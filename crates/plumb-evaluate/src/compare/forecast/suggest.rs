//! Search for scalar discriminators without selecting or reading a new sample.
use super::*;
use crate::roles::{observable_roles, prediction_targets};
use power::GaussianTarget;

mod paired;

type Names = BTreeSet<String>;
pub type Pair = [String; 2];

#[derive(Default, Serialize)]
pub struct Suggestions {
    pub gaussian: Option<GaussianTarget>,
    pub excluded: BTreeMap<String, String>,
    pub different_evidence: Vec<Mismatch>,
    pub comparable_pairs: BTreeSet<Pair>,
    pub roles: BTreeMap<String, Candidate>,
    pub differences: BTreeMap<String, Candidate>,
    pub difference_search_limited: bool,
    pub shortlist: Vec<Selection>,
    pub unseparated_pairs: BTreeSet<Pair>,
}

#[derive(Serialize)]
pub struct Mismatch {
    pub theories: Pair,
    pub blocks: BTreeMap<String, &'static str>,
}

#[derive(Default, Serialize)]
pub struct Candidate {
    #[serde(skip_serializing_if = "Option::is_none")]
    pub components: Option<Pair>,
    pub study_target: Option<String>,
    pub unit: String,
    pub description: String,
    pub coordinates: Vec<String>,
    pub observations: Names,
    pub audited: BTreeMap<String, Names>,
    pub predictions: BTreeMap<String, Prediction>,
    pub unavailable: BTreeMap<String, String>,
    pub comparisons: Vec<Contrast>,
    pub separates: BTreeSet<Pair>,
    pub next: &'static str,
}

#[derive(Serialize)]
pub struct Contrast {
    pub theories: Pair,
    #[serde(flatten)]
    pub comparison: Comparison,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub sensitivity: Option<Sensitivity>,
}

#[derive(Serialize)]
pub struct Sensitivity {
    pub extra_bias_contact_per_model: String,
    pub sufficient_standard_error: Option<String>,
}

#[derive(Serialize)]
pub struct Selection {
    pub role: String,
    pub additional_pairs: BTreeSet<Pair>,
}

fn reached_roles(p: &ResolvedProgram, theory: &ResolvedTheory) -> Names {
    let mut reached: Names = prediction_targets(p, theory)
        .iter()
        .map(|name| canonical(p, name))
        .collect();
    // One connected input justifies a search. Only a complete, checked plan supplies a prediction.
    loop {
        let before = reached.len();
        for rule in p.reductions.values() {
            if rule.inputs.is_empty()
                || rule
                    .inputs
                    .iter()
                    .any(|input| reached.contains(&canonical(p, &input.dotted())))
            {
                reached.extend(
                    rule.targets
                        .iter()
                        .map(|output| canonical(p, &output.dotted())),
                );
            }
        }
        if reached.len() == before {
            return reached;
        }
    }
}

impl Suggestions {
    pub fn record(
        &mut self,
        program: &ElaboratedProgram,
        name: &str,
        audit: &AuditSummary,
        findings: &BTreeMap<String, Finding>,
    ) {
        let p = &program.resolved;
        let theory = match accepted(program, name, audit) {
            Ok(t) => t,
            Err(reason) => {
                self.excluded.insert(name.into(), reason);
                return;
            }
        };
        let reached = reached_roles(p, theory);
        for role in &reached {
            let row = self.roles.entry(role.clone()).or_default();
            if let Ok(decl) = selected_role(p, role) {
                row.study_target = p
                    .roles
                    .keys()
                    .find(|key| !key.contains("::") && canonical(p, key) == *role)
                    .cloned();
                row.unit = plumb_syntax::parser::type_text(&decl.ty);
                row.description.clone_from(&decl.doc);
                row.coordinates = decl
                    .coordinates
                    .iter()
                    .map(|c| canonical(p, &c.role.dotted()))
                    .collect();
            }
            match predict(program, name, role, audit, findings) {
                Ok(prediction) => {
                    row.predictions.insert(name.into(), prediction);
                }
                Err(reason) => {
                    row.unavailable.insert(name.into(), reason);
                }
            }
        }
        let used: Names = findings
            .values()
            .flat_map(|f| &f.observed)
            .map(|o| canonical(p, &o.name))
            .collect();
        for obs in p
            .observables
            .values()
            .filter(|o| o.layer != Layer::Prediction)
        {
            let id = canonical(p, &obs.name);
            for role in observable_roles(Some(&program.axes_roles), obs)
                .into_iter()
                .flatten()
                .flatten()
            {
                let Some(row) = self.roles.get_mut(&canonical(p, &role)) else {
                    continue;
                };
                row.observations.insert(id.clone());
                if used.contains(&id) {
                    row.audited
                        .entry(name.into())
                        .or_default()
                        .insert(id.clone());
                }
            }
        }
    }

    pub fn finish(&mut self, audits: BTreeMap<&String, &BTreeMap<String, Finding>>) {
        let eligible = audits
            .into_iter()
            .filter(|(name, _)| !self.excluded.contains_key(*name))
            .collect::<Vec<_>>();
        for (i, &(a, left)) in eligible.iter().enumerate() {
            for &(b, right) in &eligible[i + 1..] {
                let theories = [a.clone(), b.clone()];
                let blocks = evidence_mismatches(left, right);
                if blocks.is_empty() {
                    self.comparable_pairs.insert(theories);
                } else {
                    self.different_evidence.push(Mismatch { theories, blocks });
                }
            }
        }
        for (role, candidate) in &mut self.roles {
            for &(name, _) in &eligible {
                if !candidate.predictions.contains_key(name) {
                    candidate
                        .unavailable
                        .entry(name.clone())
                        .or_insert_with(|| {
                            format!("no prediction path to `{role}` from `{name}` in this audit")
                        });
                }
            }
            candidate.assess(&self.comparable_pairs, self.gaussian.as_ref());
        }
        self.unseparated_pairs.clone_from(&self.comparable_pairs);
        shortlist(
            &self.roles,
            &mut self.unseparated_pairs,
            &mut self.shortlist,
        );
        if !self.unseparated_pairs.is_empty() {
            self.search_differences();
            shortlist(
                &self.differences,
                &mut self.unseparated_pairs,
                &mut self.shortlist,
            );
        }
    }
}

// Cover new pairs first. A larger number in different units says nothing about feasibility.
fn shortlist(
    choices: &BTreeMap<String, Candidate>,
    pending: &mut BTreeSet<Pair>,
    selected: &mut Vec<Selection>,
) {
    while !pending.is_empty() {
        let mut best = None;
        let mut score = (0, false, false);
        for (role, row) in choices {
            let n = row.separates.intersection(pending).count();
            let priority = (n, !row.observations.is_empty(), row.audited.is_empty());
            if n > 0 && priority > score {
                score = priority;
                best = Some((role, row));
            }
        }
        let Some((role, row)) = best else { break };
        let additional_pairs = row.separates.intersection(pending).cloned().collect();
        pending.retain(|pair| !row.separates.contains(pair));
        selected.push(Selection {
            role: role.clone(),
            additional_pairs,
        });
    }
}

impl Candidate {
    fn assess(&mut self, pairs: &BTreeSet<Pair>, gaussian: Option<&GaussianTarget>) {
        for pair in pairs {
            self.compare(pair, gaussian);
        }
        self.next = if !self.coordinates.is_empty() {
            "define_scalar_statistic"
        } else if pairs.is_empty() {
            "review_audits"
        } else if !self.separates.is_empty() {
            if self.components.is_some() {
                "design_paired_measurement"
            } else if !self.audited.is_empty() {
                "consider_independent_repeat"
            } else if !self.observations.is_empty() {
                "review_existing_observations"
            } else {
                "design_measurement"
            }
        } else if !self.unavailable.is_empty() {
            "review_missing_predictions"
        } else if self
            .comparisons
            .iter()
            .any(|c| matches!(c.comparison, Comparison::Unresolved { .. }))
        {
            "refine_bounds_or_find_witness"
        } else {
            "seek_another_discriminator"
        };
    }

    fn compare(&mut self, pair: &Pair, gaussian: Option<&GaussianTarget>) {
        let [a, b] = pair;
        let (Some(left), Some(right)) = (self.predictions.get(a), self.predictions.get(b)) else {
            return;
        };
        let comparison = compare(left, right);
        let sensitivity = if let Comparison::Separated { gap_lower, .. } = &comparison {
            let gap = q_from_str(gap_lower).expect("a certified gap is rational");
            self.separates.insert(pair.clone());
            Some(Sensitivity {
                extra_bias_contact_per_model: q_canonical(&(&gap / q_int(2))),
                sufficient_standard_error: gaussian.map(|g| q_canonical(&(&gap / &g.factor_upper))),
            })
        } else {
            None
        };
        self.comparisons.push(Contrast {
            theories: pair.clone(),
            comparison,
            sensitivity,
        });
    }
}
