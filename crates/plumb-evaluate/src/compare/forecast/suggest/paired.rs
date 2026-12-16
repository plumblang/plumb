use super::*;
use crate::compare::forecast::difference::difference;

const MAX_DIFFERENCES: usize = 512;

#[derive(Eq, PartialEq, Ord, PartialOrd)]
enum Source<'a> {
    Systematic(&'a str),
    Parameter(&'a str),
}

impl Suggestions {
    pub(super) fn search_differences(&mut self) {
        let pending: BTreeSet<_> = self.unseparated_pairs.iter().flatten().collect();
        let mut groups = BTreeMap::<_, Vec<_>>::new();
        // Subtraction can reduce a shared box only for same-sign loadings on the same symbol.
        for (role, row) in &self.roles {
            for (name, prediction) in &row.predictions {
                if !pending.contains(name) {
                    continue;
                }
                for (symbol, bias) in &prediction.biases {
                    if !bias.weight.is_zero() && !bias.outer.is_zero() {
                        groups
                            .entry((
                                name,
                                &prediction.unit,
                                Source::Systematic(symbol),
                                bias.weight.is_positive(),
                            ))
                            .or_default()
                            .push(role);
                    }
                }
                if let Some(form) = &prediction.affine {
                    for (param, loading) in &form.coefficients {
                        let range = &prediction.parameters[param].outer;
                        if range.lo != range.hi && !loading.coefficient.is_zero() {
                            groups
                                .entry((
                                    name,
                                    &prediction.unit,
                                    Source::Parameter(param),
                                    loading.coefficient.is_positive(),
                                ))
                                .or_default()
                                .push(role);
                        }
                    }
                }
            }
        }
        let mut seen = BTreeSet::new();
        for group in groups.values() {
            for (i, &first) in group.iter().enumerate() {
                for &second in &group[i + 1..] {
                    if !seen.insert((first, second)) {
                        continue;
                    }
                    let (a, b) = (&self.roles[first], &self.roles[second]);
                    if !self.unseparated_pairs.iter().any(|pair| {
                        pair.iter().all(|name| {
                            a.predictions.contains_key(name) && b.predictions.contains_key(name)
                        })
                    }) {
                        continue;
                    }
                    if self.differences.len() == MAX_DIFFERENCES {
                        self.difference_search_limited = true;
                        return;
                    }
                    let mut candidate = Candidate {
                        components: Some([first.clone(), second.clone()]),
                        study_target: a
                            .study_target
                            .as_ref()
                            .zip(b.study_target.as_ref())
                            .map(|(x, y)| format!("{x} - {y}")),
                        unit: a.unit.clone(),
                        open_responses: a
                            .open_responses
                            .union(&b.open_responses)
                            .cloned()
                            .collect(),
                        description: format!(
                            "Measure {first} and {second} together and subtract the second reading."
                        ),
                        ..Default::default()
                    };
                    for &name in &pending {
                        let outcome = match (a.predictions.get(name), b.predictions.get(name)) {
                            (Some(x), Some(y)) => difference(x, y),
                            _ => Err("both readings need accepted scalar predictions".into()),
                        };
                        match outcome {
                            Ok(p) => {
                                candidate.predictions.insert(name.clone(), p);
                            }
                            Err(why) => {
                                candidate.unavailable.insert(name.clone(), why);
                            }
                        }
                    }
                    candidate.assess(&self.unseparated_pairs, self.gaussian.as_ref());
                    self.differences
                        .insert(format!("{first} - {second}"), candidate);
                }
            }
        }
    }
}
