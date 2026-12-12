//! Identity of the empirical inputs, captured before forming residuals or pooling shifts.
use super::*;
use crate::graph::{audit_observation, correlations};
use plumb_domain::ComparisonInputs;
use plumb_syntax::ast::FitClause;
use plumb_syntax::elab::{canonical_def, canonical_stage};
use plumb_syntax::ir::SymbolId;
use plumb_syntax::parser::dump_expr;
use serde::Serialize;
use sha2::{Digest, Sha256};

// Stream typed sequences into the digest. Exact rationals, pi powers and enclosure
// endpoints must survive even when display rounding gives the same reported score.
pub(super) fn digest(value: impl Serialize) -> String {
    let mut hash = Sha256::new();
    serde_json::to_writer(&mut hash, &value).expect("comparison inputs serialize");
    format!("{:x}", hash.finalize())
}

fn dataset(artifact: &LoadedArtifact) -> Option<std::borrow::Cow<'_, str>> {
    match artifact {
        LoadedArtifact::Dense(_, source, _) | LoadedArtifact::Table(_, source) => {
            Some(source.dataset_sha256())
        }
        other => other.file_sha256().map(Into::into),
    }
}

#[derive(Clone)]
struct Operand {
    symbol: SymbolId,
    unit: String,
    rows: String,
    data: Option<String>,
    covariance: Option<String>,
    uncertainty: String,
    conditions: String,
}

#[derive(Clone, Default)]
pub(super) struct Inputs {
    operands: BTreeMap<String, Operand>,
    shifts: BTreeMap<String, String>,
    joint: Option<String>,
    coordinates: BTreeMap<String, String>,
    predictions: BTreeMap<String, String>,
}

impl Inputs {
    pub(super) fn capture(
        &mut self,
        program: &ElaboratedProgram,
        obs: &ResolvedObservable,
        run: &ObsRun,
        empirical: bool,
    ) {
        if self
            .operands
            .get(&obs.name)
            .is_some_and(|op| !empirical || op.data.is_some())
        {
            return;
        }
        let p = &program.resolved;
        let mut data = Vec::new();
        let mut uncertainty = Vec::new();
        let mut conditions = Vec::new();
        let mut selection = Vec::new();
        for (i, stage) in obs.stages.iter().enumerate() {
            let group = match &stage.node {
                Stage::Value(_) | Stage::Transform { .. } | Stage::DerivedFrom(_) => &mut data,
                Stage::Noise { .. }
                | Stage::NoNoise(_)
                | Stage::Shared { .. }
                | Stage::Bounded { .. } => &mut uncertainty,
                Stage::Select { .. } => &mut selection,
                Stage::Conditioned { .. } | Stage::Assuming(_) => &mut conditions,
                Stage::Supersedes { .. } => continue,
            };
            group.push((i, canonical_stage(&stage.node)));
        }
        let roles = run
            .rows
            .iter()
            .filter_map(|row| row.role.as_deref())
            .collect::<BTreeSet<_>>()
            .into_iter()
            .map(|name| {
                (
                    name,
                    (
                        symbol_id(p, name),
                        program.canonical_items.get(&format!("role:{name}")),
                    ),
                )
            })
            .collect::<BTreeMap<_, _>>();
        let coordinates = vector_axes(obs)
            .and_then(|name| p.artifacts.get(&name))
            .into_iter()
            .flat_map(|axis| axis.coordinates())
            .map(|c| (&c.name.text, c.source_key(), symbol_id(p, &c.role.dotted())))
            .collect::<Vec<_>>();
        let dimension = program
            .observable_shapes
            .get(&obs.name)
            .map(|shape| shape.dim());
        let rows = digest((
            &run.unit,
            &run.scale,
            &run.row_units,
            &run.axis_sha,
            &run.rows,
            dimension,
            roles,
            coordinates,
            &run.selected,
            selection,
        ));
        let data = empirical.then(|| {
            digest((
                symbol_id(p, &run.name),
                obs.layer,
                data,
                &run.value_sha,
                &run.vals,
            ))
        });
        let (statistical, published) = match &run.noise {
            Noise::Absent => (None, None),
            Noise::Sigma(sigmas) => (Some(digest(("sigma", sigmas))), None),
            Noise::Cov(cov, source) => (Some(digest(("cov", source, cov))), None),
            Noise::Dense(_, source) => (Some(digest(("dense", source))), None),
            Noise::Precision(precision, source) => (
                Some(precision.receipt_identity(source, &run.unit, &run.selected)),
                None,
            ),
            Noise::Limit { confidence } => (None, Some(digest(("limit", confidence)))),
            Noise::Null { p_value } => (None, Some(digest(("null", p_value)))),
            Noise::PublishedInterval(interval) => (None, Some(digest(("interval", interval)))),
        };
        let covariance = (statistical.is_some() || !run.shared.is_empty() || !run.prims.is_empty())
            .then(|| digest((&run.selected, statistical, &run.shared, &run.prims)));
        let uncertainty = digest((
            uncertainty,
            &covariance,
            published,
            &run.boxes,
            &run.response_radii,
            &run.residual_constrained,
        ));
        self.operands.insert(
            run.name.clone(),
            Operand {
                symbol: symbol_id(p, &run.name),
                unit: run.unit.clone(),
                rows,
                data,
                covariance,
                uncertainty,
                conditions: digest((conditions, &run.conditioning)),
            },
        );
    }

    pub(super) fn scalar_coordinates(
        &mut self,
        program: &ResolvedProgram,
        bindings: &BTreeMap<String, Real>,
        runs: &[ObsRun],
        plan: &Plan<'_>,
    ) {
        for row in runs
            .iter()
            .flat_map(|run| &run.rows)
            .filter(|row| row.index.is_none())
        {
            let Some(role) = row.role.as_deref() else {
                continue;
            };
            let declared = program
                .roles
                .get(role)
                .into_iter()
                .flat_map(|r| r.coordinates.iter().map(|c| &c.name.text));
            let bound = plan
                .producer(role)
                .into_iter()
                .flat_map(|p| p.arm.binders.iter().map(|b| &b.text));
            for name in declared.chain(bound) {
                if let Some(value) = bindings.get(name) {
                    self.coordinates.insert(name.clone(), digest(value));
                }
            }
        }
    }

    pub(super) fn prediction(&mut self, name: &str, values: impl Serialize) {
        let key = self
            .operands
            .get(name)
            .map_or_else(|| name.to_owned(), |op| digest(&op.symbol));
        self.predictions.insert(key, digest(values));
    }

    pub(super) fn bound(&mut self, run: &ObsRun, test: impl Serialize, limit: &Real) {
        let operand = self
            .operands
            .get_mut(&run.name)
            .expect("observed bound input");
        operand.conditions = digest((&operand.conditions, "bound", &test));
        self.prediction(&run.name, (test, limit));
    }

    pub(super) fn coincidence(&mut self, run: &ObsRun, efficiency: &Real) {
        let operand = self
            .operands
            .get_mut(&run.name)
            .expect("observed selection input");
        operand.rows = digest((&operand.rows, "coincidence", efficiency));
    }

    pub(super) fn prediction_digest(&self, model: &str) -> String {
        digest((model, &self.predictions))
    }

    pub(super) fn prediction_shifts(&mut self, run: &ObsRun, shifts: &[BoxTerm]) {
        if !shifts.is_empty() {
            self.shifts
                .insert(digest(&self.operands[&run.name].symbol), digest(shifts));
        }
    }

    pub(super) fn joint(&mut self, covariance: Option<&CovSandwich>) {
        self.joint = covariance.map(digest);
    }

    pub(super) fn covariance(&self) -> Option<String> {
        let mut blocks = self
            .operands
            .values()
            .filter_map(|operand| Some((&operand.symbol, operand.covariance.as_ref()?)))
            .collect::<Vec<_>>();
        blocks.sort_unstable();
        (!blocks.is_empty() || self.joint.is_some()).then(|| digest((blocks, &self.joint)))
    }

    pub(super) fn data(&self, run: &ObsRun) -> String {
        self.operands[&run.name]
            .data
            .clone()
            .expect("observed data are recorded")
    }

    pub(super) fn rows(&self, run: &ObsRun) -> String {
        self.operands[&run.name].rows.clone()
    }
}

impl Kernel<'_> {
    pub(super) fn comparison_inputs(&self, plan: Option<&Plan<'_>>) -> Option<ComparisonInputs> {
        let inputs = &self.inputs;
        let operands = &inputs.operands;
        let names = self
            .cmp
            .observed
            .iter()
            .map(Path::dotted)
            .collect::<Vec<_>>();
        let units = names
            .iter()
            .map(|name| Some(operands.get(name)?.unit.clone()))
            .collect::<Option<Vec<_>>>()?;
        let symbols = |cmp: &ResolvedCompare| {
            cmp.observed
                .iter()
                .map(|path| symbol_id(self.p, &path.dotted()))
                .collect::<Vec<_>>()
        };
        let fields = |field: fn(&Operand) -> &str| {
            let mut fields = operands
                .values()
                .map(|op| (op.data.as_ref().map(|_| &op.symbol), field(op)))
                .collect::<Vec<_>>();
            fields.sort_unstable();
            fields
        };
        let mut data = operands
            .values()
            .filter_map(|r| Some((&r.symbol, r.data.as_ref()?)))
            .collect::<Vec<_>>();
        data.sort_unstable();
        let lineage = self
            .cmp
            .observed
            .iter()
            .map(|path| {
                let observation = audit_observation(self.prog, path);
                (observation.symbol, observation.lineage)
            })
            .collect::<Vec<_>>();
        let mut factors = Vec::new();
        let mut projection = None;
        let mut controls = Vec::new();
        for name in operands.keys() {
            if let Some(factor) = self.factors.get(name) {
                factors.push(digest(factor.as_ref()));
            }
        }
        if let Some(fit) = self.p.fits.get(&self.cmp.name) {
            for clause in &fit.decl.clauses {
                match &clause.node {
                    FitClause::Pin(ids, path) => {
                        let factor = self.factors.get(&path.dotted())?;
                        factors.push(digest((
                            ids.iter().map(|id| &id.text).collect::<Vec<_>>(),
                            factor.as_ref(),
                        )));
                    }
                    FitClause::Valid(id, (lo, hi)) => {
                        controls.push(digest(("valid", &id.text, dump_expr(lo), dump_expr(hi))));
                    }
                    FitClause::Defect(expr) => controls.push(digest(("defect", dump_expr(expr)))),
                    FitClause::Projected {
                        basis,
                        rounding,
                        discard_contrasts,
                    } => {
                        let matrix = self.prog.artifacts.get(&basis.dotted())?;
                        projection = Some(digest((
                            dataset(matrix),
                            rounding.as_ref().map(dump_expr),
                            discard_contrasts,
                        )));
                    }
                    _ => {}
                }
            }
        }
        let pairs = correlations(self.p, &self.cmp.observed, Some(self.cmp.model_name()))
            .into_iter()
            .map(|(name, c)| {
                let source = match &c.cov.kind {
                    ExprKind::Name(path) => {
                        self.prog.artifacts.get(&path.dotted()).and_then(dataset)
                    }
                    _ => None,
                };
                (
                    self.prog.canonical_items.get(&format!("correlated:{name}")),
                    source,
                )
            })
            .collect::<Vec<_>>();
        let declarations = crate::ledger::empirical_declarations(
            self.prog,
            std::iter::once(self.cmp).chain(self.evidence.blocks.iter().copied()),
            operands
                .iter()
                .map(|(name, op)| (name.as_str(), op.data.is_some())),
            plan,
        );
        // A theory can supply both an empirical calibration and a candidate prediction.
        // Only the members reached from the empirical side belong to this question.
        let members = declarations
            .members
            .into_iter()
            .map(|(name, member)| {
                let theory = &self.p.theories[name];
                (
                    symbol_id(self.p, name),
                    theory
                        .origins
                        .get(member)
                        .map(|origin| symbol_id(self.p, origin)),
                    theory
                        .member_mixins
                        .get(member)
                        .map(|origin| symbol_id(self.p, &origin.mixin)),
                    canonical_def(&theory.defs[member]),
                )
            })
            .collect::<BTreeSet<_>>();
        // A published summary can cite an upstream measurement without re-evaluating it.
        let cited = declarations
            .observations
            .into_iter()
            .filter(|name| !operands.contains_key(*name))
            .map(|name| {
                (
                    symbol_id(self.p, name),
                    self.prog.canonical_items.get(&format!("observable:{name}")),
                )
            })
            .collect::<Vec<_>>();
        let assets = declarations
            .artifacts
            .into_iter()
            .filter_map(|name| {
                let artifact = self.p.artifacts.get(name)?;
                Some((
                    symbol_id(self.p, name),
                    plumb_syntax::parser::type_text(&artifact.ty),
                    self.prog.artifacts.get(name).and_then(dataset),
                    artifact
                        .axes
                        .iter()
                        .map(|axis| self.prog.artifacts.get(&axis.dotted()).and_then(dataset))
                        .collect::<Vec<_>>(),
                ))
            })
            .collect::<Vec<_>>();
        let cuts = std::iter::once(self.cmp)
            .chain(self.evidence.blocks.iter().copied())
            .map(|cmp| {
                (
                    symbols(cmp),
                    &cmp.scope_alpha,
                    cmp.judges
                        .iter()
                        .filter_map(|judge| match &judge.node {
                            Judge::Accept(expr) => Some(dump_expr(expr)),
                            _ => None,
                        })
                        .collect::<Vec<_>>(),
                )
            })
            .collect::<Vec<_>>();
        Some(ComparisonInputs {
            units,
            rows_sha256: digest((
                symbols(self.cmp),
                fields(|r| &r.rows),
                &inputs.coordinates,
                projection,
            )),
            data_sha256: digest((data, lineage, cited, assets, factors)),
            uncertainty_sha256: digest((
                fields(|r| &r.uncertainty),
                &inputs.shifts,
                pairs,
                &inputs.joint,
            )),
            conditions_sha256: digest((
                fields(|r| &r.conditions),
                declarations.helpers,
                members,
                declarations.lengths.into_inner(),
                cuts,
                controls,
            )),
        })
    }
}

/// A scope may certify an additional named cut separately from its joint likelihood.
pub fn include_condition(inputs: &mut ComparisonInputs, name: &str, value: &str) {
    inputs.conditions_sha256 = digest((&inputs.conditions_sha256, name, value));
}

/// A joint contour witness must identify every tested endpoint, in order.
pub fn combined_inputs<'a>(
    findings: impl Iterator<Item = &'a Finding>,
) -> Option<ComparisonInputs> {
    let inputs = findings
        .map(|f| f.comparison_inputs.as_ref())
        .collect::<Option<Vec<_>>>()?;
    let combine = |field: fn(&ComparisonInputs) -> &str| {
        digest(inputs.iter().map(|i| field(i)).collect::<Vec<_>>())
    };
    Some(ComparisonInputs {
        units: inputs.iter().flat_map(|i| i.units.clone()).collect(),
        rows_sha256: combine(|i| &i.rows_sha256),
        data_sha256: combine(|i| &i.data_sha256),
        uncertainty_sha256: combine(|i| &i.uncertainty_sha256),
        conditions_sha256: combine(|i| &i.conditions_sha256),
    })
}
