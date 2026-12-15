use super::*;
use plumb_syntax::ast::{Emission, FitDecl};
use plumb_syntax::diag::{Code, Diagnostic};
use plumb_syntax::{elab, ir::Dim};

fn design_axis<'a>(
    prog: &'a ElaboratedProgram,
    f: &FitDecl,
    index: usize,
) -> Option<&'a [AxesItem]> {
    let artifact = prog.resolved.artifacts.get(&f.model.dotted())?;
    let axis = artifact.axes.get(index)?.dotted();
    match prog.artifacts.get(&axis)? {
        LoadedArtifact::Axes(a, _) => Some(&a.items),
        _ => None,
    }
}
fn parameters<'a>(prog: &'a ElaboratedProgram, f: &FitDecl) -> Option<&'a [AxesItem]> {
    design_axis(prog, f, 0)
}
pub(super) fn emission(
    prog: &ElaboratedProgram,
    fit: &FitDecl,
    e: &Emission,
    params: &[AxesItem],
) -> Option<(Q, Vec<Q>)> {
    let mut env = Env::new();
    let ids: Vec<_> = (0..params.len() as u64).collect();
    for (p, &i) in params.iter().zip(&ids) {
        let s = super::forward::parse_unit_text(&prog.resolved.units, &p.unit)?;
        let poly = MPoly::var_pi(i, s.pi_pow).mul(&MPoly::lift(&Real::Exact(s.exact))?)?;
        env.insert(format!("{}[{}]", fit.parameter_name(), p.id), poly);
    }
    let ctx = Ctx::new(prog);
    let s = UnitScale::one();
    let result = Ev::root(&ctx, None, &s).eval(&e.expr, &env).ok()?;
    let role = &prog.resolved.roles.get(&e.role.dotted())?.ty;
    let unit = match role {
        Type::Unit(u) => unit_scale(&prog.resolved.units, u)?,
        _ => UnitScale::one(),
    };
    let normalized = result.div(&MPoly::lift(&Real::int(1).scale_unit(&unit))?)?;
    if normalized.pi_pow().is_some_and(|power| power != 0) {
        return None;
    }
    normalized.affine_terms(&ids)
}

fn located_parameters<'a>(
    p: &ResolvedProgram,
    params: &'a [AxesItem],
) -> Result<Vec<(usize, &'a AxesItem)>, (&'a AxesItem, String)> {
    let mut located = Vec::new();
    for (index, row) in params.iter().enumerate() {
        if row.typed_coordinates().is_none() {
            let values = plumb_syntax::coordinates::parse(&p.units, &row.coordinate, &[])
                .map_err(|detail| (row, detail))?;
            if values.is_empty() && row.object.is_none() {
                continue;
            }
        }
        located.push((index, row));
    }
    Ok(located)
}

pub fn check_emissions(prog: &mut ElaboratedProgram) -> Vec<Diagnostic> {
    let mut diags = Vec::new();
    if prog.resolved.fits.is_empty() {
        return diags;
    }
    let mut projections = BTreeMap::<String, BTreeMap<String, AxesItem>>::new();
    for (name, f) in &prog.resolved.fits {
        let f = &f.decl;
        let ctx = Ctx::new(prog);
        let params = parameters(prog, f);
        if let Err((span, message)) = declared_limits(&ctx, f, params.unwrap_or_default()) {
            diags.push(Diagnostic::syntax_error(
                Code::InvalidFitBound,
                span,
                message,
                Code::InvalidFitBound.explanation(),
            ));
        }
        let Some(params) = params else {
            continue;
        };
        let p = &prog.resolved;
        let located = match located_parameters(p, params) {
            Ok(rows) => rows,
            Err((row, detail)) => {
                // Declared coordinate signatures already report failures on the manifest.
                let key = p.artifacts[&f.model.dotted()].axes[0].dotted();
                let axis = p.artifacts.get(&key);
                if axis.is_some_and(|a| !a.coordinates().is_empty())
                    || p.axis_item_role(row)
                        .is_ok_and(|r| !p.roles[r].coordinates.is_empty())
                {
                    continue;
                }
                diags.push(Diagnostic::syntax_error(
                    Code::RoleMismatch,
                    axis.map_or(f.model.span, |a| a.name_span),
                    format!("fit parameter `{}` of `{key}`: {detail}", row.id),
                    "give each coordinate once, with a number and a valid unit if needed",
                ));
                continue;
            }
        };
        for e in f.emissions() {
            let Some((_, weights)) = emission(prog, f, e, params) else {
                diags.push(Diagnostic::syntax_error(
                    Code::NonAffineEmission,
                    e.expr.span,
                    "emission is not an exact affine function of the fitted coordinates",
                    Code::NonAffineEmission.explanation(),
                ));
                continue;
            };
            if !p.roles[&e.role.dotted()].coordinates.is_empty() {
                continue;
            }
            // Only nonzero coefficients locate an unsigned emission. A cancelled
            // term or an unused let binding must not move a fitted measurement.
            let mut locations = located
                .iter()
                .filter_map(|&(index, row)| (!weights[index].is_zero()).then_some(row));
            if let Some(first) = locations.next() {
                if locations.all(|other| p.same_physical_coordinates(Some(first), Some(other))) {
                    projections
                        .entry(name.clone())
                        .or_default()
                        .insert(e.label.text.clone(), first.clone());
                } else {
                    diags.push(Diagnostic::syntax_error(
                        Code::RoleMismatch,
                        e.expr.span,
                        format!(
                            "fit emission `{}` combines different physical coordinates or catalogue objects",
                            e.label.text
                        ),
                        "emit each location separately or combine parameters for the same object and location",
                    ));
                }
            }
        }
    }
    plumb_syntax::elab::bind_fit_coordinates(prog, &projections, &mut diags);
    for fit in prog.resolved.fits.values() {
        check_pins(prog, &fit.decl, &mut diags);
    }
    for cmp in prog.resolved.compares.values() {
        if crate::graph::derived_upstreams(prog, &cmp.name)
            .iter()
            .any(|k| prog.resolved.fits.contains_key(k))
            && let Some(detail) = crate::graph::detect_unmodeled_included_nuisance(prog, cmp)
        {
            diags.push(Diagnostic::syntax_error(
                Code::NuisanceDoubleCounted,
                cmp.span,
                detail,
                Code::NuisanceDoubleCounted.explanation(),
            ));
        }
    }
    diags
}

use super::validated::Factor as Precision;
use plumb_syntax::{ast::FitClause, ir::ResolvedFit};

#[derive(Default)]
struct DeclaredLimits {
    validity: BTreeMap<usize, Interval>,
    defect: Q,
    covariance_rounding: Q,
}

fn declared_limits(
    ctx: &Ctx<'_>,
    fit: &FitDecl,
    params: &[AxesItem],
) -> Result<DeclaredLimits, (plumb_syntax::span::Span, &'static str)> {
    let mut limits = DeclaredLimits::default();
    let one = UnitScale::one();
    let eval = Ev::root(ctx, None, &one);
    for c in &fit.clauses {
        let error = |msg| (c.span, msg);
        let exact = |expr, unit: &UnitScale| {
            eval.real(expr, &Env::new())
                .ok()?
                .unscale_unit(unit)?
                .exact()
                .cloned()
        };
        match &c.node {
            FitClause::Valid(id, (lo, hi)) => {
                let Some(j) = params.iter().position(|axis| axis.id == id.text) else {
                    continue;
                };
                let unit =
                    super::forward::parse_unit_text(&ctx.program.resolved.units, &params[j].unit)
                        .ok_or_else(|| error("invalid validity unit"))?;
                let lo = exact(lo, &unit)
                    .ok_or_else(|| error("validity lower endpoint must be exact"))?;
                let hi = exact(hi, &unit)
                    .ok_or_else(|| error("validity upper endpoint must be exact"))?;
                if lo > hi {
                    return Err(error("fit validity bounds are reversed"));
                }
                limits.validity.insert(j, Interval::new(lo, hi));
            }
            FitClause::Projected {
                rounding: Some(bound),
                ..
            } => {
                limits.covariance_rounding = exact(bound, &one)
                    .filter(|bound| !bound.is_negative())
                    .ok_or_else(|| {
                        error("covariance rounding bound must be exact and nonnegative")
                    })?;
            }
            FitClause::Defect(bound) => {
                let value = eval
                    .real(bound, &Env::new())
                    .ok()
                    .filter(|value| !value.lo().is_negative())
                    .ok_or_else(|| {
                        error("Gaussianity defect must have a certified nonnegative bound")
                    })?;
                limits.defect = value.hi();
            }
            _ => {}
        }
    }
    Ok(limits)
}

fn check_pins(prog: &ElaboratedProgram, f: &FitDecl, diags: &mut Vec<Diagnostic>) {
    let p = &prog.resolved;
    let Some(params) = parameters(prog, f) else {
        return;
    };
    let mut sources = BTreeSet::new();
    let mut inputs = f.observed.iter().map(Path::dotted).collect::<Vec<_>>();
    for clause in &f.clauses {
        let FitClause::Pin(ids, path) = &clause.node else {
            continue;
        };
        let key = path.dotted();
        let mut fail = |code: Code, msg: String| {
            diags.push(Diagnostic::syntax_error(
                code,
                path.span,
                msg,
                code.explanation(),
            ))
        };
        let Some((name, up, view)) = p.fit_target(&key) else {
            fail(
                Code::NonAffineEmission,
                "pin requires an emitted affine fit factor".into(),
            );
            continue;
        };
        if !sources.insert(symbol_id(p, name)) {
            fail(
                Code::SplitFactorPin,
                format!("axes from `{name}` occur in separate pins"),
            );
            continue;
        }
        let mut emitted = up.decl.emissions().collect::<Vec<_>>();
        if let Some(view) = view {
            if let Some(list) = up.decl.clauses.iter().find_map(|c| match &c.node {
                FitClause::View(id, list) if id.text == view => Some(list),
                _ => None,
            }) {
                emitted = list
                    .iter()
                    .filter_map(|id| up.decl.emissions().find(|e| e.label.text == id.text))
                    .collect();
            } else {
                emitted.retain(|e| e.label.text == view);
            }
        }
        if emitted.len() != ids.len()
            || ids.iter().map(|v| &v.text).collect::<BTreeSet<_>>().len() != ids.len()
        {
            fail(
                Code::RoleMismatch,
                "pin needs each axis of the selected view exactly once".into(),
            );
            continue;
        }
        for id in ids {
            let Some(param) = params.iter().find(|v| v.id == id.text) else {
                fail(
                    Code::UnresolvedName,
                    format!("unknown design parameter `{}`", id.text),
                );
                continue;
            };
            let axis = if ids.len() == 1 {
                emitted.first().copied()
            } else {
                emitted.iter().find(|e| e.label.text == id.text).copied()
            };
            if axis.is_none_or(|e| {
                p.axis_item_role(param).ok().map(|r| symbol_id(p, r))
                    != Some(symbol_id(p, &e.role.dotted()))
            }) {
                fail(
                    Code::RoleMismatch,
                    format!("exported role does not match parameter `{}`", id.text),
                );
            } else if let Some(e) = axis
                && prog
                    .fit_emission_axis(&format!("{name}.{}", e.label.text))
                    .is_none_or(|row| !p.same_physical_coordinates(Some(row), Some(param)))
            {
                fail(
                    Code::RoleMismatch,
                    format!(
                        "exported coordinates and catalogue object must match parameter `{}`",
                        id.text
                    ),
                );
            }
        }
        let (inc, loaded) = crate::graph::observable_nuisance_sets(prog, &key);
        for input in &inputs {
            let (other, shared) = crate::graph::observable_nuisance_sets(prog, input);
            if let Some((_, label)) = inc
                .iter()
                .find(|(k, _)| other.contains_key(*k) || shared.contains_key(*k))
                .or_else(|| loaded.iter().find(|(k, _)| other.contains_key(*k)))
            {
                fail(
                    Code::NuisanceDoubleCounted,
                    format!("pinned covariance already includes shared nuisance `{label}`"),
                );
            }
        }
        inputs.push(key);
    }
}
fn axis_error() -> Halt {
    Halt::Blocked(
        RefusalReason::AxisMismatch,
        None,
        "fit data and matrix axes differ".into(),
    )
}

// One-to-one columns preserve object identity under rescaling and permutation.
// A shared parameter can span several independent objects.
fn check_object_projections(
    params: &[AxesItem],
    rows: &[AxesItem],
    design: &[Vec<Q>],
    selected: &[usize],
) -> Run<()> {
    if !params.iter().chain(rows).any(|row| row.object.is_some()) {
        return Ok(());
    }
    for (param, column) in params.iter().zip(design) {
        let mut support = selected.iter().copied().filter(|&i| !column[i].is_zero());
        let Some(i) = support.next() else { continue };
        if support.next().is_none()
            && !param.same_object(&rows[i])
            && design.iter().filter(|col| !col[i].is_zero()).count() == 1
        {
            return Err(Halt::Blocked(
                RefusalReason::AxisMismatch,
                None,
                format!(
                    "design parameter `{}` and its observation `{}` must identify the same catalogue object",
                    param.id, rows[i].id
                ),
            ));
        }
    }
    Ok(())
}

fn matrix_data(prog: &ElaboratedProgram, path: &Path) -> Run<(Vec<Vec<Q>>, String)> {
    let key = path.dotted();
    if prog
        .resolved
        .artifacts
        .get(&key)
        .is_some_and(|art| matches!(&art.ty, Type::Named { args, .. } if !args.is_empty()))
    {
        return Err(Halt::Blocked(
            RefusalReason::Unsupported,
            Some(key),
            "a fit reads design and basis matrix entries as printed; declare it as a bare `Matrix`"
                .into(),
        ));
    }
    match prog.artifacts.get(&key) {
        Some(LoadedArtifact::Dense(d, source, _)) if d.shape.len() == 2 => {
            let mut rows = Vec::new();
            for (i, row) in d.data.chunks(d.shape[1].max(1)).enumerate() {
                rows.push(
                    row.iter()
                        .enumerate()
                        .map(|(j, &x)| {
                            if d.exact {
                                Q::from_float(x)
                            } else {
                                prog.decimal_covariances
                                    .get(&source.file_sha256)?
                                    .get(i * d.shape[1] + j)
                                    .and_then(|v| q_from_str(v))
                            }
                        })
                        .collect::<Option<Vec<_>>>()
                        .ok_or_else(axis_error)?,
                );
            }
            Ok((rows, source.dataset_sha256().into_owned()))
        }
        Some(LoadedArtifact::Matrix(m, sha)) => Ok((
            m.entries
                .iter()
                .map(|r| r.iter().map(|v| q_from_str(v)).collect())
                .collect::<Option<_>>()
                .ok_or_else(axis_error)?,
            sha.clone(),
        )),
        _ => Err(Halt::Blocked(
            RefusalReason::MissingAsset,
            Some(key),
            "fit requires the pinned matrix".into(),
        )),
    }
}
pub(super) fn mat_vec(a: &[Vec<Interval>], x: &[Interval]) -> Vec<Interval> {
    if x.len() > 8
        && let Some(product) = float_mat_vec(a, x)
    {
        return product;
    }
    a.iter()
        .map(|r| {
            r.iter()
                .zip(x)
                .filter(|(v, w)| !v.is_zero() && !w.is_zero())
                .fold(Interval::from_int(0), |s, (v, w)| s.add(&v.mul(w)))
        })
        .collect()
}
fn float_mat_vec(a: &[Vec<Interval>], x: &[Interval]) -> Option<Vec<Interval>> {
    let outward = |v: &Interval| -> Option<(f64, f64)> {
        Some((v.lo.to_f64()?.next_down(), v.hi.to_f64()?.next_up()))
    };
    let args = x.iter().map(outward).collect::<Option<Vec<_>>>()?;
    a.iter()
        .map(|row| {
            let mut lo = 0.;
            let mut hi = 0.;
            for ((c, x), v) in row.iter().zip(x).zip(&args) {
                if c.is_zero() || x.is_zero() {
                    continue;
                }
                let (l, h) = outward(c)?;
                let products = [l * v.0, l * v.1, h * v.0, h * v.1];
                if products.iter().any(|x| !x.is_finite()) {
                    return None;
                }
                lo = (lo
                    + products
                        .into_iter()
                        .fold(f64::INFINITY, f64::min)
                        .next_down())
                .next_down();
                hi = (hi
                    + products
                        .into_iter()
                        .fold(f64::NEG_INFINITY, f64::max)
                        .next_up())
                .next_up();
            }
            Some(Interval::new(Q::from_float(lo)?, Q::from_float(hi)?))
        })
        .collect()
}
fn apply(row: &[Q], v: &[Real]) -> Real {
    row.iter()
        .zip(v)
        .filter(|(q, _)| !q.is_zero())
        .fold(Real::int(0), |s, (a, b)| s.add(&b.scale(a)))
}
struct Metric {
    blocks: Vec<(std::ops::Range<usize>, Precision)>,
}
impl Metric {
    fn gram(&self, cols: &[Vec<Real>]) -> Run<Vec<Vec<Interval>>> {
        if let [(rows, block)] = self.blocks.as_slice()
            && rows.start == 0
            && cols.iter().all(|c| c.len() == rows.end)
        {
            return block.gram(cols);
        }
        let mut g = vec![vec![Interval::from_int(0); cols.len()]; cols.len()];
        for (rows, block) in &self.blocks {
            let values: Vec<_> = cols.iter().map(|col| col[rows.clone()].to_vec()).collect();
            for (r, delta) in g.iter_mut().zip(block.gram(&values)?) {
                for (a, b) in r.iter_mut().zip(delta) {
                    *a = a.add(&b);
                }
            }
        }
        Ok(g)
    }
}
struct FitData {
    x: Vec<Vec<Q>>,
    y: Vec<Real>,
    metric: Metric,
    pinned_domains: Vec<PinnedDomain>,
    defect: Q,
}

struct PinnedDomain {
    source: String,
    axis: String,
    parameter: usize,
    interval: Interval,
}

impl PinnedDomain {
    fn check(&self, values: &Interval) -> Run<()> {
        factors::gate_domain(&self.source, &self.axis, values, &self.interval)
    }
}
impl FitData {
    fn normal(&self, responses: &systematics::Responses) -> Run<Vec<Vec<Interval>>> {
        let mut cols: Vec<_> = self
            .x
            .iter()
            .map(|col| col.iter().cloned().map(Real::Exact).collect())
            .collect();
        cols.push(self.y.clone());
        cols.extend(responses.columns.values().cloned());
        self.metric.gram(&cols)
    }
    fn profile_systematics(
        &self,
        proposal: &[Q],
        responses: &systematics::Responses,
    ) -> Run<(Interval, Vec<Interval>)> {
        if responses.bounded.len() > MAX_BOX_DIMENSIONS {
            return Err(too_many_boxes(responses.bounded.len(), MAX_BOX_DIMENSIONS));
        }
        // [residual, bounded, design, Gaussian]. First marginalize unit-prior Gaussian
        // columns, then profile the free design coordinates by a Schur complement.
        let mut cols = vec![self.residual(proposal)];
        cols.extend(
            responses
                .bounded
                .iter()
                .map(|k| responses.columns[k].clone()),
        );
        let k = cols.len();
        cols.extend(
            self.x
                .iter()
                .map(|r| r.iter().cloned().map(Real::Exact).collect()),
        );
        cols.extend(
            responses
                .columns
                .iter()
                .filter(|(s, _)| !responses.bounded.contains(*s))
                .map(|(_, col)| col.clone()),
        );
        let g = validated::marginalized(
            &self.metric.gram(&cols)?,
            responses.columns.len() - responses.bounded.len(),
        )?;
        let n = g[k..].iter().map(|r| r[k..].to_vec()).collect::<Vec<_>>();
        let inv = crate::linalg::small::inverse(&n).ok_or_else(|| {
            Halt::Unresolved("cannot certify the marginalized normal inverse".into())
        })?;
        let mut qhat: Vec<_> = proposal.iter().cloned().map(Interval::point).collect();
        let mut effective = g[..k].iter().map(|r| r[..k].to_vec()).collect::<Vec<_>>();
        for (i, r) in effective.iter_mut().enumerate() {
            let v = mat_vec(&inv, &g[i][k..]);
            // At box coordinate b, the GLS minimizer is proposal + H(r + B b),
            // where H uses the Gaussian-marginalized metric and each |b_j| <= 1.
            for (q, shift) in qhat.iter_mut().zip(&v) {
                if i == 0 {
                    *q = q.add(shift);
                } else {
                    let radius = shift.abs().hi;
                    *q = q.add(&Interval::new(-&radius, radius));
                }
            }
            for (j, a) in r.iter_mut().enumerate() {
                let d = v
                    .iter()
                    .zip(&g[j][k..])
                    .fold(Interval::from_int(0), |s, (a, b)| s.add(&a.mul(b)));
                *a = a.sub(&d);
            }
        }
        Ok((validated::box_range(&effective)?, qhat))
    }
    fn residual(&self, point: &[Q]) -> Vec<Real> {
        let mut r = self.y.clone();
        for (x, q) in self.x.iter().zip(point) {
            for (v, xi) in r.iter_mut().zip(x) {
                if !xi.is_zero() {
                    *v = v.sub(&Real::Exact(xi * q));
                }
            }
        }
        r
    }
}

pub fn evaluate_fit(
    prog: &ElaboratedProgram,
    fit: &ResolvedFit,
    memo: &CertificateSession,
    factors: &mut Factors,
) -> Finding {
    let f = &fit.decl;
    let cmp = ResolvedCompare {
        scope_alpha: None,
        name: f.name.text.clone(),
        observed: f.observed.clone(),
        model: Expr {
            kind: ExprKind::Name(f.model.clone()),
            span: f.model.span,
        },
        judges: f.judges.clone(),
        method: f.method.clone(),
        span: fit.span,
        name_span: f.name.span,
    };
    let mut output = Factors::new();
    let mut finding =
        evaluate_with_kernel(prog, &cmp, memo, factors, Default::default(), |k, _| {
            k.gls(fit, &mut output)
        });
    if !output.is_empty()
        && let Some(inputs) = &finding.comparison_inputs
    {
        let empirical = identity::digest(inputs);
        for (name, mut factor) in output {
            std::sync::Arc::make_mut(&mut factor)
                .inputs
                .insert("comparison_inputs.sha256".into(), empirical.clone());
            factors.insert(name, factor);
        }
    }
    finding.assumptions = crate::ledger::own_obligation_ledger(prog, &cmp.name);
    finding
}

impl Kernel<'_> {
    fn pin_factors(
        &mut self,
        f: &FitDecl,
        params: &[AxesItem],
        data: &mut FitData,
        responses: &mut systematics::Responses,
        observed: &[ObsRun],
        ctx: &Ctx<'_>,
    ) -> Run<()> {
        let mut consumed = f.observed.iter().map(Path::dotted).collect::<Vec<_>>();
        for c in &f.clauses {
            let FitClause::Pin(ids, path) = &c.node else {
                continue;
            };
            let name = path.dotted();
            let factor = self.factors.get(&name).cloned().ok_or_else(|| {
                Halt::Blocked(
                    RefusalReason::BlockedByUpstream,
                    Some(name.clone()),
                    "upstream factor is unavailable".into(),
                )
            })?;
            if !factor.affine {
                return Err(Halt::Blocked(
                    RefusalReason::UnknownDatasetDependence,
                    Some(name),
                    "sequential stacking requires an affine factor".into(),
                ));
            }
            let defect = factors::gate_defect(&name, &factor)?;
            let domain = factors::domain(&self.prog.resolved.units, &name, &factor)?;
            let missing = observed
                .iter()
                .flat_map(|r| &r.residual_constrained)
                .find(|sym| {
                    factor.nuisance_loadings.contains_key(*sym)
                        || factor.bounded_responses.contains_key(*sym)
                });
            if let Some(sym) = missing {
                return Err(systematics::constrained_error(sym));
            }
            for earlier in &consumed {
                if let Some(hit) = crate::graph::pin_overlap(self.prog, earlier, &name) {
                    self.measures.extend(hit.measures);
                    return Err(Halt::Blocked(
                        RefusalReason::UnknownDatasetDependence,
                        Some(name),
                        format!(
                            "overlapping pinned data: {}; fit jointly instead",
                            hit.detail
                        ),
                    ));
                }
                if let Some(covariance) =
                    crate::graph::cross_covariance_source(self.prog, earlier, &name)
                {
                    return Err(Halt::Blocked(
                        RefusalReason::UnknownDatasetDependence,
                        Some(name.clone()),
                        format!(
                            "pinning `{name}` with cross covariance `{covariance}` to `{earlier}` requires a joint fit"
                        ),
                    ));
                }
            }
            consumed.push(name.clone());
            let obs = self.p.observables.get(&name).ok_or_else(axis_error)?;
            self.gate_conditioning(&[obs], &None)?;
            self.gate_upstream_validity(ctx, obs)?;
            let start = data.y.len();
            let k = factor.axes.len();
            for col in &mut data.x {
                col.resize(start + k, q_zero());
            }
            for (i, axis) in factor.axes.iter().enumerate() {
                let id = if ids.len() == 1 {
                    &ids[0].text
                } else {
                    &axis.id
                };
                let j = params
                    .iter()
                    .position(|p| &p.id == id)
                    .ok_or_else(axis_error)?;
                let from =
                    super::forward::parse_unit_text(&self.prog.resolved.units, &params[j].unit)
                        .ok_or_else(axis_error)?;
                let to = super::forward::parse_unit_text(&self.prog.resolved.units, &axis.unit)
                    .ok_or_else(axis_error)?;
                data.x[j][start + i] = unit_ratio(&from, &to)?;
                if let Some((bound, unit)) = domain.get(axis.id.as_str()) {
                    data.pinned_domains.push(PinnedDomain {
                        source: name.clone(),
                        axis: axis.id.clone(),
                        parameter: j,
                        interval: factors::affine_range(
                            bound,
                            &q_zero(),
                            &unit_ratio(unit, &from)?,
                        ),
                    });
                }
                data.y
                    .push(Real::from_interval(factors::interval(&factor.mean[i])?));
            }
            for col in responses.columns.values_mut() {
                col.resize(start + k, Real::int(0));
            }
            for (bounded, columns) in [
                (false, &factor.nuisance_loadings),
                (true, &factor.bounded_responses),
            ] {
                for (sym, values) in columns {
                    if bounded {
                        responses.bounded.insert(sym.clone());
                    }
                    let col = responses
                        .columns
                        .entry(sym.clone())
                        .or_insert_with(|| vec![Real::int(0); start + k]);
                    for (slot, value) in col[start..].iter_mut().zip(values) {
                        *slot = Real::from_interval(factors::interval(value)?);
                    }
                }
            }
            let cov = factor
                .cov_stat
                .iter()
                .map(|r| r.iter().map(factors::interval).collect::<Run<_>>())
                .collect::<Run<Vec<_>>>()?;
            let cov = factors::covariance_box(&cov)?;
            let block = Precision::from_noise(
                self.memo,
                &Noise::Cov(cov, name.clone()),
                &(0..k).collect::<Vec<_>>(),
            )?;
            data.metric.blocks.push((start..start + k, block));
            data.defect += defect;
            self.measures.insert(
                format!("upstream.{}.chi2_min", factor.fit),
                real_value(&Real::from_interval(factors::interval(&factor.chi2_min)?)),
            );
            for (id, sha) in &factor.inputs {
                self.measures
                    .insert(format!("upstream.{}.{id}", factor.fit), sha.clone().into());
            }
        }
        Ok(())
    }
    fn gls(&mut self, fit: &ResolvedFit, output: &mut Factors) -> Run<Outcome> {
        let f = &fit.decl;
        if !f.linear {
            return Err(Halt::Unresolved(
                "fit requires a verified linear design".into(),
            ));
        }
        let p = self.p;
        let observed = f
            .observed
            .iter()
            .map(|v| p.observables.get(&v.dotted()).ok_or_else(axis_error))
            .collect::<Run<Vec<_>>>()?;
        self.gate_assets(&observed, &None)?;
        if let Some(hit) = crate::graph::fit_calibration_overlap(self.prog, f) {
            self.measures.extend(hit.measures);
            return Err(Halt::Blocked(
                RefusalReason::CircularCalibration,
                None,
                format!(
                    "the offset or an emission of fit `{}` reuses {} from its observations or pins",
                    f.name.text, hit.detail
                ),
            ));
        }
        if let Some(hit) = detect_aliased_data_leaves(self.prog, self.cmp) {
            self.measures.extend(hit.measures);
            return Err(Halt::Blocked(
                RefusalReason::UnknownDatasetDependence,
                None,
                hit.detail,
            ));
        }
        self.gate_conditioning(&observed, &None)?;
        self.gate_covariate_masks(&observed, None)?;
        let program = self.prog;
        let valid_view = |member: &str| {
            crate::graph::empirical::fit_projections(program, f, Some(member)).is_empty()
        };
        // A missing uncertainty in one emission does not enter the GLS
        // solution. Every view shares the same offset and observations.
        let withheld = match gate_empirical_inputs(self.prog, self.cmp) {
            Ok(()) => None,
            Err(error @ Halt::Blocked(RefusalReason::UnspecifiedUncertainty, ..))
                if f.emissions().any(|e| valid_view(&e.label.text)) =>
            {
                Some(error)
            }
            Err(error) => return Err(error),
        };
        let ctx = self.comparison_context();
        let mut runs = Vec::new();
        for obs in &observed {
            self.gate_observation_axes(obs)?;
            let run = self.forward(&ctx, obs, true)?;
            self.check_validity(&ctx, obs, &run, None, true)?;
            self.gate_upstream_validity(&ctx, obs)?;
            runs.push(run);
        }
        self.gate_forward_models(&observed, &runs, &None)?;
        for run in &runs {
            require_uncertainty(&run.unspecified_uncertainty)?;
        }
        let (mut design, design_sha) = matrix_data(self.prog, &f.model)?;
        self.measures
            .insert("design.sha256".into(), design_sha.clone().into());
        let params = parameters(self.prog, f).ok_or_else(axis_error)?;
        let DeclaredLimits {
            mut validity,
            defect: declared_defect,
            covariance_rounding,
        } = declared_limits(&ctx, f, params)
            .map_err(|_| Halt::Failed("invalid fit certificate".into()))?;
        let n: usize = runs.iter().map(|r| r.rows.len()).sum();
        if design.len() != params.len() || design.is_empty() || design.iter().any(|r| r.len() != n)
        {
            return Err(axis_error());
        }
        let observation_axis = design_axis(self.prog, f, 1).ok_or_else(axis_error)?;
        let mut checked_offsets = BTreeSet::new();
        let mut row_scales = Vec::new();
        let mut selected = Vec::new();
        let mut y = Vec::new();
        let mut start = 0;
        for r in &runs {
            if r.rows.first().is_some_and(|row| row.index.is_none())
                && !self.p.same_physical_coordinates(
                    self.prog.scalar_axis(&r.name),
                    observation_axis.get(start),
                )
            {
                return Err(Halt::Blocked(
                    RefusalReason::AxisMismatch,
                    Some(r.name.clone()),
                    format!(
                        "the design row for `{}` has different physical coordinates or a different catalogue object",
                        r.name
                    ),
                ));
            }
            for &i in &r.selected {
                selected.push(start + i);
                let native = r.row_unit(i);
                let unit = &observation_axis[start + i].unit;
                let ratio = if r.row_units.is_empty() && unit == &r.unit {
                    q_one()
                } else {
                    unit_ratio(
                        &super::forward::parse_unit_text(&self.prog.resolved.units, unit)
                            .ok_or_else(axis_error)?,
                        native,
                    )?
                };
                if !ratio.is_one() {
                    for col in &mut design {
                        col[start + i] *= &ratio;
                    }
                }
                row_scales.push(ratio);
                let mut v = r.vals[i].clone();
                if let Some(offset) = &f.offset {
                    let coordinates = r.rows[i].coordinate_dimensions();
                    if checked_offsets.insert((unit, coordinates.clone())) {
                        let dimension = DimRatVec::from_unit_text(&self.p.units, unit)
                            .map(Dim::from_vec)
                            .ok_or_else(axis_error)?;
                        elab::check_fit_offset(self.prog, offset, &dimension, &coordinates)
                            .map_err(|detail| {
                                super::forward::axis_binding_error(
                                    &r.name,
                                    &observation_axis[start + i].id,
                                    detail,
                                )
                            })?;
                    }
                    let z = Ev::root(&ctx, Some(&r.rows[i]), native)
                        .real(offset, &Env::new())?
                        .unscale_unit(native)
                        .ok_or_else(axis_error)?;
                    v = v.sub(&z);
                }
                y.push(v);
            }
            start += r.rows.len();
            if let Some(sha) = &r.value_sha {
                self.measures
                    .insert(format!("input.{}.sha256", r.name), sha.clone().into());
            }
            if let Noise::Dense(_, sha) | Noise::Cov(_, sha) = &r.noise {
                self.measures.insert(
                    format!("input.{}.covariance_sha256", r.name),
                    sha.clone().into(),
                );
            }
        }
        check_object_projections(params, observation_axis, &design, &selected)?;
        systematics::gate(&runs)?;
        let mut responses = systematics::Responses::collect(&runs)?;
        let mut x = if selected.iter().copied().eq(0..n) {
            design
        } else {
            design
                .iter()
                .map(|col| selected.iter().map(|&i| col[i].clone()).collect())
                .collect()
        };
        let joint = correlated::assemble(self.prog, &ctx, &runs)?;
        self.inputs.joint(joint.as_ref());
        let projection = f.clauses.iter().find_map(|c| match &c.node {
            FitClause::Projected {
                basis,
                discard_contrasts,
                ..
            } => Some((basis, *discard_contrasts)),
            _ => None,
        });
        let metric = if let Some((b, discard_contrasts)) = projection {
            let (basis, sha) = matrix_data(self.prog, b)?;
            let rank = basis.first().map_or(0, Vec::len);
            if basis.len() != n || rank == 0 || basis.iter().any(|v| v.len() != rank) {
                return Err(axis_error());
            }
            let t: Vec<Vec<Q>> = (0..rank)
                .map(|j| {
                    selected
                        .iter()
                        .zip(&row_scales)
                        .map(|(&i, scale)| &basis[i][j] / scale)
                        .collect()
                })
                .collect();
            for r in &runs {
                if r.selected.len() != r.rows.len() {
                    let full = (0..r.rows.len()).collect::<Vec<_>>();
                    // Only an explicit projection licenses singular noise. A row mask
                    // still needs the original primitive covariance to be semidefinite.
                    if full.len() > crate::linalg::EXACT_LDLT_MAX_N {
                        match Precision::from_noise_classified(self.memo, &r.noise, &full) {
                            Ok(_) => continue,
                            Err(validated::NoiseFactorError::Definitive(err)) => return Err(err),
                            Err(validated::NoiseFactorError::Diagnostic(_)) => {}
                        }
                    }
                    let c = correlated::selected_noise(self.prog, &r.noise, &full)?
                        .ok_or_else(axis_error)?;
                    if !positive_semidefinite(&c.lo) {
                        return Err(Halt::Blocked(RefusalReason::NonPositiveDefiniteCovariance,
                            Some(r.name.clone()), "masked projection requires positive-semidefinite primitive covariance before selection".into()));
                    }
                }
            }
            let cov = match joint {
                Some(j) => j,
                None => joint_noise(self.prog, &runs)?,
            };
            let rounding = &covariance_rounding;
            let dropped = validate_range(&t, &cov, rounding)?;
            let mut nonzero_contrasts = 0usize;
            let mut uncertain_contrasts = false;
            let mut max_contrast = q_zero();
            let mut design_sensitive = false;
            let mut systematic_sensitive = false;
            for v in &dropped {
                let scale = v.iter().map(Signed::abs).max().unwrap_or_else(q_one);
                let unit_v: Vec<Q> = if scale.is_zero() || scale.is_one() {
                    v.clone()
                } else {
                    v.iter().map(|c| c / &scale).collect()
                };
                let contrast = apply(&unit_v, &y).iv();
                if contrast.lo.is_positive() || contrast.hi.is_negative() {
                    nonzero_contrasts += 1;
                } else if !contrast.is_zero() {
                    uncertain_contrasts = true;
                }
                let mag = contrast.lo.abs().max(contrast.hi.abs());
                if mag > max_contrast {
                    max_contrast = mag;
                }
                if !design_sensitive && x.iter().any(|col| !dot(&unit_v, col).is_zero()) {
                    design_sensitive = true;
                }
                if !systematic_sensitive
                    && responses
                        .columns
                        .values()
                        .any(|col| !apply(&unit_v, col).iv().is_zero())
                {
                    systematic_sensitive = true;
                }
            }
            self.measures
                .insert("projection.rank".into(), rank.to_string().into());
            self.measures.insert("projection.sha256".into(), sha.into());
            self.measures.insert(
                "projection.null_dim".into(),
                dropped.len().to_string().into(),
            );
            self.measures.insert(
                "projection.null_contrast_count".into(),
                nonzero_contrasts.to_string().into(),
            );
            self.measures.insert(
                "projection.null_contrast_max".into(),
                if max_contrast.is_zero() {
                    "0".into()
                } else {
                    report(&max_contrast, true).into()
                },
            );
            self.measures.insert(
                "projection.null_design_sensitive".into(),
                design_sensitive.to_string().into(),
            );
            self.measures.insert(
                "projection.null_systematic_sensitive".into(),
                systematic_sensitive.to_string().into(),
            );
            self.measures.insert(
                "projection.covariance_rounding_bound".into(),
                report(rounding, true).into(),
            );
            if !discard_contrasts {
                if nonzero_contrasts > 0 || design_sensitive || systematic_sensitive {
                    return Err(Halt::Blocked(
                        RefusalReason::NonPositiveDefiniteCovariance,
                        None,
                        "discarded covariance-null equations have a nonzero data, design, or systematic contrast".into(),
                    ));
                }
                if uncertain_contrasts {
                    return Err(Halt::Unresolved(
                        "could not certify that the discarded data contrasts vanish".into(),
                    ));
                }
            }
            let factor = if rounding.is_zero() {
                let projected = CovSandwich {
                    lo: congruence(&t, &cov.lo),
                    hi: cov.hi.as_ref().map(|m| congruence(&t, m)),
                };
                Precision::from_noise(
                    self.memo,
                    &Noise::Cov(projected, String::new()),
                    &(0..rank).collect::<Vec<_>>(),
                )?
            } else {
                Precision::with_projection(&cov.lo, &t, rounding)?
            };
            x = x
                .iter()
                .map(|col| t.iter().map(|row| dot(row, col)).collect())
                .collect();
            y = t.iter().map(|row| apply(row, &y)).collect();
            for col in responses.columns.values_mut() {
                *col = t.iter().map(|r| apply(r, col)).collect();
            }
            Metric {
                blocks: vec![(0..rank, factor)],
            }
        } else {
            let mut blocks = Vec::new();
            let mut offset = 0;
            for r in &runs {
                let factor = match Precision::from_noise_classified(
                    self.memo,
                    &r.noise,
                    &r.selected,
                ) {
                    Ok(f) => f,
                    Err(super::validated::NoiseFactorError::Definitive(err)) => return Err(err),
                    Err(super::validated::NoiseFactorError::Diagnostic(err)) => {
                        let rows = offset..offset + r.selected.len();
                        let diagnostic = match (&r.noise, &err) {
                            (
                                Noise::Dense(c, _),
                                Halt::Unresolved(_)
                                | Halt::Blocked(RefusalReason::NonPositiveDefiniteCovariance, ..),
                            ) if r.selected.iter().copied().eq(0..c.shape[0]) => {
                                approximate_contrast(c, &x, &y, rows, &mut self.measures)
                            }
                            (
                                _,
                                Halt::Blocked(RefusalReason::NonPositiveDefiniteCovariance, ..),
                            ) if r.selected.len() <= 64 => {
                                correlated::selected_noise(self.prog, &r.noise, &r.selected)?
                                    .and_then(|c| {
                                        null_contrast(&c, &x, &y, rows, &mut self.measures)
                                    })
                            }
                            _ => None,
                        };
                        if let Some(detail) = diagnostic {
                            return Err(Halt::Blocked(
                                RefusalReason::NonPositiveDefiniteCovariance,
                                None,
                                detail,
                            ));
                        }
                        return Err(err);
                    }
                };
                let end = offset + r.selected.len();
                blocks.push((offset..end, factor));
                offset = end;
            }
            if let Some(cov) = joint {
                let rows: Vec<_> = (0..y.len()).collect();
                let f = Precision::joint(self.memo, &Noise::Cov(cov, String::new()), &rows)?;
                blocks = vec![(0..rows.len(), f)];
            }
            Metric { blocks }
        };
        let mut data = FitData {
            x,
            y,
            metric,
            pinned_domains: Vec::new(),
            defect: declared_defect,
        };
        for run in &runs {
            if let Some(factor) = self.factors.get(&run.name) {
                if !factor.validity_domain.is_empty() {
                    return Err(Halt::Blocked(
                        RefusalReason::DomainViolation,
                        Some(run.name.clone()),
                        format!(
                            "fit must use `pin` to map the validity coordinates of `{}`",
                            run.name
                        ),
                    ));
                }
                data.defect += self.factor_defect(run, runs.iter())?;
            }
        }
        self.pin_factors(f, params, &mut data, &mut responses, &runs, &ctx)?;
        for domain in &data.pinned_domains {
            if let Some(declared) = validity.get(&domain.parameter)
                && (declared.lo < domain.interval.lo || declared.hi > domain.interval.hi)
            {
                return Err(Halt::Blocked(
                    RefusalReason::DomainViolation,
                    Some(domain.source.clone()),
                    format!(
                        "declared validity of `{}` must lie within the validity domain of `{}` on axis `{}`",
                        params[domain.parameter].id, domain.source, domain.axis
                    ),
                ));
            }
        }

        let floors: Vec<_> = data
            .metric
            .blocks
            .iter()
            .filter_map(|(_, b)| b.floor_shift())
            .collect();
        if let Some((m, _)) = floors.iter().min_by_key(|(m, _)| m) {
            self.measures.insert("spd.m".into(), q_canonical(m).into());
        }
        if let Some((_, s)) = floors.iter().max_by_key(|(_, s)| s) {
            self.measures
                .insert("spd.sigma".into(), q_canonical(s).into());
        }
        let g = data.normal(&responses)?;
        let p = params.len();
        let normal: Vec<_> = g[..p].iter().map(|row| row[..p].to_vec()).collect();
        let rhs: Vec<_> = g[..p].iter().map(|row| row[p].clone()).collect();
        let Some((inv, alpha)) = crate::linalg::small::inverse_with_alpha(&normal) else {
            let rows: Vec<_> = (0..data.y.len())
                .map(|i| data.x.iter().map(|col| col[i].clone()).collect())
                .collect();
            let null_basis = left_null_basis(&rows, p);
            if !null_basis.is_empty() {
                let ids = params
                    .iter()
                    .enumerate()
                    .filter(|(i, _)| null_basis.iter().any(|direction| !direction[*i].is_zero()))
                    .map(|(_, parameter)| parameter.id.clone())
                    .collect::<Vec<_>>();
                return Ok(Outcome::NonIdentifiable {
                    method: EvidenceMethod::StatisticalComparison,
                    degeneracy_witness: format!("dependent design columns {}", ids.join(", ")),
                    direction: plumb_domain::Degeneracy::DependentParameters(ids),
                });
            }
            return Err(Halt::Unresolved(
                "normal inverse could not be enclosed".into(),
            ));
        };
        self.measures
            .insert("normal.alpha".into(), report(&alpha, true).into());
        let proposal: Vec<_> = mat_vec(
            &inv,
            &rhs.iter()
                .map(|v| Interval::point(v.midpoint()))
                .collect::<Vec<_>>(),
        )
        .iter()
        .map(|v| {
            let exact = v.midpoint();
            if p > 8 {
                exact.to_f64().and_then(Q::from_float).unwrap_or(exact)
            } else {
                exact
            }
        })
        .collect();
        let point: Vec<_> = proposal.iter().cloned().map(Interval::point).collect();
        let rem = rhs
            .iter()
            .zip(mat_vec(&normal, &point))
            .map(|(a, b)| a.sub(&b))
            .collect::<Vec<_>>();
        let delta = mat_vec(&inv, &rem);
        let conditional_mean: Vec<_> = point.iter().zip(&delta).map(|(a, b)| a.add(b)).collect();
        let mut loss = data.metric.gram(&[data.residual(&proposal)])?[0][0].clone();
        let correction = delta
            .iter()
            .zip(mat_vec(&normal, &delta))
            .fold(Interval::from_int(0), |s, (a, b)| s.add(&a.mul(&b)));
        loss = loss.sub(&correction);
        loss.lo = loss.lo.max(q_zero());
        if loss.hi < loss.lo {
            return Err(Halt::Unresolved("inconsistent residual enclosure".into()));
        }
        let mut sensitivities = factors::Sensitivities::default();
        let (loss, qhat) = if responses.columns.is_empty() {
            (loss, conditional_mean.clone())
        } else {
            for (j, (name, col)) in responses.columns.iter().enumerate() {
                let rhs = g[..p]
                    .iter()
                    .map(|r| r[p + 1 + j].clone())
                    .collect::<Vec<_>>();
                let mut coeff = mat_vec(&inv, &rhs);
                if let Some(exact) = systematics::component(&data.x, col, &coeff) {
                    coeff = exact.into_iter().map(Interval::point).collect();
                } else {
                    sensitivities.constrained.insert(name.clone());
                }
                if responses.bounded.contains(name) {
                    sensitivities.bounded.insert(name.clone(), coeff);
                } else {
                    sensitivities.gaussian.insert(name.clone(), coeff);
                }
            }
            data.profile_systematics(&proposal, &responses)?
        };
        sensitivities.constrained.extend(
            runs.iter()
                .flat_map(|r| r.residual_constrained.iter().cloned()),
        );
        for (&j, range) in &validity {
            factors::gate_domain(&f.name.text, &params[j].id, &qhat[j], range)?;
        }
        for domain in data.pinned_domains {
            domain.check(&qhat[domain.parameter])?;
            validity
                .entry(domain.parameter)
                .and_modify(|range| {
                    range.lo = range.lo.clone().max(domain.interval.lo.clone());
                    range.hi = range.hi.clone().min(domain.interval.hi.clone());
                })
                .or_insert(domain.interval);
        }
        let dof = data.y.len().checked_sub(p).ok_or_else(axis_error)?;
        self.measures.insert("dof".into(), dof.to_string().into());
        let widened = factors::with_defect(loss, &data.defect);
        self.put_interval("chi2_min", &widened.lo, &widened.hi);
        let chi = Real::from_interval(widened.clone());
        let mut locals = Env::from([
            ("chi2".into(), V::new(chi.clone())),
            ("dof".into(), V::new(Real::int(dof as i128))),
        ]);
        let exact_likelihood = data.defect.is_zero();
        let estimator = if exact_likelihood {
            "qhat"
        } else {
            "surrogate_qhat"
        };
        for (axis, q) in params.iter().zip(&qhat) {
            self.put_interval(&format!("{estimator}.{}", axis.id), &q.lo, &q.hi);
            if exact_likelihood {
                let scale = super::forward::parse_unit_text(&self.prog.resolved.units, &axis.unit)
                    .ok_or_else(axis_error)?;
                locals.insert(
                    format!("{}[{}]", f.parameter_name(), axis.id),
                    V::new(Real::from_interval(q.clone()).scale_unit(&scale)),
                );
            }
        }
        if !exact_likelihood
            && f.judges.iter().any(|judge| {
                matches!(&judge.node, Judge::Accept(expr)
                if expr.indexes(f.parameter_name()) || expr.reads(f.parameter_name()))
            })
        {
            return Err(Halt::Unresolved(
                "a Gaussianity defect bounds chi-square but does not certify the fitted parameter estimate".into(),
            ));
        }
        let record = self.record_with(&runs, &design_sha, "chi2_min", real_value(&chi), "1");
        let mut verdict = self.verdict(&ctx, locals, "chi2_min", &chi, None, record)?;
        if let Outcome::Conflict { kind, .. } = &mut verdict {
            *kind = ConflictKind::CertifiedEnclosure;
        }
        if matches!(verdict, Outcome::Compared { .. }) {
            *output = self.emit_views(
                f,
                params,
                &runs,
                factors::Solution {
                    sensitivities: &sensitivities,
                    mean: &conditional_mean,
                    cov: &inv,
                    loss: &widened,
                    dof,
                    validity: &validity,
                    defect: &data.defect,
                },
            )?;
        }
        if let Some(error) = withheld {
            output.retain(|_, factor| !factor.view.is_empty() && valid_view(&factor.view));
            self.measures.clear();
            return Err(error);
        }
        Ok(verdict)
    }
}
fn joint_noise(prog: &ElaboratedProgram, runs: &[ObsRun]) -> Run<CovSandwich> {
    let mut c = CovSandwich::zeros(runs.iter().map(|r| r.selected.len()).sum());
    let mut off = 0;
    for r in runs {
        let b = correlated::selected_noise(prog, &r.noise, &r.selected)?.ok_or_else(axis_error)?;
        c.add_block(&b, off);
        off += r.selected.len();
    }
    Ok(c)
}
fn validate_range(t: &[Vec<Q>], c: &CovSandwich, rounding: &Q) -> Run<Vec<Vec<Q>>> {
    let covariance_error = |message: &str| {
        Halt::Blocked(
            RefusalReason::NonPositiveDefiniteCovariance,
            None,
            message.into(),
        )
    };
    for m in std::iter::once(&c.lo).chain(c.hi.as_ref()) {
        if m.iter()
            .enumerate()
            .any(|(i, row)| row.iter().enumerate().any(|(j, v)| v != &m[j][i]))
        {
            return Err(covariance_error("asymmetric covariance"));
        }
    }
    let n = c.lo.len();
    let dropped = left_null_basis(t, n);
    if t.len() + dropped.len() != n {
        return Err(covariance_error(
            "projection columns are linearly dependent",
        ));
    }
    if rounding.is_zero() {
        for direction in &dropped {
            if c.lo
                .iter()
                .chain(c.hi.iter().flatten())
                .any(|row| !dot(direction, row).is_zero())
            {
                return Err(covariance_error(
                    "projection does not span the covariance range",
                ));
            }
        }
    } else {
        if c.hi.is_some() {
            return Err(Halt::Unresolved(
                "projection rounding requires a point covariance".into(),
            ));
        }
        // Each null equation expresses its free row as a combination of the pivot
        // rows. Lift the pivot principal block to exhibit one supported covariance
        // inside the entrywise bounds. The positive projected floor certifies it.
        let mut lift: Matrix = (0..n)
            .map(|i| {
                (0..n)
                    .map(|j| if i == j { q_one() } else { q_zero() })
                    .collect()
            })
            .collect();
        for direction in &dropped {
            let free = direction.iter().rposition(|v| !v.is_zero()).unwrap();
            lift[free] = direction.iter().map(|value| -value).collect();
            lift[free][free] = q_zero();
        }
        let supported = congruence(&lift, &c.lo);
        if supported
            .iter()
            .zip(&c.lo)
            .any(|(a, b)| a.iter().zip(b).any(|(x, y)| (x - y).abs() > *rounding))
        {
            return Err(covariance_error(
                "projection does not span the covariance range within its declared rounding bound",
            ));
        }
    }
    Ok(dropped)
}
fn null_contrast(
    c: &CovSandwich,
    x: &[Vec<Q>],
    y: &[Real],
    rows: std::ops::Range<usize>,
    measures: &mut Measures,
) -> Option<String> {
    if c.hi.is_some() || !positive_semidefinite(&c.lo) {
        return None;
    }
    let n = c.lo.len();
    let mut columns = c.lo.clone();
    columns.extend(x.iter().map(|col| col[rows.clone()].to_vec()));
    for v in left_null_basis(&columns, n) {
        let contrast = apply(&v, &y[rows.clone()]).iv();
        if contrast.lo.is_positive() || contrast.hi.is_negative() {
            let text = real_value(&Real::from_interval(contrast));
            measures.insert("nullspace.contrast".into(), text.clone());
            return Some(format!(
                "singular covariance with nonzero null-space data contrast {text}; a marginal fit requires an explicit `projected by ... discard contrasts` clause"
            ));
        }
    }
    None
}

pub(super) fn positive_semidefinite(c: &Matrix) -> bool {
    let mut a = c.clone();
    for j in 0..a.len() {
        if a[j][j].is_negative() || (0..j).any(|i| c[j][i] != c[i][j]) {
            return false;
        }
        if a[j][j].is_zero() {
            if a[j][j + 1..].iter().any(|v| !v.is_zero()) {
                return false;
            }
            continue;
        }
        let (done, rest) = a.split_at_mut(j + 1);
        for (i, row) in rest.iter_mut().enumerate() {
            let factor = &done[j][j + 1 + i] / &done[j][j];
            for (cell, v) in row[j + 1 + i..].iter_mut().zip(&done[j][j + 1 + i..]) {
                *cell -= &factor * v;
            }
        }
    }
    true
}

// A small backward error is a diagnostic only. It never authorizes inversion
// or discarding a mode. Verify the proposed direction against the original data.
fn approximate_contrast(
    c: &plumb_domain::data::DenseArtifact,
    x: &[Vec<Q>],
    y: &[Real],
    rows: std::ops::Range<usize>,
    measures: &mut Measures,
) -> Option<String> {
    let n = c.shape[0];
    if c.data.chunks_exact(n).enumerate().any(|(i, row)| {
        row[..i]
            .iter()
            .enumerate()
            .any(|(j, &v)| v != c.data[j * n + i])
    }) {
        return None;
    }
    let mut equations = c
        .data
        .chunks_exact(n)
        .map(<[f64]>::to_vec)
        .collect::<Vec<_>>();
    for col in x {
        equations.push(
            col[rows.clone()]
                .iter()
                .map(ToPrimitive::to_f64)
                .collect::<Option<_>>()?,
        );
    }
    let contrasts = y[rows.clone()]
        .iter()
        .map(|v| v.iv().midpoint().to_f64())
        .collect::<Option<Vec<_>>>()?;
    // Row equilibration avoids comparing dimensionful design and covariance pivots.
    for row in &mut equations {
        let norm = row.iter().map(|x| x.abs()).fold(0., f64::max);
        if norm > 0. {
            for v in row {
                *v /= norm;
            }
        }
    }
    let tol = 32. * n as f64 * f64::EPSILON;
    let mut pivots = Vec::new();
    for j in 0..n {
        let i = pivots.len();
        let pivot = (i..equations.len())
            .max_by(|&a, &b| equations[a][j].abs().total_cmp(&equations[b][j].abs()))?;
        if equations[pivot][j].abs() <= tol {
            continue;
        }
        equations.swap(i, pivot);
        let d = equations[i][j];
        for v in &mut equations[i][j..] {
            *v /= d;
        }
        let (done, rest) = equations.split_at_mut(i + 1);
        for row in rest {
            let v = row[j];
            if v != 0. {
                for (a, b) in row[j..].iter_mut().zip(&done[i][j..]) {
                    *a -= v * b;
                }
            }
        }
        pivots.push(j);
    }
    let mut candidates = Vec::new();
    for free in (0..n).filter(|j| pivots.binary_search(j).is_err()) {
        let mut v = vec![0.; n];
        v[free] = 1.;
        for (row, &j) in equations.iter().zip(&pivots).rev() {
            v[j] = -row[j + 1..]
                .iter()
                .zip(&v[j + 1..])
                .map(|(r, x)| r * x)
                .sum::<f64>();
        }
        let max = v.iter().map(|v| v.abs()).fold(0., f64::max);
        for e in &mut v {
            *e /= max;
            if (*e - e.round()).abs() < tol {
                *e = e.round();
            }
        }
        let score = v
            .iter()
            .zip(&contrasts)
            .map(|(a, b)| a * b)
            .sum::<f64>()
            .abs();
        candidates.push((score, v));
    }
    candidates.sort_by(|a, b| b.0.total_cmp(&a.0));
    if candidates.is_empty() {
        candidates.push((0., crate::linalg::SpdCertificate::breakdown_direction(c)?));
    }
    for (_, direction) in candidates {
        let v: Vec<_> = direction
            .into_iter()
            .map(Q::from_float)
            .collect::<Option<_>>()?;
        let contrast = apply(&v, &y[rows.clone()]).iv();
        if contrast.contains_zero() {
            continue;
        }
        let tol = q_int(32 * n as i128) / q_int(1i128 << 52);
        let verify = |row: &[Q]| {
            let scale = row.iter().zip(&v).map(|(a, b)| (a * b).abs()).sum::<Q>();
            let residual = dot(row, &v).abs();
            (residual <= &tol * scale).then_some(residual)
        };
        let mut design = q_zero();
        if !x.iter().all(|col| {
            verify(&col[rows.clone()]).is_some_and(|r| {
                design = design.clone().max(r);
                true
            })
        }) {
            continue;
        }
        let mut covariance = q_zero();
        let ok = c.data.chunks_exact(n).all(|row| {
            let Some(row) = row
                .iter()
                .copied()
                .map(Q::from_float)
                .collect::<Option<Vec<_>>>()
            else {
                return false;
            };
            verify(&row).is_some_and(|r| {
                covariance = covariance.clone().max(r);
                true
            })
        });
        if !ok {
            continue;
        }
        let text = real_value(&Real::from_interval(contrast));
        measures.insert("nullspace.contrast".into(), text.clone());
        measures.insert(
            "nullspace.c_residual".into(),
            report(&covariance, true).into(),
        );
        measures.insert(
            "nullspace.design_residual".into(),
            report(&design, true).into(),
        );
        return Some(format!(
            "covariance breakdown with approximate null-space data contrast {text}; a marginal fit requires an explicit `projected by ... discard contrasts` clause"
        ));
    }
    None
}
