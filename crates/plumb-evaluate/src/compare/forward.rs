use super::*;
use crate::roles::{ConditioningPremises, incomplete_plan_premises, missing_role_grants};
use plumb_syntax::ir::{AxesArtifact, ResolvedReduction};
use plumb_syntax::{ast::BindingValue, elab, elab::check_bound_arm_dimensions, ir::Dim};

pub fn carried_ontology<'a>(
    p: &'a ResolvedProgram,
    roots: &[&str],
    target: &Target<'a>,
) -> (String, Vec<&'a Path>) {
    let ontology = |path: &&Path| {
        p.assumptions
            .get(&path.dotted())
            .is_some_and(|a| a.kind == AssumptionKind::PhysicalOntology)
    };
    let judged = |judges: &'a [plumb_syntax::span::Spanned<Judge>]| -> Vec<&'a Path> {
        judges
            .iter()
            .flat_map(|j| match &j.node {
                Judge::Assuming(paths) => paths.as_slice(),
                _ => &[],
            })
            .filter(ontology)
            .collect()
    };
    match target {
        Target::Node(Node::Observable(name)) => {
            let obs = &p.observables[name];
            if roots.contains(&name.as_str()) {
                return (String::new(), Vec::new());
            }
            let carried = obs
                .stages
                .iter()
                .flat_map(|stage| match &stage.node {
                    Stage::Assuming(paths)
                    | Stage::NoNoise(paths)
                    | Stage::Noise {
                        assuming: paths, ..
                    } => paths.iter().collect::<Vec<_>>(),
                    Stage::Shared { nuisance, .. } => p
                        .nuisances
                        .get(&nuisance.dotted())
                        .map(|n| n.assuming.as_slice())
                        .or_else(|| {
                            p.bounded
                                .get(&nuisance.dotted())
                                .map(|b| b.assuming.as_slice())
                        })
                        .unwrap_or_default()
                        .iter()
                        .collect(),
                    _ => Vec::new(),
                })
                .filter(ontology)
                .collect();
            (format!("observable `{name}`"), carried)
        }
        Target::Premise(by, grant) => (
            format!("`{by}`"),
            std::iter::once(*grant).filter(ontology).collect(),
        ),
        Target::Theory(t) => (
            format!("theory `{}`", t.name),
            t.grants.iter().filter(ontology).collect(),
        ),
        Target::Reduction(r) => (
            format!("rule `{}`", r.name),
            r.requires
                .iter()
                .chain(&r.grants)
                .filter(ontology)
                .collect(),
        ),
        Target::Node(Node::Fit(o)) => (format!("fit `{o}`"), judged(&p.fits[o].decl.judges)),
        Target::Node(Node::Obligation(o)) => {
            let judges = match (p.claims.get(o), p.compares.get(o)) {
                (Some(claim), _) => judged(&claim.judges),
                (None, Some(cmp)) => judged(&cmp.judges),
                (None, None) => Vec::new(),
            };
            (format!("obligation `{o}`"), judges)
        }
        Target::Shared(name) => {
            let assuming = p
                .nuisances
                .get(*name)
                .map(|n| n.assuming.as_slice())
                .or_else(|| p.bounded.get(*name).map(|b| b.assuming.as_slice()))
                .unwrap_or_default();
            (
                format!("systematic `{name}`"),
                assuming.iter().filter(ontology).collect(),
            )
        }
        _ => (String::new(), Vec::new()),
    }
}

fn fit_theory<'p>(p: &'p ResolvedProgram, compare: &ResolvedCompare) -> Option<&'p ResolvedTheory> {
    p.fits.get(&compare.name)?;
    p.theories.get(p.audit_theory.as_ref()?)
}

fn model_premises(
    program: &ElaboratedProgram,
    compare: &ResolvedCompare,
    enforce_authority: bool,
    candidate_allowed_only: bool,
) -> BTreeSet<String> {
    let p = &program.resolved;
    let scopes = crate::roles::authority_scopes(p, &compare.name);
    let mut out = BTreeSet::new();
    let theory = |t: &ResolvedTheory, out: &mut BTreeSet<String>| {
        let theory_auth = !enforce_authority
            || (!candidate_allowed_only && crate::roles::has_theory_authority(program, t));
        out.extend(
            t.grants
                .iter()
                .filter(|g| {
                    if candidate_allowed_only {
                        p.candidate_files.contains(&g.span.file)
                            && crate::roles::has_authority(p, &scopes, g)
                    } else {
                        !enforce_authority
                            || crate::roles::theory_grant_authorized(p, &scopes, g, theory_auth)
                    }
                })
                .map(Path::dotted),
        );
    };
    if p.fits.contains_key(&compare.name) {
        if let Some(selected) = fit_theory(p, compare) {
            theory(selected, &mut out);
        }
        return out;
    }
    visit_names(&compare.model, &mut |path| {
        let d = path.dotted();
        if let Some(b) = p.bridges.get(&d) {
            if let Some(t) = bridge_theory(p, b) {
                theory(t, &mut out);
            }
        } else if let Some(t) = p.theories.get(&d) {
            theory(t, &mut out);
        } else if !candidate_allowed_only && let Some(o) = p.observables.get(&d) {
            for s in &o.stages {
                match &s.node {
                    Stage::Conditioned { requires, .. } => {
                        out.extend(requires.iter().map(Path::dotted));
                    }
                    Stage::Assuming(paths) | Stage::NoNoise(paths) => {
                        out.extend(paths.iter().map(Path::dotted))
                    }
                    _ => {}
                }
            }
        } else if let Some(t) = path
            .segments
            .first()
            .and_then(|first| p.theories.get(&first.text))
        {
            theory(t, &mut out);
        }
    });
    out
}

pub fn conditioning_premises(
    program: &ElaboratedProgram,
    compare: &ResolvedCompare,
) -> ConditioningPremises {
    ConditioningPremises {
        compare: compare
            .judges
            .iter()
            .flat_map(|judge| match &judge.node {
                Judge::Assuming(paths) => paths.as_slice(),
                _ => &[],
            })
            .map(Path::dotted)
            .collect(),
        theory: model_premises(program, compare, true, false),
        candidate: model_premises(program, compare, true, true),
    }
}

fn type_args(ty: &Type) -> Option<(&str, &TypeArg, &TypeArg)> {
    let Type::Named { name, args, .. } = ty else {
        return None;
    };
    let [first, unit] = args.as_slice() else {
        return None;
    };
    Some((name.text.as_str(), first, unit))
}

pub(super) fn vector_axes(obs: &ResolvedObservable) -> Option<String> {
    match type_args(&obs.ty)? {
        ("Vector", TypeArg::Name(axes), _) => Some(axes.dotted()),
        _ => None,
    }
}

fn scalar_role(obs: &ResolvedObservable) -> Option<String> {
    match type_args(&obs.ty)? {
        ("Scalar", TypeArg::Name(role), _) => Some(role.dotted()),
        _ => None,
    }
}

fn type_arg_dim(units: &Units, arg: &TypeArg) -> Option<DimRatVec> {
    match arg {
        TypeArg::Unit(u) => DimRatVec::from_unit_expr(units, u),
        TypeArg::Scaled(s) => s.unit.as_ref().map_or(Some(DimRatVec::ZERO), |u| {
            DimRatVec::from_unit_expr(units, u)
        }),
        TypeArg::Name(p) if p.dotted() == "Dimensionless" => Some(DimRatVec::ZERO),
        TypeArg::Name(_) => None,
    }
}

fn observable_unit(units: &Units, obs: &ResolvedObservable) -> Result<(UnitScale, String), String> {
    match type_args(&obs.ty).map(|(_, _, u)| u) {
        Some(TypeArg::Unit(u)) => {
            let scale = unit_scale(units, u).ok_or("observable unit has no SI scale")?;
            let mut num = Vec::new();
            let mut den = Vec::new();
            for (id, e) in &u.factors {
                let side = if *e < 0 { &mut den } else { &mut num };
                let p = e.unsigned_abs();
                side.push(if p == 1 {
                    id.text.clone()
                } else {
                    format!("{}^{p}", id.text)
                });
            }
            let mut text = if num.is_empty() {
                "1".to_string()
            } else {
                num.join("*")
            };
            for d in den {
                text.push('/');
                text.push_str(&d);
            }
            Ok((scale, text))
        }
        _ => Ok((UnitScale::one(), "1".to_string())),
    }
}

pub(super) fn parse_unit_text(units: &Units, text: &str) -> Option<UnitScale> {
    let (exact, pi_pow) = plumb_syntax::coordinates::unit_scale(units, text)?;
    Some(UnitScale { exact, pi_pow })
}

fn scaled_coordinate(value: &Q, scale: &UnitScale) -> (Q, i32) {
    let q = value * &scale.exact;
    let power = if q.is_zero() { 0 } else { scale.pi_pow };
    (q, power)
}

#[doc(hidden)]
pub fn parse_coordinate(units: &Units, text: &str) -> Result<Vec<Coord>, String> {
    scale_coordinates(units, plumb_syntax::coordinates::parse(units, text, &[])?)
}

#[doc(hidden)]
pub fn manifest_coordinates(units: &Units, item: &AxesItem) -> Result<Vec<Coord>, String> {
    match item.typed_coordinates() {
        Some(values) => scale_coordinates(units, values.to_vec()),
        None => parse_coordinate(units, &item.coordinate),
    }
}

fn scale_coordinates(
    units: &Units,
    coordinates: Vec<plumb_syntax::coordinates::Value>,
) -> Result<Vec<Coord>, String> {
    coordinates
        .into_iter()
        .map(|coordinate| {
            let unit_scale = parse_unit_text(units, &coordinate.unit).ok_or_else(|| {
                format!(
                    "invalid unit on coordinate `{}`: `{}`",
                    coordinate.name, coordinate.unit
                )
            })?;
            Ok(Coord {
                name: coordinate.name,
                role: coordinate.role,
                source: coordinate.source,
                value_si: Real::Exact(coordinate.value).scale_unit(&unit_scale),
                unit_scale,
                dim: coordinate.dim,
            })
        })
        .collect()
}

pub(super) fn axis_binding_error(observation: &str, row: &str, detail: String) -> Halt {
    Halt::Blocked(
        RefusalReason::AxisMismatch,
        Some(observation.to_string()),
        format!("axis row `{row}` of `{observation}`: {detail}"),
    )
}

impl RowCtx {
    pub(super) fn coordinate_dimensions(&self) -> BTreeMap<&str, Dim> {
        self.coords
            .iter()
            .map(|c| (c.name.as_str(), Dim::from_vec(c.dim)))
            .collect()
    }
}

pub fn row_coordinate_names(units: &Units, text: &str) -> Vec<String> {
    parse_coordinate(units, text)
        .map(|coords| coords.into_iter().map(|c| c.name).collect())
        .unwrap_or_default()
}

pub(super) fn named_arg<'x>(args: &'x [Arg], name: &str) -> Option<&'x Expr> {
    args.iter()
        .find(|a| a.name.as_ref().is_some_and(|n| n.text == name))
        .map(|a| &a.value)
}

/// The half-width of a bounded systematic in `scale` units, the fraction of it a strict bound
/// attains, and whether the bound is strict. An unbounded `delta` has no half-width.
fn bounded_half_width(
    ctx: &Ctx<'_>,
    scale: &UnitScale,
    bound: &Expr,
    label: &str,
) -> Run<(Option<Q>, Q, bool)> {
    let Some(e) = bounded_limit(bound)? else {
        return Ok((None, q_one(), false));
    };
    let b = Ev::root(ctx, None, scale)
        .real(e, &Env::new())?
        .unscale_unit(scale)
        .ok_or_else(|| Halt::Failed("unit scale is zero".to_string()))?;
    if b.lo().is_negative() {
        return failed(format!("`{label}` has a negative bound"));
    }
    let closed = matches!(&bound.kind, ExprKind::Chain { links, .. } if links[0].0 == CmpOp::Le);
    if !closed && !b.lo().is_positive() {
        return Err(Halt::Unresolved(format!(
            "`{label}` has no certified positive strict half-width"
        )));
    }
    let outer = b.hi();
    let fraction = if outer.is_zero() {
        q_one()
    } else {
        b.lo() / &outer
    };
    Ok((Some(outer), fraction, !closed))
}

/// `abs(delta) <= B` (or `< B`): returns `None` for an unbounded `B = inf`.
pub(super) fn bounded_limit(bound: &Expr) -> Result<Option<&Expr>, String> {
    let ExprKind::Chain { first, links } = &bound.kind else {
        return Err("bounded stages declare `abs(delta) <= bound`".to_string());
    };
    let is_abs_delta = matches!(&first.kind, ExprKind::Call { callee, args }
        if callee.builtin_ref() == Some("abs")
            && matches!(args.as_slice(), [a] if matches!(&a.value.kind, ExprKind::Name(p) if p.dotted() == "delta")));
    match links.as_slice() {
        [(CmpOp::Le | CmpOp::Lt, rhs)] if is_abs_delta => {
            if matches!(&rhs.kind, ExprKind::Name(p) if p.builtin_ref() == Some("inf")) {
                Ok(None)
            } else {
                Ok(Some(rhs))
            }
        }
        _ => Err("bounded stages declare `abs(delta) <= bound`".to_string()),
    }
}

pub fn box_narrowed(prog: &ElaboratedProgram, child: &Param, ancestor: &Param) -> bool {
    if child.bounds == ancestor.bounds {
        return true;
    }
    let Some((a_lo, a_hi)) = &ancestor.bounds else {
        return true;
    };
    let Some((c_lo, c_hi)) = &child.bounds else {
        return false;
    };
    let ctx = Ctx::new(prog);
    let one = UnitScale::one();
    let ev = Ev::root(&ctx, None, &one);
    let Ok(a_lo) = ev.real(a_lo, &Env::new()) else {
        return false;
    };
    let Ok(a_hi) = ev.real(a_hi, &Env::new()) else {
        return false;
    };
    let Ok(c_lo) = ev.real(c_lo, &Env::new()) else {
        return false;
    };
    let Ok(c_hi) = ev.real(c_hi, &Env::new()) else {
        return false;
    };
    let le = |x: &Real, y: &Real| match (x.parts(), y.parts()) {
        (Some((a, p)), Some((b, q))) if p == q || a.is_zero() || b.is_zero() => a <= b,
        _ => x.hi() <= y.lo(),
    };
    le(&a_lo, &c_lo) && le(&c_hi, &a_hi)
}

impl<'a> Kernel<'a> {
    /// The pooling key of a top-level symbol: its defining module and original name, so an
    /// imported alias pools with the symbol it renames.
    pub(super) fn canonical(&self, name: &str) -> String {
        match self.p.symbol_origins.get(name) {
            Some((module, orig)) => format!("{module}::{orig}"),
            None => name.to_string(),
        }
    }

    /// Observables an observable's `value` reads, transitively.
    fn upstream_closure(&self, obs: &ResolvedObservable) -> Vec<&'a ResolvedObservable> {
        let mut out: Vec<&'a ResolvedObservable> = Vec::new();
        let mut todo = vec![obs.name.clone()];
        let mut seen = BTreeSet::new();
        while let Some(name) = todo.pop() {
            if !seen.insert(name.clone()) {
                continue;
            }
            let Some(o) = self.p.observables.get(&name) else {
                continue;
            };
            if o.name != obs.name {
                out.push(o);
            }
            for stage in &o.stages {
                if let Stage::Value(e) = &stage.node {
                    todo.extend(self.value_upstreams(e).iter().map(|u| u.name.clone()));
                }
            }
        }
        out
    }

    /// Observables an observable descends from through `value`, `derived from`, `def`, `convention`,
    /// `theory`, `bridge`, `claim`, or `compare`, transitively.
    fn lineage_closure(&self, obs: &ResolvedObservable) -> Vec<&'a ResolvedObservable> {
        let mut out = Vec::new();
        let mut seen = BTreeSet::new();
        for target in lineage(self.prog, &[&obs.name]) {
            if let Target::Node(Node::Observable(name)) = target
                && name != obs.name
                && seen.insert(name.clone())
                && let Some(o) = self.p.observables.get(&name)
            {
                out.push(o);
            }
        }
        out
    }

    fn conditions(obs: &ResolvedObservable) -> impl Iterator<Item = (&str, &Expr)> {
        obs.stages.iter().filter_map(|s| match &s.node {
            Stage::Conditioned {
                on,
                valid_when: Some(e),
                ..
            } => Some((on.text.as_str(), e)),
            _ => None,
        })
    }

    pub(super) fn validity_premises(obs: &ResolvedObservable) -> Vec<&Expr> {
        Self::conditions(obs).map(|(_, e)| e).collect()
    }

    /// Whether the observable or any observable it stacks or descends from declares a `valid when` premise.
    pub(super) fn has_validity_premises(&self, obs: &ResolvedObservable) -> bool {
        std::iter::once(obs)
            .chain(self.lineage_closure(obs))
            .any(|o| !Self::validity_premises(o).is_empty())
    }

    fn masks_on_outcome(&self, operands: &[&ResolvedObservable], predicate: &Expr) -> bool {
        let p = self.p;
        let mut reads_x = false;
        free_names(predicate, &mut Vec::new(), &mut |path, _| {
            if resolve_global(p, &path.dotted()).is_none() && path.dotted() == "x" {
                reads_x = true;
            }
        });
        if reads_x {
            return true;
        }
        let masked = expr_data_leaves(self.prog, predicate, &[]);
        if masked.is_empty() {
            return false;
        }
        operands.iter().any(|obs| {
            crate::graph::observed_leaves(self.prog, &obs.name)
                .outcome_leaves()
                .any(|v| masked.keys().any(|m| m.overlaps(&v)))
        })
    }

    fn value_upstreams(&self, e: &Expr) -> Vec<&'a ResolvedObservable> {
        let p = self.p;
        let mut out: Vec<&'a ResolvedObservable> = Vec::new();
        free_names(e, &mut Vec::new(), &mut |path, _| {
            if let Some(o) = p.observables.get(&path.dotted())
                && !out.iter().any(|x| x.name == o.name)
            {
                out.push(o);
            }
        });
        out
    }
    pub(super) fn method(&self) -> &str {
        self.cmp.method.name.text.as_str()
    }

    pub(super) fn put(&mut self, key: &str, x: &Real) {
        self.measures.insert(key.to_string(), real_value(x));
    }

    pub(super) fn accepts(&self) -> Vec<&'a Expr> {
        self.cmp
            .judges
            .iter()
            .filter_map(|j| match &j.node {
                Judge::Accept(e) => Some(e),
                _ => None,
            })
            .collect()
    }

    /// Assumptions the observations and the model already carry on their own.
    fn own_assumptions(
        &self,
        observed: &[&ResolvedObservable],
        planned: &Planned<'_>,
    ) -> BTreeSet<String> {
        let mut own = model_premises(self.prog, self.cmp, false, false);
        if let Some(Ok(plan)) = planned {
            own.extend(plan.grants().into_iter().map(|(grant, _)| grant.dotted()));
        }
        for obs in observed {
            for stage in &obs.stages {
                match &stage.node {
                    Stage::Noise { assuming, .. } => own.extend(assuming.iter().map(Path::dotted)),
                    Stage::Assuming(paths) | Stage::NoNoise(paths) => {
                        own.extend(paths.iter().map(Path::dotted))
                    }
                    Stage::Conditioned { requires, .. } => {
                        own.extend(requires.iter().map(Path::dotted));
                    }
                    Stage::Shared { nuisance, .. } => {
                        if let Some(n) = self.p.nuisances.get(&nuisance.dotted()) {
                            own.extend(n.assuming.iter().map(Path::dotted));
                        }
                        if let Some(b) = self.p.bounded.get(&nuisance.dotted()) {
                            own.extend(b.assuming.iter().map(Path::dotted));
                        }
                    }
                    _ => {}
                }
            }
        }
        own
    }

    /// A latent truncation is ignorable for a plain Gaussian bound only under a statistical premise the
    /// comparison itself adds on top of everything the observation and model already assume.
    fn declares_ignorable_selection(
        &self,
        observed: &[&ResolvedObservable],
        planned: &Planned<'_>,
    ) -> bool {
        let own = self.own_assumptions(observed, planned);
        self.cmp.judges.iter().any(|j| match &j.node {
            Judge::Assuming(paths) => paths.iter().any(|path| {
                let id = path.dotted();
                !own.contains(&id)
                    && self
                        .p
                        .assumptions
                        .get(&id)
                        .is_some_and(|a| a.kind == AssumptionKind::StatisticalModel)
            }),
            _ => false,
        })
    }

    fn model_observables(&self) -> Vec<&'a ResolvedObservable> {
        let mut out = Vec::new();
        let mut push = |e: &Expr| {
            if let ExprKind::Name(p) = &e.kind
                && let Some(o) = self.p.observables.get(&p.dotted())
            {
                out.push(o);
            }
        };
        match &self.cmp.model.kind {
            ExprKind::Call { callee, args } if callee.builtin_ref() == Some("joint") => {
                args.iter().for_each(|a| push(&a.value));
            }
            _ => push(&self.cmp.model),
        }
        out
    }

    fn observable_artifacts(
        &self,
        obs: &ResolvedObservable,
        out: &mut Vec<String>,
        align_axes: bool,
    ) {
        let p = self.p;
        if let Some(axes) = vector_axes(obs) {
            out.push(axes);
        }
        let refs = |e: &Expr, out: &mut Vec<String>| {
            use plumb_syntax::ast::{NameUse, expression_names};

            expression_names(e, &mut Vec::new(), false, &mut |path, usage| {
                let n = path.dotted();
                if align_axes
                    && matches!(self.prog.artifacts.get(&n), Some(LoadedArtifact::Table(..)))
                    && !matches!(usage, NameUse::TableColumn(_))
                {
                    return;
                }
                if p.artifacts.contains_key(&n) {
                    out.push(n);
                }
            });
        };
        let order = |s: &Stage| match s {
            Stage::Value(_) => 0,
            Stage::Noise { .. } => 1,
            _ => 2,
        };
        let mut stages: Vec<&Stage> = obs.stages.iter().map(|s| &s.node).collect();
        stages.sort_by_key(|s| order(s));
        for stage in stages {
            match stage {
                Stage::Value(e) => refs(e, out),
                Stage::Noise { model, .. } => refs(model, out),
                Stage::Transform { body, .. } => refs(body, out),
                Stage::Shared { along, .. } => refs(along, out),
                Stage::Bounded { bound, along, .. } => {
                    refs(bound, out);
                    refs(along, out);
                }
                Stage::Select { predicate, .. } => refs(predicate, out),
                _ => {}
            }
        }
    }

    /// Artifacts reached from `e` through the defs and theory defs it calls, in the order a
    /// depth-first walk meets them, found on an explicit stack. A role an arm reads is produced by
    /// another arm of the plan, which is walked in its own right.
    fn expr_artifacts<'x>(
        &self,
        e: &'x Expr,
        theory: Option<&'x ResolvedTheory>,
        seen: &mut BTreeSet<String>,
        out: &mut Vec<String>,
    ) where
        'a: 'x,
    {
        enum Work<'x> {
            Expr(&'x Expr, Option<&'x ResolvedTheory>),
            Artifact(String),
            Definition(String, &'x Def, Option<&'x ResolvedTheory>),
        }
        let p = self.p;
        let mut stack = vec![Work::Expr(e, theory)];
        while let Some(work) = stack.pop() {
            let (e, theory) = match work {
                Work::Artifact(name) => {
                    out.push(name);
                    continue;
                }
                Work::Definition(key, def, theory) => {
                    if seen.insert(key) {
                        stack.extend(def.expressions().rev().map(|expr| Work::Expr(expr, theory)));
                    }
                    continue;
                }
                Work::Expr(e, theory) => (e, theory),
            };
            let mut paths: Vec<&'x Path> = Vec::new();
            visit_names(e, &mut |path| paths.push(path));
            let mut next = Vec::new();
            for path in paths {
                let d = path.dotted();
                if p.artifacts.contains_key(&d) {
                    next.push(Work::Artifact(d));
                    continue;
                }
                match path.segments.as_slice() {
                    [seg] => {
                        let n = seg.text.as_str();
                        if let Some(t) = theory
                            && let Some(def) = t.defs.get(n)
                        {
                            next.push(Work::Definition(format!("{}.{n}", t.name), def, Some(t)));
                        } else if let Some(def) = p.defs.get(n) {
                            next.push(Work::Definition(n.to_string(), &def.def, None));
                        }
                    }
                    [t, d] => {
                        if let Some(theory) = p.theories.get(&t.text)
                            && let Some(def) = theory.defs.get(&d.text)
                        {
                            let key = format!("{}.{}", t.text, d.text);
                            next.push(Work::Definition(key, def, Some(theory)));
                        }
                    }
                    _ => {}
                }
            }
            stack.extend(next.into_iter().rev());
        }
    }

    pub(super) fn gate_assets(
        &self,
        observed: &[&'a ResolvedObservable],
        planned: &Planned<'_>,
    ) -> Run<()> {
        let mut names = Vec::new();
        let mut direct: Vec<&'a ResolvedObservable> = observed
            .iter()
            .copied()
            .chain(self.model_observables())
            .collect();
        for obs in observed {
            direct.extend(self.fiducials(obs)?.into_values());
        }
        let upstream: Vec<&'a ResolvedObservable> = direct
            .iter()
            .flat_map(|o| self.upstream_closure(o))
            .collect();
        for obs in direct.iter().chain(&upstream) {
            self.observable_artifacts(obs, &mut names, false);
        }
        let mut seen = BTreeSet::new();
        if let Some(Ok(plan)) = planned {
            for owner in plan.owners() {
                let theory = match owner {
                    Owner::Bridge(_) => plan.theory,
                    Owner::Reduction(_) => None,
                };
                for arm in plan.arms_of(owner) {
                    self.expr_artifacts(&arm.body, theory, &mut seen, &mut names);
                }
            }
        }
        let operands: Vec<_> = observed
            .iter()
            .copied()
            .chain(self.model_observables())
            .collect();
        for (i, a) in operands.iter().enumerate() {
            for b in &operands[..i] {
                if let Some((_, c)) = self.p.correlation(&a.name, &b.name) {
                    self.expr_artifacts(&c.cov, None, &mut seen, &mut names);
                    if let ExprKind::Name(path) = &c.cov.kind
                        && let Some(art) = self.p.artifacts.get(&path.dotted())
                    {
                        names.push(path.dotted());
                        names.extend(art.axes.iter().map(Path::dotted));
                    }
                }
            }
        }
        self.expr_artifacts(&self.cmp.model, None, &mut seen, &mut names);
        let mut seen = BTreeSet::new();
        for name in names {
            if !seen.insert(name.clone()) {
                continue;
            }
            let usable = matches!(
                self.prog.artifacts.get(&name),
                Some(
                    LoadedArtifact::Axes(..)
                        | LoadedArtifact::Table(..)
                        | LoadedArtifact::Dense(..)
                        | LoadedArtifact::Matrix(..)
                )
            );
            if !usable {
                let state = match self.prog.artifacts.get(&name) {
                    Some(LoadedArtifact::HashHole) => "is not pinned in the lockfile",
                    Some(LoadedArtifact::MissingBytes { .. }) => {
                        "is pinned but its bytes are absent"
                    }
                    Some(_) => "did not load",
                    None => "has no pinned bytes",
                };
                return Err(Halt::Blocked(
                    RefusalReason::MissingAsset,
                    Some(name.clone()),
                    format!("artifact `{name}` {state}"),
                ));
            }
        }
        Ok(())
    }

    pub(super) fn gate_joint(&self) -> Run<()> {
        if let ExprKind::Call { callee, args } = &self.cmp.model.kind
            && callee.builtin_ref() == Some("joint")
            && args.len() >= 2
        {
            return Err(Halt::Blocked(
                RefusalReason::UnknownDatasetDependence,
                None,
                format!(
                    "{} alternative models share one observation and no cross-dependence is declared",
                    args.len()
                ),
            ));
        }
        Ok(())
    }

    pub(super) fn gate_conditioning(
        &mut self,
        observed: &[&'a ResolvedObservable],
        planned: &Planned<'_>,
    ) -> Run<()> {
        let p = self.p;
        let scopes = crate::roles::authority_scopes(p, &self.cmp.name);
        let missing_detail = |req: &str,
                              mut message: String,
                              plan: Option<&Plan<'_>>,
                              roles: &[String]| {
            let theory = match model_ref(p, self.cmp) {
                Some(ModelRef::Theory(t)) => Some(t),
                Some(ModelRef::Bridge(b)) => bridge_theory(p, b),
                None => fit_theory(p, self.cmp),
            };
            let grants = theory.into_iter().flat_map(|t| &t.grants).chain(
                plan.into_iter()
                    .flat_map(|plan| plan.effective_grants_for_roles(roles)),
            );
            if let Some(owner) = grants
                .filter(|g| g.dotted() == req && !crate::roles::has_authority(p, &scopes, g))
                .find_map(|g| p.candidate_grants.get(&g.span))
            {
                message.push_str(&format!(". Candidate `{owner}` asserts it, but the scope's `allow` policy does not list `{req}`"));
            }
            Halt::Blocked(
                RefusalReason::IncompatibleConditioning,
                Some(req.to_owned()),
                message,
            )
        };
        let mut premises = conditioning_premises(self.prog, self.cmp);
        premises
            .compare
            .extend(self.evidence.proved_premises.iter().cloned());
        let rule_detail = |plan: &Plan<'_>, rule: &ResolvedReduction, missing: &str| {
            missing_detail(
                missing,
                format!(
                    "rule `{}` requires `{missing}` from its inputs, the theory, or the comparison",
                    rule.name
                ),
                Some(plan),
                &rule.inputs.iter().map(Path::dotted).collect::<Vec<_>>(),
            )
        };
        let rule_refusal = planned
            .as_ref()
            .and_then(|plan| plan.as_ref().ok())
            .and_then(|plan| {
                let (rule, missing) = premises.missing_rule(plan)?;
                Some(rule_detail(plan, rule, &missing))
            });

        if p.audit_scope.is_none()
            && let Some(refusal) = rule_refusal
        {
            return Err(refusal);
        }
        let models = self.model_observables();
        let roots: Vec<_> = observed
            .iter()
            .chain(&models)
            .map(|o| o.name.as_str())
            .collect();
        // A prediction supplies its own model assumptions. Its calibrated inputs still
        // have to satisfy every explicit conditioning requirement.
        let operands = observed.iter().copied().chain(
            models
                .into_iter()
                .filter(|o| o.layer != plumb_syntax::ast::Layer::Prediction),
        );
        let mut direct_refusal = None;
        let mut direct_missing = BTreeMap::<String, BTreeSet<String>>::new();
        let mut guarded_inputs = BTreeSet::new();
        let mut missing_bridge = false;
        let mut unusable_ambiguous_bridge = None;
        for root in operands {
            let roles: Vec<_> = crate::roles::observable_roles(Some(&self.prog.axes_roles), root)
                .into_iter()
                .flatten()
                .flatten()
                .collect();
            let model = model_ref(p, self.cmp);
            let single;
            let local_plan = match planned {
                Some(Ok(plan)) if rule_refusal.is_none() => Some(Ok(plan)),
                Some(_) => {
                    single = model.map(|model| {
                        Plan::for_model(self.prog, model, &roles)
                            .map(|plan| plan.for_obligation(&self.cmp.name))
                    });
                    single.as_ref().map(|plan| plan.as_ref())
                }
                None => None,
            };
            let selected_plan = local_plan.and_then(Result::ok);
            let missing_rule = selected_plan.and_then(|plan| {
                premises
                    .missing_rule(plan)
                    .map(|(rule, needed)| (plan, rule, needed))
            });
            // A rule outside its declared domain grants nothing, so routing cannot rest on it.
            let mut out_of_domain =
                selected_plan
                    .filter(|_| missing_rule.is_none())
                    .and_then(|plan| {
                        let halt = super::rule_domains(self.prog, self.cmp, plan, &roles).err()?;
                        Some((premises.available(Some((plan, &roles))), halt))
                    });
            let usable_plan =
                selected_plan.filter(|_| missing_rule.is_none() && out_of_domain.is_none());
            // Outside an audit, name the guard when only the out-of-domain rule would supply `req`.
            let mut domain_refusal = |req: &str| {
                out_of_domain
                    .take_if(|(granted, _)| p.audit_scope.is_none() && granted.contains(req))
                    .map(|(_, halt)| halt)
            };
            let missing_bridge_grants = if p.audit_scope.is_none()
                && matches!(local_plan, Some(Err(PlanError::Missing { .. })))
                && let Some(model) = model
            {
                missing_role_grants(p, model, &roles)
            } else {
                BTreeSet::new()
            };
            let mut lineage = lineage(self.prog, &[&root.name]);
            for input in crate::graph::decision_inputs(self.prog, self.cmp, selected_plan, &roles) {
                if let Target::Node(Node::Observable(name)) = &input
                    && !roots.contains(&name.as_str())
                    && !Self::validity_premises(&p.observables[name]).is_empty()
                {
                    guarded_inputs.insert(name.clone());
                }
                lineage.push(input);
            }
            let local = if let Some(model) = model
                && local_plan.is_some()
                && usable_plan.is_none()
            {
                let required = lineage
                    .iter()
                    .flat_map(|target| match target {
                        Target::Node(Node::Observable(name)) => {
                            p.observables[name].stages.as_slice()
                        }
                        _ => &[],
                    })
                    .flat_map(|stage| match &stage.node {
                        Stage::Conditioned { requires, .. } => requires.as_slice(),
                        _ => &[],
                    })
                    .chain(
                        lineage
                            .iter()
                            .flat_map(|target| carried_ontology(p, &roots, target).1),
                    )
                    .map(Path::dotted)
                    .collect();
                let ambiguous = matches!(local_plan, Some(Err(PlanError::Ambiguous { .. })));
                let alternatives = ambiguous
                    .then(|| {
                        incomplete_plan_premises(
                            self.prog, model, self.cmp, &roles, &premises, &required,
                        )
                    })
                    .flatten();
                let local = alternatives.unwrap_or_else(|| {
                    if ambiguous {
                        unusable_ambiguous_bridge.get_or_insert(root.name.as_str());
                    }
                    incomplete_plan_premises(self.prog, model, self.cmp, &[], &premises, &required)
                        .unwrap_or_else(|| premises.available(None))
                });
                // Separate producers can establish conditioning without supplying a bridge
                // to this observation. Keep the rule refusal when its own chain carries the
                // observation's premises, as the missing guard is then the remaining gap.
                if let Some(Ok(plan)) = local_plan
                    && required.is_subset(&local)
                    && !required.is_subset(&premises.available(Some((plan, &roles))))
                {
                    missing_bridge = true;
                }
                local
            } else {
                premises.available(usable_plan.map(|plan| (plan, roles.as_slice())))
            };
            // The premises a conditioned stage lacks, led by the first one that refuses it.
            let unmet = |obs: &ResolvedObservable, requires: &[Path]| {
                let missing: Vec<_> = requires
                    .iter()
                    .map(Path::dotted)
                    .filter(|req| !local.contains(req))
                    .collect();
                let req = missing
                    .iter()
                    .find(|req| obs.name != root.name || !missing_bridge_grants.contains(*req))?
                    .clone();
                Some((req, missing))
            };
            let lineage_missing = || {
                lineage
                    .iter()
                    .filter_map(|target| match target {
                        Target::Node(Node::Observable(name)) => Some(&p.observables[name]),
                        _ => None,
                    })
                    .flat_map(|obs| {
                        obs.stages
                            .iter()
                            .filter_map(move |stage| match &stage.node {
                                Stage::Conditioned { requires, .. } => {
                                    Some((obs.name.clone(), unmet(obs, requires)?.1))
                                }
                                _ => None,
                            })
                    })
            };
            for target in &lineage {
                if let Target::Node(Node::Observable(name)) = target {
                    let obs = &p.observables[name];
                    for stage in &obs.stages {
                        let Stage::Conditioned { on, requires, .. } = &stage.node else {
                            continue;
                        };
                        if let Some((req, missing)) = unmet(obs, requires) {
                            let req = &req;
                            let guard = missing_rule.as_ref().filter(|(plan, _, needed)| {
                                // When this chain would supply the observation's premises,
                                // its missing guard explains their absence. Keep the actual
                                // observation requirements below for audit routing.
                                req == needed
                                    || (obs.name == root.name && {
                                        let available = premises.available(Some((plan, &roles)));
                                        missing.iter().all(|req| available.contains(req))
                                    })
                            });
                            let refusal = if let Some((plan, rule, needed)) = guard {
                                rule_detail(plan, rule, needed)
                            } else {
                                missing_detail(
                                    req,
                                    format!(
                                        "`{}` is conditioned on `{}` requiring `{req}`, which the model does not grant",
                                        obs.name, on.text
                                    ),
                                    usable_plan,
                                    &roles,
                                )
                            };
                            if let Some(halt) = domain_refusal(req) {
                                return Err(halt);
                            }
                            if p.audit_scope.is_none() || obs.name != root.name {
                                for (name, missing) in lineage_missing() {
                                    direct_missing.entry(name).or_default().extend(missing);
                                }
                                // Audit supersession routes an observed root only when that root
                                // refuses, so an ancestor's refusal reports ancestors alone.
                                if p.audit_scope.is_some() {
                                    direct_missing
                                        .retain(|name, _| !roots.contains(&name.as_str()));
                                }
                                record_missing(&mut self.measures, direct_missing);
                                return Err(refusal);
                            }
                            direct_refusal.get_or_insert(refusal);
                            direct_missing
                                .entry(obs.name.clone())
                                .or_default()
                                .extend(missing);
                        }
                    }
                }
                let (what, carried) = carried_ontology(p, &roots, target);
                if let Some(req) = carried.iter().find(|r| !local.contains(&r.dotted())) {
                    let req = req.dotted();
                    if let Some(halt) = domain_refusal(&req) {
                        return Err(halt);
                    }
                    return Err(missing_detail(
                        &req,
                        format!(
                            "the lineage of `{}` carries the physical ontology `{req}` through {what}, which the model does not grant",
                            root.name
                        ),
                        usable_plan,
                        &roles,
                    ));
                }
            }
        }
        if let Some(refusal) = direct_refusal {
            record_missing(&mut self.measures, direct_missing);
            return Err(refusal);
        }
        if let Some(name) = unusable_ambiguous_bridge {
            return Err(Halt::Blocked(
                RefusalReason::MissingBridge,
                None,
                format!("no usable prediction or rule chain for `{name}`"),
            ));
        }
        match rule_refusal {
            Some(Halt::Blocked(_, _, detail)) if missing_bridge => {
                Err(Halt::Blocked(RefusalReason::MissingBridge, None, detail))
            }
            refusal => refusal.map_or(Ok(()), Err),
        }?;
        if !guarded_inputs.is_empty() {
            let ctx = self.comparison_context();
            for name in guarded_inputs {
                self.check_input_validity(&ctx, &p.observables[&name])?;
            }
        }
        Ok(())
    }

    pub(super) fn resolve_model(
        &mut self,
        observed: &[&'a ResolvedObservable],
        planned: &'a Planned<'a>,
    ) -> Run<Model<'a>> {
        let p = self.p;
        let mut model = &self.cmp.model;
        if let ExprKind::Call { callee, args } = &model.kind
            && callee.builtin_ref() == Some("joint")
            && let [only] = args.as_slice()
        {
            model = &only.value;
        }
        let missing =
            |detail: String| Err(Halt::Blocked(RefusalReason::MissingBridge, None, detail));
        match &model.kind {
            ExprKind::Name(path) => {
                let name = path.dotted();
                if let Some(o) = p.observables.get(&name) {
                    if observed.len() != 1 {
                        return failed("an observable model compares against one observation");
                    }
                    return Ok(Model::Observable(o));
                }
                match planned {
                    Some(Ok(plan)) => {
                        self.bridge_id = Some(plan.id());
                        Ok(Model::Plan(plan))
                    }
                    Some(Err(PlanError::Missing { detail, .. })) => missing(detail.clone()),
                    Some(Err(PlanError::Ambiguous { detail, .. })) => Err(Halt::Blocked(
                        RefusalReason::AmbiguousBridge,
                        None,
                        detail.clone(),
                    )),
                    None => missing(format!(
                        "`{name}` is not a prediction, theory or observable"
                    )),
                }
            }
            ExprKind::Call { callee, args } => match p.conditions.get(&callee.dotted()) {
                Some(cond) => Ok(Model::Bound { cond, args }),
                None => missing(format!(
                    "`{}` is not a declared condition",
                    callee.display_name()
                )),
            },
            _ => missing(
                "the model is not a prediction, theory, observable or condition".to_string(),
            ),
        }
    }

    pub(super) fn comparison_context(&self) -> Ctx<'a> {
        let rows = self
            .cmp
            .observed
            .iter()
            .filter_map(|p| self.p.observables.get(&p.dotted()))
            .chain(self.model_observables())
            .map(|o| {
                vector_axes(o)
                    .and_then(|a| self.prog.axes_roles.get(&a))
                    .map_or(1, Vec::len)
            })
            .fold(0usize, usize::saturating_add);
        Ctx::new(self.prog).with_rows(rows)
    }

    pub(super) fn context(&self, plan: Option<&Plan<'_>>) -> Run<Ctx<'a>> {
        self.context_over(plan, false)
    }

    /// With `boxes`, every parameter the comparison searches is bound to its full box, as rule
    /// guards must hold across the whole domain the scoring explores.
    pub(super) fn context_over(&self, plan: Option<&Plan<'_>>, boxes: bool) -> Run<Ctx<'a>> {
        let mut cx = self.comparison_context();
        let one = UnitScale::one();
        let mut globals = BTreeMap::new();
        let scoped_contour = self.method() == "exclusion_contour"
            && self.p.audit_comparisons.contains(&self.cmp.name);
        let point = self.p.is_point_comparison(&self.cmp.name);
        let point_parameter = |name: &str| {
            point
                && plan
                    .and_then(|p| p.theory)
                    .is_some_and(|t| t.params.iter().any(|p| p.name.text == name))
        };
        {
            let ev = Ev::root(&cx, None, &one);
            let enclose = |lo: Real, hi: Real| -> Run<Real> {
                if lo == hi {
                    return Ok(lo);
                }
                if lo.hi() > hi.lo() {
                    return failed("parameter interval endpoints are unordered");
                }
                Ok(Real::from_interval(Interval::new(lo.lo(), hi.hi())))
            };
            for j in &self.cmp.judges {
                if let Judge::At(bindings) = &j.node {
                    for b in bindings {
                        let eval = |e| {
                            ev.real(e, &Env::new()).map_err(|err| {
                                Halt::evaluation(err, |detail| {
                                    Halt::Failed(format!("`{}`: {detail}", b.name.text))
                                })
                            })
                        };
                        let v = match &b.value {
                            BindingValue::Exact(e) => eval(e)?,
                            BindingValue::Interval { lo, hi }
                                if boxes || scoped_contour || point_parameter(&b.name.text) =>
                            {
                                enclose(eval(lo)?, eval(hi)?)?
                            }
                            _ => {
                                return failed(format!(
                                    "`{}` is bound to an interval box; `{}` needs exact `at` bindings",
                                    b.name.text, self.cmp.method.name.text
                                ));
                            }
                        };
                        globals.insert(b.name.text.clone(), v);
                    }
                }
            }
            if (boxes || scoped_contour)
                && let Some(plan) = plan
            {
                for (name, lo, hi) in crate::ledger::default_boxes(self.p, self.cmp, plan) {
                    globals.insert(
                        name.to_owned(),
                        enclose(ev.real(lo, &Env::new())?, ev.real(hi, &Env::new())?)?,
                    );
                }
            }
            if scoped_contour
                && let Some(plan) = plan
                && let Some(name) = plan
                    .parameters_read()
                    .into_iter()
                    .find(|name| !globals.contains_key(*name))
            {
                return Err(Halt::Blocked(
                    RefusalReason::IncompatibleConditioning,
                    Some(name.to_owned()),
                    format!("published contour requires declared bounds for parameter `{name}`"),
                ));
            }
        }
        cx.forget_parameter_calls();
        cx.integrals.get_mut().clear();
        cx.set_globals(globals);
        Ok(cx)
    }

    fn axes_of(&self, obs: &ResolvedObservable) -> Run<Option<(&AxesArtifact, &str)>> {
        let Some(axes) = vector_axes(obs) else {
            return Ok(None);
        };
        match self.prog.artifacts.get(&axes) {
            Some(LoadedArtifact::Axes(a, sha)) => Ok(Some((a, sha))),
            _ => failed(format!("`{axes}` is not a loaded axis manifest")),
        }
    }

    /// An observable model must have the observation's shape and physical dimension.
    fn gate_model_shape(&self, obs: &ResolvedObservable, model: &ResolvedObservable) -> Run<()> {
        let refuse = |what: &str| {
            Err(Halt::Blocked(
                RefusalReason::AxisMismatch,
                None,
                format!("`{}` {what} `{}`", model.name, obs.name),
            ))
        };
        let (Some((ko, _, uo)), Some((km, _, um))) = (type_args(&obs.ty), type_args(&model.ty))
        else {
            return refuse("has no observable shape comparable with");
        };
        let role = |o| scalar_role(o).and_then(|r| self.p.canonical_role(&r));
        if ko != km || (ko == "Scalar" && (role(obs).is_none() || role(obs) != role(model))) {
            return refuse("has a different shape or role from");
        }
        // A residual can compare different releases of the same physical rows.
        // Each noise or data read still has to identify its own release.
        if ko == "Vector" {
            let (Some((a, _)), Some((b, _))) = (self.axes_of(obs)?, self.axes_of(model)?) else {
                return refuse("has different physical rows from");
            };
            if !self.p.same_axis_rows(a, b) {
                if let Some((row, _)) = a
                    .items
                    .iter()
                    .zip(&b.items)
                    .find(|(a, b)| !a.same_object(b))
                {
                    return refuse(&format!(
                        "does not identify the same catalogue object on row `{}` as",
                        row.id
                    ));
                }
                return refuse("has different physical rows from");
            }
        }
        if ko == "Scalar"
            && !self.p.same_physical_coordinates(
                self.prog.scalar_axis(&obs.name),
                self.prog.scalar_axis(&model.name),
            )
        {
            return refuse("has different physical coordinates or catalogue objects from");
        }
        let units = &self.prog.resolved.units;
        if type_arg_dim(units, uo).is_none_or(|d| Some(d) != type_arg_dim(units, um)) {
            return refuse("has a different physical dimension from");
        }
        Ok(())
    }

    pub(super) fn gate_axes(
        &self,
        observed: &[&'a ResolvedObservable],
        model: &Model<'_>,
    ) -> Run<()> {
        self.check_axes(observed, Some(model))
    }

    fn gate_selector_values(&self, obs: &ResolvedObservable, items: &[AxesItem]) -> Run<()> {
        for (cell, table, role) in obs.stages.iter().filter_map(|s| s.node.model_coordinate()) {
            let ExprKind::Index { column, .. } = &cell.kind else {
                continue;
            };
            let Some((ty, values)) = self
                .prog
                .typed_tables
                .get(&table.dotted())
                .and_then(|t| t.columns.get(&column.value))
            else {
                continue;
            };
            let scale = crate::num::type_arg_scale(&self.p.units, ty);
            let key = role.dotted();
            for (index, row) in items.iter().enumerate() {
                let Some(coords) = row.typed_coordinates() else {
                    continue;
                };
                let axis_value = coords
                    .iter()
                    .find(|c| c.name == column.value && c.role.as_ref() == Some(&key))
                    .and_then(|c| {
                        parse_unit_text(&self.p.units, &c.unit)
                            .map(|unit| scaled_coordinate(&c.value, &unit))
                    });
                let cell_value = values
                    .get(index)
                    .zip(scale.as_ref())
                    .map(|(q, unit)| scaled_coordinate(q, unit));
                if axis_value.is_none() || axis_value != cell_value {
                    return Err(axis_binding_error(
                        &obs.name,
                        &row.id,
                        format!(
                            "model coordinate column `{}` disagrees with the manifest",
                            column.value
                        ),
                    ));
                }
            }
        }
        Ok(())
    }
    pub(super) fn gate_observation_axes(&self, obs: &'a ResolvedObservable) -> Run<()> {
        self.check_axes(&[obs], None)
    }
    fn check_axes(
        &self,
        observed: &[&'a ResolvedObservable],
        model: Option<&Model<'_>>,
    ) -> Run<()> {
        let mut inputs = observed.to_vec();
        if let Some(Model::Observable(m)) = model {
            for obs in observed {
                self.gate_model_shape(obs, m)?;
            }
            inputs.push(*m);
        }
        for obs in observed {
            for fiducial in self.fiducials(obs)?.into_values() {
                self.gate_model_shape(obs, fiducial)?;
                inputs.push(fiducial);
            }
        }
        for obs in inputs {
            let Some((axis, sha)) = self.axes_of(obs)? else {
                continue;
            };
            let observed_axis = vector_axes(obs).expect("a vector axis");
            let labels: Vec<_> = axis.items.iter().map(|i| &i.id).collect();
            let mut arts = Vec::new();
            self.observable_artifacts(obs, &mut arts, true);
            for name in arts {
                let mismatch = |what: &str| -> Run<()> {
                    Err(Halt::Blocked(
                        RefusalReason::AxisMismatch,
                        None,
                        format!("`{name}` {what} the axis manifest of `{}`", obs.name),
                    ))
                };
                if self.p.artifacts.get(&name).is_some_and(|art| {
                    art.axes.iter().any(|declared| {
                        let key = declared.dotted();
                        matches!(self.prog.artifacts.get(&key), Some(LoadedArtifact::Axes(_, digest))
                            if digest == sha && !self.prog.aligned_axes(&observed_axis, &key))
                    })
                }) {
                    return mismatch("declares different physical coordinates on");
                }
                match self.prog.artifacts.get(&name) {
                    Some(LoadedArtifact::Table(t, _)) => {
                        if t.axis_manifest_sha256.as_deref() != Some(sha) {
                            return mismatch("is pinned to a different revision of");
                        }
                        if t.rows.len() != labels.len() {
                            return mismatch(&format!("has {} rows, expected {} from", t.rows.len(), labels.len()));
                        }
                        if let Some(detail) = plumb_syntax::ir::axis_label_mismatch(labels.iter().map(|s| Some(s.as_str())), t.rows.iter().map(|r| Some(r.label.as_str()))) {
                            return Err(Halt::Blocked(RefusalReason::AxisMismatch, None,
                                format!("table `{name}`: {detail}. Align the table rows with the manifest IDs in order")));
                        }
                    }
                    Some(LoadedArtifact::Dense(..)) => {
                        if self.p.artifacts[&name].axes.iter().any(|axis| !matches!(self.prog.artifacts.get(&axis.dotted()),Some(LoadedArtifact::Axes(_, s)) if s==sha)) {
                            return mismatch("is pinned to different axes from");
                        }
                    }
                    Some(LoadedArtifact::Matrix(m, _)) => {
                        if m.axis_manifest_sha256.as_deref() != Some(sha) {
                            return mismatch("is pinned to a different revision of");
                        }
                        if m.labels.len() != labels.len() {
                            return mismatch(&format!("has {} labels, expected {} from", m.labels.len(), labels.len()));
                        }
                        if let Some(detail) = plumb_syntax::ir::axis_label_mismatch(labels.iter().map(|s| Some(s.as_str())), m.labels.iter().map(|s| Some(s.as_str()))) {
                            return Err(Halt::Blocked(RefusalReason::AxisMismatch, None,
                                format!("matrix `{name}`: {detail}. Align the matrix rows and columns with the manifest IDs in order")));
                        }
                        let n = labels.len();
                        if m.entries.len() != n || m.entries.iter().any(|r| r.len() != n) {
                            return mismatch("is not square on");
                        }
                    }
                    _ => {}
                }
            }
        }
        Ok(())
    }

    pub(super) fn model_coordinates(
        &mut self,
        observed: &[&ResolvedObservable],
        model: &Model<'_>,
        mut evaluate: impl FnMut(&ResolvedCompare, &Plan<'_>, &str) -> Run<Real>,
    ) -> Run<BTreeMap<String, Real>> {
        let mut coordinates = BTreeMap::new();
        for obs in observed {
            for stage in &obs.stages {
                let Some((_, _, path)) = stage.node.model_coordinate() else {
                    continue;
                };
                let role = path.dotted();
                if coordinates.contains_key(&role) {
                    continue;
                }
                let Model::Plan(plan) = model else {
                    return Err(Halt::Blocked(
                        RefusalReason::MissingBridge,
                        Some(role.clone()),
                        format!("model coordinate `{role}` needs a physical role prediction"),
                    ));
                };
                let value = evaluate(self.cmp, plan, &role)?;
                let ty = &self.p.roles[&role].ty;
                let scale = match ty {
                    Type::Unit(unit) => unit_scale(&self.prog.resolved.units, unit)
                        .ok_or_else(|| "unsupported model coordinate unit".to_string())?,
                    _ => UnitScale::one(),
                };
                let key = format!("coordinate.{role}");
                self.put(
                    &key,
                    &value
                        .unscale_unit(&scale)
                        .ok_or_else(|| "zero model coordinate unit".to_string())?,
                );
                self.measures.insert(
                    format!("{key}.unit"),
                    plumb_syntax::parser::type_text(ty).into(),
                );
                coordinates.insert(role, value);
            }
        }
        Ok(coordinates)
    }

    pub(super) fn gate_covariate_masks(
        &self,
        observed: &[&ResolvedObservable],
        model: Option<&Model<'_>>,
    ) -> Run<()> {
        let mut operands = observed.to_vec();
        if let Some(Model::Observable(response)) = model {
            operands.push(response);
        }
        for obs in observed {
            for stage in &obs.stages {
                if let Stage::Select {
                    mode: SelectMode::MaskCovariate | SelectMode::ModelCoordinate,
                    predicate,
                } = &stage.node
                    && self.masks_on_outcome(
                        &operands,
                        stage
                            .node
                            .model_coordinate()
                            .map_or(predicate, |(cell, _, _)| cell),
                    )
                {
                    return Err(Halt::Blocked(
                        RefusalReason::UnconsumedBias,
                        Some(format!("{}.select", obs.name)),
                        "a covariate mask reads an outcome of this comparison".into(),
                    ));
                }
            }
        }
        Ok(())
    }

    pub(super) fn gate_forward_models(
        &self,
        observed: &[&ResolvedObservable],
        runs: &[ObsRun],
        planned: &Planned<'_>,
    ) -> Run<()> {
        for run in runs {
            for (mode, _) in &run.pending {
                let consumed = match (self.method(), mode) {
                    // Checked against Larsson's bound inside the kernel, where the model bound is known.
                    ("postselected_bound", SelectMode::TruncateLatent) => true,
                    ("gaussian_bound", SelectMode::TruncateLatent) => {
                        self.declares_ignorable_selection(observed, planned)
                    }
                    _ => false,
                };
                if !consumed {
                    return Err(Halt::Blocked(
                        RefusalReason::UnconsumedBias,
                        Some(format!("{}.select", run.name)),
                        format!(
                            "`{}` cannot consume the {mode:?} selection on `{}`",
                            self.method(),
                            run.name
                        ),
                    ));
                }
            }
        }
        if self.method() != "exclusion_contour"
            && let Some(run) = runs
                .iter()
                .find(|r| matches!(r.noise, Noise::PublishedInterval(_)))
        {
            return Err(Halt::Blocked(RefusalReason::IncompatibleConditioning, Some(run.name.clone()), "a published interval supplies only a scalar membership test with exclusion_contour".into()));
        }
        if let Some(Ok(plan)) = planned {
            self.gate_arm_dimensions(runs, plan)?;
            self.gate_theory_shifts(plan)?;
        }
        Ok(())
    }

    fn gate_arm_dimensions(&self, runs: &[ObsRun], plan: &Plan<'_>) -> Run<()> {
        if !plan.has_arm_binders() {
            return Ok(());
        }
        let rows = runs
            .iter()
            .flat_map(|run| run.selected.iter().map(|&i| &run.rows[i]))
            .filter_map(|row| {
                Some((
                    row.role.as_deref()?,
                    row.coords
                        .iter()
                        .map(|c| (c.name.as_str(), c.dim))
                        .collect::<Vec<_>>(),
                ))
            });
        let resolve_arm = |role: &str| {
            let producer = plan.producer(role)?;
            let lexical = match producer.owner {
                Owner::Bridge(_) => plan.theory,
                Owner::Reduction(_) => None,
            };
            Some((lexical, producer.arm))
        };
        check_bound_arm_dimensions(self.prog, self.cmp, plan.theory, &resolve_arm, rows)
            .map_err(|detail| Halt::Blocked(RefusalReason::AxisMismatch, None, detail))
    }

    // -- forward model --------------------------------------------------------

    fn rows_of(&self, obs: &ResolvedObservable) -> Run<Vec<RowCtx>> {
        let coordinates = |item: &AxesItem| manifest_coordinates(&self.p.units, item);
        let Some(axes) = vector_axes(obs) else {
            let role = scalar_role(obs);
            let location = self.prog.scalar_axis(&obs.name);
            if let (Some(key), Some(row)) = (&role, location)
                && !self.p.role_accepts_coordinates(key, row)
            {
                return Err(axis_binding_error(
                    &obs.name,
                    &row.id,
                    format!(
                        "the inherited location does not match the coordinate signature of `{key}`"
                    ),
                ));
            }
            let coords = location
                .map(coordinates)
                .transpose()
                .map_err(|detail| axis_binding_error(&obs.name, "scalar", detail))?
                .unwrap_or_default();
            return Ok(vec![RowCtx {
                axes: None,
                index: None,
                id: None,
                role,
                coords,
            }]);
        };
        let Some(LoadedArtifact::Axes(a, _)) = self.prog.artifacts.get(&axes) else {
            return failed(format!("`{axes}` is not a loaded axis manifest"));
        };
        self.gate_selector_values(obs, &a.items)?;
        let roles = self.prog.axes_roles.get(&axes);
        a.items
            .iter()
            .enumerate()
            .map(|(i, item)| {
                Ok(RowCtx {
                    axes: Some(axes.clone()),
                    index: Some(i),
                    id: Some(item.id.clone()),
                    role: roles.and_then(|rows| rows.get(i).cloned().flatten()),
                    coords: coordinates(item)
                        .map_err(|detail| axis_binding_error(&obs.name, &item.id, detail))?,
                })
            })
            .collect()
    }

    fn n_selected_key(&self, obs: &str) -> String {
        if self.cmp.observed.len() == 1 {
            "n_selected".to_string()
        } else {
            format!("{obs}.n_selected")
        }
    }

    fn stacked_inputs(&self, obs: &ResolvedObservable) -> Vec<&'a ResolvedObservable> {
        let mut out: Vec<&'a ResolvedObservable> = Vec::new();
        for stage in &obs.stages {
            if let Stage::Value(e) = &stage.node {
                for u in self.value_upstreams(e) {
                    if !out.iter().any(|x| x.name == u.name) {
                        out.push(u);
                    }
                }
            }
        }
        out
    }

    /// Every observable stacked into `root`, inputs before the observables that stack them, found on
    /// an explicit stack so arbitrarily long `value` chains never recurse.
    fn stack_order(&self, root: &ResolvedObservable) -> Run<Vec<&'a ResolvedObservable>> {
        let mut order = Vec::new();
        let mut done = BTreeSet::new();
        let mut path = BTreeSet::from([root.name.clone()]);
        let mut stack = vec![(root.name.clone(), self.stacked_inputs(root), 0usize)];
        while let Some((parent, inputs, next)) = stack.last_mut() {
            if let Some(&u) = inputs.get(*next) {
                *next += 1;
                if u.stages
                    .iter()
                    .any(|s| matches!(s.node, Stage::Select { .. }))
                {
                    return failed(format!(
                        "`{parent}` stacks `{}`, whose selection cannot be carried into a derived value",
                        u.name
                    ));
                }
                if done.contains(&u.name) {
                    continue;
                }
                if !path.insert(u.name.clone()) {
                    return failed(format!("`{}` depends on its own value", u.name));
                }
                stack.push((u.name.clone(), self.stacked_inputs(u), 0));
                continue;
            }
            let Some((name, ..)) = stack.pop() else {
                break;
            };
            path.remove(&name);
            if name != root.name
                && let Some(o) = self.p.observables.get(&name)
            {
                order.push(o);
            }
            done.insert(name);
        }
        Ok(order)
    }

    /// Observation stacks precede the evaluated observable model stack, then the bounded shifts of
    /// the planned theory predictions in role order. Shared stages remain visible when their
    /// responses cancel. Only `value` carries stages from upstream.
    pub(super) fn active_biases(&self, plan: Option<&Plan<'_>>) -> Vec<String> {
        let observed = self
            .cmp
            .observed
            .iter()
            .filter_map(|path| self.p.observables.get(&path.dotted()));
        let mut biases = Vec::new();
        let mut seen = BTreeSet::new();
        for root in observed.chain(self.evaluated_model) {
            // A refusal can leave an invalid stack unbuilt. Its root still describes the operand.
            let inputs = self.stack_order(root).unwrap_or_default();
            for obs in inputs.into_iter().chain(std::iter::once(root)) {
                if !seen.insert(&obs.name) {
                    continue;
                }
                let (_, original) = symbol_id(self.p, &obs.name);
                for stage in &obs.stages {
                    let tag = match &stage.node {
                        Stage::Transform { .. } => "transform",
                        Stage::Shared { nuisance, .. } => {
                            biases.push(format!(
                                "{original}.shared.{}",
                                symbol_id(self.p, &nuisance.dotted()).1
                            ));
                            continue;
                        }
                        Stage::Bounded { name, .. } => &name.text,
                        Stage::Noise { .. } => "noise",
                        Stage::Select { .. } => "select",
                        _ => continue,
                    };
                    biases.push(format!("{original}.{tag}"));
                }
            }
        }
        for (_, producer) in plan.into_iter().flat_map(Plan::producers) {
            let Owner::Bridge(bridge) = producer.owner else {
                continue;
            };
            for shift in &producer.arm.shared {
                let bias = format!(
                    "{}.shared.{}",
                    symbol_id(self.p, &bridge.theory).1,
                    symbol_id(self.p, &shift.systematic.dotted()).1
                );
                if !biases.contains(&bias) {
                    biases.push(bias);
                }
            }
        }
        biases
    }

    pub(super) fn forward(
        &mut self,
        ctx: &Ctx<'_>,
        obs: &ResolvedObservable,
        observed: bool,
    ) -> Run<ObsRun> {
        let mut done: BTreeMap<String, ObsRun> = BTreeMap::new();
        for u in self.stack_order(obs)? {
            self.gate_observation_axes(u)?;
            if let Some(factor) = self.factors.get(&u.name)
                && (!factors::gate_defect(&u.name, factor)?.is_zero()
                    || !factor.validity_domain.is_empty())
            {
                return Err(Halt::Blocked(
                    RefusalReason::DomainViolation,
                    Some(u.name.clone()),
                    format!(
                        "the observable transform cannot propagate the factor certificate for `{}`",
                        u.name
                    ),
                ));
            }
            let run = self.forward_stages(ctx, u, observed, &done)?;
            self.inputs.capture(self.prog, u, &run, true);
            done.insert(u.name.clone(), run);
        }
        let run = self.forward_stages(ctx, obs, observed, &done)?;
        let empirical =
            observed || obs.layer != Layer::Prediction || self.cmp.model_name() != obs.name;
        self.inputs.capture(self.prog, obs, &run, empirical);
        if !observed && matches!(run.noise, Noise::PublishedInterval(_)) {
            return Err(Halt::Blocked(RefusalReason::IncompatibleConditioning, Some(obs.name.clone()),
                "a published interval is a membership test, not a model prediction or a fixed covariate".into()));
        }
        Ok(run)
    }

    fn forward_stages(
        &mut self,
        ctx: &Ctx<'_>,
        obs: &ResolvedObservable,
        observed: bool,
        done: &BTreeMap<String, ObsRun>,
    ) -> Run<ObsRun> {
        let (scale, unit) = observable_unit(&self.prog.resolved.units, obs)?;
        let rows = self.rows_of(obs)?;
        let one = UnitScale::one();
        let mut run = ObsRun {
            row_units: Vec::new(),
            response_radii: BTreeMap::new(),
            residual_constrained: BTreeSet::new(),
            validated_noise: false,
            unspecified_uncertainty: None,
            rescaled: false,
            name: obs.name.clone(),
            scale: scale.clone(),
            unit,
            axis_sha: self.axes_of(obs)?.map(|(_, sha)| sha.to_owned()),
            value_sha: None,
            conditioning: Vec::new(),
            vals: Vec::new(),
            selected: (0..rows.len()).collect(),
            noise: Noise::Absent,
            shared: Vec::new(),
            boxes: Vec::new(),
            pending: Vec::new(),
            prims: BTreeMap::new(),
            rows: Vec::new(),
        };
        if let Some(f) = self.factors.get(&obs.name).cloned() {
            if rows.len() != f.axes.len() {
                return Err(Halt::Blocked(
                    RefusalReason::AxisMismatch,
                    Some(obs.name.clone()),
                    "factor axes differ from the declared view".into(),
                ));
            }
            self.load_factor(&f, &mut run)?;
            run.rows = rows;
            return Ok(run);
        }
        let per_row = |e: &Expr, cell: &UnitScale| -> Run<Vec<Real>> {
            rows.iter()
                .map(|row| {
                    Ev::root(ctx, Some(row), cell)
                        .real(e, &Env::new())
                        .map_err(|error| {
                            Halt::evaluation(error, |m| {
                                Halt::Failed(format!("`{}`: {m}", obs.name))
                            })
                        })
                })
                .collect()
        };
        let to_unit = |x: Real| -> Run<Real> {
            x.unscale_unit(&scale)
                .ok_or_else(|| Halt::Failed("unit scale is zero".to_string()))
        };
        let exact = |x: Real, what: &str| -> Run<Q> {
            x.exact()
                .cloned()
                .ok_or_else(|| Halt::Failed(format!("{what} of `{}` must be exact", obs.name)))
        };
        for stage in &obs.stages {
            if !observed && matches!(stage.node, Stage::Select { .. }) {
                return failed(format!(
                    "model observable `{}` declares a selection",
                    obs.name
                ));
            }
            self.check_stage_coordinates(obs, &rows, &stage.node)?;
            match &stage.node {
                Stage::Value(e) if !self.value_upstreams(e).is_empty() => {
                    let ups = self.value_upstreams(e);
                    self.stack_value(ctx, obs, e, &ups, &rows, &scale, done, &mut run)?;
                }
                Stage::Value(e) => {
                    run.vals = per_row(e, &scale)?
                        .into_iter()
                        .map(to_unit)
                        .collect::<Run<_>>()?;
                    let mut first_table = None;
                    visit_names(e, &mut |p| {
                        if first_table.is_none()
                            && let Some(
                                LoadedArtifact::Table(_, source)
                                | LoadedArtifact::Dense(_, source, _),
                            ) = self.prog.artifacts.get(&p.dotted())
                        {
                            first_table = Some(source.dataset_sha256().into_owned());
                        }
                    });
                    run.value_sha = first_table;
                }
                Stage::Transform { var, body } => {
                    if run.vals.len() != rows.len() {
                        return failed(format!("`{}` transforms before its value", obs.name));
                    }
                    let propagate = !run.boxes.is_empty()
                        || !run.shared.is_empty()
                        || !matches!(run.noise, Noise::Absent);
                    let mut slopes = vec![q_one(); rows.len()];
                    for &i in &run.selected {
                        let ev = Ev::root(ctx, Some(&rows[i]), &scale);
                        if propagate {
                            slopes[i] = transform_slope(&ev, &var.text, body)?.ok_or_else(|| {
                                Halt::Failed(format!(
                                    "`{}` transforms an earlier systematic or noise term non-affinely",
                                    obs.name
                                ))
                            })?;
                        } else if !transform_slope(&ev, &var.text, body)?
                            .is_some_and(|s| s.is_one())
                        {
                            run.rescaled = true;
                        }
                        let env =
                            Env::from([(var.text.clone(), V::new(run.vals[i].scale_unit(&scale)))]);
                        let x = ev.real(body, &env)?;
                        run.vals[i] = to_unit(x)?;
                    }
                    if propagate {
                        run.rescale(&slopes)?;
                    }
                }
                Stage::Shared { nuisance, along }
                    if self.p.bounded.contains_key(&nuisance.dotted()) =>
                {
                    let systematic = &self.p.bounded[&nuisance.dotted()];
                    let (limit, inner_fraction, strict) =
                        bounded_half_width(ctx, &scale, &systematic.bound, &systematic.name)?;
                    let w = per_row(along, &one)?
                        .into_iter()
                        .map(|x| exact(x, "a shared bounded response"))
                        .collect::<Run<Vec<_>>>()?;
                    run.boxes.push(BoxTerm {
                        key: self.canonical(&systematic.name),
                        label: systematic.name.clone(),
                        bound: limit,
                        inner_fraction,
                        strict,
                        weights: w,
                    });
                }
                Stage::Shared { nuisance, along } => {
                    let n = self.p.nuisances.get(&nuisance.dotted()).ok_or_else(|| {
                        Halt::Failed(format!("`{}` is not a nuisance", nuisance.dotted()))
                    })?;
                    let sigma = n.gaussian_sigma().ok_or_else(|| {
                        Halt::Failed("shared nuisances need a Gaussian prior with sigma".into())
                    })?;
                    let n_scale = match &n.ty {
                        Type::Unit(u) => {
                            unit_scale(&self.prog.resolved.units, u).ok_or_else(|| {
                                Halt::Failed(format!("nuisance `{}` unit has no SI scale", n.name))
                            })?
                        }
                        _ => UnitScale::one(),
                    };
                    let s_si = Ev::root(ctx, None, &n_scale).real(sigma, &Env::new())?;
                    let s_in_n = s_si
                        .unscale_unit(&n_scale)
                        .ok_or_else(|| Halt::Failed("unit scale is zero".to_string()))?;
                    let s_exact = exact(s_in_n, "the shared nuisance sigma")?;
                    if !s_exact.is_positive() {
                        return Err(Halt::Blocked(
                            RefusalReason::NonPositiveDefiniteCovariance,
                            Some(n.name.clone()),
                            format!(
                                "the prior sigma of shared nuisance `{}` is not certified positive",
                                n.name
                            ),
                        ));
                    }
                    let col = per_row(along, &one)?
                        .into_iter()
                        .map(|x| exact(to_unit(s_si.mul(&x))?, "a shared response"))
                        .collect::<Run<Vec<_>>>()?;
                    run.shared.push((self.canonical(&n.name), col));
                }
                Stage::Bounded { name, bound, along } => {
                    let label = format!("{}.{}", obs.name, name.text);
                    let (limit, inner_fraction, strict) =
                        bounded_half_width(ctx, &scale, bound, &label)?;
                    let w = per_row(along, &one)?
                        .into_iter()
                        .map(|x| exact(x, "a bounded response"))
                        .collect::<Run<Vec<_>>>()?;
                    run.boxes.push(BoxTerm {
                        key: format!("{}.{}", self.canonical(&obs.name), name.text),
                        label,
                        bound: limit,
                        inner_fraction,
                        strict,
                        weights: w,
                    });
                }
                Stage::Noise { model, assuming } => {
                    if !run.prims.is_empty() {
                        require_uncertainty(&run.unspecified_uncertainty)?;
                        return failed(format!(
                            "`{}` declares noise on top of the noise it stacks from its inputs",
                            obs.name
                        ));
                    }
                    run.noise = self.noise(ctx, obs, model, assuming, &rows, &scale)?;
                    if let Noise::Precision(_, sha) = &run.noise {
                        self.measures.insert(
                            format!("input.{}.precision_sha256", obs.name),
                            sha.clone().into(),
                        );
                    }
                    run.validated_noise = validated::needed(std::slice::from_ref(&run));
                }
                Stage::Select { mode, predicate } => {
                    if *mode == SelectMode::TruncateLatent {
                        run.pending.push((*mode, predicate.clone()));
                        continue;
                    }
                    let is_mask = matches!(
                        mode,
                        SelectMode::MaskCovariate | SelectMode::ModelCoordinate
                    );
                    if !is_mask && run.vals.len() != rows.len() {
                        return failed(format!("`{}` selects before its value", obs.name));
                    }
                    let scalar_mask =
                        *mode == SelectMode::MaskCovariate && vector_axes(obs).is_none();
                    let coordinate = if let Some((cell, _, role)) = stage.node.model_coordinate() {
                        let name = role.dotted();
                        Some((
                            cell,
                            ctx.model_coordinates.get(&name).ok_or_else(|| {
                                Halt::Blocked(
                                    RefusalReason::MissingBridge,
                                    Some(name.clone()),
                                    format!("no model prediction for coordinate `{name}`"),
                                )
                            })?,
                        ))
                    } else {
                        None
                    };
                    let mut kept = Vec::new();
                    for &i in &run.selected {
                        let env = match mode {
                            SelectMode::MaskCovariate | SelectMode::ModelCoordinate => Env::new(),
                            _ => Env::from([(
                                "x".to_string(),
                                V::new(run.vals[i].scale_unit(&scale)),
                            )]),
                        };
                        let ev = Ev::root(ctx, Some(&rows[i]), &scale);
                        let truth = match coordinate {
                            Some((cell, value)) => {
                                ev.real(cell, &env).map(|v| cmp3(CmpOp::Eq, &v, value))
                            }
                            None => ev.truth(predicate, &env),
                        };
                        // A scalar record's covariate mask may name a covariate outside the record; only a
                        // predicate that evaluates here can drop the row.
                        let truth = match truth {
                            Err(e) if scalar_mask && is_unbound(&e) => Some(true),
                            other => other?,
                        };
                        match truth {
                            Some(true) => kept.push(i),
                            Some(false) => {}
                            None => {
                                return failed(format!(
                                    "selection on `{}` is undecidable for row {i}",
                                    obs.name
                                ));
                            }
                        }
                    }
                    run.selected = kept;
                    if !is_mask {
                        run.pending.push((*mode, predicate.clone()));
                    }
                    if scalar_mask {
                        continue;
                    }
                    let key = self.n_selected_key(&obs.name);
                    self.measures
                        .insert(key, q_canonical(&q_int(run.selected.len() as i128)).into());
                }
                Stage::Conditioned { on, requires, .. } => {
                    let reqs: Vec<String> = requires
                        .iter()
                        .map(|p| symbol_id(self.p, &p.dotted()).1)
                        .collect();
                    run.conditioning
                        .push(format!("{}({})", on.text, reqs.join(",")));
                }
                Stage::DerivedFrom(_)
                | Stage::Assuming(_)
                | Stage::NoNoise(_)
                | Stage::Supersedes { .. } => {}
            }
        }
        if run.selected.len() != 1
            && obs
                .stages
                .iter()
                .any(|s| s.node.model_coordinate().is_some())
        {
            return failed(format!(
                "model coordinates of `{}` select {} rows; exactly one tabulated point is required",
                obs.name,
                run.selected.len()
            ));
        }
        if run.vals.len() != rows.len() && !matches!(run.noise, Noise::PublishedInterval(_)) {
            return failed(format!("`{}` has no value", obs.name));
        }
        if obs.layer != Layer::Prediction
            && self.stacked_inputs(obs).is_empty()
            && !obs.stages.iter().any(|s| {
                matches!(
                    s.node,
                    Stage::Noise { .. }
                        | Stage::NoNoise(_)
                        | Stage::Shared { .. }
                        | Stage::Bounded { .. }
                )
            })
        {
            run.unspecified_uncertainty = Some(obs.name.clone());
        }
        if let Noise::PublishedInterval(interval) = &run.noise
            && let Some(value) = run.vals.first()
        {
            if value.hi() < interval.lower || value.lo() > interval.upper {
                return Err(Halt::Blocked(
                    RefusalReason::DomainViolation,
                    Some(obs.name.clone()),
                    "the published centre lies outside its interval".into(),
                ));
            }
            if value.lo() < interval.lower || value.hi() > interval.upper {
                return Err(Halt::Unresolved(
                    "cannot certify the published centre lies in its interval".into(),
                ));
            }
        }
        run.rows = rows;
        Ok(run)
    }

    fn check_stage_coordinates(
        &self,
        obs: &ResolvedObservable,
        rows: &[RowCtx],
        stage: &Stage,
    ) -> Run<()> {
        let mut checked = BTreeSet::new();
        let validity = matches!(
            stage,
            Stage::Conditioned {
                valid_when: Some(_),
                ..
            }
        );
        for row in rows.iter().filter(|row| validity || !row.coords.is_empty()) {
            let dimensions = row.coordinate_dimensions();
            if checked.insert(dimensions.clone()) {
                elab::check_coordinate_stage(self.prog, obs, stage, &dimensions).map_err(
                    |detail| {
                        axis_binding_error(&obs.name, row.id.as_deref().unwrap_or("?"), detail)
                    },
                )?;
            }
        }
        Ok(())
    }

    /// Primitive noise sources of a run: those it stacked, or its own Gaussian noise as one source.
    fn primitives(
        &self,
        run: &ObsRun,
        obs: &ResolvedObservable,
    ) -> Run<BTreeMap<String, Primitive>> {
        if !run.prims.is_empty() {
            return Ok(run.prims.clone());
        }
        let n = run.vals.len();
        let all: Vec<usize> = (0..n).collect();
        let cov = match &run.noise {
            Noise::Absent => return Ok(BTreeMap::new()),
            Noise::Null { .. } | Noise::Limit { .. } | Noise::PublishedInterval(_) => {
                return failed(format!(
                    "the published test on `{}` cannot be stacked into a derived value",
                    obs.name
                ));
            }
            noise => covariance_block(noise, &all, &q_one())?.unwrap_or_default(),
        };
        let loadings = (0..n)
            .map(|i| {
                (0..n)
                    .map(|j| if i == j { q_one() } else { q_zero() })
                    .collect()
            })
            .collect();
        Ok(BTreeMap::from([(
            self.canonical(&obs.name),
            Primitive { loadings, cov },
        )]))
    }

    fn stacked_coordinates_match(
        &self,
        source: &ResolvedObservable,
        input: &ObsRun,
        target: &ResolvedObservable,
        rows: &[RowCtx],
    ) -> Run<bool> {
        if let (Some(left), Some(right)) = (vector_axes(source), vector_axes(target)) {
            return Ok(self.prog.aligned_axes(&left, &right));
        }
        let [row] = input.rows.as_slice() else {
            return Ok(false);
        };
        let actual = self
            .axes_of(source)?
            .and_then(|(axis, _)| axis.items.first())
            .or_else(|| self.prog.scalar_axis(&source.name));
        let to = self.axes_of(target)?;
        let scalar = self.prog.scalar_axis(&target.name);
        Ok(rows.iter().enumerate().all(|(index, other)| {
            // A global scalar of a different role may calibrate every row. A located
            // input cannot become a global scalar just by changing its output role.
            (row.coords.is_empty()
                && actual.is_none_or(|item| item.object.is_none())
                && row.role != other.role)
                || self.p.same_physical_coordinates(
                    actual,
                    to.and_then(|(axis, _)| axis.items.get(index)).or(scalar),
                )
        }))
    }

    /// `x = c + sum_k L_k x_k`: pushes the noise loadings, shared nuisance responses and bounded
    /// responses of every upstream observable through the exact affine weights, so a symbol shared
    /// by two inputs cancels or adds coherently by its canonical key.
    #[allow(clippy::too_many_arguments)]
    fn stack_value(
        &mut self,
        ctx: &Ctx<'_>,
        obs: &ResolvedObservable,
        e: &Expr,
        ups: &[&'a ResolvedObservable],
        rows: &[RowCtx],
        scale: &UnitScale,
        done: &BTreeMap<String, ObsRun>,
        run: &mut ObsRun,
    ) -> Run<()> {
        if !matches!(run.noise, Noise::Absent) || !run.vals.is_empty() {
            return failed(format!(
                "`{}` stacks its inputs after declaring its own value or noise",
                obs.name
            ));
        }
        let n = rows.len();
        let mut upruns: Vec<&ObsRun> = Vec::with_capacity(ups.len());
        for u in ups {
            let ur = done.get(&u.name).ok_or_else(|| {
                Halt::Failed(format!(
                    "`{}` was not evaluated before `{}`",
                    u.name, obs.name
                ))
            })?;
            if matches!(ur.noise, Noise::PublishedInterval(_)) {
                return Err(Halt::Blocked(
                    RefusalReason::IncompatibleConditioning,
                    Some(u.name.clone()),
                    "a published interval has no uncertainty model for numerical stacking".into(),
                ));
            }
            let m = ur.vals.len();
            let aligned = m == 1 || (m == n && (n == 1 || ur.axis_sha == run.axis_sha));
            if !aligned || !self.stacked_coordinates_match(u, ur, obs, rows)? {
                return Err(Halt::Blocked(
                    RefusalReason::AxisMismatch,
                    Some(u.name.clone()),
                    format!(
                        "`{}` is not on the rows of `{}` and cannot be stacked into it. Check the row order, physical coordinates and catalogue objects",
                        u.name, obs.name
                    ),
                ));
            }
            if run.unspecified_uncertainty.is_none() {
                run.unspecified_uncertainty
                    .clone_from(&ur.unspecified_uncertainty);
            }
            upruns.push(ur);
        }
        systematics::gate(upruns.iter().copied())?;
        let at = |ur: &ObsRun, i: usize| if ur.vals.len() == 1 { 0 } else { i };
        let to_unit = |x: Real| -> Run<Real> {
            x.unscale_unit(scale)
                .ok_or_else(|| Halt::Failed("unit scale is zero".to_string()))
        };

        let ids: Vec<u64> = ups.iter().map(|_| ctx.fresh_var()).collect();
        let mut affine: Option<Vec<(Q, Vec<Q>)>> = Some(Vec::with_capacity(n));
        for row in rows {
            // Each input stands for the rational coefficient of its power of pi, so `c0` and the `l_k`
            // are in this observable's power of pi.
            let env = Env::with_observations(
                ups.iter()
                    .zip(&ids)
                    .zip(&upruns)
                    .map(|((u, id), ur)| (u.name.clone(), MPoly::var_pi(*id, ur.scale.pi_pow))),
            );
            let evaluated = Ev::root(ctx, Some(row), scale).eval::<MPoly>(e, &env);
            if let Err(error @ EvalError::AxisMismatch(_)) = evaluated {
                return Err(error.into());
            }
            let terms = evaluated
                .ok()
                .filter(|poly| poly.pi_pow().is_none_or(|p| p == scale.pi_pow))
                .and_then(|poly| poly.affine_terms(&ids));
            match (terms, affine.as_mut()) {
                (Some(t), Some(acc)) => acc.push(t),
                _ => {
                    affine = None;
                    break;
                }
            }
        }

        let Some(affine) = affine else {
            if let Some((u, _)) = ups.iter().zip(&upruns).find(|(_, ur)| {
                !matches!(ur.noise, Noise::Absent) || !ur.shared.is_empty() || !ur.boxes.is_empty()
            }) {
                require_uncertainty(&run.unspecified_uncertainty)?;
                return Err(Halt::Blocked(
                    RefusalReason::DomainViolation,
                    Some(obs.name.clone()),
                    format!(
                        "`{}` is not an exact affine function of `{}`, whose noise or systematics cannot be propagated through it",
                        obs.name, u.name
                    ),
                ));
            }
            for (i, row) in rows.iter().enumerate() {
                let env = Env::with_observations(ups.iter().zip(&upruns).map(|(u, ur)| {
                    (
                        u.name.clone(),
                        V::new(ur.vals[at(ur, i)].scale_unit(&ur.scale)),
                    )
                }));
                let x = Ev::root(ctx, Some(row), scale)
                    .real(e, &env)
                    .map_err(|error| {
                        Halt::evaluation(error, |m| Halt::Failed(format!("`{}`: {m}", obs.name)))
                    })?;
                run.vals.push(to_unit(x)?);
            }
            for ur in &upruns {
                run.conditioning.extend(ur.conditioning.iter().cloned());
            }
            return Ok(());
        };

        let mut shared: BTreeMap<String, Vec<Q>> = BTreeMap::new();
        let mut prims: BTreeMap<String, Primitive> = BTreeMap::new();
        for (k, (u, ur)) in ups.iter().zip(&upruns).enumerate() {
            run.validated_noise |= ur.validated_noise;
            if ups.len() > 1 || ur.rescaled {
                run.rescaled = true;
            }
            // m_k converts the upstream's row units into this observable's row units.
            if scale.exact.is_zero() {
                return failed("unit scale is zero");
            }
            let ratio = &ur.scale.exact / &scale.exact;
            if ur.scale.pi_pow != scale.pi_pow && !ur.boxes.is_empty() {
                return failed(format!(
                    "the bounded systematics of `{}` cannot be pooled across a transcendental factor of pi",
                    u.name
                ));
            }
            let m: Vec<Q> = affine.iter().map(|(_, l)| &l[k] * &ratio).collect();
            if m.iter().any(|v| !v.is_one()) || ur.scale.pi_pow != scale.pi_pow {
                run.rescaled = true;
            }
            run.residual_constrained
                .extend(ur.residual_constrained.iter().cloned());
            for (key, rad) in &ur.response_radii {
                let acc = run
                    .response_radii
                    .entry(key.clone())
                    .or_insert_with(|| vec![q_zero(); n]);
                for (i, (r, mi)) in acc.iter_mut().zip(&m).enumerate() {
                    *r += mi.abs() * &rad[at(ur, i)];
                }
            }
            for (key, col) in &ur.shared {
                let acc = shared
                    .entry(key.clone())
                    .or_insert_with(|| vec![q_zero(); n]);
                for (i, (slot, mi)) in acc.iter_mut().zip(&m).enumerate() {
                    *slot += mi * &col[at(ur, i)];
                }
            }
            for bx in &ur.boxes {
                let bound = bx.bound.as_ref().map(|b| b * &ratio);
                let slot = match run.boxes.iter().position(|b| b.key == bx.key) {
                    Some(slot) => slot,
                    None => {
                        run.boxes.push(BoxTerm {
                            key: bx.key.clone(),
                            label: bx.label.clone(),
                            bound: bound.clone(),
                            inner_fraction: bx.inner_fraction.clone(),
                            strict: bx.strict,
                            weights: vec![q_zero(); n],
                        });
                        run.boxes.len() - 1
                    }
                };
                let term = &mut run.boxes[slot];
                term.strict |= bx.strict;
                if bx.inner_fraction < term.inner_fraction {
                    term.inner_fraction.clone_from(&bx.inner_fraction);
                }
                let relative = match (&term.bound, bound) {
                    (Some(old), Some(new)) if !old.is_zero() => new / old,
                    (Some(_), Some(new)) => {
                        term.weights.fill(q_zero());
                        term.bound = Some(new);
                        q_one()
                    }
                    (None, None) => q_one(),
                    _ => {
                        return failed(
                            "incompatible finite and unbounded responses to one systematic",
                        );
                    }
                };
                for (i, (w, (_, l))) in term.weights.iter_mut().zip(&affine).enumerate() {
                    *w += &relative * &l[k] * &bx.weights[at(ur, i)];
                }
            }
            for (key, prim) in self.primitives(ur, u)? {
                let width = prim.cov.lo.len();
                let entry = prims.entry(key).or_insert_with(|| Primitive {
                    loadings: vec![vec![q_zero(); width]; n],
                    cov: prim.cov.clone(),
                });
                for (i, (row, mi)) in entry.loadings.iter_mut().zip(&m).enumerate() {
                    for (acc, w) in row.iter_mut().zip(&prim.loadings[at(ur, i)]) {
                        *acc += mi * w;
                    }
                }
            }
            run.conditioning.extend(ur.conditioning.iter().cloned());
        }
        for (i, (c0, l)) in affine.iter().enumerate() {
            let mut x = Real::Exact(c0.clone());
            for (ur, lk) in upruns.iter().zip(l) {
                x = x.add(&ur.vals[at(ur, i)].scale(&(lk * &ur.scale.exact)));
            }
            run.vals.push(
                x.unscale(&scale.exact)
                    .ok_or_else(|| Halt::Failed("unit scale is zero".to_string()))?,
            );
        }
        run.shared = shared.into_iter().collect();
        if !prims.is_empty() {
            let mut cov = CovSandwich::zeros(n);
            for prim in prims.values() {
                let project = |c: &Matrix| congruence(&prim.loadings, c);
                cov.add_block(
                    &CovSandwich {
                        lo: project(&prim.cov.lo),
                        hi: prim.cov.hi.as_ref().map(project),
                    },
                    0,
                );
            }
            run.noise = Noise::Cov(cov, format!("derived:{}", self.canonical(&obs.name)));
            run.prims = prims;
        }
        Ok(())
    }

    fn published_interval(
        &self,
        obs: &ResolvedObservable,
        args: &[Arg],
        assuming: &[Path],
        scale: &UnitScale,
    ) -> Run<Noise> {
        let refuse = |reason, message: &str| {
            Halt::Blocked(reason, Some(obs.name.clone()), message.to_owned())
        };
        if scalar_role(obs).is_none() {
            return Err(refuse(
                RefusalReason::AxisMismatch,
                "a published interval applies to one scalar observable",
            ));
        }
        let premises: BTreeMap<_, _> = assuming
            .iter()
            .filter_map(|path| {
                let a = self.p.assumptions.get(&path.dotted())?;
                Some((self.canonical(&a.name), (a.kind, &a.statement)))
            })
            .collect();
        if !premises
            .values()
            .any(|(kind, _)| *kind == AssumptionKind::StatisticalModel)
        {
            return Err(refuse(
                RefusalReason::MissingAssumption,
                "name the statistical construction with `noise published_interval(...) assuming stat.<construction>`",
            ));
        }
        let invalid = || {
            refuse(
                RefusalReason::DomainViolation,
                "a published interval requires exact lower < upper and 0 < level < 1",
            )
        };
        if args.len() != 3 {
            return Err(invalid());
        }
        let fixed = Ctx::new(self.prog);
        let quantity = |name, unit: &UnitScale| -> Run<Q> {
            let e = named_arg(args, name).ok_or_else(invalid)?;
            Ev::root(&fixed, None, unit)
                .real(e, &Env::new())
                .ok()
                .and_then(|v| v.unscale_unit(unit))
                .and_then(|v| v.exact().cloned())
                .ok_or_else(invalid)
        };
        let lower = quantity("lower", scale)?;
        let upper = quantity("upper", scale)?;
        let level = quantity("level", &UnitScale::one())?;
        if lower >= upper || level <= q_zero() || level >= q_one() {
            return Err(invalid());
        }
        Ok(Noise::PublishedInterval(Box::new(PublishedInterval {
            lower,
            upper,
            level,
            construction: serde_json::to_string(&premises)
                .expect("string-keyed assumption declarations serialize"),
        })))
    }

    fn gate_noise_axes(&self, obs: &ResolvedObservable, name: &str) -> Run<()> {
        let mismatch = || {
            Halt::Blocked(
                RefusalReason::AxisMismatch,
                Some(name.to_string()),
                format!(
                    "matrix `{name}` does not match the physical rows of `{}`",
                    obs.name
                ),
            )
        };
        let axes = &self.p.artifacts[name].axes;
        let first = axes.first().ok_or_else(mismatch)?.dotted();
        if let Some(LoadedArtifact::Matrix(matrix, _)) = self.prog.artifacts.get(name)
            && !matrix.matches_manifest(self.prog.artifacts.get(&first))
        {
            return Err(mismatch());
        }
        let observed = vector_axes(obs);
        for axis in axes {
            let key = axis.dotted();
            let Some(LoadedArtifact::Axes(manifest, digest)) = self.prog.artifacts.get(&key) else {
                return Err(mismatch());
            };
            if let Some(expected) = &observed {
                if !matches!(self.prog.artifacts.get(expected), Some(LoadedArtifact::Axes(_, sha)) if sha == digest)
                    || !self.prog.aligned_axes(expected, &key)
                {
                    return Err(mismatch());
                }
            } else {
                let [row] = manifest.items.as_slice() else {
                    return Err(mismatch());
                };
                let role = scalar_role(obs)
                    .and_then(|role| self.p.canonical_role(&role))
                    .ok_or_else(mismatch)?;
                let (_, unit) = observable_unit(&self.p.units, obs).map_err(|_| mismatch())?;
                let (_, label) = symbol_id(self.p, &obs.name);
                if (row.id != label && row.id != obs.name)
                    || self.p.axis_item_role(row) != Ok(role)
                    || !self.p.same_row_unit(&row.unit, &unit)
                    || !self
                        .p
                        .same_physical_coordinates(self.prog.scalar_axis(&obs.name), Some(row))
                    || !self.prog.aligned_axes(&first, &key)
                {
                    return Err(mismatch());
                }
            }
        }
        Ok(())
    }

    fn noise(
        &self,
        ctx: &Ctx<'_>,
        obs: &ResolvedObservable,
        model: &Expr,
        assuming: &[Path],
        rows: &[RowCtx],
        scale: &UnitScale,
    ) -> Run<Noise> {
        let ExprKind::Call { callee, args } = &model.kind else {
            return failed(format!("noise of `{}` is not a declared model", obs.name));
        };
        match callee.builtin_ref().unwrap_or_default() {
            "gaussian" => {
                let precision = named_arg(args, "precision").is_some();
                if let Some(e) = named_arg(args, "sigma") {
                    let sig = rows
                        .iter()
                        .map(|row| {
                            let x = Ev::root(ctx, Some(row), scale).real(e, &Env::new())?;
                            x.unscale_unit(scale)
                                .ok_or_else(|| Halt::Failed("unit scale is zero".to_string()))
                        })
                        .collect::<Run<Vec<_>>>()?;
                    return Ok(Noise::Sigma(sig));
                }
                let matrix_name = if precision { "precision" } else { "cov" };
                let matrix_label = if precision {
                    "precision matrix"
                } else {
                    "covariance"
                };
                if let Some(ExprKind::Name(path)) = named_arg(args, matrix_name).map(|e| &e.kind) {
                    let name = path.dotted();
                    self.gate_noise_axes(obs, &name)?;
                    let mut normalization = q_one();
                    if let Type::Named { args, .. } = &self.p.artifacts[&name].ty
                        && let [unit] = args.as_slice()
                    {
                        let invalid_scale =
                            || Halt::Failed(format!("invalid {matrix_label} unit scale"));
                        let input = type_arg_scale(&self.prog.resolved.units, unit)
                            .ok_or_else(invalid_scale)?;
                        let want = scale
                            .pow(if precision { -2 } else { 2 })
                            .ok_or_else(invalid_scale)?;
                        normalization = unit_ratio(&input, &want)?;
                    }
                    let n = rows.len();
                    let exact = |entries: Vec<Vec<Q>>, sha| {
                        if precision {
                            Noise::Precision(
                                precision::PrecisionNoise::exact(entries, n, normalization.clone()),
                                sha,
                            )
                        } else {
                            let entries = entries
                                .into_iter()
                                .map(|row| row.into_iter().map(|v| v * &normalization).collect())
                                .collect();
                            Noise::Cov(CovSandwich::exact(entries), sha)
                        }
                    };
                    if let Some(LoadedArtifact::Dense(d, source, _)) =
                        self.prog.artifacts.get(&path.dotted())
                    {
                        if d.shape != [n, n] {
                            return Err(Halt::Blocked(
                                RefusalReason::AxisMismatch,
                                Some(path.dotted()),
                                format!("{matrix_label} dimensions differ from the observation"),
                            ));
                        }
                        if let Some((i, j)) = self.prog.asymmetric_decimals.get(&path.dotted()) {
                            return Err(Halt::Blocked(
                                RefusalReason::NonPositiveDefiniteCovariance,
                                Some(path.dotted()),
                                format!("asymmetric decimal values at ({i}, {j})"),
                            ));
                        }
                        for i in 0..n {
                            for j in 0..i {
                                if d.data[i * n + j] != d.data[j * n + i] {
                                    return Err(Halt::Blocked(
                                        RefusalReason::NonPositiveDefiniteCovariance,
                                        Some(path.dotted()),
                                        format!("asymmetric at ({i}, {j})"),
                                    ));
                                }
                            }
                        }
                        let dataset_sha256 = source.dataset_sha256().into_owned();
                        if n > crate::linalg::EXACT_LDLT_MAX_N || !d.exact {
                            if precision {
                                return Ok(Noise::Precision(
                                    precision::PrecisionNoise::dense(d.clone(), n, normalization),
                                    dataset_sha256,
                                ));
                            }
                            if normalization != q_one() {
                                return Err(Halt::Blocked(
                                    RefusalReason::Unsupported,
                                    Some(path.dotted()),
                                    "a binary or CSV covariance is read in the observation's unit squared; declare it without an element unit or as a JSON `Matrix`".into(),
                                ));
                            }
                            return Ok(Noise::Dense(d.clone(), dataset_sha256));
                        }
                        let entries = d
                            .data
                            .chunks(n.max(1))
                            .map(|row| {
                                row.iter()
                                    .map(|v| Q::from_float(*v).expect("finite FITS entry"))
                                    .collect()
                            })
                            .collect();
                        return Ok(exact(entries, dataset_sha256));
                    }
                    let Some(LoadedArtifact::Matrix(m, sha)) =
                        self.prog.artifacts.get(&path.dotted())
                    else {
                        return failed(format!("`{}` is not a loaded matrix", path.dotted()));
                    };
                    let entries = m
                        .entries
                        .iter()
                        .map(|row| {
                            row.iter()
                                .map(|c| {
                                    q_from_str(c).ok_or_else(|| {
                                        Halt::Failed(format!("matrix entry `{c}` is not a number"))
                                    })
                                })
                                .collect::<Run<Vec<_>>>()
                        })
                        .collect::<Run<Vec<_>>>()?;
                    if entries.len() != n || entries.iter().any(|r| r.len() != n) {
                        return Err(Halt::Blocked(
                            RefusalReason::AxisMismatch,
                            Some(path.dotted()),
                            format!(
                                "`{}` is not a {n} x {n} {matrix_label} for the rows of `{}`",
                                path.dotted(),
                                obs.name
                            ),
                        ));
                    }
                    return Ok(exact(entries, sha.clone()));
                }
                failed("gaussian noise needs `sigma`, `cov`, or `precision`")
            }
            "published_null" => {
                let p = named_arg(args, "p_value")
                    .ok_or_else(|| Halt::Failed("published_null needs `p_value`".to_string()))?;
                let one = UnitScale::one();
                let p_value = Ev::root(ctx, None, &one).real(p, &Env::new())?;
                Ok(Noise::Null { p_value })
            }
            "published_interval" => self.published_interval(obs, args, assuming, scale),
            "published_limit" => {
                let invalid = || {
                    let detail = "a published limit needs one confidence level strictly between zero and one";
                    Halt::Blocked(
                        RefusalReason::DomainViolation,
                        Some(format!("{}.noise", obs.name)),
                        detail.into(),
                    )
                };
                let p = named_arg(args, "confidence")
                    .filter(|_| args.len() == 1)
                    .ok_or_else(invalid)?;
                let confidence = Ev::root(ctx, None, &UnitScale::one()).real(p, &Env::new())?;
                if confidence.lo() <= q_zero() || confidence.hi() >= q_one() {
                    return Err(invalid());
                }
                Ok(Noise::Limit { confidence })
            }
            other => failed(format!("`{other}` is not a supported noise model")),
        }
    }

    // -- predictions ----------------------------------------------------------

    pub(super) fn predictions(
        &mut self,
        ctx: &Ctx<'_>,
        run: &ObsRun,
        model: &Model<'a>,
    ) -> Run<Prediction> {
        let m = run.selected.len();
        match model {
            Model::Observable(o) => {
                let mrun = self.forward(ctx, o, false)?;
                if self.method() == "exclusion_contour" {
                    self.evaluated_model = Some(o);
                    if !matches!(mrun.noise, Noise::Absent) {
                        require_uncertainty(&mrun.unspecified_uncertainty)?;
                        return Err(Halt::Blocked(
                            RefusalReason::UnconsumedBias,
                            Some(format!("{}.noise", o.name)),
                            "the published endpoint supplies no joint test for a noisy model"
                                .into(),
                        ));
                    }
                    self.check_validity(ctx, o, &mrun, None, true)?;
                    self.gate_upstream_validity(ctx, o)?;
                }
                gate_primitive_spd(&mrun)?;
                if mrun.rows.len() != run.rows.len() {
                    return Err(Halt::Blocked(
                        RefusalReason::AxisMismatch,
                        None,
                        format!("`{}` and `{}` have different lengths", o.name, run.name),
                    ));
                }
                let scale = unit_ratio(&mrun.scale, &run.scale)?;
                let preds = run
                    .selected
                    .iter()
                    .map(|&i| mrun.vals[i].scale(&scale))
                    .collect();
                let cov = covariance_block(&mrun.noise, &run.selected, &(&scale * &scale))?
                    .unwrap_or_else(|| CovSandwich::zeros(m));
                // The model's own systematics, in the observation's row units: a shared nuisance response
                // rescales with the units, a bounded response keeps its weight on the rescaled bound.
                let shared = mrun
                    .shared
                    .iter()
                    .map(|(key, col)| (key.clone(), col.iter().map(|w| w * &scale).collect()))
                    .collect();
                let boxes = mrun
                    .boxes
                    .into_iter()
                    .map(|bx| BoxTerm {
                        bound: bx.bound.map(|b| b * &scale),
                        ..bx
                    })
                    .collect();
                Ok(Prediction {
                    unspecified_uncertainty: mrun.unspecified_uncertainty,
                    vals: preds,
                    cov,
                    shared,
                    boxes,
                })
            }
            Model::Plan(plan) => {
                let preds = self.plan_predictions(ctx, run, plan)?;
                Ok(Prediction {
                    unspecified_uncertainty: None,
                    vals: preds,
                    cov: CovSandwich::zeros(m),
                    shared: Vec::new(),
                    boxes: self.theory_boxes(ctx, run, plan)?,
                })
            }
            Model::Bound { .. } => failed(format!(
                "`{}` compares against a model, not a condition",
                self.method()
            )),
        }
    }
    pub(super) fn gate_coordinate_bindings(&self, runs: &[ObsRun], plan: &Plan<'_>) -> Run<()> {
        let at: BTreeMap<_, _> = self
            .cmp
            .judges
            .iter()
            .filter_map(|judge| match &judge.node {
                Judge::At(bindings) => Some(bindings),
                _ => None,
            })
            .flatten()
            .map(|binding| (binding.name.text.as_str(), &binding.value))
            .collect();
        let mut checked = BTreeSet::new();
        let mut fallback = None;
        let mut at_roles = BTreeMap::new();
        let mut at_binders = BTreeSet::new();
        // Another selected observation can establish the physical input of an
        // otherwise unsigned arm, independently of comparison order.
        let mut bound_roles = elab::BoundCoordinateRoles::new();
        for run in runs {
            for &i in &run.selected {
                let row = &run.rows[i];
                let Some(role) = row
                    .role
                    .as_deref()
                    .and_then(|key| self.p.canonical_role(key))
                else {
                    continue;
                };
                for coord in &row.coords {
                    if let Some(key) = coord
                        .role
                        .as_deref()
                        .and_then(|key| self.p.canonical_role(key))
                    {
                        bound_roles
                            .entry((role, &coord.name))
                            .or_default()
                            .insert(key);
                    }
                }
            }
        }
        for run in runs {
            for &i in &run.selected {
                let row = &run.rows[i];
                let Some(producer) = row.role.as_deref().and_then(|role| plan.producer(role))
                else {
                    continue;
                };
                let refuse = |detail| {
                    axis_binding_error(&run.name, row.id.as_deref().unwrap_or("scalar"), detail)
                };
                let arm = producer.arm;
                let role = arm.label.dotted();
                let signature = &self.p.roles[&role].coordinates;
                let coordinates = row.coordinate_binders(arm).map_err(refuse)?;
                let dims = arm
                    .binders
                    .iter()
                    .zip(coordinates)
                    .enumerate()
                    .map(|(index, (binder, coordinate))| {
                        if let Some(coordinate) = coordinate {
                            return Ok(Dim::from_vec(coordinate.dim));
                        }
                        at_binders.insert(binder.text.as_str());
                        if let Some(input) = signature.get(index) {
                            let name = binder.text.as_str();
                            if row.index.is_some() || !at.contains_key(name) {
                                return Err(format!("missing coordinate `{name}` of `{role}`. Supply the named row coordinate or an explicit scalar `at` binding"));
                            }
                            let key = input.role.dotted();
                            if let Some(other) = at_roles.insert(name, key.clone())
                                && key != other
                            {
                                return Err(format!("one `at {name}` binding cannot supply both `{other}` and `{key}`"));
                            }
                        }
                        fallback
                            .get_or_insert_with(|| {
                                elab::coordinate_binding_dimensions(self.prog, &at, plan.theory)
                            })
                            .get(binder.text.as_str())
                            .cloned()
                            .unwrap_or(Ok(Dim::Any))
                    })
                    .collect::<Result<Vec<_>, _>>()
                    .map_err(refuse)?;
                for (coord, actual) in signature.iter().zip(&dims) {
                    let key = coord.role.dotted();
                    if *actual != self.p.roles[&key].dim(&self.p.units) {
                        return Err(refuse(format!(
                            "coordinate `{}` of `{role}` needs the units of `{key}`",
                            coord.name.text
                        )));
                    }
                }
                let coordinate_dims = row.coordinate_dimensions();
                if checked.insert((role.clone(), dims.clone(), coordinate_dims.clone())) {
                    let arms = plan
                        .closure_producers(std::slice::from_ref(&role))
                        .into_iter()
                        .map(|p| {
                            let theory = if matches!(p.owner, Owner::Bridge(_)) {
                                plan.theory
                            } else {
                                None
                            };
                            (p.arm.label.dotted(), (theory, p.arm))
                        })
                        .collect();
                    elab::check_coordinate_arm(
                        self.prog,
                        &role,
                        dims.into_iter(),
                        &coordinate_dims,
                        &arms,
                        &bound_roles,
                    )
                    .map_err(refuse)?;
                }
            }
        }
        // An `at` value can still supply an arm coordinate after the theory fixes its namesake.
        if let Some(theory) = plan.theory
            && let Some(name) = at.keys().copied().find(|&name| {
                !at_binders.contains(name)
                    && theory.defs.contains_key(name)
                    && self
                        .p
                        .theory_chain(theory)
                        .iter()
                        .any(|t| self.p.reads_parameter(t, name, false))
            })
        {
            return Err(Halt::Blocked(
                RefusalReason::IncompatibleConditioning,
                None,
                format!(
                    "`at {name}` binds no parameter: `{}` replaces `{name}` with a definition",
                    theory.name
                ),
            ));
        }
        Ok(())
    }

    /// The bounded systematics a theory's predictions carry, weighted on the rows of `run` they
    /// produce. Half-widths are in `run`'s units like an observation's `shared` stage, and the
    /// weights convert them into each row's unit, which differs per row in a joint factor view.
    pub(super) fn theory_boxes(
        &mut self,
        ctx: &Ctx<'_>,
        run: &ObsRun,
        plan: &Plan<'a>,
    ) -> Run<Vec<BoxTerm>> {
        let mut boxes: Vec<BoxTerm> = Vec::new();
        for &i in &run.selected {
            let row = &run.rows[i];
            let Some(producer) = row.role.as_deref().and_then(|role| plan.producer(role)) else {
                continue;
            };
            for shift in &producer.arm.shared {
                let systematic = &self.p.bounded[&shift.systematic.dotted()];
                let key = self.canonical(&systematic.name);
                let along =
                    Ev::root(ctx, Some(row), &UnitScale::one()).real(&shift.along, &Env::new())?;
                let weight = along.exact().cloned().ok_or_else(|| {
                    Halt::Failed(format!(
                        "the `shared {}` response of the prediction of `{}` must be exact",
                        systematic.name,
                        producer.arm.label.dotted()
                    ))
                })?;
                if run.row_units.is_empty() {
                    let at = match boxes.iter().position(|b| b.key == key) {
                        Some(at) => at,
                        None => {
                            let (bound, inner_fraction, strict) = bounded_half_width(
                                ctx,
                                &run.scale,
                                &systematic.bound,
                                &systematic.name,
                            )?;
                            boxes.push(BoxTerm {
                                key,
                                label: systematic.name.clone(),
                                bound,
                                inner_fraction,
                                strict,
                                weights: vec![q_zero(); run.rows.len()],
                            });
                            boxes.len() - 1
                        }
                    };
                    boxes[at].weights[i] += weight;
                } else {
                    let (row_bound, inner_fraction, strict) = bounded_half_width(
                        ctx,
                        run.row_unit(i),
                        &systematic.bound,
                        &systematic.name,
                    )?;
                    let Some(row_bound) = row_bound else {
                        return Err(Halt::Unresolved(format!(
                            "bounded systematic `{}` has no finite worst-case bound on row {}",
                            systematic.name, i
                        )));
                    };
                    let at = match boxes.iter().position(|b| b.key == key) {
                        Some(at) => {
                            boxes[at].strict |= strict;
                            if inner_fraction < boxes[at].inner_fraction {
                                boxes[at].inner_fraction = inner_fraction;
                            }
                            at
                        }
                        None => {
                            boxes.push(BoxTerm {
                                key,
                                label: systematic.name.clone(),
                                bound: Some(q_one()),
                                inner_fraction,
                                strict,
                                weights: vec![q_zero(); run.rows.len()],
                            });
                            boxes.len() - 1
                        }
                    };
                    boxes[at].weights[i] += weight * row_bound;
                }
            }
        }
        self.inputs.prediction_shifts(run, &boxes);
        Ok(boxes)
    }

    /// Only Gaussian comparisons, consistency graphs and exclusion contours carry a theory's
    /// bounded systematics, and only on the role the prediction produces: a rule or a sibling arm
    /// reading that role would move with it unbounded.
    pub(super) fn gate_theory_shifts(&self, plan: &Plan<'_>) -> Run<()> {
        let shifted: BTreeMap<&str, String> = plan
            .producers()
            .filter_map(|(role, p)| Some((role, p.arm.shared.first()?.systematic.dotted())))
            .collect();
        let Some((role, systematic)) = shifted.iter().next() else {
            return Ok(());
        };
        if !matches!(
            self.method(),
            "gaussian_ldlt" | "bounded_gaussian" | "consistency_graph" | "exclusion_contour"
        ) {
            return Err(Halt::Blocked(
                RefusalReason::UnconsumedBias,
                Some(systematic.clone()),
                format!(
                    "`{}` has no term for the bounded systematic `{systematic}` on the prediction of `{role}`; compare with bounded_gaussian",
                    self.method()
                ),
            ));
        }
        let unpropagated = |reader: String, role: &str| {
            let systematic = &shifted[role];
            Err(Halt::Blocked(
                RefusalReason::UnconsumedBias,
                Some(systematic.clone()),
                format!(
                    "{reader} reads `{role}`, so the bounded systematic `{systematic}` on its prediction does not reach the compared role; declare the propagated systematic on the prediction of the compared role"
                ),
            ))
        };
        for owner in plan.owners() {
            if let Owner::Reduction(rule) = owner
                && let Some(input) = rule
                    .inputs
                    .iter()
                    .find(|input| shifted.contains_key(input.dotted().as_str()))
            {
                return unpropagated(format!("rule `{}`", rule.name), &input.dotted());
            }
        }
        for (role, producer) in plan.producers() {
            let mut read = None;
            plumb_syntax::ast::walk_expression_names(
                &producer.arm.body,
                &mut Vec::new(),
                true,
                None,
                &mut |path, _| {
                    if let Some(other) = path.role_ref()
                        && other != role
                        && shifted.contains_key(other)
                    {
                        read.get_or_insert_with(|| other.to_owned());
                    }
                },
            );
            if let Some(other) = read {
                return unpropagated(format!("the prediction of `{role}`"), &other);
            }
        }
        Ok(())
    }

    pub(super) fn plan_predictions(
        &self,
        ctx: &Ctx<'_>,
        run: &ObsRun,
        plan: &Plan<'a>,
    ) -> Run<Vec<Real>> {
        let mut preds = Vec::with_capacity(run.selected.len());
        for &i in &run.selected {
            let row = &run.rows[i];
            let role = row.role.as_deref().unwrap_or("?");
            let producer = plan.producer(role).ok_or_else(|| {
                Halt::Blocked(
                    RefusalReason::MissingBridge,
                    None,
                    format!("no arm produces role `{role}` for `{}`", run.name),
                )
            })?;
            let (owner, arm) = (producer.owner, producer.arm);
            let mut vals = Vec::new();
            for (b, coord) in
                arm.binders
                    .iter()
                    .zip(row.coordinate_binders(arm).map_err(|detail| {
                        axis_binding_error(&run.name, row.id.as_deref().unwrap_or("scalar"), detail)
                    })?)
            {
                let v = match coord {
                    Some(c) => c.value_si.clone(),
                    None => ctx.globals().get(&b.text).cloned().ok_or_else(|| {
                        Halt::Failed(format!("arm binder `{}` has no value", b.text))
                    })?,
                };
                vals.push((b.text.clone(), V::new(v)));
            }
            let ev = Ev {
                plan: Some(plan),
                ..Ev::root(ctx, Some(row), run.row_unit(i))
            };
            let x = ev
                .call_arm(owner, arm, vals)
                .map_err(|e| {
                    let detail = format!("{} `{}`: {e}", owner.kind(), owner.name());
                    match e {
                        EvalError::AxisMismatch(_) => {
                            Halt::Blocked(RefusalReason::AxisMismatch, None, detail)
                        }
                        EvalError::DefGuard(failure) => Halt::DefGuard(failure),
                        EvalError::Unresolved(_) => Halt::Unresolved(detail),
                        EvalError::WorkLimit(_) => Halt::WorkLimit(detail),
                        EvalError::Unsupported(_) => {
                            Halt::Blocked(RefusalReason::Unsupported, None, detail)
                        }
                        EvalError::Domain(_) => Halt::Blocked(
                            RefusalReason::DomainViolation,
                            Some(run.name.clone()),
                            detail,
                        ),
                        _ => Halt::Failed(detail),
                    }
                })?
                .into_real()?;
            preds.push(
                x.unscale_unit(run.row_unit(i))
                    .ok_or_else(|| Halt::Failed("unit scale is zero".to_string()))?,
            );
        }
        Ok(preds)
    }

    fn fiducials(&self, obs: &ResolvedObservable) -> Run<BTreeMap<String, &'a ResolvedObservable>> {
        let mut out = BTreeMap::new();
        for (on, guard) in Self::conditions(obs) {
            if guard.reads("fiducial")
                && !out.contains_key(on)
                && let Some(peer) = self.fiducial_of(obs, on)?
            {
                out.insert(on.to_owned(), peer);
            }
        }
        Ok(out)
    }

    /// The template is local to both the defining module and the named condition.
    fn fiducial_of(
        &self,
        obs: &ResolvedObservable,
        on: &str,
    ) -> Run<Option<&'a ResolvedObservable>> {
        let obs_sym = symbol_id(self.p, &obs.name);
        let mut seen = BTreeSet::new();
        let peers: Vec<&'a ResolvedObservable> = self
            .p
            .observables
            .values()
            .filter(|o| {
                let sym = symbol_id(self.p, &o.name);
                sym.0 == obs_sym.0
                    && sym != obs_sym
                    && o.stages.iter().any(|s| {
                        matches!(&s.node, Stage::Conditioned { on: other, .. } if other.text == on)
                    })
                    && seen.insert(sym)
            })
            .collect();
        match peers.as_slice() {
            [] => Ok(None),
            [only] => Ok(Some(*only)),
            many => {
                // A shifted model or an echo of the observed data is not an
                // independent template for this particular observation.
                let mut predictions = many.iter().copied().filter(|o| {
                    o.layer == Layer::Prediction
                        && self.gate_model_shape(obs, o).is_ok()
                        && crate::graph::pin_overlap(self.prog, &obs.name, &o.name).is_none()
                });
                match (predictions.next(), predictions.next()) {
                    (Some(peer), None) => Ok(Some(peer)),
                    _ => Err(Halt::Blocked(
                        RefusalReason::IncompatibleConditioning,
                        Some(obs.name.clone()),
                        format!("condition `{on}` has no unique fiducial for `{}`", obs.name),
                    )),
                }
            }
        }
    }

    /// Evaluates every `valid when` premise row by row, the observation's own and those of every
    /// observable it stacks or descends from; `preds` are the model predictions on the selected rows.
    pub(super) fn gate_validity(
        &mut self,
        ctx: &Ctx<'_>,
        run: &ObsRun,
        preds: Option<&[Real]>,
    ) -> Run<()> {
        if let Some(values) = preds
            && self.method() != "consistency_graph"
        {
            self.inputs.prediction(&run.name, values);
        }
        let Some(obs) = self.p.observables.get(&run.name) else {
            return Ok(());
        };
        self.check_validity(ctx, obs, run, preds, false)?;
        self.gate_upstream_validity(ctx, obs)
    }

    pub(super) fn gate_upstream_validity(
        &mut self,
        ctx: &Ctx<'_>,
        obs: &ResolvedObservable,
    ) -> Run<()> {
        for upstream in self.lineage_closure(obs) {
            if Self::validity_premises(upstream).is_empty() {
                continue;
            }
            self.check_input_validity(ctx, upstream)?;
        }
        Ok(())
    }

    fn check_input_validity(&mut self, ctx: &Ctx<'_>, upstream: &'a ResolvedObservable) -> Run<()> {
        let run = self.forward(ctx, upstream, true)?;
        self.check_validity(ctx, upstream, &run, None, true)
    }

    pub(super) fn check_validity(
        &mut self,
        ctx: &Ctx<'_>,
        obs: &'a ResolvedObservable,
        run: &ObsRun,
        preds: Option<&[Real]>,
        stacked: bool,
    ) -> Run<()> {
        let conds = Self::conditions(obs).collect::<Vec<_>>();
        if conds.is_empty() {
            return Ok(());
        }
        let mut fiducials = BTreeMap::new();
        for (on, f) in self.fiducials(obs)? {
            self.gate_model_shape(obs, f)?;
            self.gate_observation_axes(f)?;
            let frun = self.forward(ctx, f, false)?;
            if frun.rows.len() != run.rows.len() {
                return Err(Halt::Blocked(
                    RefusalReason::AxisMismatch,
                    Some(f.name.clone()),
                    format!("`{}` and `{}` have different lengths", f.name, run.name),
                ));
            }
            fiducials.insert(on, frun);
        }
        let validity_value = |r: &ObsRun, i: usize| -> Run<Real> {
            let v = if self.method() == "exclusion_contour" {
                exclusion::observable_range(r, i)?
            } else {
                r.vals[i].clone()
            };
            Ok(v.scale_unit(r.row_unit(i)))
        };
        for (a, &i) in run.selected.iter().enumerate() {
            let ev = Ev::root(ctx, Some(&run.rows[i]), run.row_unit(i));
            for &(on, cond) in &conds {
                let mut env = Env::new();
                if cond.reads("fiducial") {
                    let operand = fiducials.get(on).unwrap_or(run);
                    if operand.vals.is_empty() {
                        return Err(Halt::Blocked(
                            RefusalReason::DomainViolation,
                            Some(operand.name.clone()),
                            "the validity premise reads `fiducial` but the published interval has no central value".into(),
                        ));
                    }
                    env.insert("fiducial".to_string(), V::new(validity_value(operand, i)?));
                }
                if let Some(p) = preds.and_then(|p| p.get(a)) {
                    env.insert(
                        "predicted".to_string(),
                        V::new(p.scale_unit(run.row_unit(i))),
                    );
                }
                let holds = match ev.truth(cond, &env) {
                    Ok(holds) => holds,
                    Err(e @ (EvalError::AxisMismatch(_) | EvalError::DefGuard(_))) => {
                        return Err(Halt::from(e));
                    }
                    // A stacked input has no model prediction of its own to certify the premise against.
                    Err(_) if stacked => None,
                    Err(e) => {
                        return Err(Halt::Blocked(
                            RefusalReason::DomainViolation,
                            Some(run.name.clone()),
                            format!(
                                "cannot evaluate the validity premise of `{}` on row {i}: {e}",
                                run.name
                            ),
                        ));
                    }
                };
                if holds != Some(true) {
                    let how = if holds.is_none() {
                        "cannot be certified"
                    } else {
                        "fails"
                    };
                    return Err(Halt::Blocked(
                        RefusalReason::DomainViolation,
                        Some(run.name.clone()),
                        format!("the validity premise of `{}` {how} on row {i}", run.name),
                    ));
                }
            }
        }
        Ok(())
    }
}

/// Covariance block of a noise model on the selected rows, scaled by `factor` (a squared unit ratio).
pub(super) fn covariance_block(
    noise: &Noise,
    sel: &[usize],
    factor: &Q,
) -> Run<Option<CovSandwich>> {
    let m = sel.len();
    Ok(match noise {
        Noise::Dense(data, _) => {
            let n = data.shape[0];
            if n > crate::linalg::EXACT_LDLT_MAX_N || sel.len() > crate::linalg::EXACT_LDLT_MAX_N {
                return failed(format!(
                    "dense {n} x {n} covariance exceeds the exact rational limit ({}); requires validated comparison path",
                    crate::linalg::EXACT_LDLT_MAX_N
                ));
            }
            crate::linalg::SpdCertificate::certify(data)?;
            let mut c = CovSandwich::zeros(sel.len());
            for (i, &a) in sel.iter().enumerate() {
                for (j, &b) in sel.iter().enumerate() {
                    c.lo[i][j] = Q::from_float(data.data[a * n + b]).expect("finite data") * factor;
                }
            }
            if !data.exact {
                let mut hi = c.lo.clone();
                for (i, row) in c.lo.iter_mut().enumerate() {
                    // A diagonal row-sum envelope dominates every symmetric decimal rounding perturbation.
                    let error: Q = row.iter().map(Q::abs).sum::<Q>() / q_int(1i128 << 52);
                    row[i] -= &error;
                    hi[i][i] += error;
                }
                c.hi = Some(hi);
            }
            Some(c)
        }
        Noise::Absent => None,
        Noise::Sigma(s) => {
            let mut c = CovSandwich::zeros(m);
            for (a, &i) in sel.iter().enumerate() {
                if s.get(i).is_some_and(|sig| !sig.lo().is_positive()) {
                    return Err(Halt::Blocked(
                        RefusalReason::NonPositiveDefiniteCovariance,
                        None,
                        format!("Gaussian sigma on row {i} is not certified positive"),
                    ));
                }
                let sig = s
                    .get(i)
                    .ok_or_else(|| Halt::Failed("Gaussian sigma missing".into()))?
                    .iv();
                if sig.lo != sig.hi {
                    c.hi.get_or_insert_with(|| c.lo.clone());
                }
                c.lo[a][a] = &sig.lo * &sig.lo * factor;
                if let Some(hi) = &mut c.hi {
                    hi[a][a] = &sig.hi * &sig.hi * factor;
                }
            }
            Some(c)
        }
        Noise::Cov(entries, _) => {
            let select = |entries: &Matrix| {
                let cell = |i: usize, j: usize| {
                    entries
                        .get(i)
                        .and_then(|r| r.get(j))
                        .map(|c| c * factor)
                        .ok_or_else(|| {
                            Halt::Blocked(
                                RefusalReason::AxisMismatch,
                                None,
                                "the covariance does not cover the selected rows".to_string(),
                            )
                        })
                };
                sel.iter()
                    .map(|&i| sel.iter().map(|&j| cell(i, j)).collect::<Run<Vec<_>>>())
                    .collect::<Run<Vec<_>>>()
            };
            Some(CovSandwich {
                lo: select(&entries.lo)?,
                hi: entries.hi.as_ref().map(select).transpose()?,
            })
        }
        Noise::Precision(precision, sha) => Some(precision.covariance(sel, factor, sha)?),
        Noise::PublishedInterval(_) => {
            return Err(Halt::Blocked(
                RefusalReason::IncompatibleConditioning,
                None,
                "a published interval has no Gaussian covariance".into(),
            ));
        }
        Noise::Null { .. } | Noise::Limit { .. } => {
            return failed("published tests carry no Gaussian covariance");
        }
    })
}

/// Every primitive noise block must be positive definite on its own: a shared nuisance's rank-one term
/// added afterwards cannot repair an indefinite statistical covariance.
pub(super) fn gate_primitive_spd(run: &ObsRun) -> Run<()> {
    check_primitive_blocks(run, |block| ldlt_factor(block).is_some())
}

pub(super) fn check_primitive_blocks(
    run: &ObsRun,
    mut positive: impl FnMut(&[Vec<Q>]) -> bool,
) -> Run<()> {
    let mut valid = |block: &[Vec<Q>]| block.is_empty() || positive(block);
    let ok = if run.prims.is_empty() {
        match &run.noise {
            // Selection must never hide an indefinite primitive covariance.
            Noise::Cov(entries, _) => valid(&entries.lo),
            Noise::Sigma(sigmas) => sigmas.iter().all(|s| s.lo().is_positive()),
            _ => covariance_block(&run.noise, &run.selected, &q_one())?
                .as_ref()
                .is_none_or(|c| valid(&c.lo)),
        }
    } else {
        run.prims.values().all(|p| valid(&p.cov.lo))
    };
    if !ok {
        return Err(Halt::Blocked(
            RefusalReason::NonPositiveDefiniteCovariance,
            Some(run.name.clone()),
            format!(
                "the statistical covariance of `{}` is not certified positive definite on its own",
                run.name
            ),
        ));
    }
    Ok(())
}

fn record_missing(measures: &mut Measures, missing: BTreeMap<String, BTreeSet<String>>) {
    for (observation, premises) in missing {
        measures.insert(
            format!("conditioning.missing.{observation}"),
            premises.into_iter().collect::<Vec<_>>().join(",").into(),
        );
    }
}
