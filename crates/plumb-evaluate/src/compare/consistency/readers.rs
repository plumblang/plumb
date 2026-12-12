//! Effective parameters of observation rows on the audit and comparison domains.
mod constraints;
mod controls;
mod guards;
mod identity;
mod totality;

use super::super::{Factors, RowCtx, eval::calculus_value, factors::affine_range};
use super::*;
use crate::claims::{
    CalculusLocals, Scalar, Symbols, calculus, derivative::simplify_deep, effective_parameters,
};

type RowKey = (String, String, String);
type Rows = Vec<(RowCtx, UnitScale)>;

#[derive(Default)]
pub(in crate::compare) struct SelectedRows(BTreeMap<RowKey, Rows>);

impl SelectedRows {
    fn selected(run: &ObsRun) -> Rows {
        run.selected
            .iter()
            .map(|&i| (run.rows[i].clone(), run.row_unit(i).clone()))
            .collect()
    }

    pub(in crate::compare) fn record(
        &mut self,
        block: &str,
        theory: &ResolvedTheory,
        runs: &[ObsRun],
    ) {
        for run in runs {
            let key = (theory.name.clone(), block.to_owned(), run.name.clone());
            self.0.entry(key).or_insert_with(|| Self::selected(run));
        }
    }
}

#[derive(Default)]
pub struct Reads {
    pub mentioned: BTreeSet<String>,
    pub confirmed: BTreeSet<String>,
    pub uncertain: BTreeSet<String>,
    pub deferred: bool,
}

#[derive(Clone, Copy)]
pub enum ReaderGoal<'a> {
    // Retry deferred observations with Activity for any still unanswered parameters.
    Probe(&'a BTreeSet<&'a str>),
    Activity(&'a BTreeSet<&'a str>),
    Surplus(&'a BTreeSet<&'a str>),
}

impl<'a> ReaderGoal<'a> {
    pub fn wanted(self) -> &'a BTreeSet<&'a str> {
        match self {
            Self::Probe(wanted) | Self::Activity(wanted) | Self::Surplus(wanted) => wanted,
        }
    }
}

impl Reads {
    // Each comparison here contains one observation, including when a sibling has no plan.
    pub fn for_observation(
        program: &ElaboratedProgram,
        plan: &Plan<'_>,
        compare: &ResolvedCompare,
        memo: &ComparisonMemo<'_>,
        domain: Option<&ReaderDomain>,
        goal: ReaderGoal<'_>,
    ) -> Self {
        let Some(theory) = plan.theory else {
            return Self::default();
        };
        let mut reads = Self::default();
        let roles = plan.producers().map(|(role, _)| role.to_owned()).collect();
        let binders = plan
            .producers()
            .flat_map(|(_, p)| &p.arm.binders)
            .map(|b| b.span)
            .collect();
        reads.mentioned.extend(
            plan.parameters_read_for_selection(roles, binders)
                .into_iter()
                .map(str::to_owned),
        );
        let independent =
            theory.constraints.is_empty() && domain.is_some_and(|d| d.controls.is_empty());
        if reads.mentioned.is_empty()
            || (independent
                && !reads
                    .mentioned
                    .iter()
                    .any(|name| goal.wanted().contains(name.as_str())))
        {
            return reads;
        }
        // Active theory parameters already match the audit domain. Local role
        // coordinates and the restrictions of unlinked checks are per comparison.
        let active = program.resolved.audit_comparisons.contains(&compare.name);
        let mut at = compare
            .judges
            .iter()
            .flat_map(|judge| match &judge.node {
                Judge::At(at) => at.as_slice(),
                _ => &[],
            })
            .filter(|binding| {
                !active
                    || !theory
                        .params
                        .iter()
                        .any(|p| p.name.text == binding.name.text)
            })
            .peekable();
        let local;
        let domain = if let Some(domain) = domain
            && at.peek().is_some()
        {
            local = domain.for_comparison(program, theory, at, goal.wanted());
            local.as_ref()
        } else {
            domain
        };
        let Some(domain) = domain else {
            reads.uncertain.clone_from(&reads.mentioned);
            reads.uncertain.extend(
                domain_parameters_read(&program.resolved, theory)
                    .into_iter()
                    .map(str::to_owned),
            );
            return reads;
        };
        let [observed] = compare.observed.as_slice() else {
            reads.uncertain.clone_from(&reads.mentioned);
            return reads;
        };
        let name = observed.dotted();
        let key = (theory.name.clone(), compare.name.clone(), name.clone());
        let selected = memo.reader_rows.borrow();
        let recovered;
        let rows = if let Some(rows) = selected.0.get(&key) {
            Some(rows)
        } else {
            // Frozen scopes outside the audit and incomplete blocks have no recorded execution.
            let factors = Factors::new();
            let mut kernel = Kernel::for_plan(program, compare, memo.certificates, &factors);
            let run = kernel
                .context_over(Some(plan), true)
                .and_then(|ctx| kernel.forward(&ctx, &program.resolved.observables[&name], true));
            recovered = run.ok().map(|run| SelectedRows::selected(&run));
            recovered.as_ref()
        };
        let selectors = program.resolved.observables[&name]
            .stages
            .iter()
            .filter_map(|s| s.node.model_coordinate().map(|(_, _, p)| p.dotted()))
            .collect::<BTreeSet<_>>();
        let selector_inputs = (!selectors.is_empty()).then(|| {
            plan.parameters_read_for_selection(selectors, BTreeSet::new())
                .into_iter()
                .map(str::to_owned)
                .collect()
        });
        let classify = |slice: &Slice, reads: &mut Self| {
            let Some(rows) = rows else {
                reads.uncertain = slice.parameters(&slice.axes(&reads.mentioned));
                reads.uncertain.extend(reads.mentioned.clone());
                return;
            };
            let uncertain = selector_inputs
                .as_ref()
                .map(|names| slice.axes(names))
                .unwrap_or_default();
            slice.classify(program, plan, rows, reads, uncertain, goal);
        };
        if let Some(slice) = &domain.free {
            classify(slice, &mut reads);
        }
        for (name, slice) in &domain.probes {
            if !goal.wanted().contains(name.as_str())
                || (independent && !reads.mentioned.contains(name))
            {
                continue;
            }
            let mut probe = Self {
                mentioned: reads.mentioned.clone(),
                ..Self::default()
            };
            classify(slice, &mut probe);
            reads.deferred |= probe.deferred;
            reads.uncertain.remove(name);
            if probe.confirmed.contains(name) {
                reads.confirmed.insert(name.clone());
            } else if probe.uncertain.contains(name) {
                reads.uncertain.insert(name.clone());
            }
        }
        reads
    }
}

// Coordinate = offset + slope * axis. Exact affine ties share one independent axis.
struct Coordinate {
    axis: usize,
    offset: Q,
    slope: Q,
}

impl Coordinate {
    fn range(&self, domain: &[Interval]) -> Interval {
        affine_range(&domain[self.axis], &self.offset, &self.slope)
    }

    fn inverse(&self, range: &Interval) -> Interval {
        affine_range(
            range,
            &(-&self.offset / &self.slope),
            &(q_one() / &self.slope),
        )
    }
}

pub struct ReaderDomain<'a> {
    controls: controls::Controls,
    fixed: &'a BTreeMap<String, Expr>,
    free: Option<Slice>,
    probes: BTreeMap<String, Slice>,
}

impl<'a> ReaderDomain<'a> {
    pub fn new(
        program: &ElaboratedProgram,
        theory: &ResolvedTheory,
        fixed: &'a BTreeMap<String, Expr>,
        wanted: &BTreeSet<&str>,
    ) -> Option<Self> {
        Self::build(
            program,
            theory,
            fixed,
            wanted,
            &BTreeMap::new(),
            Default::default(),
        )
    }

    pub fn for_audit(
        program: &ElaboratedProgram,
        theory: &ResolvedTheory,
        fixed: &'a BTreeMap<String, Expr>,
        wanted: &BTreeSet<&str>,
    ) -> Option<Self> {
        Self::build(
            program,
            theory,
            fixed,
            wanted,
            &BTreeMap::new(),
            controls::Controls::required(program, theory),
        )
    }

    fn for_comparison<'b>(
        &self,
        program: &ElaboratedProgram,
        theory: &ResolvedTheory,
        at: impl Iterator<Item = &'b plumb_syntax::ast::Binding>,
        wanted: &BTreeSet<&str>,
    ) -> Option<Self> {
        let ctx = Ctx::new(program);
        let unit = UnitScale::one();
        let ev = Ev::root(&ctx, None, &unit);
        let value = |e| ev.real(e, &Env::new()).ok();
        let mut bindings = BTreeMap::new();
        for binding in at {
            let name = binding.name.text.as_str();
            if let Some(fixed) = self.fixed.get(name) {
                let point = value(fixed)?;
                let (lo, hi) = match &binding.value {
                    BindingValue::Exact(v) => (v, v),
                    BindingValue::Interval { lo, hi } => (lo, hi),
                };
                if point.sub(&value(lo)?).hi().is_negative()
                    || point.sub(&value(hi)?).lo().is_positive()
                {
                    // No assignment can satisfy both restrictions.
                    return Some(Self {
                        fixed: self.fixed,
                        controls: self.controls.clone(),
                        free: None,
                        probes: BTreeMap::new(),
                    });
                }
            }
            let bound = match &binding.value {
                BindingValue::Interval { lo, .. }
                    if wanted.contains(name) && matches_domain(program, &binding.value, lo, lo) =>
                {
                    BindingValue::Exact(lo.clone())
                }
                other => other.clone(),
            };
            if bindings.insert(name, bound).is_some() {
                return None;
            }
        }
        Self::build(
            program,
            theory,
            self.fixed,
            wanted,
            &bindings,
            self.controls.clone(),
        )
    }

    fn build(
        program: &ElaboratedProgram,
        theory: &ResolvedTheory,
        fixed: &'a BTreeMap<String, Expr>,
        wanted: &BTreeSet<&str>,
        bindings: &BTreeMap<&str, BindingValue>,
        controls: controls::Controls,
    ) -> Option<Self> {
        // A fixed-point test still uses a parameter when changing just that input
        // would change the prediction. Keep every other restriction in force.
        let mut probes = BTreeMap::new();
        for &name in wanted {
            if !fixed.contains_key(name)
                && !matches!(bindings.get(name), Some(BindingValue::Exact(_)))
            {
                continue;
            }
            probes.insert(
                name.to_owned(),
                Slice::new(
                    program,
                    theory,
                    fixed,
                    bindings,
                    wanted,
                    Some(name),
                    &controls,
                )?,
            );
        }
        let free = if probes.len() < wanted.len() {
            Some(Slice::new(
                program, theory, fixed, bindings, wanted, None, &controls,
            )?)
        } else {
            None
        };
        Some(Self {
            fixed,
            controls,
            free,
            probes,
        })
    }
}

struct Slice {
    controls: BTreeSet<String>,
    params: Parameters,
    conditioned: bool,
    coordinates: Vec<Coordinate>,
    product: Option<constraints::Product>,
    outer: Vec<Interval>,
    inner: Vec<Interval>,
    excluded: BTreeSet<(usize, Q)>,
    unresolved: BTreeSet<String>,
}

struct SymbolicInputs {
    ranges: BTreeMap<String, Interval>,
    bindings: Symbols,
}

impl Slice {
    fn new(
        program: &ElaboratedProgram,
        theory: &ResolvedTheory,
        fixed: &BTreeMap<String, Expr>,
        at: &BTreeMap<&str, BindingValue>,
        wanted: &BTreeSet<&str>,
        probe: Option<&str>,
        controls: &controls::Controls,
    ) -> Option<Self> {
        let ctx = Ctx::new(program);
        let unit = UnitScale::one();
        let ev = Ev::root(&ctx, None, &unit);
        let mut conditioned = false;
        let bindings = theory.params.iter().filter_map(|p| {
            let name = p.name.text.as_str();
            if Some(name) != probe
                && let Some(value) = fixed.get(name)
            {
                conditioned = true;
                return Some((name, BindingValue::Exact(value.clone())));
            }
            if let Some(bound) = at.get(name)
                && (Some(name) != probe || matches!(bound, BindingValue::Interval { .. }))
            {
                conditioned = true;
                return Some((name, bound.clone()));
            }
            let (lo, hi) = p.bounds.clone()?;
            Some((name, BindingValue::Interval { lo, hi }))
        });
        let bindings = bindings
            .map(|(name, bound)| Some((name, controls.intersect(&ev, name, bound)?)))
            .collect::<Option<Vec<_>>>()?;
        let local = at
            .iter()
            .filter(|(name, _)| !theory.params.iter().any(|p| p.name.text == **name))
            .map(|(&name, value)| (name, value.clone()));
        let params =
            Parameters::read_bindings(&ev, Some(theory), bindings.into_iter().chain(local)).ok()?;
        let outer = params.outer.clone();
        let mut domain = Self {
            conditioned,
            product: None,
            coordinates: (0..params.names.len())
                .map(|axis| Coordinate {
                    axis,
                    offset: q_zero(),
                    slope: q_one(),
                })
                .collect(),
            params,
            outer,
            inner: Vec::new(),
            controls: controls.owners.clone(),
            unresolved: controls.unprojected.clone(),
            excluded: BTreeSet::new(),
        };
        let ev = Ev {
            theory: Some(theory),
            ..ev
        };
        domain.apply_constraints(ev, theory, wanted)?;
        let inner = domain.inner_bounds()?;
        for (c, name) in domain.coordinates.iter().zip(&domain.params.names) {
            if inner[c.axis].is_point() && !domain.outer[c.axis].is_point() {
                domain.unresolved.insert(name.clone());
            }
        }
        domain.inner = inner;
        Some(domain)
    }

    fn inner_bounds(&self) -> Option<Vec<Interval>> {
        let mut inner = self.outer.clone();
        for (c, allowed) in self.coordinates.iter().zip(&self.params.inner) {
            inner[c.axis] = inner[c.axis].intersection(&c.inverse(allowed))?;
        }
        Some(inner)
    }

    fn symbolic_inputs(
        &self,
        program: &ElaboratedProgram,
        theory: &ResolvedTheory,
        range: &[Interval],
    ) -> SymbolicInputs {
        let mut bindings = Symbols::new();
        if !self.conditioned {
            return SymbolicInputs {
                ranges: theory_parameter_ranges(program, theory),
                bindings,
            };
        }
        let symbol = |name: &str| format!("@param:{}.{name}", theory.name);
        let quantity = |q: &Q, pi_pow| {
            Scalar::quantity(
                q.clone(),
                UnitScale {
                    exact: q_one(),
                    pi_pow,
                },
            )
        };
        let ranges = self
            .params
            .values(range)
            .map(|(name, value)| {
                if let Some((q, power)) = value.parts() {
                    bindings.insert(symbol(&name), quantity(q, power));
                }
                (name, value.iv())
            })
            .collect();
        // The calculus terms use coherent units. The affine axes use the rational
        // coefficients of each coordinate's power of pi.
        for (i, c) in self.coordinates.iter().enumerate() {
            if i == c.axis || range[i].is_point() {
                continue;
            }
            let power = self.params.pi_pow[i];
            let axis = Scalar::Variable(symbol(&self.params.names[c.axis]));
            let slope = quantity(&c.slope, power - self.params.pi_pow[c.axis]);
            let scaled = Scalar::binary(BinOp::Mul, slope, axis);
            let value = Scalar::binary(BinOp::Add, quantity(&c.offset, power), scaled);
            bindings.insert(symbol(&self.params.names[i]), value);
        }
        SymbolicInputs { ranges, bindings }
    }

    fn polynomials(&self, ctx: &Ctx<'_>) -> Env<'static, MPoly> {
        ctx.fresh.set(self.coordinates.len() as u64);
        let mut globals = Env::new();
        for (name, value) in &self.params.fixed {
            if let Some(value) = MPoly::lift(value) {
                globals.insert(name.clone(), value);
            }
        }
        for (i, c) in self.coordinates.iter().enumerate() {
            let range = c.range(&self.outer);
            let terms = if let Some(p) = self.product.as_ref().filter(|p| p.output == c.axis) {
                let [a, b] = p.inputs;
                vec![
                    (Vec::new(), &c.offset + &c.slope * &p.offset),
                    (vec![(a as u64, 1), (b as u64, 1)], &c.slope * &p.scale),
                ]
            } else if range.is_point() {
                vec![(Vec::new(), range.lo)]
            } else {
                vec![
                    (Vec::new(), c.offset.clone()),
                    (vec![(c.axis as u64, 1)], c.slope.clone()),
                ]
            };
            let terms = terms.into_iter().filter(|(_, c)| !c.is_zero()).collect();
            globals.insert(
                self.params.names[i].clone(),
                MPoly(terms, self.params.pi_pow[i]),
            );
        }
        globals
    }

    fn values(&self, axes: &[Interval]) -> Vec<Interval> {
        let derived = self.product.as_ref().map(|p| (p.output, p.range(axes)));
        self.coordinates
            .iter()
            .map(|c| match &derived {
                Some((axis, range)) if c.axis == *axis => affine_range(range, &c.offset, &c.slope),
                _ => c.range(axes),
            })
            .collect()
    }

    fn parameters(&self, axes: &BTreeSet<usize>) -> BTreeSet<String> {
        self.coordinates
            .iter()
            .zip(&self.params.names)
            .filter(|(c, _)| axes.contains(&c.axis))
            .map(|(_, n)| n.clone())
            .collect()
    }

    fn axes<N: Ord + std::borrow::Borrow<str>>(&self, names: &BTreeSet<N>) -> BTreeSet<usize> {
        let mut axes: BTreeSet<_> = self
            .coordinates
            .iter()
            .zip(&self.params.names)
            .filter(|(c, name)| names.contains(name.as_str()) && !self.outer[c.axis].is_point())
            .map(|(c, _)| c.axis)
            .collect();
        if let Some(p) = &self.product
            && axes.remove(&p.output)
        {
            axes.extend(p.inputs);
        }
        axes
    }

    fn classify(
        &self,
        program: &ElaboratedProgram,
        plan: &Plan<'_>,
        rows: &Rows,
        reads: &mut Reads,
        mut uncertain: BTreeSet<usize>,
        goal: ReaderGoal<'_>,
    ) {
        let theory = plan.theory.expect("reader plans have a theory");
        let mut possible = self.axes(&reads.mentioned);
        if self.unresolved.is_empty() {
            let wanted = self.axes(goal.wanted());
            possible.retain(|i| wanted.contains(i));
        }
        for name in &reads.mentioned {
            if !self.params.names.contains(name) && !self.params.fixed.contains_key(name) {
                reads.uncertain.insert(name.clone());
            }
        }
        if possible.is_empty() {
            return;
        }
        let ctx = Ctx::new(program);
        let defer_numerics = matches!(goal, ReaderGoal::Probe(_)) && self.unresolved.is_empty();
        let globals = self.polynomials(&ctx);
        let activity = !matches!(goal, ReaderGoal::Surplus(_));
        let mut live = BTreeSet::new();
        let range = OnceCell::new();
        let inputs = std::cell::LazyCell::new(|| {
            self.symbolic_inputs(program, theory, &self.values(&self.outer))
        });
        let mut selected = BTreeMap::new();
        let mut dependencies = BTreeMap::new();
        let mut identities = BTreeMap::new();
        for (row, scale) in rows {
            let needed =
                |axis: &usize| !(live.contains(axis) || activity && uncertain.contains(axis));
            if !possible.iter().any(needed) {
                break;
            }
            if ctx.steps.get() >= ctx.step_limit {
                if defer_numerics {
                    reads.deferred = true;
                } else {
                    uncertain.extend(&possible);
                }
                break;
            }
            let Some(producer) = row.role.as_deref().and_then(|role| plan.producer(role)) else {
                uncertain.extend(&possible);
                break;
            };
            let root = Ev {
                plan: Some(plan),
                ..Ev::root(&ctx, Some(row), scale)
            };
            let ev = Ev {
                theory: root.arm_theory(producer.owner),
                owner: Some(producer.owner),
                ..root
            };
            let mut prediction = Row {
                ev,
                theory,
                arm: producer.arm,
                row,
                defer_numerics: false,
            };
            let (body, branch) = self.active_branch(&prediction, &globals, &producer.arm.body);
            // A nonconstant exact polynomial varies on every independent box with interior.
            if let Some(poly) = prediction.evaluate(&globals, body) {
                live.extend(
                    poly.0
                        .keys()
                        .flatten()
                        .map(|(i, _)| *i as usize)
                        .filter(|i| possible.contains(i)),
                );
                continue;
            }
            let fallback: BTreeSet<_> = producer
                .arm
                .binders
                .iter()
                .filter(|b| row.binder_coordinate(producer.arm, &b.text).is_none())
                .map(|b| b.span)
                .collect();
            let mentioned = selected
                .entry((row.role.as_deref(), fallback.clone()))
                .or_insert_with(|| {
                    self.axes(&plan.parameters_read_for_selection(
                        row.role.iter().cloned().collect(),
                        fallback.clone(),
                    ))
                });
            let mut candidates = mentioned.clone();
            candidates.retain(|i| possible.contains(i) && needed(i));
            if candidates.is_empty() {
                continue;
            }
            prediction.defer_numerics = defer_numerics;
            let mut axes = |expr: &Expr| {
                dependencies
                    .entry((row.role.as_deref(), expr.span, fallback.clone()))
                    .or_insert_with(|| {
                        prediction
                            .simplified_parameters(
                                plan,
                                expr,
                                &fallback,
                                || &inputs,
                                self.conditioned.then_some(&globals),
                            )
                            .map(|names| self.axes(&names))
                            .unwrap_or_else(|| mentioned.clone())
                    })
                    .clone()
            };
            let certified = std::cell::LazyCell::new(|| {
                let prove = || {
                    prediction
                        .bridge_dependencies(plan, body, &fallback, &inputs, Some(self))
                        .map(|names| self.axes(&names))
                };
                // A proof using observed coordinates applies only to that row.
                if fallback.len() != producer.arm.binders.len() {
                    return prove();
                }
                identities
                    .entry((row.role.as_deref(), body.span, fallback.clone()))
                    .or_insert_with(prove)
                    .clone()
            });
            let support = axes(body);
            let expanded = || prediction.bridge_dependencies(plan, body, &fallback, &inputs, None);
            // Algebraic cancellation proves equality only where the original row is defined.
            if candidates.is_disjoint(&support) && certified.is_some() {
                continue;
            }
            let range = range.get_or_init(|| self.bindings(&self.values(&self.outer)));
            let before = ctx.uncertain_interpolations.get();
            let enclosure = prediction.enclose_body(range, body);
            let deterministic = enclosure.is_some() && ctx.uncertain_interpolations.get() == before;
            match &enclosure {
                Some(iv) if iv.is_point() => continue,
                None if defer_numerics
                    && (!candidates.is_subset(&support)
                        || !prediction.wide_operand(
                            body,
                            range,
                            |term| axes(term).is_disjoint(&candidates),
                            || certified.is_none() && expanded().is_none(),
                        )) =>
                {
                    reads.deferred = true;
                    continue;
                }
                _ => {}
            }
            if deterministic {
                candidates.retain(|i| support.contains(i));
            } else if enclosure.is_none()
                && let Some(proved) = certified.as_ref()
            {
                candidates.retain(|i| support.contains(i) && proved.contains(i));
            }
            if candidates.is_empty() {
                continue;
            }
            let mut cuts = Vec::new();
            if let Some(branch) = branch
                && let Some(poly) = self.coalesce(&prediction, &globals, branch, &mut cuts)
                && deterministic
            {
                candidates.retain(|i| {
                    poly.0
                        .keys()
                        .flatten()
                        .any(|(axis, _)| *axis as usize == *i)
                });
            }
            if !activity {
                candidates.retain(|&i| {
                    if self.varies(&prediction, i, &cuts) {
                        live.insert(i);
                        return false;
                    }
                    true
                });
                if deterministic
                    && !candidates.is_empty()
                    && let Some(axis) = self.quadratic_witness(&prediction, &globals, body)
                    && candidates.remove(&axis)
                {
                    live.insert(axis);
                }
            }
            if deterministic
                && !candidates.is_empty()
                && let Some(support) = prediction.addend_axes(body, range, axes)
            {
                candidates.retain(|i| support.contains(i));
            }
            if deterministic
                && !candidates.is_empty()
                && let Some(names) = expanded()
            {
                let support = self.axes(&names);
                candidates.retain(|i| support.contains(i));
            }
            uncertain.extend(candidates);
        }
        reads.confirmed = self.parameters(&live);
        reads.uncertain.extend(self.parameters(&uncertain));
        if !self.unresolved.is_disjoint(&reads.confirmed)
            || !self.unresolved.is_disjoint(&reads.uncertain)
        {
            reads.uncertain.extend(self.unresolved.clone());
            reads.uncertain.append(&mut reads.confirmed);
        }
        reads
            .uncertain
            .retain(|name| !reads.confirmed.contains(name));
    }

    fn bindings(&self, values: &[Interval]) -> Env<'static, V> {
        self.params
            .values(values)
            .map(|(n, v)| (n, V::new(v)))
            .collect()
    }
}

struct Row<'a> {
    ev: Ev<'a>,
    theory: &'a ResolvedTheory,
    arm: &'a Arm,
    row: &'a RowCtx,
    defer_numerics: bool,
}

impl Row<'_> {
    fn enclosure(&self, globals: &Env<V>) -> Option<Interval> {
        self.enclose_body(globals, &self.arm.body)
    }

    fn enclose_body(&self, globals: &Env<V>, body: &Expr) -> Option<Interval> {
        self.evaluate(globals, body)?
            .into_real()
            .ok()
            .map(|v| v.iv())
    }

    // Width only rules out a singleton proof. A deferred operand might still
    // cancel one of the requested axes even if the whole row stays wide.
    fn wide_operand(
        &self,
        body: &Expr,
        globals: &Env<V>,
        mut independent: impl FnMut(&Expr) -> bool,
        unreduced_quotient: impl FnOnce() -> bool,
    ) -> bool {
        let ExprKind::Binary { op, lhs, rhs } = &body.kind else {
            return false;
        };
        let wide = |expr| {
            matches!(self.evaluate(globals, expr).and_then(|v| v.into_real().ok()),
            Some(Real::Approx(iv)) if !iv.is_point())
        };
        match op {
            BinOp::Add | BinOp::Sub => {
                wide(lhs) && independent(rhs) || wide(rhs) && independent(lhs)
            }
            // A wide numerator gives a non-point quotient or a failed enclosure.
            // Without further cancellation both leave the same possible readers.
            BinOp::Div => wide(lhs) && (independent(rhs) || unreduced_quotient()),
            _ => false,
        }
    }

    fn addend_axes(
        &self,
        body: &Expr,
        globals: &Env<V>,
        mut axes: impl FnMut(&Expr) -> BTreeSet<usize>,
    ) -> Option<BTreeSet<usize>> {
        fn split(expr: &Expr) -> Option<[&Expr; 2]> {
            let ExprKind::Binary {
                op: BinOp::Add | BinOp::Sub,
                lhs,
                rhs,
            } = &expr.kind
            else {
                return None;
            };
            Some([lhs, rhs])
        }
        let mut pending = Vec::from(split(body)?);
        let mut support = BTreeSet::new();
        while let Some(expr) = pending.pop() {
            if let Some(terms) = split(expr) {
                pending.extend(terms);
            } else {
                let possible = axes(expr);
                if !possible.is_empty()
                    && !self
                        .evaluate(globals, expr)?
                        .into_real()
                        .ok()?
                        .iv()
                        .is_point()
                {
                    support.extend(possible);
                }
            }
        }
        Some(support)
    }

    fn simplified_parameters<'a>(
        &self,
        plan: &Plan<'_>,
        body: &Expr,
        fallback: &BTreeSet<plumb_syntax::span::Span>,
        inputs: impl FnOnce() -> &'a SymbolicInputs,
        globals: Option<&Env<MPoly>>,
    ) -> Option<BTreeSet<String>> {
        match self.ev.owner? {
            Owner::Bridge(_) => {
                let program = self.ev.cx.program;
                let inputs = inputs();
                effective_parameters(
                    &program.resolved,
                    &self.theory.name,
                    body,
                    self.locals(fallback),
                    &inputs.ranges,
                    &inputs.bindings,
                )
            }
            Owner::Reduction(_) => {
                let roles = self.rule_inputs(plan, body, globals)?;
                let binders = roles
                    .iter()
                    .filter_map(|role| plan.producer(role))
                    .flat_map(|p| &p.arm.binders)
                    .map(|b| b.span)
                    .collect();
                Some(
                    plan.parameters_read_for_selection(roles, binders)
                        .into_iter()
                        .map(str::to_owned)
                        .collect(),
                )
            }
        }
    }

    fn locals<'a>(
        &'a self,
        fallback: &'a BTreeSet<plumb_syntax::span::Span>,
    ) -> impl Iterator<Item = String> + 'a {
        self.arm
            .binders
            .iter()
            .filter(|b| {
                !fallback.contains(&b.span)
                    || !self.theory.params.iter().any(|p| p.name.text == b.text)
            })
            .map(|b| b.text.clone())
    }

    // Treat any opaque input as a distinct indeterminate. Only use this composition to
    // eliminate inputs, since the surviving symbols need not vary independently.
    fn rule_inputs(
        &self,
        plan: &Plan<'_>,
        body: &Expr,
        globals: Option<&Env<MPoly>>,
    ) -> Option<BTreeSet<String>> {
        let producers = plan.closure_producers(std::slice::from_ref(self.row.role.as_ref()?));
        let (_, upstream) = producers.split_last()?;
        let mut inputs = BTreeMap::new();
        for (i, producer) in upstream.iter().enumerate() {
            let arm = producer.arm;
            let value = match producer.owner {
                Owner::Bridge(_)
                    if arm.binders.is_empty()
                        && let Some(globals) = globals =>
                {
                    // This cache spans rows. Only fold a bridge proven constant without row data.
                    let ev = Ev {
                        theory: Some(self.theory),
                        owner: Some(producer.owner),
                        row: None,
                        ..self.ev
                    };
                    GraphEval::new(ev, Some(self.theory), globals)
                        .eval(&arm.body, &Env::new())
                        .ok()
                        .filter(|value| value.constant().is_some())
                }
                Owner::Bridge(_) => None,
                Owner::Reduction(_) => self.rule_polynomial(arm, &arm.body, &inputs),
            };
            let name = format!("{}.{}", plumb_syntax::ast::ROLE_REF, arm.label.dotted());
            inputs.insert(name, value.unwrap_or_else(|| MPoly::var(i as u64)));
        }
        let output = self.rule_polynomial(self.arm, body, &inputs)?;
        output
            .0
            .keys()
            .flatten()
            .map(|(index, _)| Some(upstream.get(*index as usize)?.arm.label.dotted()))
            .collect()
    }

    fn rule_polynomial(
        &self,
        arm: &Arm,
        body: &Expr,
        inputs: &BTreeMap<String, MPoly>,
    ) -> Option<MPoly> {
        let mut locals = CalculusLocals::default();
        for name in inputs.keys().chain(arm.binders.iter().map(|b| &b.text)) {
            locals.names.insert(name.clone(), name.clone());
        }
        let term = calculus(
            &self.ev.cx.program.resolved,
            None,
            None,
            crate::claims::derivative::CalculusTheories {
                selected: Some(self.theory),
                ..Default::default()
            },
            body,
            locals,
            BTreeMap::new(),
        )
        .ok()?;
        calculus_value(
            &simplify_deep(&term, true)?,
            &|name| Ok(inputs.get(name).cloned()),
            &self.ev,
        )
        .ok()
    }

    fn evaluate<T: Field>(&self, globals: &Env<T>, body: &Expr) -> Option<T> {
        let mut locals = Env::new();
        for (binder, coord) in self
            .arm
            .binders
            .iter()
            .zip(self.row.coordinate_binders(self.arm).ok()?)
        {
            let value = match coord {
                Some(coord) => T::lift(&coord.value_si)?,
                None => globals.get(&binder.text)?.clone(),
            };
            locals.insert(binder.text.clone(), value);
        }
        let mut graph = GraphEval::new(self.ev, Some(self.theory), globals);
        graph.defer_numerics = self.defer_numerics;
        graph.eval(body, &locals).ok()
    }
}

// A single-coordinate polynomial a * ((x - center)^2 - squared).
struct Quadratic {
    axis: usize,
    center: Q,
    squared: Q,
    leading: Q,
}

fn quadratic(diff: &MPoly) -> Option<Quadratic> {
    let axis = diff.0.keys().flatten().next()?.0;
    let (mut a, mut b, mut c) = (None, q_zero(), q_zero());
    for (m, coefficient) in &diff.0 {
        match m.as_slice() {
            [(i, 2)] if *i == axis => a = Some(coefficient.clone()),
            [(i, 1)] if *i == axis => b = coefficient.clone(),
            [] => c = coefficient.clone(),
            _ => return None,
        }
    }
    let a = a?;
    let axis = axis as usize;
    let center = -b / (q_int(2) * &a);
    let squared = &center * &center - c / &a;
    Some(Quadratic {
        axis,
        center,
        squared,
        leading: a,
    })
}

fn affine(poly: &MPoly) -> Option<(Q, Vec<(usize, Q)>)> {
    let mut terms = Vec::new();
    let mut constant = q_zero();
    for (monomial, coefficient) in &poly.0 {
        match monomial.as_slice() {
            [] => constant = coefficient.clone(),
            [(i, 1)] => terms.push((*i as usize, coefficient.clone())),
            _ => return None,
        }
    }
    Some((constant, terms))
}

fn reverse(op: CmpOp) -> CmpOp {
    use CmpOp::*;
    match op {
        Ge => Le,
        Gt => Lt,
        Le => Ge,
        Lt => Gt,
        Eq | Ne => op,
    }
}
