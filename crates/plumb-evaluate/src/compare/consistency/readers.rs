//! Effective parameters of selected observation rows, over the declared theory domain.
use super::super::{Factors, RowCtx, eval::calculus_value, factors::affine_range};
use super::*;
use crate::claims::{CalculusLocals, calculus, derivative::simplify_deep, effective_parameters};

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
}

impl Reads {
    // Each comparison here contains one observation, including when a sibling has no plan.
    pub fn for_observation(
        program: &ElaboratedProgram,
        plan: &Plan<'_>,
        compare: &ResolvedCompare,
        memo: &ComparisonMemo<'_>,
        domain: Option<&ReaderDomain>,
        wanted: &BTreeSet<&str>,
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
        if reads.mentioned.is_empty()
            || (theory.constraints.is_empty()
                && !reads
                    .mentioned
                    .iter()
                    .any(|name| wanted.contains(name.as_str())))
        {
            return reads;
        }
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
            rows
        } else {
            // Frozen scopes outside the audit and incomplete blocks have no recorded execution.
            let factors = Factors::new();
            let mut kernel = Kernel::for_plan(program, compare, memo.certificates, &factors);
            let run = kernel
                .context_over(Some(plan), true)
                .and_then(|ctx| kernel.forward(&ctx, &program.resolved.observables[&name], true));
            let Ok(run) = run else {
                reads
                    .uncertain
                    .extend(domain.parameters(&domain.axes(&reads.mentioned)));
                reads.uncertain.extend(reads.mentioned.clone());
                return reads;
            };
            recovered = SelectedRows::selected(&run);
            &recovered
        };
        let selectors = program.resolved.observables[&name]
            .stages
            .iter()
            .filter_map(|s| s.node.model_coordinate().map(|(_, _, p)| p.dotted()))
            .collect::<BTreeSet<_>>();
        let mut uncertain = BTreeSet::new();
        if !selectors.is_empty() {
            let names = plan.parameters_read_for_selection(selectors, BTreeSet::new());
            uncertain.extend(domain.axes(&names.into_iter().map(str::to_owned).collect()));
        }
        domain.classify(program, plan, theory, rows, &mut reads, uncertain);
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

enum Guard {
    Decided(bool),
    Boundary(usize, Q),
}

pub struct ReaderDomain {
    params: Parameters,
    coordinates: Vec<Coordinate>,
    outer: Vec<Interval>,
    inner: Vec<Interval>,
    unresolved: BTreeSet<String>,
}

impl ReaderDomain {
    pub fn new(program: &ElaboratedProgram, theory: &ResolvedTheory) -> Option<Self> {
        let ctx = Ctx::new(program);
        let unit = UnitScale::one();
        let ev = Ev::root(&ctx, None, &unit);
        let bindings = theory.params.iter().filter_map(|p| {
            let (lo, hi) = p.bounds.clone()?;
            Some((p.name.text.as_str(), BindingValue::Interval { lo, hi }))
        });
        let params = Parameters::read_bindings(&ev, Some(theory), bindings).ok()?;
        let outer = params.outer.clone();
        let mut domain = Self {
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
            unresolved: BTreeSet::new(),
        };
        let ev = Ev {
            theory: Some(theory),
            ..ev
        };
        let mut pending = theory
            .constraints
            .iter()
            .rev()
            .map(|c| &c.predicate)
            .collect::<Vec<_>>();
        while let Some(predicate) = pending.pop() {
            if let ExprKind::Binary {
                op: BinOp::And,
                lhs,
                rhs,
            } = &predicate.kind
            {
                pending.extend([rhs.as_ref(), lhs.as_ref()]);
            } else if domain.restrict(ev, predicate).is_none() && domain.unresolved.is_empty() {
                domain.unresolved.extend(
                    domain_parameters_read(&program.resolved, theory)
                        .into_iter()
                        .map(str::to_owned),
                );
            }
        }
        let mut inner = domain.outer.clone();
        for (c, allowed) in domain.coordinates.iter().zip(&domain.params.inner) {
            inner[c.axis] = inner[c.axis].intersection(&c.inverse(allowed))?;
        }
        for (c, name) in domain.coordinates.iter().zip(&domain.params.names) {
            if inner[c.axis].is_point() && !domain.outer[c.axis].is_point() {
                domain.unresolved.insert(name.clone());
            }
        }
        domain.inner = inner;
        Some(domain)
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
            let terms = if range.is_point() {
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

    fn restrict(&mut self, ev: Ev<'_>, predicate: &Expr) -> Option<()> {
        let ExprKind::Chain { first, links } = &predicate.kind else {
            return None;
        };
        let mut left = first.as_ref();
        for (op, right) in links {
            let globals = self.polynomials(ev.cx);
            let graph = GraphEval::new(ev, ev.theory, &globals);
            let diff = graph
                .eval(left, &Env::new())
                .ok()?
                .sub(&graph.eval(right, &Env::new()).ok()?)?;
            let (constant, terms) = affine(&diff)?;
            match terms.as_slice() {
                [] => {}
                [(i, a)] => {
                    let bound = -constant / a;
                    let op = if a.is_negative() { reverse(*op) } else { *op };
                    if self.outer[*i].compare(op, &Interval::point(bound.clone())) == Some(false) {
                        return None;
                    }
                    self.outer[*i] = self.outer[*i].restrict(op, &bound, true);
                }
                [(i, a), (j, b)] if *op == CmpOp::Eq => {
                    let link = Coordinate {
                        axis: *i,
                        offset: -constant / b,
                        slope: -a / b,
                    };
                    self.outer[*i] = self.outer[*i].intersection(&link.inverse(&self.outer[*j]))?;
                    for c in self.coordinates.iter_mut().filter(|c| c.axis == *j) {
                        c.axis = *i;
                        c.offset += &c.slope * &link.offset;
                        c.slope *= &link.slope;
                    }
                }
                _ => return None,
            }
            left = right;
        }
        Some(())
    }

    fn values(&self, axes: &[Interval]) -> Vec<Interval> {
        self.coordinates.iter().map(|c| c.range(axes)).collect()
    }

    fn parameters(&self, axes: &BTreeSet<usize>) -> BTreeSet<String> {
        self.coordinates
            .iter()
            .zip(&self.params.names)
            .filter(|(c, _)| axes.contains(&c.axis))
            .map(|(_, n)| n.clone())
            .collect()
    }

    fn guard(&self, row: &Row<'_>, globals: &Env<MPoly>, guard: &Expr) -> Option<Guard> {
        let ExprKind::Chain { first, links } = &guard.kind else {
            return None;
        };
        let [(op, right)] = links.as_slice() else {
            return None;
        };
        let diff = row
            .evaluate(globals, first)?
            .sub(&row.evaluate(globals, right)?)?;
        let (constant, terms) = affine(&diff)?;
        let [(axis, slope)] = terms.as_slice() else {
            return diff
                .constant()?
                .iv()
                .compare(*op, &Interval::zero())
                .map(Guard::Decided);
        };
        let range = affine_range(&self.outer[*axis], &constant, slope);
        if let Some(truth) = range.compare(*op, &Interval::zero()) {
            return Some(Guard::Decided(truth));
        }
        // A strict domain can exclude the boundary retained by its closed enclosure.
        let mut edge = self.outer.clone();
        let at = -constant / slope;
        edge[*axis] = Interval::point(at.clone());
        if self
            .params
            .domain_truth(row.ev.cx, Some(row.theory), &self.values(&edge))
            != Some(false)
        {
            return Some(Guard::Boundary(*axis, at));
        }
        Some(Guard::Decided(match op {
            CmpOp::Eq => false,
            CmpOp::Ne => true,
            _ if range.lo.is_negative() && range.hi.is_positive() => {
                return Some(Guard::Boundary(*axis, at));
            }
            CmpOp::Le | CmpOp::Lt => range.lo.is_negative(),
            CmpOp::Ge | CmpOp::Gt => range.hi.is_positive(),
        }))
    }

    fn axes(&self, names: &BTreeSet<String>) -> BTreeSet<usize> {
        self.coordinates
            .iter()
            .zip(&self.params.names)
            .filter(|(c, name)| names.contains(*name) && !self.outer[c.axis].is_point())
            .map(|(c, _)| c.axis)
            .collect()
    }

    fn classify(
        &self,
        program: &ElaboratedProgram,
        plan: &Plan<'_>,
        theory: &ResolvedTheory,
        rows: &Rows,
        reads: &mut Reads,
        mut uncertain: BTreeSet<usize>,
    ) {
        let possible = self.axes(&reads.mentioned);
        for name in &reads.mentioned {
            if !self.params.names.contains(name) && !self.params.fixed.contains_key(name) {
                reads.uncertain.insert(name.clone());
            }
        }
        if possible.is_empty() {
            return;
        }
        let ctx = Ctx::new(program);
        let globals = self.polynomials(&ctx);
        let mut live = BTreeSet::new();
        let range = self.values(&self.outer);
        let ranges = OnceCell::new();
        let mut dependencies = BTreeMap::new();
        for (row, scale) in rows {
            if possible.is_subset(&live) {
                break;
            }
            if ctx.steps.get() >= ctx.step_limit {
                uncertain.extend(&possible);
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
            let prediction = Row {
                ev,
                theory,
                arm: producer.arm,
                row,
            };
            let mut body = &producer.arm.body;
            let mut boundary = None;
            while let ExprKind::If { guard, yes, no } = &body.kind {
                match self.guard(&prediction, &globals, guard) {
                    Some(Guard::Decided(truth)) => body = if truth { yes } else { no },
                    Some(Guard::Boundary(axis, at)) => {
                        boundary = Some((axis, at));
                        break;
                    }
                    None => break,
                }
            }
            // A nonconstant exact polynomial varies on every independent box with interior.
            if let Some(poly) = prediction.evaluate(&globals, body) {
                live.extend(poly.0.keys().flatten().map(|(i, _)| *i as usize));
                continue;
            }
            if self
                .prediction(&prediction, &range)
                .is_some_and(|iv| iv.is_point())
            {
                continue;
            }
            let fallback: BTreeSet<_> = producer
                .arm
                .binders
                .iter()
                .filter(|b| row.binder_coordinate(producer.arm, &b.text).is_none())
                .map(|b| b.span)
                .collect();
            let candidates = dependencies
                .entry((row.role.as_deref(), body.span, fallback.clone()))
                .or_insert_with(|| {
                    let names = prediction
                        .simplified_parameters(plan, body, &fallback, &ranges)
                        .unwrap_or_else(|| {
                            plan.parameters_read_for_selection(
                                row.role.iter().cloned().collect(),
                                fallback,
                            )
                            .into_iter()
                            .map(str::to_owned)
                            .collect()
                        });
                    self.axes(&names)
                });
            for &i in candidates.iter() {
                if live.contains(&i) {
                    continue;
                }
                let cut = boundary
                    .as_ref()
                    .and_then(|(axis, at)| (*axis == i).then_some(at));
                if self.varies(&prediction, i, cut) {
                    live.insert(i);
                } else {
                    uncertain.insert(i);
                }
            }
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

    fn prediction(&self, row: &Row<'_>, values: &[Interval]) -> Option<Interval> {
        let globals = self
            .params
            .values(values)
            .map(|(n, v)| (n, V::new(v)))
            .collect();
        row.evaluate(&globals, &row.arm.body)?
            .into_real()
            .ok()
            .map(|v| v.iv())
    }

    // Only disjoint enclosures at two admissible assignments can establish variation.
    fn varies(&self, row: &Row<'_>, axis: usize, cut: Option<&Q>) -> bool {
        let mut point: Vec<_> = self
            .inner
            .iter()
            .map(|iv| Interval::point(iv.midpoint()))
            .collect();
        let bounds = &self.inner[axis];
        let mut previous: Option<Interval> = None;
        let pivot = cut.cloned().unwrap_or_else(|| bounds.midpoint());
        for value in [
            pivot.clone(),
            bounds.lo.clone(),
            bounds.hi.clone(),
            (&bounds.lo + &pivot) / q_int(2),
            (&bounds.hi + pivot) / q_int(2),
        ] {
            point[axis] = Interval::point(value);
            let values = self.values(&point);
            if !values
                .iter()
                .zip(&self.params.inner)
                .all(|(value, bound)| value.lo >= bound.lo && value.hi <= bound.hi)
                || self
                    .params
                    .domain_truth(row.ev.cx, Some(row.theory), &values)
                    != Some(true)
            {
                continue;
            }
            if let Some(result) = self.prediction(row, &values) {
                if previous
                    .as_ref()
                    .is_some_and(|a| a.intersection(&result).is_none())
                {
                    return true;
                }
                previous = Some(result);
            }
        }
        false
    }
}

struct Row<'a> {
    ev: Ev<'a>,
    theory: &'a ResolvedTheory,
    arm: &'a Arm,
    row: &'a RowCtx,
}

impl Row<'_> {
    fn simplified_parameters(
        &self,
        plan: &Plan<'_>,
        body: &Expr,
        fallback: &BTreeSet<plumb_syntax::span::Span>,
        ranges: &OnceCell<BTreeMap<String, Interval>>,
    ) -> Option<BTreeSet<String>> {
        match self.ev.owner? {
            Owner::Bridge(_) => {
                let program = self.ev.cx.program;
                let locals = self
                    .arm
                    .binders
                    .iter()
                    .filter(|b| !fallback.contains(&b.span))
                    .map(|b| b.text.clone());
                effective_parameters(
                    &program.resolved,
                    &self.theory.name,
                    body,
                    locals,
                    ranges.get_or_init(|| theory_parameter_ranges(program, self.theory)),
                )
            }
            Owner::Reduction(_) => {
                let roles = self.rule_inputs(plan, body)?;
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

    // Treat any opaque input as a distinct indeterminate. Only use this composition to
    // eliminate inputs, since the surviving symbols need not vary independently.
    fn rule_inputs(&self, plan: &Plan<'_>, body: &Expr) -> Option<BTreeSet<String>> {
        let producers = plan.closure_producers(std::slice::from_ref(self.row.role.as_ref()?));
        let (_, upstream) = producers.split_last()?;
        let mut inputs = BTreeMap::new();
        for (i, producer) in upstream.iter().enumerate() {
            let arm = producer.arm;
            let value = match producer.owner {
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
            (None, Some(self.theory)),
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
        GraphEval::new(self.ev, Some(self.theory), globals)
            .eval(body, &locals)
            .ok()
    }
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
