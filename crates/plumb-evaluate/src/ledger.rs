use crate::graph::{
    Instances, Lexical, Node, Target, VALIDITY_LOCALS, VisitKey, bridge_theory, correlations,
    fit_controls, resolve, resolve_global, shared_expression,
};
use crate::roles::{ModelRef, Owner, Plan, compare_plan, model_ref, standalone_bridge_grants};
use plumb_domain::{Assumption, AssumptionKind, AssumptionLedger, AxiomReport};
use plumb_syntax::ast::{Arm, Binding, BindingValue, Expr, Goal, Judge, Path, Prop, Stage};
use plumb_syntax::ir::{
    ElaboratedProgram, ResolvedAssumption, ResolvedBounded, ResolvedBridge, ResolvedClaim,
    ResolvedCompare, ResolvedCondition, ResolvedConvention, ResolvedNuisance, ResolvedProgram,
    ResolvedReduction, ResolvedTable, ResolvedTheory, SymbolId, symbol_id,
};
use plumb_syntax::span::Spanned;
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};

/// One pending step of the closure walk; effects stay in declaration order because children are
/// pushed in reverse onto an explicit stack.
enum Work<'p> {
    Target(Target<'p>, Instances<'p>),
    Expr(&'p Expr, Lexical<'p>, Vec<&'p str>),
    Prop(&'p Prop, Vec<&'p str>),
    Paths(&'p [Path], &'p str),
    Observable(&'p str),
    PredictionUncertainty(&'p str),
    Shared(&'p str),
    Theory(&'p ResolvedTheory, Instances<'p>),
    TheoryDef(&'p ResolvedTheory, &'p str, Instances<'p>),
    Bridge(&'p ResolvedBridge),
    Reduction(&'p ResolvedReduction),
    Judges(&'p [Spanned<Judge>], &'p str, Vec<String>),
    Obligation(&'p str),
    Claim(&'p ResolvedClaim),
    /// A premise whose certified `ode` solution an `ode_enclosure` claim reads.
    Certified(&'p ResolvedAssumption, &'p str),
    Compare(&'p ResolvedCompare, Option<Plan<'p>>),
}

pub(crate) enum Helper<'a> {
    Assumption(&'a ResolvedAssumption),
    Bounded(&'a ResolvedBounded),
    Condition(&'a ResolvedCondition),
    Convention(&'a ResolvedConvention),
    Def(&'a plumb_syntax::ast::Def),
    Nuisance(&'a ResolvedNuisance),
    Table(&'a ResolvedTable),
}

#[derive(Default)]
pub(crate) struct EmpiricalDeclarations<'a> {
    pub helpers: BTreeMap<&'a str, Helper<'a>>,
    pub members: BTreeSet<(&'a str, &'a str)>,
    pub lengths: RefCell<BTreeSet<(SymbolId, usize)>>,
    pub observations: BTreeSet<&'a str>,
    pub artifacts: BTreeSet<&'a str>,
}

/// Transitive closure of every assumption reachable through the static dependency graph, so a
/// systematic that cancels algebraically still leaves its premises on the ledger.
struct Closure<'p> {
    p: &'p ResolvedProgram,
    program: &'p ElaboratedProgram,
    ledger: AssumptionLedger,
    candidate_grantors: BTreeMap<String, BTreeSet<String>>,
    seen: BTreeSet<VisitKey<'p>>,
    declarations: Option<EmpiricalDeclarations<'p>>,
}

/// The box a comparison searches for a parameter it leaves unbound: the theory's declared default.
pub(crate) fn default_boxes<'p>(
    p: &ResolvedProgram,
    compare: &ResolvedCompare,
    plan: &Plan<'p>,
) -> Vec<(&'p str, &'p Expr, &'p Expr)> {
    default_boxes_for(p, compare, plan, None)
}

pub(crate) fn default_boxes_for<'p>(
    p: &ResolvedProgram,
    compare: &ResolvedCompare,
    plan: &Plan<'p>,
    producers: Option<&[crate::roles::Producer<'p>]>,
) -> Vec<(&'p str, &'p Expr, &'p Expr)> {
    let Some(theory) = plan.theory else {
        return Vec::new();
    };
    let method = compare.method.name.text.as_str();
    if method != "consistency_graph"
        && !(method == "exclusion_contour" && p.audit_comparisons.contains(&compare.name))
    {
        return Vec::new();
    }
    let bound: BTreeSet<&str> = compare
        .judges
        .iter()
        .filter_map(|j| match &j.node {
            Judge::At(bindings) => Some(bindings),
            _ => None,
        })
        .flatten()
        .map(|b| b.name.text.as_str())
        .collect();
    let mut read = match producers {
        Some(used) => plan.parameters_read_by(used.iter().copied()),
        None => plan.parameters_read(),
    };
    read.extend(crate::roles::domain_parameters_read(p, theory));
    theory
        .params
        .iter()
        .filter(|param| read.contains(param.name.text.as_str()))
        .filter(|param| !bound.contains(param.name.text.as_str()))
        .filter_map(|param| {
            let (lo, hi) = param.bounds.as_ref()?;
            Some((param.name.text.as_str(), lo, hi))
        })
        .collect()
}

impl<'p> Closure<'p> {
    fn new(program: &'p ElaboratedProgram) -> Self {
        Self {
            p: &program.resolved,
            program,
            ledger: AssumptionLedger::default(),
            candidate_grantors: BTreeMap::new(),
            seen: BTreeSet::new(),
            declarations: None,
        }
    }

    fn first(&mut self, key: String) -> bool {
        self.seen.insert(Instances::default().key(key))
    }

    fn record_length(&self, name: &str) {
        if let Some(declarations) = &self.declarations
            && let Some(n) = self
                .program
                .typed_tables
                .get(name)
                .map(|t| t.nrows)
                .or_else(|| self.p.tables.get(name).map(|t| t.rows.len()))
        {
            declarations
                .lengths
                .borrow_mut()
                .insert((symbol_id(self.p, name), n));
        }
    }

    // The dependency walker skips table cells for len(table), but the row
    // count itself can set a cut or enter a premise.
    fn table_length(&self, path: &Path, theory: Option<&ResolvedTheory>) -> bool {
        if !self.p.is_table_name(path, theory) {
            return false;
        }
        self.record_length(&path.dotted());
        true
    }

    fn expr_targets<'l>(
        &self,
        instances: Instances<'p>,
        expr: &'p Expr,
        lex: Lexical<'p>,
        locals: &mut Vec<&'l str>,
        out: &mut Vec<Work<'p>>,
    ) where
        'p: 'l,
    {
        instances.expression_targets(
            self.p,
            expr,
            lex,
            locals,
            &|path| self.table_length(path, lex.theory),
            |target, next, _| out.push(Work::Target(target, next)),
        );
    }

    fn declaration(&mut self, name: &'p str, helper: Helper<'p>) {
        if let Some(declarations) = &mut self.declarations {
            declarations.helpers.insert(name, helper);
        }
    }

    fn paths(&mut self, paths: &[Path], by: &str, out: &mut Vec<Work<'p>>) {
        for path in paths {
            if let Some(a) = self.p.assumptions.get(&path.dotted()) {
                if let Some(owner) = self.p.candidate_grants.get(&path.span) {
                    self.candidate_grantors
                        .entry(a.name.clone())
                        .or_default()
                        .insert(format!("candidate {owner}"));
                }
                self.premise(a, by);
                if self.declarations.is_some()
                    && let Some(discharge) = &a.discharge
                    && self.first(format!("states:{}", a.name))
                {
                    out.push(Work::Prop(&discharge.states, Vec::new()));
                }
            }
        }
    }

    fn premise(&mut self, a: &'p ResolvedAssumption, by: &str) {
        self.declaration(&a.name, Helper::Assumption(a));
        self.ledger.insert(Assumption {
            id: a.name.clone(),
            kind: a.kind,
            statement: a.statement.clone(),
            discharged_by: None,
            introduced_by: Some(by.to_string()),
        });
    }

    fn run(&mut self, root: Work<'p>) {
        let mut stack = vec![root];
        while let Some(work) = stack.pop() {
            let mut next = self.step(work);
            next.reverse();
            stack.append(&mut next);
        }
        for (id, owners) in std::mem::take(&mut self.candidate_grantors) {
            if let Some(premise) = self.ledger.assumptions.get_mut(&id) {
                premise.introduced_by = Some(owners.into_iter().collect::<Vec<_>>().join(", "));
            }
        }
    }

    fn step(&mut self, work: Work<'p>) -> Vec<Work<'p>> {
        let p = self.p;
        let none = Lexical::default();
        let mut out = Vec::new();
        match work {
            Work::Target(target, instances) => return self.target(target, instances),
            Work::Expr(e, lex, mut locals) => {
                self.expr_targets(
                    Instances::selected(lex.theory),
                    e,
                    lex,
                    &mut locals,
                    &mut out,
                );
            }
            Work::Prop(prop, mut locals) => {
                plumb_syntax::ast::proposition_names(
                    prop,
                    &mut locals,
                    Some(&|path| self.table_length(path, None)),
                    &mut |path, usage| {
                        if let Some(target) = resolve(p, none, path, usage) {
                            out.push(Work::Target(target, Instances::default()));
                        }
                    },
                );
            }
            Work::Paths(paths, by) => self.paths(paths, by, &mut out),
            Work::Certified(premise, by) => {
                self.premise(premise, by);
                if let Some(discharge) = &premise.discharge
                    && self.first(format!("certified:{}", premise.name))
                {
                    out.push(Work::Prop(&discharge.states, Vec::new()));
                }
            }
            Work::Observable(name) | Work::PredictionUncertainty(name) => {
                let prediction = matches!(work, Work::PredictionUncertainty(_));
                if !self.first(format!("obs:{name}")) {
                    return out;
                }
                if let Some((_, fit, member)) = p.fit_target(name) {
                    return self.target(Target::FitOutput(&fit.decl, member), Instances::default());
                }
                let Some(obs) = p.observables.get(name) else {
                    return out;
                };
                let name = obs.name.as_str();
                if let Some(declarations) = &mut self.declarations
                    && !prediction
                {
                    declarations.observations.insert(name);
                    if let Some(plumb_syntax::ir::ObservableShape::Vector { axes, .. }) =
                        self.program.observable_shapes.get(name)
                    {
                        declarations.artifacts.insert(axes);
                    }
                }
                for stage in &obs.stages {
                    if prediction
                        && matches!(
                            stage.node,
                            Stage::Value(_) | Stage::DerivedFrom(_) | Stage::Transform { .. }
                        )
                    {
                        continue;
                    }
                    match &stage.node {
                        Stage::Value(e) => out.push(Work::Expr(e, none, Vec::new())),
                        Stage::Transform { var, body } => {
                            out.push(Work::Expr(body, none, vec![&var.text]));
                        }
                        Stage::Shared { nuisance, along } => {
                            if let Some(n) = shared_key(p, &nuisance.dotted()) {
                                out.push(Work::Shared(n));
                            }
                            out.push(Work::Expr(along, none, Vec::new()));
                        }
                        Stage::Bounded {
                            name: b,
                            bound,
                            along,
                        } => {
                            out.push(Work::Expr(bound, none, vec!["delta", &b.text]));
                            out.push(Work::Expr(along, none, Vec::new()));
                        }
                        Stage::Noise { model, assuming } => {
                            out.push(Work::Paths(assuming, name));
                            out.push(Work::Expr(model, none, Vec::new()));
                        }
                        Stage::Select { mode, predicate } => {
                            out.push(Work::Expr(
                                predicate,
                                none,
                                mode.predicate_locals().to_vec(),
                            ));
                        }
                        Stage::Conditioned {
                            requires,
                            valid_when,
                            ..
                        } => {
                            out.push(Work::Paths(requires, name));
                            if let Some(e) = valid_when {
                                out.push(Work::Expr(e, none, VALIDITY_LOCALS.to_vec()));
                            }
                        }
                        Stage::DerivedFrom(paths) => {
                            for path in paths {
                                if let Some(target) = resolve_global(p, &path.dotted()) {
                                    out.push(Work::Target(target, Instances::default()));
                                }
                            }
                        }
                        Stage::Assuming(paths) | Stage::NoNoise(paths) => {
                            out.push(Work::Paths(paths, name))
                        }
                        Stage::Supersedes { .. } => {}
                    }
                }
            }
            Work::Shared(name) => {
                if !self.first(format!("shared:{name}")) {
                    return out;
                }
                if let Some(n) = p.nuisances.get(name) {
                    self.declaration(name, Helper::Nuisance(n));
                    out.push(Work::Paths(&n.assuming, &n.name));
                } else if let Some(b) = p.bounded.get(name) {
                    self.declaration(name, Helper::Bounded(b));
                    out.push(Work::Paths(&b.assuming, &b.name));
                }
                if let Some((expr, locals)) = shared_expression(p, name) {
                    out.push(Work::Expr(expr, none, locals));
                }
            }
            Work::Theory(t, instances) => {
                if self
                    .seen
                    .insert(instances.key(format!("theory:{}", t.name)))
                {
                    out.push(Work::Paths(&t.grants, &t.name));
                    let lex = instances.constraint_scope(t);
                    for constraint in &t.constraints {
                        let predicate = &constraint.predicate;
                        self.ledger.insert(Assumption {
                            id: format!("{}::where.{}", constraint.origin, constraint.ordinal),
                            kind: AssumptionKind::ParameterDomain,
                            statement: format!(
                                "where {}",
                                plumb_syntax::parser::expr_text(predicate, 0)
                            ),
                            discharged_by: None,
                            introduced_by: Some(constraint.origin.clone()),
                        });
                        self.expr_targets(instances, predicate, lex, &mut Vec::new(), &mut out);
                    }
                }
            }
            Work::TheoryDef(t, d, instances) => {
                if !self
                    .seen
                    .insert(instances.key(format!("theory:{}.{d}", t.name)))
                {
                    return out;
                }
                if let Some(def) = t.defs.get(d) {
                    if let Some(declarations) = &mut self.declarations {
                        declarations.members.insert((&t.name, d));
                    }
                    let lex = Lexical {
                        theory: Some(t),
                        owner: None,
                    };
                    let mut params = def.params.iter().map(|x| x.name.text.as_str()).collect();
                    for expr in def.expressions() {
                        self.expr_targets(instances, expr, lex, &mut params, &mut out);
                    }
                }
            }
            Work::Bridge(b) => {
                if !self.first(format!("bridge:{}", b.name)) {
                    return out;
                }
                let theory = bridge_theory(p, b);
                if let Some(t) = theory {
                    out.push(Work::Theory(t, Instances::selected(Some(t))));
                }
                out.extend(
                    standalone_bridge_grants(self.program, b)
                        .into_iter()
                        .map(|grant| Work::Paths(std::slice::from_ref(grant), &b.name)),
                );
                let lex = Lexical {
                    theory,
                    owner: Some(Owner::Bridge(b)),
                };
                for arm in &b.arms {
                    let binders = arm.binders.iter().map(|x| x.text.as_str()).collect();
                    out.push(Work::Expr(&arm.body, lex, binders));
                    out.extend(arm_shifts(p, arm, none));
                }
            }
            Work::Reduction(r) => {
                if !self.first(format!("reduction:{}", r.name)) {
                    return out;
                }
                out.push(Work::Paths(&r.grants, &r.name));
                out.push(Work::Paths(&r.requires, &r.name));
                let lex = Lexical {
                    theory: None,
                    owner: Some(Owner::Reduction(r)),
                };
                for arm in &r.arms {
                    let binders = arm.binders.iter().map(|x| x.text.as_str()).collect();
                    out.push(Work::Expr(&arm.body, lex, binders));
                }
            }
            Work::Judges(judges, by, accept_locals) => {
                let mut locals = accept_locals.iter().map(String::as_str).collect();
                for judge in judges {
                    match &judge.node {
                        Judge::At(bindings) | Judge::Witness(bindings) => {
                            for e in bindings.iter().flat_map(|b| b.value.exprs()) {
                                out.push(Work::Expr(e, none, Vec::new()));
                            }
                        }
                        Judge::Accept(e) => {
                            self.expr_targets(Instances::default(), e, none, &mut locals, &mut out);
                        }
                        Judge::Assuming(paths) => out.push(Work::Paths(paths, by)),
                        Judge::Expect { .. } => {}
                    }
                }
            }
            Work::Obligation(name) => {
                if !self.first(format!("obligation:{name}")) {
                    return out;
                }
                if let Some(claim) = p.claims.get(name) {
                    out.push(Work::Claim(claim));
                } else if let Some(fit) = p.fits.get(name) {
                    let fit = &fit.decl;
                    for (key, c) in correlations(p, &fit.observed, None) {
                        out.push(Work::Paths(&c.assuming, key));
                        out.push(Work::Expr(&c.cov, none, Vec::new()));
                    }
                    for path in fit.observations_with_pins() {
                        if let Some(target) = resolve_global(p, &path.dotted()) {
                            out.push(Work::Target(target, Instances::default()));
                        }
                    }
                    for expr in fit_controls(fit) {
                        out.push(Work::Expr(expr, none, Vec::new()));
                    }
                    for clause in &fit.clauses {
                        use plumb_syntax::ast::FitClause;
                        if let FitClause::Projected {
                            basis,
                            rounding,
                            discard_contrasts,
                        } = &clause.node
                        {
                            let mut statement = format!(
                                "fit `{}` projects onto `{}`",
                                fit.name.text,
                                basis.dotted()
                            );
                            if *discard_contrasts {
                                statement.push_str(" and uses only the marginal likelihood on the retained coordinates");
                            } else {
                                statement
                                    .push_str(" and requires the discarded equations to vanish");
                            }
                            if let Some(bound) = rounding {
                                statement.push_str(&format!(
                                    ", allowing covariance rounding up to {} per entry",
                                    plumb_syntax::parser::expr_text(bound, 0)
                                ));
                            }
                            self.ledger.insert(Assumption {
                                id: format!("{}::projected_by.{}", fit.name.text, basis.dotted()),
                                kind: AssumptionKind::StatisticalModel,
                                statement,
                                discharged_by: None,
                                introduced_by: Some(fit.name.text.clone()),
                            });
                        }
                        if let FitClause::Valid(id, (lo, hi)) = &clause.node {
                            self.ledger.insert(Assumption {
                                id: format!("{}::valid.{}", fit.name.text, id.text),
                                kind: AssumptionKind::RegimeApproximation,
                                statement: format!(
                                    "fit `{}` is valid for `{}` in [{}, {}]",
                                    fit.name.text,
                                    id.text,
                                    plumb_syntax::parser::expr_text(lo, 0),
                                    plumb_syntax::parser::expr_text(hi, 0),
                                ),
                                discharged_by: None,
                                introduced_by: Some(fit.name.text.clone()),
                            });
                        }
                        if let FitClause::Defect(bound) = &clause.node {
                            self.ledger.insert(Assumption {
                                id: format!("{}::defect", fit.name.text),
                                kind: AssumptionKind::RegimeApproximation,
                                statement: format!(
                                    "fit `{}` declares a uniform absolute chi-square discrepancy at most {} for its emitted likelihood",
                                    fit.name.text,
                                    plumb_syntax::parser::expr_text(bound, 0),
                                ),
                                discharged_by: None,
                                introduced_by: Some(fit.name.text.clone()),
                            });
                        }
                    }
                    out.push(Work::Judges(
                        &fit.judges,
                        &fit.name.text,
                        [fit.parameter_name(), "chi2", "dof"]
                            .map(String::from)
                            .to_vec(),
                    ));
                } else if let Some(compare) = p.compares.get(name) {
                    out.push(Work::Compare(
                        compare,
                        compare_plan(p, Some(self.program), compare).and_then(Result::ok),
                    ));
                }
            }
            Work::Claim(claim) => {
                self.first(format!("obligation:{}", claim.name));
                match &claim.goal {
                    Goal::Relation {
                        subject, condition, ..
                    } => {
                        out.push(Work::Expr(subject, none, Vec::new()));
                        out.push(Work::Expr(condition, none, Vec::new()));
                    }
                    Goal::Prop(prop) => {
                        out.push(Work::Prop(prop, Vec::new()));
                        if claim.method.name.text == "ode_enclosure" {
                            plumb_syntax::ast::proposition_names(
                                prop,
                                &mut Vec::new(),
                                None,
                                &mut |path, _| {
                                    if let Some(read) = p.certified_state(path) {
                                        out.push(Work::Certified(read.premise, &claim.name));
                                    }
                                },
                            );
                        }
                    }
                }
                out.push(Work::Judges(&claim.judges, &claim.name, Vec::new()));
            }
            Work::Compare(compare, plan) => {
                self.first(format!("obligation:{}", compare.name));
                for (key, c) in correlations(p, &compare.observed, Some(compare.model_name())) {
                    out.push(Work::Paths(&c.assuming, key));
                    out.push(Work::Expr(&c.cov, none, Vec::new()));
                }
                for judge in &compare.judges {
                    if let Judge::At(bindings) = &judge.node {
                        for binding in bindings {
                            if matches!(&binding.value, BindingValue::Interval { .. }) {
                                self.ledger.insert(Assumption {
                                    id: format!("{}::box.{}", compare.name, binding.name.text),
                                    kind: AssumptionKind::ParameterDomain,
                                    statement: plumb_syntax::parser::bindings_text(
                                        std::slice::from_ref(binding),
                                    ),
                                    discharged_by: None,
                                    introduced_by: Some(compare.name.clone()),
                                });
                            }
                        }
                    }
                }
                for obs in &compare.observed {
                    if let Some((name, _)) = p.observables.get_key_value(&obs.dotted()) {
                        out.push(Work::Observable(name));
                    }
                }

                // A theory reaches the observations only through the arms its plan evaluates, and
                // only those bridges and reductions put their grants on the ledger.
                if let Some(plan) = plan
                    && let Some(theory) = plan.theory
                {
                    // The comparison binds its theory's parameters: by `at`, or by the default boxes below.
                    for param in &theory.params {
                        self.first(format!("parameter:{}.{}", theory.name, param.name.text));
                    }
                    for (name, lo, hi) in default_boxes(p, compare, &plan) {
                        out.push(Work::Expr(lo, none, Vec::new()));
                        out.push(Work::Expr(hi, none, Vec::new()));
                        let binding = Binding {
                            name: plumb_syntax::ast::Ident {
                                text: name.to_string(),
                                span: lo.span,
                            },
                            value: BindingValue::Interval {
                                lo: lo.clone(),
                                hi: hi.clone(),
                            },
                        };
                        self.ledger.insert(Assumption {
                            id: format!("{}::box.{name}", compare.name),
                            kind: AssumptionKind::ParameterDomain,
                            statement: plumb_syntax::parser::bindings_text(std::slice::from_ref(
                                &binding,
                            )),
                            discharged_by: None,
                            introduced_by: Some(theory.name.clone()),
                        });
                    }
                    out.push(Work::Theory(theory, Instances::selected(Some(theory))));
                    // Every role dependency is already present in the plan.
                    for (grant, by) in plan.grants() {
                        out.push(Work::Paths(std::slice::from_ref(grant), by));
                    }
                    for owner in plan.owners() {
                        if let Owner::Reduction(r) = owner {
                            out.push(Work::Paths(&r.requires, &r.name));
                        }
                        let lex = Lexical {
                            theory: matches!(owner, Owner::Bridge(_)).then_some(theory),
                            owner: None,
                        };
                        for arm in plan.arms_of(owner) {
                            let binders = arm.binders.iter().map(|x| x.text.as_str()).collect();
                            out.push(Work::Expr(&arm.body, lex, binders));
                            out.extend(arm_shifts(p, arm, none));
                        }
                    }
                } else {
                    match model_ref(p, compare) {
                        Some(ModelRef::Theory(theory)) => {
                            out.push(Work::Theory(theory, Instances::selected(Some(theory))))
                        }
                        Some(ModelRef::Bridge(bridge)) => {
                            if let Some(theory) = bridge_theory(p, bridge) {
                                out.push(Work::Theory(theory, Instances::selected(Some(theory))));
                            }
                        }
                        None => out.push(Work::Expr(&compare.model, none, Vec::new())),
                    }
                }
                out.push(Work::Judges(
                    &compare.judges,
                    &compare.name,
                    compare.accept_statistic_names(),
                ));
            }
        }
        out
    }

    fn target(&mut self, target: Target<'p>, instances: Instances<'p>) -> Vec<Work<'p>> {
        let p = self.p;
        let none = Lexical::default();
        match target {
            Target::FitOutput(fit, member) => {
                if !self.first(format!("output:{}:{member:?}", fit.name.text)) {
                    return Vec::new();
                }
                let mut out = vec![Work::Obligation(&fit.name.text)];
                for (expr, binder) in fit.output_expressions(member) {
                    out.push(Work::Expr(expr, none, binder.into_iter().collect()));
                }
                out
            }
            Target::Node(Node::Fit(k)) => vec![Work::Obligation(&p.fits[&k].decl.name.text)],
            Target::Node(Node::Artifact(_) | Node::Table(_)) => Vec::new(),
            Target::Node(Node::Observable(o)) => p
                .observables
                .get_key_value(&o)
                .map(|(name, _)| vec![Work::Observable(name)])
                .unwrap_or_default(),
            Target::Node(Node::Def(d)) => {
                if !self.seen.insert(instances.key(format!("def:{d}"))) {
                    return Vec::new();
                }
                let (name, entry) = p.defs.get_key_value(&d).expect("resolved definition");
                let def = &entry.def;
                self.declaration(name, Helper::Def(def));
                let mut out = Vec::new();
                if let Some(fixed) = &def.fixed {
                    if let Some((name, _)) = p.observables.get_key_value(&fixed.source.dotted()) {
                        out.push(Work::Observable(name));
                    }
                    out.push(Work::Paths(
                        std::slice::from_ref(&fixed.premise),
                        &def.name.text,
                    ));
                }
                let mut params = def.params.iter().map(|x| x.name.text.as_str()).collect();
                for expr in def.expressions() {
                    self.expr_targets(instances, expr, none, &mut params, &mut out);
                }
                out
            }
            Target::Node(Node::Convention(c)) => {
                if !self.seen.insert(instances.key(format!("convention:{c}"))) {
                    return Vec::new();
                }
                let convention = &p.conventions[&c];
                self.declaration(&convention.name, Helper::Convention(convention));
                let mut out = Vec::new();
                self.expr_targets(
                    instances,
                    &convention.value,
                    none,
                    &mut Vec::new(),
                    &mut out,
                );
                out
            }
            Target::Node(Node::TheoryDef(t, d)) => {
                let (theory, def) = match p.theories.get(&t).and_then(|th| {
                    th.defs
                        .get_key_value(&d)
                        .map(|(name, _)| (th, name.as_str()))
                }) {
                    Some(found) => found,
                    None => return Vec::new(),
                };
                let instances = instances.or_theory(theory);
                vec![
                    Work::Theory(theory, instances),
                    Work::TheoryDef(theory, def, instances),
                ]
            }
            Target::Node(Node::BridgeArm(b, _)) => vec![Work::Bridge(&p.bridges[&b])],
            Target::Node(Node::ReductionArm(r, _)) => vec![Work::Reduction(&p.reductions[&r])],
            Target::Node(Node::Obligation(o)) => p
                .claims
                .get_key_value(&o)
                .map(|(name, _)| name.as_str())
                .or_else(|| p.compares.get_key_value(&o).map(|(name, _)| name.as_str()))
                .map(|name| vec![Work::Obligation(name)])
                .unwrap_or_default(),
            Target::Node(Node::TheoryParam(t, member)) => {
                if !self.first(format!("parameter:{t}.{member}")) {
                    return Vec::new();
                }
                let theory = &p.theories[&t];
                let mut work = vec![Work::Theory(theory, instances.or_theory(theory))];
                if let Some((lo, hi)) = theory
                    .params
                    .iter()
                    .find(|param| param.name.text == member)
                    .and_then(|param| param.bounds.as_ref())
                {
                    work.extend([
                        Work::Expr(lo, none, Vec::new()),
                        Work::Expr(hi, none, Vec::new()),
                    ]);
                }
                work
            }
            Target::Node(Node::Theory(t)) => vec![Work::Theory(
                &p.theories[&t],
                Instances::selected(Some(&p.theories[&t])),
            )],
            Target::Node(
                Node::Module(_)
                | Node::Bridge(_)
                | Node::Reduction(_)
                | Node::Scope(_)
                | Node::Supersession(_),
            )
            | Target::Release(_)
            | Target::Opaque(_) => Vec::new(),
            Target::InlineRows(name) => {
                self.record_length(name);
                Vec::new()
            }
            Target::InlineTable(name, column) => {
                if !self
                    .seen
                    .insert(instances.key(format!("table:{name}:{column:?}")))
                {
                    return Vec::new();
                }
                self.declaration(name, Helper::Table(&p.tables[name]));
                let mut out = Vec::new();
                for cell in p.tables[name].cells(column) {
                    self.expr_targets(instances, cell, none, &mut Vec::new(), &mut out);
                }
                out
            }
            Target::Artifact(a) => {
                if let Some(declarations) = &mut self.declarations {
                    declarations.artifacts.insert(a);
                }
                p.artifacts
                    .get(a)
                    .into_iter()
                    .flat_map(|art| &art.includes)
                    .filter_map(|n| p.nuisances.get_key_value(&n.dotted()))
                    .map(|(key, _)| Work::Shared(key))
                    .collect()
            }
            Target::Theory(t) => {
                let instances = Instances::selected(Some(t));
                let mut out = vec![Work::Theory(t, instances)];
                out.extend(
                    t.defs
                        .keys()
                        .map(|d| Work::TheoryDef(t, d.as_str(), instances)),
                );
                out
            }
            Target::Bridge(b) => vec![Work::Bridge(b)],
            Target::Reduction(r) => vec![Work::Reduction(r)],
            Target::Condition(c) => {
                if !self.first(format!("condition:{c}")) {
                    return Vec::new();
                }
                let cond = &p.conditions[c];
                self.declaration(c, Helper::Condition(cond));
                let params = cond.params.iter().map(|x| x.name.text.as_str()).collect();
                vec![Work::Prop(&cond.body, params)]
            }
            Target::Premise(by, path) => vec![Work::Paths(std::slice::from_ref(path), by)],
            Target::Shared(n) => vec![Work::Shared(n)],
        }
    }
}

/// The bounded systematics a prediction arm carries, with the premises behind their bounds.
fn arm_shifts<'p>(p: &'p ResolvedProgram, arm: &'p Arm, none: Lexical<'p>) -> Vec<Work<'p>> {
    arm.shared
        .iter()
        .flat_map(|shift| {
            shared_key(p, &shift.systematic.dotted())
                .map(Work::Shared)
                .into_iter()
                .chain([Work::Expr(&shift.along, none, Vec::new())])
        })
        .collect()
}

/// The declared name of a shared nuisance or bounded systematic, borrowed from the program.
fn shared_key<'p>(p: &'p ResolvedProgram, name: &str) -> Option<&'p str> {
    p.nuisances
        .get_key_value(name)
        .map(|(k, _)| k.as_str())
        .or_else(|| p.bounded.get_key_value(name).map(|(k, _)| k.as_str()))
}

/// Buckets the assumptions on `only` (or on every ledger) from the evaluated `ledgers`. A premise
/// counts as discharged when any ledger records its discharge, because findings blocked upstream
/// never record one.
pub fn axiom_report<'a>(
    ledgers: impl IntoIterator<Item = &'a AssumptionLedger>,
    only: Option<&AssumptionLedger>,
) -> AxiomReport {
    let mut merged = AssumptionLedger::default();
    for assumption in ledgers.into_iter().flat_map(|l| l.assumptions.values()) {
        match merged.assumptions.get_mut(&assumption.id) {
            Some(seen) if seen.discharged_by.is_none() => {
                seen.discharged_by.clone_from(&assumption.discharged_by);
            }
            Some(_) => {}
            None => merged.insert(assumption.clone()),
        }
    }
    if let Some(only) = only {
        merged.assumptions.retain(|id, _| only.contains(id));
    }
    AxiomReport::from_ledger(&merged)
}

pub fn collect_claim_ledger<'p>(
    program: &'p ElaboratedProgram,
    claim: &'p ResolvedClaim,
) -> AssumptionLedger {
    let mut closure = Closure::new(program);
    closure.run(Work::Claim(claim));
    closure.ledger
}

pub(super) fn observation_has_premises(program: &ElaboratedProgram, name: &str) -> bool {
    let mut closure = Closure::new(program);
    closure.run(Work::Observable(name));
    !closure.ledger.assumptions.is_empty()
}

pub(super) fn record_conflict_bindings(
    name: &str,
    judges: &[Spanned<Judge>],
    ledger: &mut AssumptionLedger,
) {
    for judge in judges {
        let Judge::At(bindings) = &judge.node else {
            continue;
        };
        for binding in bindings
            .iter()
            .filter(|b| matches!(b.value, BindingValue::Exact(_)))
        {
            ledger.insert(Assumption {
                id: format!("{name}::fixed.{}", binding.name.text),
                kind: AssumptionKind::ParameterDomain,
                statement: plumb_syntax::parser::bindings_text(std::slice::from_ref(binding)),
                discharged_by: None,
                introduced_by: Some(name.to_owned()),
            });
        }
    }
}

pub fn collect_compare_ledger<'p>(
    program: &'p ElaboratedProgram,
    compare: &'p ResolvedCompare,
) -> AssumptionLedger {
    let plan = compare_plan(&program.resolved, Some(program), compare).and_then(Result::ok);
    planned_compare_ledger(program, compare, plan)
}

/// Keep the same lexical scope as the ledger, without following a candidate's
/// prediction, parameter values or constraints into the empirical identity.
pub(crate) fn empirical_declarations<'p>(
    program: &'p ElaboratedProgram,
    comparisons: impl IntoIterator<Item = &'p ResolvedCompare>,
    operands: impl IntoIterator<Item = (&'p str, bool)>,
    plan: Option<&Plan<'p>>,
) -> EmpiricalDeclarations<'p> {
    let mut closure = Closure::new(program);
    closure.declarations = Some(EmpiricalDeclarations::default());
    let p = &program.resolved;
    for (name, empirical) in operands {
        closure.run(if empirical {
            Work::Observable(name)
        } else {
            Work::PredictionUncertainty(name)
        });
    }
    for (_, producer) in plan.into_iter().flat_map(Plan::producers) {
        for work in arm_shifts(p, producer.arm, Lexical::default()) {
            closure.run(work);
        }
    }
    for cmp in comparisons {
        for (name, c) in correlations(p, &cmp.observed, Some(cmp.model_name())) {
            closure.run(Work::Paths(&c.assuming, name));
            closure.run(Work::Expr(&c.cov, Lexical::default(), Vec::new()));
        }
        let mut locals = cmp.accept_statistic_names();
        if let Some(fit) = p.fits.get(&cmp.name) {
            locals = [fit.decl.parameter_name(), "chi2", "dof"]
                .map(String::from)
                .to_vec();
            for expr in fit_controls(&fit.decl) {
                closure.run(Work::Expr(expr, Lexical::default(), Vec::new()));
            }
        }
        for judge in &cmp.judges {
            if matches!(judge.node, Judge::Accept(_) | Judge::Assuming(_)) {
                closure.run(Work::Judges(
                    std::slice::from_ref(judge),
                    &cmp.name,
                    locals.clone(),
                ));
            }
        }
    }
    closure.declarations.unwrap_or_default()
}

pub(super) fn planned_compare_ledger<'p>(
    program: &'p ElaboratedProgram,
    compare: &'p ResolvedCompare,
    plan: Option<Plan<'p>>,
) -> AssumptionLedger {
    let mut closure = Closure::new(program);
    closure.run(Work::Compare(compare, plan));
    for owner in crate::graph::empirical::projections(program, compare).into_keys() {
        closure.run(Work::Observable(owner));
    }
    closure.ledger
}
pub fn discharge_suppliers(program: &ElaboratedProgram, name: &str) -> Vec<String> {
    if !program
        .resolved
        .assumptions
        .values()
        .any(|a| a.discharging_claim().is_some())
    {
        return Vec::new();
    }
    own_obligation_ledger(program, name)
        .assumptions
        .keys()
        .filter_map(|key| {
            Some(
                program
                    .resolved
                    .assumptions
                    .get(key)?
                    .discharging_claim()?
                    .dotted(),
            )
        })
        .collect()
}

pub fn own_obligation_ledger(elaborated: &ElaboratedProgram, name: &str) -> AssumptionLedger {
    if let Some((_, fit, member)) = elaborated.resolved.fit_target(name) {
        let mut closure = Closure::new(elaborated);
        closure.run(Work::Target(
            Target::FitOutput(&fit.decl, member),
            Instances::default(),
        ));
        for owner in
            crate::graph::empirical::fit_projections(elaborated, &fit.decl, member).into_keys()
        {
            closure.run(Work::Observable(owner));
        }
        closure.ledger
    } else if let Some(claim) = elaborated.resolved.claims.get(name) {
        collect_claim_ledger(elaborated, claim)
    } else if let Some(compare) = elaborated.resolved.compares.get(name) {
        collect_compare_ledger(elaborated, compare)
    } else {
        AssumptionLedger::default()
    }
}

/// Only reads satisfied entirely by certified projections may use their narrower
/// evidence. An explicit `after` requires the whole finding, even for a pin.
pub fn projected_fits<'a>(
    program: &ElaboratedProgram,
    name: &str,
    compare: Option<&ResolvedCompare>,
    factors: &'a crate::compare::Factors,
) -> BTreeMap<String, Vec<&'a plumb_domain::Factor>> {
    let p = &program.resolved;
    let mut projections: BTreeMap<_, _> = crate::graph::upstreams(program, name, compare)
        .into_iter()
        .filter(|(fit, keys)| !keys.is_empty() && !keys.contains(fit))
        .filter_map(|(fit, keys)| {
            let selected = keys
                .iter()
                .map(|key| factors.get(key).filter(|f| f.fit == fit).map(AsRef::as_ref))
                .collect::<Option<Vec<_>>>()?;
            Some((fit, selected))
        })
        .collect();
    if !projections.is_empty() {
        let owner = p.fit_target(name).map_or(name, |(key, _, _)| key);
        for (target, after) in p.active_scopes().flat_map(|scope| scope.dependencies()) {
            if target == owner {
                for dep in after {
                    projections.remove(&dep.dotted());
                }
            }
        }
    }
    projections
}

/// A fit's finding covers every emitted axis. A consumer of one projection
/// inherits the evidence of that projection, including the fit's common inputs.
pub fn inherited_ledger<'a>(
    program: &ElaboratedProgram,
    name: &str,
    compare: Option<&ResolvedCompare>,
    factors: &crate::compare::Factors,
    upstream: impl IntoIterator<Item = &'a plumb_domain::Finding>,
) -> AssumptionLedger {
    let projections = std::cell::LazyCell::new(|| projected_fits(program, name, compare, factors));
    let mut ledger = AssumptionLedger::default();
    for finding in upstream {
        let id = &finding.obligation_id;
        if program.resolved.fits.contains_key(id)
            && let Some(selected) = projections.get(id)
        {
            for factor in selected {
                ledger.extend_from(&factor.assumptions);
            }
        } else {
            ledger.extend_from(&finding.assumptions);
        }
    }
    ledger
}
