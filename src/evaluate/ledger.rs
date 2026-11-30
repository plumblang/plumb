use crate::domain::{Assumption, AssumptionLedger};
use crate::evaluate::graph::{
    Lexical, Node, Target, free_names, prop_exprs, resolve, resolve_global,
};
use crate::syntax::ast::{Expr, Goal, Judge, Path, Prop, Stage};
use crate::syntax::ir::{
    ResolvedBridge, ResolvedClaim, ResolvedCompare, ResolvedProgram, ResolvedTheory,
};
use crate::syntax::span::Spanned;
use std::collections::BTreeSet;

/// Transitive closure of every assumption reachable through the static dependency graph, so a
/// systematic that cancels algebraically still leaves its premises on the ledger.
struct Closure<'p> {
    p: &'p ResolvedProgram,
    ledger: AssumptionLedger,
    seen: BTreeSet<String>,
}

impl<'p> Closure<'p> {
    fn new(p: &'p ResolvedProgram) -> Self {
        Self {
            p,
            ledger: AssumptionLedger::default(),
            seen: BTreeSet::new(),
        }
    }

    fn first(&mut self, key: String) -> bool {
        self.seen.insert(key)
    }

    fn paths(&mut self, paths: &[Path], by: &str) {
        for path in paths {
            if let Some(a) = self.p.assumptions.get(&path.dotted()) {
                self.ledger.insert(Assumption {
                    id: a.name.clone(),
                    kind: a.kind,
                    statement: a.statement.clone(),
                    introduced_by: Some(by.to_string()),
                });
            }
        }
    }

    fn expr(&mut self, e: &'p Expr, lex: Lexical<'p>, locals: &[&'p str]) {
        let mut locals = locals.to_vec();
        let mut found = Vec::new();
        free_names(e, &mut locals, &mut |path, _| found.push(path));
        for path in found {
            if let Some(target) = resolve(self.p, lex, path) {
                self.target(target);
            }
        }
    }

    fn prop(&mut self, prop: &'p Prop, locals: &[&'p str]) {
        let mut exprs = Vec::new();
        prop_exprs(prop, &mut locals.to_vec(), &mut |e, locals| {
            exprs.push((e, locals.to_vec()));
        });
        for (e, locals) in exprs {
            self.expr(e, Lexical::default(), &locals);
        }
        let mut targets = Vec::new();
        invariant_targets(prop, &mut targets);
        for path in targets {
            if let Some(target) = resolve_global(self.p, &path.dotted()) {
                self.target(target);
            }
        }
    }

    fn target(&mut self, target: Target<'p>) {
        let p = self.p;
        match target {
            Target::Node(Node::Observable(o)) => self.observable(&o),
            Target::Node(Node::Def(d)) => {
                if self.first(format!("def:{d}")) {
                    let def = &p.defs[&d].def;
                    let params: Vec<&str> =
                        def.params.iter().map(|x| x.name.text.as_str()).collect();
                    self.expr(&def.body, Lexical::default(), &params);
                }
            }
            Target::Node(Node::Convention(c)) => {
                if self.first(format!("convention:{c}")) {
                    self.expr(&p.conventions[&c].value, Lexical::default(), &[]);
                }
            }
            Target::Node(Node::TheoryDef(t, d)) => {
                let theory = &p.theories[&t];
                self.theory(theory);
                self.theory_def(theory, &d);
            }
            Target::Node(Node::BridgeArm(b, _)) => self.bridge(&p.bridges[&b]),
            Target::Node(Node::Obligation(o)) => self.obligation(&o),
            Target::Node(Node::Module(_)) => {}
            Target::Artifact(a) => {
                if let Some(art) = p.artifacts.get(a) {
                    for nuisance in &art.includes {
                        self.shared(&nuisance.dotted());
                    }
                }
            }
            Target::InlineTable(_) => {}
            Target::Theory(t) => {
                self.theory(t);
                for d in t.defs.keys() {
                    self.theory_def(t, d);
                }
            }
            Target::Bridge(b) => self.bridge(b),
            Target::Condition(c) => {
                if self.first(format!("condition:{c}")) {
                    let cond = &p.conditions[c];
                    let params: Vec<&str> =
                        cond.params.iter().map(|x| x.name.text.as_str()).collect();
                    self.prop(&cond.body, &params);
                }
            }
            Target::Shared(n) => self.shared(n),
        }
    }

    fn theory(&mut self, t: &'p ResolvedTheory) {
        if self.first(format!("theory:{}", t.name)) {
            self.paths(&t.grants, &t.name);
        }
    }

    fn theory_def(&mut self, t: &'p ResolvedTheory, d: &str) {
        if !self.first(format!("theory:{}.{d}", t.name)) {
            return;
        }
        if let Some(def) = t.defs.get(d) {
            let params: Vec<&str> = def.params.iter().map(|x| x.name.text.as_str()).collect();
            let lex = Lexical {
                theory: Some(t),
                bridge: None,
            };
            self.expr(&def.body, lex, &params);
        }
    }

    fn bridge(&mut self, b: &'p ResolvedBridge) {
        if !self.first(format!("bridge:{}", b.name)) {
            return;
        }
        let theory = self.p.theories.get(&b.theory);
        if let Some(t) = theory {
            self.theory(t);
        }
        let lex = Lexical {
            theory,
            bridge: Some(b),
        };
        for arm in &b.arms {
            let binders: Vec<&str> = arm.binders.iter().map(|x| x.text.as_str()).collect();
            self.expr(&arm.body, lex, &binders);
        }
    }

    fn shared(&mut self, name: &str) {
        if !self.first(format!("shared:{name}")) {
            return;
        }
        let p = self.p;
        if let Some(n) = p.nuisances.get(name) {
            self.paths(&n.assuming, &n.name);
            self.expr(&n.prior, Lexical::default(), &[]);
        }
        if let Some(b) = p.bounded.get(name) {
            self.paths(&b.assuming, &b.name);
            self.expr(&b.bound, Lexical::default(), &["delta", &b.name]);
        }
    }

    fn observable(&mut self, name: &str) {
        if !self.first(format!("obs:{name}")) {
            return;
        }
        let p = self.p;
        let Some(obs) = p.observables.get(name) else {
            return;
        };
        let none = Lexical::default();
        for stage in &obs.stages {
            match &stage.node {
                Stage::Value(e) => self.expr(e, none, &[]),
                Stage::Transform { var, body } => self.expr(body, none, &[&var.text]),
                Stage::Shared { nuisance, along } => {
                    self.shared(&nuisance.dotted());
                    self.expr(along, none, &[]);
                }
                Stage::Bounded {
                    name: b,
                    bound,
                    along,
                } => {
                    self.expr(bound, none, &["delta", &b.text]);
                    self.expr(along, none, &[]);
                }
                Stage::Noise { model, assuming } => {
                    self.paths(assuming, name);
                    self.expr(model, none, &[]);
                }
                Stage::Select { predicate, .. } => self.expr(predicate, none, &["x"]),
                Stage::Conditioned {
                    requires,
                    valid_when,
                    ..
                } => {
                    self.paths(requires, name);
                    if let Some(e) = valid_when {
                        self.expr(e, none, &["predicted", "fiducial", "observed"]);
                    }
                }
                Stage::DerivedFrom(paths) => {
                    for path in paths {
                        if let Some(target) = resolve_global(p, &path.dotted()) {
                            self.target(target);
                        }
                    }
                }
                Stage::Assuming(paths) => self.paths(paths, name),
            }
        }
    }

    fn judges(&mut self, judges: &'p [Spanned<Judge>], by: &str) {
        let none = Lexical::default();
        for judge in judges {
            match &judge.node {
                Judge::At(bindings) | Judge::Witness(bindings) => {
                    for e in bindings.iter().flat_map(|b| b.value.exprs()) {
                        self.expr(e, none, &[]);
                    }
                }
                Judge::Accept(e) => self.expr(e, none, &["chi2", "pull", "p_value", "excess"]),
                Judge::Assuming(paths) => self.paths(paths, by),
                Judge::Expect { .. } => {}
            }
        }
    }

    fn obligation(&mut self, name: &str) {
        if !self.first(format!("obligation:{name}")) {
            return;
        }
        let p = self.p;
        if let Some(claim) = p.claims.get(name) {
            self.claim(claim);
        } else if let Some(compare) = p.compares.get(name) {
            self.compare(compare);
        }
    }

    fn claim(&mut self, claim: &'p ResolvedClaim) {
        self.seen.insert(format!("obligation:{}", claim.name));
        match &claim.goal {
            Goal::Relation {
                subject, condition, ..
            } => {
                self.expr(subject, Lexical::default(), &[]);
                self.expr(condition, Lexical::default(), &[]);
            }
            Goal::Prop(prop) => self.prop(prop, &[]),
        }
        self.judges(&claim.judges, &claim.name);
    }

    fn compare(&mut self, compare: &'p ResolvedCompare) {
        self.seen.insert(format!("obligation:{}", compare.name));
        let p = self.p;
        for obs in &compare.observed {
            self.observable(&obs.dotted());
        }
        self.expr(&compare.model, Lexical::default(), &[]);
        let mut theories = Vec::new();
        free_names(&compare.model, &mut Vec::new(), &mut |path, _| {
            if p.theories.contains_key(&path.dotted()) {
                theories.push(path.dotted());
            }
        });
        for t in theories {
            for b in p.bridges.values().filter(|b| {
                b.theory == t && compare.observed.iter().any(|o| o.dotted() == b.target)
            }) {
                self.bridge(b);
            }
        }
        self.judges(&compare.judges, &compare.name);
    }
}

fn invariant_targets<'p>(prop: &'p Prop, out: &mut Vec<&'p Path>) {
    match prop {
        Prop::Forall { body, .. } | Prop::Exists { body, .. } => invariant_targets(body, out),
        Prop::Invariant { target, .. } => out.push(target),
        Prop::Limit { .. } | Prop::Holds(_) => {}
    }
}

pub fn collect_claim_ledger<'p>(
    p: &'p ResolvedProgram,
    claim: &'p ResolvedClaim,
) -> AssumptionLedger {
    let mut closure = Closure::new(p);
    closure.claim(claim);
    closure.ledger
}

pub fn collect_compare_ledger<'p>(
    p: &'p ResolvedProgram,
    compare: &'p ResolvedCompare,
) -> AssumptionLedger {
    let mut closure = Closure::new(p);
    closure.compare(compare);
    closure.ledger
}
