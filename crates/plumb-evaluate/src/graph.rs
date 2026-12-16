pub(crate) mod empirical;
#[doc(hidden)]
pub use empirical::projections as empirical_projections;
#[doc(hidden)]
pub mod identity;
use crate::roles::{
    ModelReads, ModelRef, Owner, Plan, compare_plan, compare_reads, model_ref,
    standalone_bridge_grants,
};
pub use identity::OverlapRefusal;
pub use identity::audit_observation;
use identity::{Identity, overlap};
use plumb_syntax::ast::{Def, Expr, ExprKind, FitDecl, Goal, Judge, NameUse, Path, Prop, Stage};
use plumb_syntax::diag::{Code, Diagnostic, Label};
use plumb_syntax::ir::{
    ArtifactKind, ElaboratedProgram, LoadedArtifact, ResolvedBridge, ResolvedCompare,
    ResolvedCorrelation, ResolvedObservable, ResolvedProgram, ResolvedReduction, ResolvedTheory,
};
use plumb_syntax::span::Span;
use std::collections::{BTreeMap, BTreeSet, VecDeque};

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum Node {
    Module(String),
    Scope(SymbolId),
    Supersession(SymbolId),
    Def(String),
    Convention(String),
    Table(String),
    TheoryDef(String, String),
    TheoryParam(String, String),
    BridgeArm(String, String),
    Fit(String),
    Artifact(String),
    Observable(String),
    Obligation(String),
    Theory(String),
    Bridge(String),
    Reduction(String),
    ReductionArm(String, String),
}

impl Node {
    fn describe(&self) -> String {
        match self {
            Node::Module(m) => format!("module `{m}`"),
            Node::Scope((_, s)) => format!("scope `{s}`"),
            Node::Supersession((_, o)) => format!("supersession of `{o}`"),
            Node::Def(d) => format!("def `{d}`"),
            Node::Table(t) => format!("table `{t}`"),
            Node::Convention(c) => format!("convention `{c}`"),
            Node::TheoryParam(t, p) => format!("parameter `{t}.{p}`"),
            Node::TheoryDef(t, d) => format!("def `{t}.{d}`"),
            Node::BridgeArm(b, a) => format!("prediction arm `{b}.{a}`"),
            Node::Fit(k) => format!("fit `{k}`"),
            Node::Artifact(k) => format!("artifact `{k}`"),
            Node::Observable(o) => format!("observable `{o}`"),
            Node::Obligation(o) => format!("obligation `{o}`"),
            Node::Theory(t) => format!("theory `{t}`"),
            Node::Bridge(b) => format!("prediction `{b}`"),
            Node::Reduction(r) => format!("rule `{r}`"),
            Node::ReductionArm(r, a) => format!("rule arm `{r}.{a}`"),
        }
    }
}

/// What a free name in an expression refers to, in the evaluator's lookup order.
#[derive(Clone)]
pub enum Target<'p> {
    Node(Node),
    FitOutput(&'p FitDecl, Option<&'p str>),
    Artifact(&'p str),
    InlineTable(&'p str, Option<&'p str>),
    InlineRows(&'p str),
    Release(&'p str),
    Opaque(&'p Path),
    Theory(&'p ResolvedTheory),
    Bridge(&'p ResolvedBridge),
    Reduction(&'p ResolvedReduction),
    Condition(&'p str),
    Shared(&'p str),
    Premise(&'p str, &'p Path),
}

impl Target<'_> {
    /// The structural graph node a reference names: declarations with dependencies of their own.
    fn node(self) -> Option<Node> {
        match self {
            Target::Node(n) => Some(n),
            Target::FitOutput(fit, _) => Some(Node::Fit(fit.name.text.clone())),
            Target::InlineTable(name, _) => Some(Node::Table(name.into())),
            Target::Theory(t) => Some(Node::Theory(t.name.clone())),
            Target::Bridge(b) => Some(Node::Bridge(b.name.clone())),
            Target::Reduction(r) => Some(Node::Reduction(r.name.clone())),
            _ => None,
        }
    }
}

#[derive(Clone, Copy, Default)]
pub struct Lexical<'p> {
    pub theory: Option<&'p ResolvedTheory>,
    /// The bridge or reduction whose arm is being read.
    pub owner: Option<Owner<'p>>,
}

fn arm_node(owner: Owner<'_>, role: &str) -> Node {
    match owner {
        Owner::Bridge(b) => Node::BridgeArm(b.name.clone(), role.to_string()),
        Owner::Reduction(r) => Node::ReductionArm(r.name.clone(), role.to_string()),
    }
}

pub fn resolve<'p>(
    p: &'p ResolvedProgram,
    lex: Lexical<'p>,
    path: &Path,
    usage: NameUse<'p>,
) -> Option<Target<'p>> {
    if matches!(usage, NameUse::FoldShape | NameUse::FoldSource) {
        let name = path.dotted();
        return p
            .artifacts
            .get_key_value(&name)
            .map(|(k, _)| Target::Artifact(k))
            .or_else(|| {
                p.tables.get_key_value(&name).map(|(k, _)| {
                    if usage == NameUse::FoldShape {
                        Target::InlineRows(k)
                    } else {
                        Target::InlineTable(k, None)
                    }
                })
            });
    }
    // A role read in an arm is a sibling arm when its owner produces it; an input role of a reduction is
    // produced by whichever chain the comparison's plan picks.
    if let Some(role) = path.role_ref() {
        return lex
            .owner
            .filter(|owner| owner.arm(role).is_some())
            .map(|owner| Target::Node(arm_node(owner, role)));
    }
    match path.segments.as_slice() {
        [seg] => {
            let n = seg.text.as_str();
            if let Some(t) = lex.theory.filter(|_| !path.declaration) {
                if p.reads_parameter(t, n, usage == NameUse::Call) {
                    return Some(Target::Node(Node::TheoryParam(t.name.clone(), n.into())));
                }
                if t.defs.contains_key(n) {
                    return Some(Target::Node(Node::TheoryDef(t.name.clone(), n.into())));
                }
            }
            resolve_global(p, n).map(|target| match target {
                Target::InlineTable(name, _) => Target::InlineTable(name, usage.column()),
                target => target,
            })
        }
        [owner, member] => {
            if let Some(t) = p.theories.get(&owner.text)
                && t.params.iter().any(|param| param.name.text == member.text)
            {
                return Some(Target::Node(Node::TheoryParam(
                    t.name.clone(),
                    member.text.clone(),
                )));
            }
            if let Some(t) = p.theories.get(&owner.text)
                && t.defs.contains_key(&member.text)
            {
                return Some(Target::Node(Node::TheoryDef(
                    owner.text.clone(),
                    member.text.clone(),
                )));
            }
            if let Some(b) = p.bridges.get(&owner.text)
                && let Some(arm) = b.arms.iter().find(|a| a.leaf() == member.text)
            {
                return Some(Target::Node(Node::BridgeArm(
                    owner.text.clone(),
                    arm.label.dotted(),
                )));
            }
            if let Some((name, _)) = p.tables.get_key_value(&owner.text) {
                return Some(Target::InlineTable(name, None));
            }
            resolve_global(p, &path.dotted())
        }
        _ => resolve_global(p, &path.dotted()),
    }
}

pub(crate) fn resolve_global<'p>(p: &'p ResolvedProgram, n: &str) -> Option<Target<'p>> {
    if p.defs.contains_key(n) {
        Some(Target::Node(Node::Def(n.into())))
    } else if p.conventions.contains_key(n) {
        Some(Target::Node(Node::Convention(n.into())))
    } else if let Some((_, fit, member)) = p.fit_target(n) {
        Some(Target::FitOutput(&fit.decl, member))
    } else if p.observables.contains_key(n) {
        Some(Target::Node(Node::Observable(n.into())))
    } else if p.claims.contains_key(n) || p.compares.contains_key(n) {
        Some(Target::Node(Node::Obligation(n.into())))
    } else if let Some((name, _)) = p.releases.get_key_value(n) {
        Some(Target::Release(name))
    } else if let Some((name, _)) = p.artifacts.get_key_value(n) {
        Some(Target::Artifact(name))
    } else if let Some((name, _)) = p.tables.get_key_value(n) {
        Some(Target::InlineTable(name, None))
    } else if let Some(t) = p.theories.get(n) {
        Some(Target::Theory(t))
    } else if let Some(b) = p.bridges.get(n) {
        Some(Target::Bridge(b))
    } else if let Some(r) = p.reductions.get(n) {
        Some(Target::Reduction(r))
    } else if let Some((name, _)) = p.conditions.get_key_value(n) {
        Some(Target::Condition(name))
    } else if let Some((name, _)) = p.nuisances.get_key_value(n) {
        Some(Target::Shared(name))
    } else {
        p.bounded
            .get_key_value(n)
            .map(|(name, _)| Target::Shared(name))
    }
}

use plumb_syntax::ast::interval_endpoints;
pub(crate) use plumb_syntax::ast::{VALIDITY_LOCALS, free_names};

pub(crate) fn shared_expression<'p>(
    p: &'p ResolvedProgram,
    name: &str,
) -> Option<(&'p Expr, Vec<&'p str>)> {
    if let Some(n) = p.nuisances.get(name) {
        return Some((&n.prior, Vec::new()));
    }
    let b = p.bounded.get(name)?;
    Some((&b.bound, vec!["delta", &b.name]))
}

pub(crate) fn fit_controls(fit: &FitDecl) -> impl Iterator<Item = &Expr> {
    use plumb_syntax::ast::FitClause;
    fit.clauses.iter().flat_map(|clause| {
        match &clause.node {
            FitClause::Free(_, Some((lo, hi))) | FitClause::Valid(_, (lo, hi)) => {
                [Some(lo), Some(hi)]
            }
            FitClause::Projected {
                rounding: Some(bound),
                ..
            }
            | FitClause::Defect(bound) => [Some(bound), None],
            _ => [None, None],
        }
        .into_iter()
        .flatten()
    })
}

pub(crate) fn correlations<'p>(
    p: &'p ResolvedProgram,
    observed: &[Path],
    model: Option<String>,
) -> Vec<(&'p String, &'p ResolvedCorrelation)> {
    let mut pairs = Vec::new();
    if p.correlations.is_empty() {
        return pairs;
    }
    let operands: Vec<_> = observed
        .iter()
        .map(Path::dotted)
        .chain(model.filter(|m| p.observables.contains_key(m)))
        .collect();
    for (i, a) in operands.iter().enumerate() {
        pairs.extend(operands[..i].iter().filter_map(|b| p.correlation(a, b)));
    }
    pairs
}

// ---------------------------------------------------------------------------
// Structural cycles
// ---------------------------------------------------------------------------

#[derive(Default)]
struct Edges {
    out: BTreeMap<Node, Vec<(Node, Span)>>,
}

impl Edges {
    fn add(&mut self, from: &Node, to: Node, span: Span) {
        let list = self.out.entry(from.clone()).or_default();
        if !list.iter().any(|(t, _)| *t == to) {
            list.push((to, span));
        }
    }

    fn expr<'p>(
        &mut self,
        p: &'p ResolvedProgram,
        from: &Node,
        lex: Lexical<'p>,
        e: &'p Expr,
        locals: &[&str],
    ) {
        let mut locals = locals.to_vec();
        let mut found = Vec::new();
        plumb_syntax::ast::expression_names(e, &mut locals, false, &mut |path, call| {
            if let Some(n) = resolve(p, lex, path, call).and_then(Target::node) {
                found.push((n, path.span));
            }
        });
        for (n, span) in found {
            self.add(from, n, span);
        }
    }

    fn judges<'p>(
        &mut self,
        p: &'p ResolvedProgram,
        from: &Node,
        judges: &'p [plumb_syntax::span::Spanned<Judge>],
        accept_locals: &[&str],
    ) {
        for judge in judges {
            match &judge.node {
                Judge::At(bindings) | Judge::Witness(bindings) => {
                    for e in bindings.iter().flat_map(|b| b.value.exprs()) {
                        self.expr(p, from, Lexical::default(), e, &[]);
                    }
                }
                Judge::Accept(expr) => {
                    self.expr(p, from, Lexical::default(), expr, accept_locals);
                }
                Judge::Assuming(_) | Judge::Expect { .. } => {}
            }
        }
    }
}

fn structural_edges(p: &ResolvedProgram) -> Edges {
    let mut g = Edges::default();
    let none = Lexical::default();
    for (module, imports) in &p.module_imports {
        let from = Node::Module(module.clone());
        g.out.entry(from.clone()).or_default();
        for (target, span) in imports {
            g.add(&from, Node::Module(target.clone()), *span);
        }
    }
    for (name, table) in &p.tables {
        let from = Node::Table(name.clone());
        for cell in table.rows.iter().flat_map(|r| &r.cells) {
            g.expr(p, &from, none, cell, &[]);
        }
    }
    for (name, d) in &p.defs {
        if let Some(fixed) = &d.def.fixed {
            g.add(
                &Node::Def(name.clone()),
                Node::Observable(fixed.source.dotted()),
                fixed.source.span,
            );
        }
        let params: Vec<&str> = d.def.params.iter().map(|x| x.name.text.as_str()).collect();
        for expr in d.def.expressions() {
            g.expr(p, &Node::Def(name.clone()), none, expr, &params);
        }
    }
    for (name, c) in &p.conventions {
        g.expr(p, &Node::Convention(name.clone()), none, &c.value, &[]);
    }
    for (tname, t) in &p.theories {
        let lex = Lexical {
            theory: Some(t),
            owner: None,
        };
        let theory = Node::Theory(tname.clone());
        g.out.entry(theory.clone()).or_default();
        if let Some((parent, span)) = &t.extends
            && p.theories.contains_key(parent)
        {
            g.add(&theory, Node::Theory(parent.clone()), *span);
        }
        for param in &t.params {
            let from = Node::TheoryParam(tname.clone(), param.name.text.clone());
            g.add(&theory, from.clone(), param.name.span);
            if let Some((lo, hi)) = &param.bounds {
                g.expr(p, &from, none, lo, &[]);
                g.expr(p, &from, none, hi, &[]);
            }
        }
        for constraint in &t.constraints {
            g.expr(p, &theory, lex, &constraint.predicate, &[]);
        }
        for (dname, def) in &t.defs {
            let params: Vec<&str> = def.params.iter().map(|x| x.name.text.as_str()).collect();
            let from = Node::TheoryDef(tname.clone(), dname.clone());
            g.add(&theory, from.clone(), def.name.span);
            for expr in def.expressions() {
                g.expr(p, &from, lex, expr, &params);
            }
        }
    }
    for (bname, b) in &p.bridges {
        let lex = Lexical {
            theory: p.theories.get(&b.theory),
            owner: Some(Owner::Bridge(b)),
        };
        let bridge = Node::Bridge(bname.clone());
        g.out.entry(bridge.clone()).or_default();
        if let Some(t) = bridge_theory(p, b) {
            g.add(&bridge, Node::Theory(t.name.clone()), b.theory_span);
        }
        for arm in &b.arms {
            let binders: Vec<&str> = arm.binders.iter().map(|x| x.text.as_str()).collect();
            let from = Node::BridgeArm(bname.clone(), arm.label.dotted());
            g.add(&bridge, from.clone(), arm.label.span);
            g.expr(p, &from, lex, &arm.body, &binders);
            for shift in &arm.shared {
                if let Some((expr, locals)) = shared_expression(p, &shift.systematic.dotted()) {
                    g.expr(p, &from, none, expr, &locals);
                }
                g.expr(p, &from, Lexical::default(), &shift.along, &[]);
            }
        }
    }
    for (rname, r) in &p.reductions {
        let lex = Lexical {
            theory: None,
            owner: Some(Owner::Reduction(r)),
        };
        let reduction = Node::Reduction(rname.clone());
        g.out.entry(reduction.clone()).or_default();
        // A reduction depends on every reduction that produces one of its inputs.
        for input in &r.inputs {
            let role = input.dotted();
            for (upstream, _) in p.reductions.iter().filter(|(_, u)| u.arm(&role).is_some()) {
                g.add(&reduction, Node::Reduction(upstream.clone()), input.span);
            }
        }
        for arm in &r.arms {
            let binders: Vec<&str> = arm.binders.iter().map(|x| x.text.as_str()).collect();
            let from = Node::ReductionArm(rname.clone(), arm.label.dotted());
            g.add(&reduction, from.clone(), arm.label.span);
            g.expr(p, &from, lex, &arm.body, &binders);
        }
    }
    for (name, fit) in &p.fits {
        let f = &fit.decl;
        let node = Node::Fit(name.clone());
        let mut edge = |path: &Path| {
            let key = path.dotted();
            let target = if p.artifacts.contains_key(&key) {
                Some(Node::Artifact(key))
            } else {
                resolve_global(p, &key).and_then(Target::node)
            };
            if let Some(target) = target {
                g.add(&node, target, path.span);
            }
        };
        edge(&f.model);
        for o in &f.observed {
            edge(o);
        }
        for c in &f.clauses {
            if let plumb_syntax::ast::FitClause::Projected { basis: v, .. }
            | plumb_syntax::ast::FitClause::Pin(_, v) = &c.node
            {
                edge(v);
            }
        }
        for expr in fit_controls(f) {
            g.expr(p, &node, none, expr, &[]);
        }
        for (_, c) in correlations(p, &f.observed, None) {
            g.expr(p, &node, none, &c.cov, &[]);
        }
        for (expr, binder) in f.output_expressions(None) {
            g.expr(p, &node, none, expr, binder.as_slice());
        }
        g.judges(p, &node, &f.judges, &[f.parameter_name(), "chi2", "dof"]);
    }
    for (oname, obs) in &p.observables {
        let from = Node::Observable(oname.clone());
        for stage in &obs.stages {
            match &stage.node {
                Stage::Value(e) => g.expr(p, &from, none, e, &[]),
                Stage::Transform { var, body } => g.expr(p, &from, none, body, &[&var.text]),
                Stage::Shared { nuisance, along } => {
                    if let Some((expr, locals)) = shared_expression(p, &nuisance.dotted()) {
                        g.expr(p, &from, none, expr, &locals);
                    }
                    g.expr(p, &from, none, along, &[]);
                }
                Stage::Bounded { name, bound, along } => {
                    g.expr(p, &from, none, bound, &["delta", &name.text]);
                    g.expr(p, &from, none, along, &[]);
                }
                Stage::Noise { model, .. } => g.expr(p, &from, none, model, &[]),
                Stage::Select { predicate, mode } => {
                    g.expr(p, &from, none, predicate, mode.predicate_locals())
                }
                Stage::DerivedFrom(paths) => {
                    for path in paths {
                        if let Some(n) = resolve_global(p, &path.dotted()).and_then(Target::node) {
                            g.add(&from, n, path.span);
                        }
                    }
                }
                Stage::Conditioned {
                    valid_when: Some(predicate),
                    ..
                } => {
                    g.expr(p, &from, none, predicate, &VALIDITY_LOCALS);
                }
                Stage::Conditioned { .. } | Stage::Assuming(_) | Stage::NoNoise(_) => {}
                Stage::Supersedes { target, .. } => {
                    let target = symbol_id(p, &target.dotted());
                    let replacement = symbol_id(p, &obs.name);
                    if target != replacement {
                        g.add(
                            &Node::Supersession(target),
                            Node::Supersession(replacement),
                            stage.span,
                        );
                    }
                }
            }
        }
    }
    for (cname, cmp) in &p.compares {
        let from = Node::Obligation(cname.clone());
        for path in &cmp.observed {
            if let Some(target) = resolve_global(p, &path.dotted()).and_then(Target::node) {
                g.add(&from, target, path.span);
            }
        }
        g.expr(p, &from, none, &cmp.model, &[]);
        for (_, c) in correlations(p, &cmp.observed, Some(cmp.model_name())) {
            g.expr(p, &from, none, &c.cov, &[]);
        }
        let mut model = Vec::new();
        model_steps(p, compare_reads(p, None, cmp), true, cmp, &mut model);
        for step in model {
            match step.target {
                Target::Bridge(b) => g.add(&from, Node::Bridge(b.name.clone()), cmp.model.span),
                Target::Reduction(r) => {
                    g.add(&from, Node::Reduction(r.name.clone()), cmp.model.span);
                }
                _ => {}
            }
        }
        let statistics = cmp.accept_statistic_names();
        let locals: Vec<_> = statistics.iter().map(String::as_str).collect();
        g.judges(p, &from, &cmp.judges, &locals);
    }
    for (cname, claim) in &p.claims {
        let from = Node::Obligation(cname.clone());
        match &claim.goal {
            Goal::Relation {
                subject, condition, ..
            } => {
                g.expr(p, &from, none, subject, &[]);
                g.expr(p, &from, none, condition, &[]);
            }
            Goal::Prop(prop) => {
                plumb_syntax::ast::proposition_names(
                    prop,
                    &mut Vec::new(),
                    None,
                    &mut |path, usage| {
                        if let Some(node) = resolve(p, none, path, usage).and_then(Target::node) {
                            g.add(&from, node, path.span);
                        }
                    },
                );
            }
        }
        g.judges(p, &from, &claim.judges, &[]);
    }
    for scope in p.scopes.values() {
        let node = |key: &str| Node::Scope(symbol_id(p, key));
        for target in scope.shared_scopes() {
            g.add(&node(&scope.name), node(&target.dotted()), target.span);
        }
    }
    for scope in p.active_scopes() {
        for (name, after) in scope.dependencies() {
            let from = Node::Obligation(name);
            for dep in after {
                g.add(&from, Node::Obligation(dep.dotted()), dep.span);
            }
        }
    }
    g
}

/// Strongly connected components by Tarjan's algorithm on an explicit stack.
#[doc(hidden)]
pub fn tarjan(adj: &[Vec<usize>]) -> Vec<Vec<usize>> {
    const UNSEEN: usize = usize::MAX;
    let n = adj.len();
    let mut index = vec![UNSEEN; n];
    let mut low = vec![0; n];
    let mut on_stack = vec![false; n];
    let mut stack = Vec::new();
    let mut sccs = Vec::new();
    let mut next = 0;
    let mut call: Vec<(usize, usize)> = Vec::new();
    for root in 0..n {
        if index[root] != UNSEEN {
            continue;
        }
        index[root] = next;
        low[root] = next;
        next += 1;
        stack.push(root);
        on_stack[root] = true;
        call.push((root, 0));
        while let Some(&(v, i)) = call.last() {
            if let Some(&w) = adj[v].get(i) {
                if let Some(top) = call.last_mut() {
                    top.1 += 1;
                }
                if index[w] == UNSEEN {
                    index[w] = next;
                    low[w] = next;
                    next += 1;
                    stack.push(w);
                    on_stack[w] = true;
                    call.push((w, 0));
                } else if on_stack[w] {
                    low[v] = low[v].min(index[w]);
                }
                continue;
            }
            call.pop();
            if let Some(&(u, _)) = call.last() {
                low[u] = low[u].min(low[v]);
            }
            if low[v] == index[v] {
                let mut scc = Vec::new();
                while let Some(w) = stack.pop() {
                    on_stack[w] = false;
                    scc.push(w);
                    if w == v {
                        break;
                    }
                }
                scc.sort_unstable();
                sccs.push(scc);
            }
        }
    }
    sccs
}

/// Every import, definition, lineage and ordering cycle, one `P0330` per strongly connected component.
pub fn check_cycles(program: &ResolvedProgram) -> Vec<Diagnostic> {
    cycles_in(structural_edges(program))
}

pub fn discharge_cycles(program: &ElaboratedProgram) -> Vec<Diagnostic> {
    let p = &program.resolved;
    let mut edges = structural_edges(p);
    for (name, node, span) in p
        .claims
        .iter()
        .map(|(n, c)| (n, Node::Obligation(n.clone()), c.span))
        .chain(
            p.compares
                .iter()
                .map(|(n, c)| (n, Node::Obligation(n.clone()), c.span)),
        )
        .chain(
            p.fits
                .iter()
                .map(|(n, f)| (n, Node::Fit(n.clone()), f.span)),
        )
    {
        for supplier in crate::ledger::discharge_suppliers(program, name) {
            edges.add(&node, Node::Obligation(supplier), span);
        }
    }
    cycles_in(edges)
}

fn cycles_in(edges: Edges) -> Vec<Diagnostic> {
    let mut nodes: BTreeSet<Node> = BTreeSet::new();
    for (from, outs) in &edges.out {
        nodes.insert(from.clone());
        nodes.extend(outs.iter().map(|(t, _)| t.clone()));
    }
    let nodes: Vec<Node> = nodes.into_iter().collect();
    let id: BTreeMap<&Node, usize> = nodes.iter().enumerate().map(|(i, n)| (n, i)).collect();
    let mut adj: Vec<Vec<usize>> = vec![Vec::new(); nodes.len()];
    let mut spans: BTreeMap<(usize, usize), Span> = BTreeMap::new();
    for (from, outs) in &edges.out {
        let a = id[from];
        for (to, span) in outs {
            let b = id[to];
            adj[a].push(b);
            spans.entry((a, b)).or_insert(*span);
        }
    }
    for list in &mut adj {
        list.sort_unstable();
        list.dedup();
    }
    let mut sccs: Vec<Vec<usize>> = tarjan(&adj)
        .into_iter()
        .filter(|scc| scc.len() > 1 || adj[scc[0]].contains(&scc[0]))
        .collect();
    sccs.sort();
    sccs.into_iter()
        .map(|scc| cycle_diagnostic(&nodes, &adj, &spans, &scc))
        .collect()
}

fn cycle_diagnostic(
    nodes: &[Node],
    adj: &[Vec<usize>],
    spans: &BTreeMap<(usize, usize), Span>,
    scc: &[usize],
) -> Diagnostic {
    let members: BTreeSet<usize> = scc.iter().copied().collect();
    let start = scc[0];
    let mut parent: BTreeMap<usize, usize> = BTreeMap::new();
    let mut queue = VecDeque::from([start]);
    let mut last = start;
    'search: while let Some(v) = queue.pop_front() {
        for &w in &adj[v] {
            if !members.contains(&w) {
                continue;
            }
            if w == start {
                last = v;
                break 'search;
            }
            if let std::collections::btree_map::Entry::Vacant(slot) = parent.entry(w) {
                slot.insert(v);
                queue.push_back(w);
            }
        }
    }
    let mut path = vec![start];
    let mut at = last;
    while at != start {
        path.push(at);
        at = parent[&at];
    }
    path[1..].reverse();
    path.push(start);
    let hops: Vec<(usize, usize)> = path.windows(2).map(|w| (w[0], w[1])).collect();
    let text = path
        .iter()
        .map(|&i| nodes[i].describe())
        .collect::<Vec<_>>()
        .join(" -> ");
    let message = format!("dependency cycle: {text}");
    let mut diag = Diagnostic::syntax_error(
        Code::DependencyCycle,
        spans[&hops[0]],
        message,
        Code::DependencyCycle.explanation(),
    );
    for hop in &hops[1..] {
        diag.secondary.push(Label {
            span: spans[hop],
            text: format!(
                "{} depends on {}",
                nodes[hop.0].describe(),
                nodes[hop.1].describe()
            ),
        });
    }
    diag
}

// ---------------------------------------------------------------------------
// Canonical symbols
// ---------------------------------------------------------------------------

pub(crate) use plumb_syntax::ir::{SymbolId, symbol_id};

/// The symbol a name written inside `bridge` denotes, read in the module that declares the bridge.
pub(crate) fn bridge_ref(p: &ResolvedProgram, bridge: &ResolvedBridge, local: &str) -> SymbolId {
    if bridge.mixin.is_some() {
        return symbol_id(p, local);
    }
    let (module, _) = symbol_id(p, &bridge.name);
    let own = (module, local.to_string());
    if own.0 == "<entry>" || p.symbol_origins.get(local) == Some(&own) {
        return symbol_id(p, local);
    }
    if p.symbol_origins.values().any(|origin| *origin == own) {
        return own;
    }
    symbol_id(p, local)
}

pub(crate) fn prediction_grant_available(
    p: &ResolvedProgram,
    theory: Option<&ResolvedTheory>,
    bridge: &ResolvedBridge,
    grant: &Path,
) -> bool {
    let Some(theory) = theory else {
        return true;
    };
    if theory.relaxed.is_empty() {
        return true;
    }
    let id = symbol_id(p, &grant.dotted());
    !p.theory_chain(theory)
        .into_iter()
        .take_while(|level| !bridge_maps(p, bridge, &level.name))
        .any(|level| {
            level
                .relaxations
                .iter()
                .any(|path| symbol_id(p, &path.dotted()) == id)
        })
}

pub(crate) fn bridge_maps(p: &ResolvedProgram, bridge: &ResolvedBridge, theory: &str) -> bool {
    bridge_ref(p, bridge, &bridge.theory) == symbol_id(p, theory)
}

pub fn bridge_theory<'p>(
    p: &'p ResolvedProgram,
    bridge: &ResolvedBridge,
) -> Option<&'p ResolvedTheory> {
    let id = bridge_ref(p, bridge, &bridge.theory);
    if let Some(t) = p.theories.get(&bridge.theory)
        && symbol_id(p, &bridge.theory) == id
    {
        return Some(t);
    }
    p.theories
        .iter()
        .find(|(name, _)| symbol_id(p, name) == id)
        .map(|(_, t)| t)
}

// ---------------------------------------------------------------------------
// Static dependency walk
// ---------------------------------------------------------------------------

/// Return the definition's lexical scope and the instance supplying parameter
/// values. A sibling may call back into the selected model.
#[doc(hidden)]
pub fn member_binding<'p>(
    p: &ResolvedProgram,
    current: Option<&'p ResolvedTheory>,
    selected: Option<&'p ResolvedTheory>,
    owner: &'p ResolvedTheory,
    name: &str,
) -> (&'p ResolvedTheory, &'p ResolvedTheory) {
    let instance = p.member_instance(current, selected, owner);
    let lexical = if owner.defs.contains_key(name) {
        owner
    } else {
        instance
    };
    (lexical, instance)
}

#[derive(Clone, Copy, Default)]
pub(crate) struct Instances<'p> {
    current: Option<&'p ResolvedTheory>,
    selected: Option<&'p ResolvedTheory>,
}

pub(crate) type VisitKey<'p> = (String, Option<&'p str>, Option<&'p str>);

impl<'p> Instances<'p> {
    pub(crate) fn selected(theory: Option<&'p ResolvedTheory>) -> Self {
        Self {
            current: theory,
            selected: theory,
        }
    }

    pub(crate) fn or_theory(self, theory: &'p ResolvedTheory) -> Self {
        if self.current.is_some() {
            self
        } else {
            Self::selected(Some(theory))
        }
    }

    // Inherited predicates constrain the instance, even on a lexically selected definition.
    pub(crate) fn constraint_scope(self, declaring: &'p ResolvedTheory) -> Lexical<'p> {
        Lexical {
            theory: self.current.or(Some(declaring)),
            owner: None,
        }
    }

    pub(crate) fn key(self, node: String) -> VisitKey<'p> {
        (
            node,
            self.current.map(|t| t.name.as_str()),
            self.selected.map(|t| t.name.as_str()),
        )
    }

    fn resolve(
        self,
        p: &'p ResolvedProgram,
        lex: Lexical<'p>,
        path: &Path,
        usage: NameUse<'p>,
    ) -> Option<(Target<'p>, Self)> {
        let mut target = resolve(p, lex, path, usage)?;
        let next = match &target {
            Target::Node(Node::TheoryDef(owner, name) | Node::TheoryParam(owner, name)) => {
                let (lexical, current) =
                    member_binding(p, self.current, self.selected, &p.theories[owner], name);
                if lexical.name != *owner {
                    target = Target::Node(if lexical.defs.contains_key(name) {
                        Node::TheoryDef(lexical.name.clone(), name.clone())
                    } else {
                        Node::TheoryParam(lexical.name.clone(), name.clone())
                    });
                }
                Self {
                    current: Some(current),
                    ..self
                }
            }
            Target::Node(Node::Def(_) | Node::Convention(_)) | Target::InlineTable(..) => self,
            _ => Self::default(),
        };
        Some((target, next))
    }

    pub(crate) fn expression_targets<'l>(
        self,
        p: &'p ResolvedProgram,
        expr: &'p Expr,
        lex: Lexical<'p>,
        locals: &mut Vec<&'l str>,
        table: &dyn Fn(&Path) -> bool,
        mut visit: impl FnMut(Target<'p>, Self, NameUse<'p>),
    ) where
        'p: 'l,
    {
        plumb_syntax::ast::walk_expression_names(
            expr,
            locals,
            false,
            Some(table),
            &mut |path, usage| {
                if let Some((target, next)) = self.resolve(p, lex, path, usage) {
                    visit(target, next, usage);
                }
            },
        );
    }

    fn expr_steps(
        self,
        p: &'p ResolvedProgram,
        e: &'p Expr,
        lex: Lexical<'p>,
        locals: &[&str],
        counts: bool,
        out: &mut Vec<Step<'p>>,
    ) {
        self.expression_targets(
            p,
            e,
            lex,
            &mut locals.to_vec(),
            &|path| p.is_table_name(path, lex.theory),
            |target, instances, usage| {
                out.push(Step {
                    expression: Some(e),
                    target,
                    instances,
                    usage,
                    counts,
                })
            },
        );
    }
}

#[derive(Clone)]
struct Step<'p> {
    expression: Option<&'p Expr>,
    target: Target<'p>,
    instances: Instances<'p>,
    usage: NameUse<'p>,
    /// Whether reaching data through this edge makes the parent observable data-derived.
    counts: bool,
}

impl<'p> Step<'p> {
    fn direct(target: Target<'p>) -> Self {
        Self {
            expression: None,
            target,
            instances: Instances::default(),
            usage: NameUse::Value,
            counts: true,
        }
    }
}

fn expr_steps<'p>(
    p: &'p ResolvedProgram,
    e: &'p Expr,
    lex: Lexical<'p>,
    locals: &[&str],
    counts: bool,
    out: &mut Vec<Step<'p>>,
) {
    Instances::selected(lex.theory).expr_steps(p, e, lex, locals, counts, out);
}

fn shift_steps<'p>(
    p: &'p ResolvedProgram,
    arm: &'p plumb_syntax::ast::Arm,
    out: &mut Vec<Step<'p>>,
) {
    for shift in &arm.shared {
        expr_steps(p, &shift.along, Lexical::default(), &[], true, out);
        if let Some(target) = resolve_global(p, &shift.systematic.dotted()) {
            out.push(Step::direct(target));
        }
    }
}

fn prop_steps<'p>(
    p: &'p ResolvedProgram,
    prop: &'p Prop,
    locals: &[&'p str],
    out: &mut Vec<Step<'p>>,
) {
    let lex = Lexical::default();
    plumb_syntax::ast::proposition_names(
        prop,
        &mut locals.to_vec(),
        Some(&|path| p.is_table_name(path, None)),
        &mut |path, usage| {
            if let Some(target) = resolve(p, lex, path, usage) {
                out.push(Step {
                    usage,
                    ..Step::direct(target)
                });
            }
        },
    );
}

fn judge_steps<'p>(
    p: &'p ResolvedProgram,
    judges: &'p [plumb_syntax::span::Spanned<Judge>],
    accept_locals: &[&str],
    out: &mut Vec<Step<'p>>,
) {
    for judge in judges {
        match &judge.node {
            Judge::At(bindings) | Judge::Witness(bindings) => {
                for e in bindings.iter().flat_map(|b| b.value.exprs()) {
                    expr_steps(p, e, Lexical::default(), &[], true, out);
                }
            }
            Judge::Accept(expr) => {
                expr_steps(p, expr, Lexical::default(), accept_locals, true, out);
            }
            Judge::Assuming(_) | Judge::Expect { .. } => {}
        }
    }
}

fn model_expression_steps<'p>(
    p: &'p ResolvedProgram,
    cmp: &'p ResolvedCompare,
    out: &mut Vec<Step<'p>>,
) {
    let mut direct = Vec::new();
    expr_steps(p, &cmp.model, Lexical::default(), &[], true, &mut direct);
    out.extend(
        direct
            .into_iter()
            .filter(|step| !matches!(step.target, Target::Theory(_) | Target::Bridge(_))),
    );
    let theory = match model_ref(p, cmp) {
        Some(ModelRef::Theory(theory)) => Some(theory),
        Some(ModelRef::Bridge(bridge)) => bridge_theory(p, bridge),
        None => None,
    };
    if let Some(theory) = theory {
        let lex = Lexical {
            theory: Some(theory),
            owner: None,
        };
        for constraint in &theory.constraints {
            expr_steps(p, &constraint.predicate, lex, &[], true, out);
        }
    }
}

fn arm_steps<'p>(
    p: &'p ResolvedProgram,
    theory: Option<&'p ResolvedTheory>,
    arm: &'p plumb_syntax::ast::Arm,
    out: &mut Vec<Step<'p>>,
) {
    let lex = Lexical {
        theory,
        owner: None,
    };
    let binders: Vec<_> = arm.binders.iter().map(|x| x.text.as_str()).collect();
    expr_steps(p, &arm.body, lex, &binders, true, out);
    shift_steps(p, arm, out);
}

fn compare_judge_steps<'p>(
    p: &'p ResolvedProgram,
    cmp: &'p ResolvedCompare,
    out: &mut Vec<Step<'p>>,
) {
    let statistics = cmp.accept_statistic_names();
    let locals: Vec<_> = statistics.iter().map(String::as_str).collect();
    judge_steps(p, &cmp.judges, &locals, out);
}

/// The model side of a comparison: the model expression, a named theory only through the bridges and
/// reductions that produce the observations' roles (with the defs the theory supplies to an inherited
/// bridge), `at` binding and `accept` threshold.
fn model_steps<'p>(
    p: &'p ResolvedProgram,
    reads: ModelReads<'p>,
    declaration_edges: bool,
    cmp: &'p ResolvedCompare,
    out: &mut Vec<Step<'p>>,
) {
    model_expression_steps(p, cmp, out);
    let add_owners = |owners: Vec<Owner<'p>>, out: &mut Vec<_>| {
        out.extend(owners.into_iter().map(|owner| {
            Step::direct(match owner {
                Owner::Bridge(b) => Target::Bridge(b),
                Owner::Reduction(r) => Target::Reduction(r),
            })
        }));
    };
    match reads {
        // Static cycle diagnostics use declaration edges before axes are loaded.
        ModelReads::Planned(plan) if declaration_edges => add_owners(plan.owners(), out),
        ModelReads::Planned(plan) => {
            if let Some(t) = plan.theory {
                out.extend(
                    t.grants
                        .iter()
                        .map(|g| Step::direct(Target::Premise(&t.name, g))),
                );
            }
            for (_, lo, hi) in crate::ledger::default_boxes(p, cmp, &plan) {
                for bound in [lo, hi] {
                    expr_steps(p, bound, Lexical::default(), &[], true, out);
                }
            }
            for (grant, by) in plan.grants() {
                out.push(Step::direct(Target::Premise(by, grant)));
            }
            for owner in plan.owners() {
                let theory = match owner {
                    Owner::Bridge(_) => plan.theory,
                    Owner::Reduction(r) => {
                        out.extend(
                            r.requires
                                .iter()
                                .map(|g| Step::direct(Target::Premise(&r.name, g))),
                        );
                        None
                    }
                };
                for arm in plan.arms_of(owner) {
                    arm_steps(p, theory, arm, out);
                }
            }
        }
        ModelReads::Possible {
            owners,
            theory_defs,
        } => {
            add_owners(owners, out);
            for (theory, def) in theory_defs {
                out.push(Step::direct(Target::Node(Node::TheoryDef(
                    theory.name.clone(),
                    def.to_string(),
                ))));
            }
        }
    }
    compare_judge_steps(p, cmp, out);
}

pub(super) fn has_structured_predictions<'p>(p: &'p ResolvedProgram, plan: &Plan<'p>) -> bool {
    let mut pending = Vec::new();
    let mut seen = BTreeSet::new();
    for owner in plan.owners() {
        let theory = match owner {
            Owner::Bridge(_) => plan.theory,
            Owner::Reduction(_) => None,
        };
        for arm in plan.arms_of(owner) {
            let binders = arm.binders.iter().map(|b| b.text.as_str()).collect();
            pending.push((&arm.body, theory, binders));
        }
    }
    while let Some((body, theory, mut locals)) = pending.pop() {
        // Specialized copies of one definition share its spans.
        if !seen.insert((std::ptr::from_ref(body), theory.map(|t| &t.name))) {
            continue;
        }
        if body.any_subexpression(&|expr| match &expr.kind {
            ExprKind::Array(_) | ExprKind::Subscript { .. } => true,
            ExprKind::Call { callee, args } => callee
                .builtin_ref()
                .and_then(|n| plumb_syntax::ast::InterpolationCall::parse(n, args))
                .is_some(),
            _ => false,
        }) {
            return true;
        }
        let mut row_access = false;
        plumb_syntax::ast::expression_names(body, &mut locals, false, &mut |path, usage| {
            match resolve(
                p,
                Lexical {
                    theory,
                    owner: None,
                },
                path,
                usage,
            ) {
                Some(Target::Artifact(_))
                    if matches!(usage, NameUse::TableColumn(_) | NameUse::Value) =>
                {
                    row_access = true;
                }
                Some(Target::Node(Node::Def(name))) => {
                    let def = &p.defs[&name].def;
                    for expr in def.expressions() {
                        pending.push((
                            expr,
                            None,
                            def.params.iter().map(|p| p.name.text.as_str()).collect(),
                        ));
                    }
                }
                Some(Target::Node(Node::TheoryDef(theory, name))) => {
                    let theory = &p.theories[&theory];
                    let def = &theory.defs[&name];
                    for expr in def.expressions() {
                        pending.push((
                            expr,
                            Some(theory),
                            def.params.iter().map(|p| p.name.text.as_str()).collect(),
                        ));
                    }
                }
                Some(Target::Node(Node::Convention(name))) => {
                    pending.push((&p.conventions[&name].value, None, Vec::new()));
                }
                _ => {}
            }
        });
        if row_access {
            return true;
        }
    }
    false
}

fn covariance_steps<'p>(
    p: &'p ResolvedProgram,
    observed: &[Path],
    model: Option<String>,
    out: &mut Vec<Step<'p>>,
) {
    for (_, c) in correlations(p, observed, model) {
        expr_steps(p, &c.cov, Lexical::default(), &[], false, out);
    }
}

fn compare_steps<'p>(
    p: &'p ResolvedProgram,
    program: Option<&ElaboratedProgram>,
    cmp: &'p ResolvedCompare,
    out: &mut Vec<Step<'p>>,
) {
    observed_steps(p, cmp, out);
    covariance_steps(p, &cmp.observed, Some(cmp.model_name()), out);
    model_steps(
        p,
        compare_reads(p, program, cmp),
        program.is_none(),
        cmp,
        out,
    );
}

fn observed_steps<'p>(p: &'p ResolvedProgram, cmp: &ResolvedCompare, out: &mut Vec<Step<'p>>) {
    for path in &cmp.observed {
        let Some(target) = resolve_global(p, &path.dotted()) else {
            continue;
        };
        out.push(Step::direct(target));
    }
}

fn fit_decision_steps<'p>(p: &'p ResolvedProgram, fit: &'p FitDecl, out: &mut Vec<Step<'p>>) {
    covariance_steps(p, &fit.observed, None, out);
    for expr in fit_controls(fit) {
        expr_steps(p, expr, Lexical::default(), &[], false, out);
    }
    judge_steps(p, &fit.judges, &[fit.parameter_name(), "chi2", "dof"], out);
}

fn fit_input_steps<'p>(
    p: &'p ResolvedProgram,
    fit: &'p FitDecl,
    identity: bool,
    out: &mut Vec<Step<'p>>,
) {
    for path in fit.observations_with_pins() {
        if let Some(target) = resolve_global(p, &path.dotted()) {
            out.push(Step::direct(target));
        }
    }
    if !identity {
        fit_decision_steps(p, fit, out);
    }
}

fn fit_output_steps<'p>(
    p: &'p ResolvedProgram,
    fit: &'p FitDecl,
    member: Option<&'p str>,
    out: &mut Vec<Step<'p>>,
) {
    for (expr, binder) in fit.output_expressions(member) {
        expr_steps(p, expr, Lexical::default(), binder.as_slice(), true, out);
    }
}

fn obligation_steps<'p>(
    p: &'p ResolvedProgram,
    program: Option<&ElaboratedProgram>,
    name: &str,
    out: &mut Vec<Step<'p>>,
) {
    if let Some((_, fit, member)) = p.fit_target(name) {
        fit_input_steps(p, &fit.decl, false, out);
        fit_output_steps(p, &fit.decl, member, out);
    } else if let Some(cmp) = p.compares.get(name) {
        compare_steps(p, program, cmp, out);
    } else if let Some(claim) = p.claims.get(name) {
        match &claim.goal {
            Goal::Relation {
                subject, condition, ..
            } => {
                expr_steps(p, subject, Lexical::default(), &[], true, out);
                expr_steps(p, condition, Lexical::default(), &[], true, out);
            }
            Goal::Prop(prop) => prop_steps(p, prop, &[], out),
        }
        judge_steps(p, &claim.judges, &[], out);
    }
}

/// The visit key of a node with dependencies, or `None` for a leaf or a dangling reference.
fn node_key<'p>(p: &ResolvedProgram, step: &Step<'p>) -> Option<VisitKey<'p>> {
    Some(step.instances.key(match &step.target {
        Target::Node(Node::Observable(o)) if p.observables.contains_key(o) => format!("obs:{o}"),
        Target::Node(Node::Def(d)) if p.defs.contains_key(d) => format!("def:{d}"),
        Target::Node(Node::Convention(c)) if p.conventions.contains_key(c) => {
            format!("convention:{c}")
        }
        Target::Node(Node::TheoryDef(t, d))
            if p.theories.get(t).is_some_and(|t| t.defs.contains_key(d)) =>
        {
            format!("theory:{t}.{d}")
        }
        Target::Node(Node::BridgeArm(b, a))
            if p.bridges.get(b).is_some_and(|b| b.arm(a).is_some()) =>
        {
            format!("bridge:{b}.{a}")
        }
        Target::Node(Node::ReductionArm(r, a))
            if p.reductions.get(r).is_some_and(|r| r.arm(a).is_some()) =>
        {
            format!("reduction:{r}.{a}")
        }
        Target::Reduction(r) => format!("reduction:{}", r.name),
        Target::FitOutput(fit, member) => format!("output:{}:{member:?}", fit.name.text),
        Target::Node(Node::Fit(o)) => format!("fit:{o}"),
        Target::Node(Node::Obligation(o)) => format!("obligation:{o}"),
        Target::Condition(c) => format!("condition:{c}"),
        Target::InlineTable(name, None) => format!("table:{name}"),
        Target::InlineTable(name, Some(column)) => format!("table:{name}[{column:?}]"),
        Target::Theory(t) => format!("theory:{}", t.name),
        Target::Bridge(b) => format!("bridge:{}", b.name),
        Target::Shared(s) if p.nuisances.contains_key(*s) || p.bounded.contains_key(*s) => {
            format!("shared:{s}")
        }
        _ => return None,
    }))
}

// Lineage also records data leaves. A forecast can depend on a raw table
// without consuming a named observation or an included systematic.
fn dependency_key<'p>(p: &ResolvedProgram, step: &Step<'p>) -> Option<VisitKey<'p>> {
    Some(step.instances.key(match &step.target {
        Target::Artifact(a) if p.artifacts.contains_key(*a) => format!("artifact:{a}"),
        Target::InlineRows(t) => format!("rows:{t}"),
        Target::Release(r) => format!("release:{r}"),
        _ => return node_key(p, step),
    }))
}

// These expressions affect the decision even when they supply no measured centre.
fn decision_stage_steps<'p>(p: &'p ResolvedProgram, stage: &'p Stage, out: &mut Vec<Step<'p>>) {
    let none = Lexical::default();
    match stage {
        Stage::Shared { nuisance, along } => {
            if let Some(target) = resolve_global(p, &nuisance.dotted()) {
                out.push(Step {
                    counts: false,
                    ..Step::direct(target)
                });
            }
            expr_steps(p, along, none, &[], false, out);
        }
        Stage::Bounded { name, bound, along } => {
            expr_steps(p, bound, none, &["delta", &name.text], false, out);
            expr_steps(p, along, none, &[], false, out);
        }
        Stage::Noise { model, .. } => expr_steps(p, model, none, &[], false, out),
        Stage::Select { predicate, mode } => {
            expr_steps(p, predicate, none, mode.predicate_locals(), false, out);
        }
        Stage::Conditioned {
            valid_when: Some(predicate),
            ..
        } => {
            expr_steps(p, predicate, none, &VALIDITY_LOCALS, false, out);
        }
        Stage::Conditioned { .. }
        | Stage::Value(_)
        | Stage::Transform { .. }
        | Stage::DerivedFrom(_)
        | Stage::Assuming(_)
        | Stage::NoNoise(_)
        | Stage::Supersedes { .. } => {}
    }
}

fn children<'p>(
    p: &'p ResolvedProgram,
    program: Option<&ElaboratedProgram>,
    step: &Step<'p>,
    identity: bool,
) -> Vec<Step<'p>> {
    let none = Lexical::default();
    let mut out = Vec::new();
    match &step.target {
        Target::FitOutput(fit, member) => {
            out.push(Step::direct(Target::Node(Node::Fit(fit.name.text.clone()))));
            fit_output_steps(p, fit, *member, &mut out);
        }
        Target::Node(Node::Observable(o)) => {
            let Some(obs) = p.observables.get(o) else {
                return out;
            };
            if let Some((_, fit, member)) = p.fit_target(o) {
                out.push(Step::direct(Target::FitOutput(&fit.decl, member)));
                return out;
            }
            for stage in &obs.stages {
                match &stage.node {
                    Stage::Value(e) => expr_steps(p, e, none, &[], true, &mut out),
                    Stage::Transform { var, body } => {
                        expr_steps(p, body, none, &[&var.text], true, &mut out);
                    }
                    Stage::Noise { model, .. } if identity => {
                        for endpoint in interval_endpoints(model) {
                            expr_steps(p, endpoint, none, &[], true, &mut out);
                        }
                    }
                    Stage::DerivedFrom(paths) => {
                        for path in paths {
                            let name = path.dotted();
                            if let Some(target) = resolve_global(p, &name).or_else(|| {
                                name.starts_with("benchmark.")
                                    .then_some(Target::Opaque(path))
                            }) {
                                out.push(Step {
                                    counts: false,
                                    ..Step::direct(target)
                                });
                            }
                        }
                    }
                    _ if !identity => decision_stage_steps(p, &stage.node, &mut out),
                    _ => {}
                }
            }
        }
        Target::InlineTable(name, column) => {
            for cell in p.tables[*name].cells(*column) {
                step.instances
                    .expr_steps(p, cell, none, &[], true, &mut out);
            }
        }
        Target::Node(Node::Def(d)) => {
            let def = &p.defs[d].def;
            if let Some(fixed) = &def.fixed {
                out.push(Step::direct(Target::Node(Node::Observable(
                    fixed.source.dotted(),
                ))));
                out.push(Step {
                    counts: false,
                    ..Step::direct(Target::Premise(&def.name.text, &fixed.premise))
                });
            }
            let params: Vec<&str> = def.params.iter().map(|x| x.name.text.as_str()).collect();
            for expr in def.expressions() {
                step.instances
                    .expr_steps(p, expr, none, &params, true, &mut out);
            }
        }
        Target::Node(Node::Convention(c)) => {
            step.instances
                .expr_steps(p, &p.conventions[c].value, none, &[], true, &mut out);
        }
        Target::Node(Node::TheoryDef(t, d)) => {
            let theory = &p.theories[t];
            let def = &theory.defs[d];
            let instances = step.instances.or_theory(theory);
            let params: Vec<&str> = def.params.iter().map(|x| x.name.text.as_str()).collect();
            let lex = Lexical {
                theory: Some(theory),
                owner: None,
            };
            if !identity {
                let domain = instances.constraint_scope(theory);
                for constraint in &theory.constraints {
                    instances.expr_steps(p, &constraint.predicate, domain, &[], false, &mut out);
                }
            }
            for expr in def.expressions() {
                instances.expr_steps(p, expr, lex, &params, true, &mut out);
            }
        }
        Target::Node(Node::BridgeArm(b, a)) => {
            let bridge = &p.bridges[b];
            if let Some(arm) = bridge.arm(a) {
                let binders: Vec<&str> = arm.binders.iter().map(|x| x.text.as_str()).collect();
                let lex = Lexical {
                    theory: bridge_theory(p, bridge),
                    owner: Some(Owner::Bridge(bridge)),
                };
                expr_steps(p, &arm.body, lex, &binders, true, &mut out);
                shift_steps(p, arm, &mut out);
            }
        }
        Target::Node(Node::ReductionArm(r, a)) => {
            let reduction = &p.reductions[r];
            if let Some(arm) = reduction.arm(a) {
                let binders: Vec<&str> = arm.binders.iter().map(|x| x.text.as_str()).collect();
                let lex = Lexical {
                    theory: None,
                    owner: Some(Owner::Reduction(reduction)),
                };
                expr_steps(p, &arm.body, lex, &binders, true, &mut out);
            }
        }
        Target::Node(Node::Fit(o)) => fit_input_steps(p, &p.fits[o].decl, identity, &mut out),
        Target::Node(Node::Obligation(o)) => obligation_steps(p, program, o, &mut out),
        Target::Condition(c) => {
            let cond = &p.conditions[*c];
            let params: Vec<&str> = cond.params.iter().map(|x| x.name.text.as_str()).collect();
            prop_steps(p, &cond.body, &params, &mut out);
        }
        Target::Theory(t) => {
            let lex = Lexical {
                theory: Some(t),
                owner: None,
            };
            for constraint in &t.constraints {
                expr_steps(p, &constraint.predicate, lex, &[], true, &mut out);
            }
            for d in t.defs.keys() {
                out.push(Step::direct(Target::Node(Node::TheoryDef(
                    t.name.clone(),
                    d.clone(),
                ))));
            }
        }
        Target::Bridge(b) => {
            for arm in &b.arms {
                out.push(Step::direct(Target::Node(Node::BridgeArm(
                    b.name.clone(),
                    arm.label.dotted(),
                ))));
            }
        }
        Target::Reduction(r) => {
            for arm in &r.arms {
                out.push(Step::direct(Target::Node(Node::ReductionArm(
                    r.name.clone(),
                    arm.label.dotted(),
                ))));
            }
        }
        Target::Artifact(a) if !identity => {
            for included in &p.artifacts[*a].includes {
                if let Some(target @ Target::Shared(_)) = resolve_global(p, &included.dotted()) {
                    out.push(Step {
                        counts: false,
                        ..Step::direct(target)
                    });
                }
            }
        }
        Target::Shared(s) => {
            if let Some((expr, locals)) = shared_expression(p, s) {
                expr_steps(p, expr, none, &locals, false, &mut out);
            }
        }
        _ => {}
    }
    out
}

// ---------------------------------------------------------------------------
// Obligation lineage
// ---------------------------------------------------------------------------

pub(crate) fn prediction_guard<'p>(
    p: &'p ResolvedProgram,
    plan: &crate::roles::Plan<'p>,
) -> Option<&'p Def> {
    if !p.has_def_guards() {
        return None;
    }
    let mut todo = Vec::new();
    for owner in plan.owners() {
        let lex = Lexical {
            theory: match owner {
                Owner::Bridge(_) => plan.theory,
                Owner::Reduction(_) => None,
            },
            owner: None,
        };
        for arm in plan.arms_of(owner) {
            for binders in plan.arm_locals(arm) {
                expr_steps(p, &arm.body, lex, &binders, true, &mut todo);
            }
        }
    }
    let mut seen = BTreeSet::new();
    while let Some(step) = todo.pop() {
        let def = match &step.target {
            Target::Node(Node::Def(name)) => Some(&p.defs[name].def),
            Target::Node(Node::TheoryDef(theory, member)) => Some(&p.theories[theory].defs[member]),
            Target::InlineTable(_, _) | Target::Node(Node::Convention(_)) => None,
            _ => continue,
        };
        if let Some(def) = def.filter(|def| def.guard.is_some()) {
            return Some(def);
        }
        if let Some(key) = node_key(p, &step)
            && seen.insert(key)
        {
            todo.extend(children(p, None, &step, false));
        }
    }
    None
}

/// Claims and comparisons an obligation consumes through everything it reads: observable `value` and
/// `derived from` lineage, defs, conventions, theory defs, bridges and `at` bindings.
pub fn derived_upstreams(program: &ElaboratedProgram, obligation: &str) -> BTreeSet<String> {
    upstreams(program, obligation, None).into_keys().collect()
}

pub fn compare_upstreams(
    program: &ElaboratedProgram,
    compare: &ResolvedCompare,
) -> BTreeSet<String> {
    upstreams(program, &compare.name, Some(compare))
        .into_keys()
        .collect()
}

/// Schedule the fit once, but remember which projections supply the evidence.
pub fn upstreams(
    program: &ElaboratedProgram,
    obligation: &str,
    compare: Option<&ResolvedCompare>,
) -> BTreeMap<String, BTreeSet<String>> {
    let p = &program.resolved;
    let mut todo = Vec::new();
    if let Some(compare) = compare {
        compare_steps(p, Some(program), compare, &mut todo);
    } else {
        obligation_steps(p, Some(program), obligation, &mut todo);
    }
    let mut seen = BTreeSet::new();
    let mut out: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    while let Some(step) = todo.pop() {
        if let Target::FitOutput(fit, member) = &step.target {
            let name = &fit.name.text;
            if name != obligation {
                let key = member.map_or_else(|| name.clone(), |id| format!("{name}.{id}"));
                out.entry(name.clone()).or_default().insert(key);
            }
            continue;
        }
        if let Target::Node(Node::Obligation(o) | Node::Fit(o)) = &step.target {
            if o != obligation {
                out.entry(o.clone()).or_default();
            }
            continue;
        }
        if let Some(key) = dependency_key(p, &step)
            && seen.insert(key)
        {
            todo.extend(children(p, Some(program), &step, false));
        }
    }
    out
}

/// The observables `roots`, then every declaration they descend from through observable stages,
/// theories (with their defs), bridges (with their theory and arms), claims, comparisons,
/// defs and conventions.
pub fn lineage<'p>(program: &'p ElaboratedProgram, roots: &[&str]) -> Vec<Target<'p>> {
    let p = &program.resolved;
    let todo = roots
        .iter()
        .rev()
        .filter_map(|r| resolve_global(p, r))
        .map(Step::direct)
        .collect();
    lineage_from(program, todo, false)
}

/// Observations used to set a decision, in addition to the data being compared. A grant
/// attached to a model helper is not itself a `conditioned on` requirement.
pub(crate) fn decision_inputs<'p>(
    program: &'p ElaboratedProgram,
    compare: &'p ResolvedCompare,
    plan: Option<&Plan<'p>>,
    roles: &[String],
) -> Vec<Target<'p>> {
    let p = &program.resolved;
    let mut steps = Vec::new();
    if let Some(fit) = p.fits.get(&compare.name) {
        let fit = &fit.decl;
        fit_decision_steps(p, fit, &mut steps);
        if let Some(offset) = &fit.offset {
            expr_steps(p, offset, Lexical::default(), &[], false, &mut steps);
        }
    } else {
        model_expression_steps(p, compare, &mut steps);
        compare_judge_steps(p, compare, &mut steps);
        covariance_steps(p, &compare.observed, Some(compare.model_name()), &mut steps);
        if let Some(plan) = plan {
            let producers = plan.closure_producers(roles);
            for (_, lo, hi) in crate::ledger::default_boxes_for(p, compare, plan, Some(&producers))
            {
                for bound in [lo, hi] {
                    expr_steps(p, bound, Lexical::default(), &[], false, &mut steps);
                }
            }
            for producer in producers {
                let theory = match producer.owner {
                    Owner::Bridge(_) => plan.theory,
                    Owner::Reduction(_) => None,
                };
                arm_steps(p, theory, producer.arm, &mut steps);
            }
        }
    }
    let todo = steps.into_iter().rev().collect();
    lineage_from(program, todo, false)
        .into_iter()
        .filter(|t| match t {
            Target::Node(Node::Observable(name)) => p.observables[name]
                .stages
                .iter()
                .any(|s| matches!(s.node, Stage::Conditioned { .. })),
            _ => false,
        })
        .collect()
}

pub(crate) fn forecast_inputs<'p>(
    program: &'p ElaboratedProgram,
    plan: &Plan<'p>,
) -> Vec<Target<'p>> {
    let p = &program.resolved;
    let mut steps = Vec::new();
    for (_, producer) in plan.producers() {
        let theory = match producer.owner {
            Owner::Bridge(_) => plan.theory,
            Owner::Reduction(_) => None,
        };
        arm_steps(p, theory, producer.arm, &mut steps);
    }
    if let Some(t) = plan.theory {
        for param in &t.params {
            if let Some((lo, hi)) = &param.bounds {
                for bound in [lo, hi] {
                    expr_steps(p, bound, Lexical::default(), &[], false, &mut steps);
                }
            }
        }
        for c in &t.constraints {
            expr_steps(
                p,
                &c.predicate,
                Lexical {
                    theory: Some(t),
                    owner: None,
                },
                &[],
                false,
                &mut steps,
            );
        }
    }
    lineage_from(program, steps, false)
}

fn lineage_from<'p>(
    program: &'p ElaboratedProgram,
    mut todo: Vec<Step<'p>>,
    identity: bool,
) -> Vec<Target<'p>> {
    let p = &program.resolved;
    let mut seen = BTreeSet::new();
    let mut out = Vec::new();
    while let Some(step) = todo.pop() {
        let target = &step.target;
        if matches!(target, Target::Premise(..)) {
            out.push(step.target);
            continue;
        }
        let Some(key) = dependency_key(p, &step) else {
            continue;
        };
        if !seen.insert(key) {
            continue;
        }
        let mut next = Vec::new();
        match target {
            Target::Node(Node::Obligation(name)) if p.compares.contains_key(name) => {
                let compare = &p.compares[name];
                observed_steps(p, compare, &mut next);
                if !identity {
                    covariance_steps(p, &compare.observed, Some(compare.model_name()), &mut next);
                }
                let reads = match compare_plan(p, Some(program), compare) {
                    Some(Ok(plan)) => ModelReads::Planned(plan),
                    _ => ModelReads::Possible {
                        owners: Vec::new(),
                        theory_defs: Vec::new(),
                    },
                };
                model_steps(p, reads, false, compare, &mut next);
            }
            other => {
                match other {
                    Target::Node(Node::TheoryDef(t, _)) => next.extend(
                        p.theories[t]
                            .grants
                            .iter()
                            .map(|g| Step::direct(Target::Premise(&p.theories[t].name, g))),
                    ),
                    Target::Node(Node::BridgeArm(b, _)) => {
                        next.push(Step::direct(Target::Bridge(&p.bridges[b])))
                    }
                    Target::Node(Node::ReductionArm(r, _)) => {
                        next.push(Step::direct(Target::Reduction(&p.reductions[r])));
                    }
                    Target::Bridge(b) => {
                        next.extend(bridge_theory(p, b).map(Target::Theory).map(Step::direct));
                        next.extend(
                            standalone_bridge_grants(program, b)
                                .into_iter()
                                .map(|grant| Step::direct(Target::Premise(&b.name, grant))),
                        );
                    }
                    _ => {}
                }
                next.extend(children(p, Some(program), &step, identity));
            }
        }
        todo.extend(next.into_iter().rev());
        out.push(step.target);
    }
    out
}

// ---------------------------------------------------------------------------
// Primitive data leaves
// ---------------------------------------------------------------------------

pub use plumb_syntax::ir::{DataLeaf, LiteralOriginKind};

struct Frame<'p> {
    key: Option<(VisitKey<'p>, bool)>,
    literal: Option<String>,
    steps: Vec<Step<'p>>,
    next: usize,
    reached: bool,
    counts: bool,
}

struct Leaves<'p> {
    stochastic_only: bool,
    has_fixed: bool,
    prog: &'p ElaboratedProgram,
    p: &'p ResolvedProgram,
    matching: Option<&'p Identity>,
    memo: BTreeMap<(VisitKey<'p>, bool), bool>,
    out: Identity,
}

fn varies(expr: &Expr, parameters: &BTreeSet<&str>) -> bool {
    use plumb_syntax::ast::BinOp;
    let zero = |e: &Expr| match &e.kind {
        ExprKind::Number(n) | ExprKind::Quantity { value: n, .. } => {
            n.digits.bytes().all(|c| c == b'0')
        }
        _ => false,
    };
    let same = |a: &Expr, b: &Expr| {
        plumb_syntax::parser::expr_text(a, 0) == plumb_syntax::parser::expr_text(b, 0)
    };
    match &expr.kind {
        ExprKind::Let { var, value, body } => {
            let mut active = parameters.clone();
            if varies(value, parameters) {
                active.insert(&var.text);
            } else {
                active.remove(var.text.as_str());
            }
            varies(body, &active)
        }
        ExprKind::Unary { operand, .. } => varies(operand, parameters),
        ExprKind::Binary { op, lhs, rhs } => match op {
            BinOp::Mul if zero(lhs) || zero(rhs) => false,
            BinOp::Pow if zero(rhs) => false,
            BinOp::Sub | BinOp::Div if same(lhs, rhs) => false,
            _ => varies(lhs, parameters) || varies(rhs, parameters),
        },
        ExprKind::If { guard, yes, no } => {
            varies(yes, parameters)
                || (!same(yes, no) && (varies(no, parameters) || varies(guard, parameters)))
        }
        ExprKind::Call { callee, args } => {
            parameters.contains(callee.dotted().as_str())
                || args.iter().any(|a| varies(&a.value, parameters))
        }
        _ => {
            let mut read = false;
            plumb_syntax::ast::visit_names(expr, &mut |path| {
                if let Some(id) = path.segments.first() {
                    read |= !path.declaration && parameters.contains(id.text.as_str());
                }
            });
            read
        }
    }
}

// A transparent alias inherits its target. A dummy argument does not make a reading a transformation.
fn fixed_value(program: &ElaboratedProgram, receiver: Option<&str>, name: &str, def: &Def) -> bool {
    if def.params.is_empty() {
        return !matches!(def.body.kind, ExprKind::Name(_));
    }
    let p = &program.resolved;
    let evaluate = || {
        !varies(
            &def.body,
            &def.params.iter().map(|p| p.name.text.as_str()).collect(),
        ) || crate::claims::independent_of_arguments(p, receiver.map(|t| &p.theories[t]), def)
    };
    let key = (receiver.map(str::to_owned), name.to_owned());
    match program.argument_independence.get(&key) {
        Some(cell) => *cell.get_or_init(evaluate),
        None => evaluate(),
    }
}

// Test the canonical origin before proving constancy on the actual receiver.
// The caller still follows the definition's children even when its own ID cannot match.
fn fixed_origin(
    program: &ElaboratedProgram,
    target: &Target<'_>,
    relevant: impl FnOnce(&SymbolId) -> bool,
) -> Option<(SymbolId, String)> {
    let p = &program.resolved;
    match target {
        Target::Node(Node::Def(d)) => {
            let id = symbol_id(p, d);
            (relevant(&id) && fixed_value(program, None, d, &p.defs[d].def))
                .then(|| (id, d.clone()))
        }
        Target::Node(Node::TheoryDef(t, d)) => {
            let id = identity::member_origin(program, t, d);
            (relevant(&id) && fixed_value(program, Some(t), d, &p.theories[t].defs[d]))
                .then(|| (id, format!("{t}.{d}")))
        }
        _ => None,
    }
}

enum Entered<'p> {
    Done(bool),
    Frame(Frame<'p>),
}

impl<'p> Leaves<'p> {
    fn new(prog: &'p ElaboratedProgram) -> Self {
        Self {
            prog,
            p: &prog.resolved,
            matching: None,
            memo: BTreeMap::new(),
            out: Identity::default(),
            stochastic_only: false,
            has_fixed: false,
        }
    }

    fn stochastic(prog: &'p ElaboratedProgram) -> Self {
        Self {
            stochastic_only: true,
            ..Self::new(prog)
        }
    }

    fn leaf(&mut self, leaf: DataLeaf, label: String) {
        self.out.leaf(leaf, label);
    }

    fn literal(&mut self, name: &str) {
        let (module, orig) = symbol_id(self.p, name);
        let has_value = self
            .p
            .observables
            .get(name)
            .is_none_or(|o| o.stages.iter().any(|s| matches!(s.node, Stage::Value(_))));
        let label = if has_value {
            format!("the literal value of `{name}`")
        } else {
            format!("the shared lineage origin `{name}`")
        };
        self.leaf(
            DataLeaf::LiteralOrigin {
                module,
                name: orig,
                kind: if has_value {
                    LiteralOriginKind::Value
                } else {
                    LiteralOriginKind::Lineage
                },
            },
            label,
        );
    }

    fn terminal(&mut self, target: &Target<'p>, column: Option<&str>, _counted: bool) -> bool {
        match target {
            Target::Artifact(name) => {
                let Some(art) = self.p.artifacts.get(*name) else {
                    return false;
                };
                if let Some(axes) = art.axes.first() {
                    self.out.axes(self.prog, axes);
                }
                if art.kind == ArtifactKind::Axes {
                    if self.prog.axes_identity.contains_key(*name) {
                        self.out.axes_named(self.prog, name);
                        return true;
                    }
                    return false;
                }
                if !matches!(
                    art.kind,
                    ArtifactKind::Table
                        | ArtifactKind::Matrix
                        | ArtifactKind::Fits
                        | ArtifactKind::Csv
                ) {
                    return false;
                }
                let sha = match self.prog.artifacts.get(*name) {
                    Some(
                        LoadedArtifact::Table(_, source) | LoadedArtifact::Dense(_, source, _),
                    ) => source.dataset_sha256().into_owned(),
                    Some(LoadedArtifact::Matrix(_, sha)) => sha.clone(),
                    _ => format!("unloaded:{name}"),
                };
                let kind = if art.kind == ArtifactKind::Matrix {
                    "matrix"
                } else {
                    "table"
                };
                match column {
                    Some(col) => self.leaf(
                        DataLeaf::TableColumn {
                            artifact_sha256: sha,
                            column: col.to_string(),
                        },
                        format!("`{name}[\"{col}\"]`"),
                    ),
                    None => self.leaf(
                        DataLeaf::TableWhole {
                            artifact_sha256: sha,
                        },
                        format!("the {kind} `{name}`"),
                    ),
                }
                true
            }
            Target::InlineRows(name) => {
                self.leaf(
                    DataLeaf::LiteralTable {
                        table: symbol_id(self.p, name),
                        column: None,
                    },
                    format!("the inline table `{name}`"),
                );
                true
            }
            Target::Release(name) => {
                self.out.whole(self.prog, symbol_id(self.p, name));
                true
            }
            Target::Opaque(path) => {
                let tag = path.dotted();
                let label = format!("the opaque lineage tag `{tag}`");
                self.leaf(DataLeaf::Opaque { tag }, label);
                true
            }
            _ => false,
        }
    }

    fn enter(&mut self, step: Step<'p>, empirical: bool) -> Entered<'p> {
        if let Target::Node(Node::Def(name)) = &step.target
            && self.p.defs[name].def.fixed.is_some()
        {
            self.has_fixed = true;
            if self.stochastic_only {
                return Entered::Done(false);
            }
        }
        let Some(key) = node_key(self.p, &step) else {
            return Entered::Done(self.terminal(&step.target, step.usage.column(), step.counts));
        };
        // A fixed input of a theoretical residual is not a measurement of that
        // input. Crossing back into a measurement restores empirical tracking.
        let empirical = match &step.target {
            Target::FitOutput(..) => true,
            Target::Node(Node::Fit(_)) => false,
            Target::Node(Node::Observable(o)) => {
                self.p.observables[o].layer != plumb_syntax::ast::Layer::Prediction
            }
            Target::Node(Node::Convention(_)) => false,
            _ => empirical,
        };
        let key = (key, empirical);
        if let Some(&reached) = self.memo.get(&key) {
            return Entered::Done(reached);
        }
        self.memo.insert(key.clone(), false);
        if let Some(((module, name), d)) =
            fixed_origin(self.prog, &step.target, |(module, name)| {
                self.matching.is_none_or(|other| {
                    other.leaves.contains_key(&DataLeaf::LiteralOrigin {
                        module: module.clone(),
                        name: name.clone(),
                        kind: LiteralOriginKind::Definition,
                    })
                })
            })
        {
            if empirical {
                self.out
                    .empirical_definitions
                    .insert((module.clone(), name.clone()));
            }
            self.leaf(
                DataLeaf::LiteralOrigin {
                    module,
                    name,
                    kind: LiteralOriginKind::Definition,
                },
                format!("the value supplied by `{d}`"),
            );
        }
        if let Target::Node(Node::Convention(c)) = &step.target {
            self.out.convention(symbol_id(self.p, c));
        }
        if let Target::Node(Node::Fit(f)) = &step.target {
            let (m, n) = symbol_id(self.p, f);
            self.out.fit(format!("{m}::{n}"));
        }
        if let Target::Node(Node::Observable(o)) = &step.target
            && let Some(obs) = self.p.observables.get(o)
            && let plumb_syntax::ast::Type::Named { name, args, .. } = &obs.ty
            && name.text == "Vector"
            && let Some(plumb_syntax::ast::TypeArg::Name(axis)) = args.first()
        {
            self.out.axes(self.prog, axis);
        }
        let inline = if let Target::InlineTable(name, column) = &step.target {
            let label = match column {
                Some(col) => format!("the inline column `{name}[\"{col}\"]`"),
                None => format!("the inline table `{name}`"),
            };
            self.leaf(
                DataLeaf::LiteralTable {
                    table: symbol_id(self.p, name),
                    column: column.map(str::to_owned),
                },
                label,
            );
            true
        } else {
            false
        };
        let literal = match &step.target {
            Target::Node(Node::Observable(o)) => Some(o.clone()),
            _ => None,
        };
        Entered::Frame(Frame {
            key: Some(key),
            literal,
            steps: children(self.p, Some(self.prog), &step, true),
            next: 0,
            reached: inline,
            counts: step.counts,
        })
    }

    /// Visits every node reachable from `roots` once on an explicit stack; returns whether any data is reached.
    fn run(&mut self, roots: Vec<Step<'p>>, mut visit_observable: impl FnMut(&str)) -> bool {
        let mut stack = vec![Frame {
            key: None,
            literal: None,
            steps: roots,
            next: 0,
            reached: false,
            counts: true,
        }];
        loop {
            let top = stack.last_mut().expect("the root frame is popped last");
            if let Some(step) = top.steps.get(top.next).cloned() {
                top.next += 1;
                let counts = step.counts;
                match self.enter(
                    step,
                    top.key.as_ref().is_some_and(|(_, empirical)| *empirical),
                ) {
                    Entered::Done(reached) => {
                        if counts && let Some(top) = stack.last_mut() {
                            top.reached |= reached;
                        }
                    }
                    Entered::Frame(frame) => stack.push(frame),
                }
                continue;
            }
            let Some(frame) = stack.pop() else {
                return false;
            };
            let reached = match &frame.literal {
                Some(name) => {
                    visit_observable(name);
                    if !frame.reached {
                        self.literal(name);
                    }
                    true
                }
                None => frame.reached,
            };
            if let Some(key) = frame.key {
                self.memo.insert(key, reached);
            }
            match stack.last_mut() {
                Some(parent) => parent.reached |= frame.counts && reached,
                None => return reached,
            }
        }
    }

    fn observable(&mut self, name: &str, visit: impl FnMut(&str)) -> bool {
        self.run(
            vec![Step::direct(resolve_global(self.p, name).unwrap_or_else(
                || Target::Node(Node::Observable(name.to_string())),
            ))],
            visit,
        )
    }

    fn model(&mut self, cmp: &'p ResolvedCompare) -> bool {
        let mut steps = Vec::new();
        let reads = compare_reads(self.p, Some(self.prog), cmp);
        model_steps(self.p, reads, false, cmp, &mut steps);
        self.run(steps, |_| {})
    }
}

#[doc(hidden)]
pub fn observed_leaves(program: &ElaboratedProgram, obs: &str) -> Identity {
    let mut leaves = Leaves::new(program);
    leaves.observable(obs, |_| {});
    leaves.out
}

// A common, explicitly held input is still part of the evidence, but is
// not an additional stochastic realization shared by two residuals.
fn stochastic_leaves(program: &ElaboratedProgram, name: &str) -> Identity {
    let mut leaves = Leaves::stochastic(program);
    leaves.observable(name, |_| {});
    leaves.out
}

struct ObservationIdentity {
    full: Identity,
    stochastic: Option<Identity>,
}

impl ObservationIdentity {
    fn new(program: &ElaboratedProgram, name: &str) -> Self {
        let mut leaves = Leaves::new(program);
        leaves.observable(name, |_| {});
        Self {
            full: leaves.out,
            stochastic: leaves.has_fixed.then(|| stochastic_leaves(program, name)),
        }
    }

    fn overlap(&self, program: &ElaboratedProgram, other: &Self) -> Option<OverlapRefusal> {
        if let (Some(a), Some(b)) = (&self.stochastic, &other.stochastic) {
            overlap(program, a, &other.full)
                .or_else(|| overlap(program, &self.full, b))
                .or_else(|| overlap(program, a, b))
        } else {
            overlap(program, &self.full, &other.full)
        }
    }
}

pub fn cross_covariance_source<'p>(
    program: &'p ElaboratedProgram,
    a: &str,
    b: &str,
) -> Option<&'p str> {
    let p = &program.resolved;
    if p.correlations.is_empty() {
        return None;
    }
    let sources = |root: &str| {
        let mut ids = BTreeSet::from([symbol_id(p, root)]);
        let todo = resolve_global(p, root)
            .into_iter()
            .map(Step::direct)
            .collect();
        for target in lineage_from(program, todo, true) {
            if let Target::Node(Node::Observable(name) | Node::Fit(name)) = target {
                ids.insert(symbol_id(p, &name));
            }
        }
        ids
    };
    let left = sources(a);
    let right = sources(b);
    p.correlations.iter().find_map(|(name, corr)| {
        // A cross block on one view establishes dependence for the originating fit.
        let [x, y] = corr.pair.each_ref().map(|path| {
            let endpoint = path.dotted();
            let source = p
                .fit_target(&endpoint)
                .map_or(endpoint.as_str(), |(fit, _, _)| fit);
            symbol_id(p, source)
        });
        let crosses =
            (left.contains(&x) && right.contains(&y)) || (left.contains(&y) && right.contains(&x));
        crosses.then_some(name.as_str())
    })
}

// A covariance on the original observables is usable only where the kernel actually
// assembles that pair. Summarizing either side needs the transformed cross block.
fn unpropagated_correlation(
    program: &ElaboratedProgram,
    a: &str,
    b: &str,
) -> Option<OverlapRefusal> {
    let name = cross_covariance_source(program, a, b)?;
    Some(OverlapRefusal {
        detail: format!(
            "combining `{a}` and `{b}` requires propagating cross covariance `{name}`; use the original joint observations"
        ),
        measures: BTreeMap::new(),
    })
}

pub fn pin_overlap(program: &ElaboratedProgram, a: &str, b: &str) -> Option<OverlapRefusal> {
    overlap(
        program,
        &observed_leaves(program, a),
        &observed_leaves(program, b),
    )
}

pub(crate) fn fit_identity(program: &ElaboratedProgram, name: &str) -> BTreeMap<String, String> {
    observed_leaves(program, name).digests()
}

/// GLS propagates the fitted coordinates' covariance. Reusing an input in
/// an external coefficient or offset would silently treat that read as exact.
pub(crate) fn fit_calibration_overlap(
    program: &ElaboratedProgram,
    fit: &FitDecl,
) -> Option<OverlapRefusal> {
    let mut steps = Vec::new();
    fit_output_steps(&program.resolved, fit, None, &mut steps);
    if steps.is_empty() {
        return None;
    }
    let mut calibration = Leaves::new(program);
    calibration.run(steps, |_| {});
    let mut inputs = Leaves::new(program);
    for path in fit.observations_with_pins() {
        inputs.observable(&path.dotted(), |_| {});
    }
    overlap(program, &calibration.out, &inputs.out)
}

pub(crate) fn expr_data_leaves(
    program: &ElaboratedProgram,
    expr: &Expr,
    locals: &[&str],
) -> BTreeMap<DataLeaf, String> {
    let mut leaves = Leaves::new(program);
    let mut steps = Vec::new();
    expr_steps(
        &program.resolved,
        expr,
        Lexical::default(),
        locals,
        true,
        &mut steps,
    );
    leaves.run(steps, |_| {});
    leaves.out.leaves
}

fn value_observables(p: &ResolvedProgram, obs: &ResolvedObservable) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    for stage in &obs.stages {
        if let Stage::Value(e) = &stage.node {
            free_names(e, &mut Vec::new(), &mut |path, _| {
                let name = path.dotted();
                if p.observables.contains_key(&name) {
                    out.insert(name);
                }
            });
        }
    }
    out
}

/// Distinct primitive inputs a stacked observable combines must not read the same data: each carries
/// its own noise, so a shared data leaf would count it twice.
fn stacked_alias(program: &ElaboratedProgram, obs: &str) -> Option<OverlapRefusal> {
    let p = &program.resolved;
    let mut primitives = BTreeSet::new();
    let mut seen = BTreeSet::new();
    let mut todo = vec![obs.to_string()];
    while let Some(name) = todo.pop() {
        if !seen.insert(name.clone()) {
            continue;
        }
        let Some(o) = p.observables.get(&name) else {
            continue;
        };
        let ups = value_observables(p, o);
        for (i, a) in ups.iter().enumerate() {
            for b in ups.iter().take(i) {
                if let Some(hit) = unpropagated_correlation(program, a, b) {
                    return Some(hit);
                }
            }
        }
        if ups.is_empty() {
            if name != obs {
                primitives.insert(name);
            }
        } else {
            todo.extend(ups);
        }
    }
    let names: Vec<String> = primitives.into_iter().collect();
    let sets: Vec<_> = names
        .iter()
        .map(|n| ObservationIdentity::new(program, n))
        .collect();
    for (i, a) in sets.iter().enumerate() {
        for (j, b) in sets.iter().enumerate().skip(i + 1) {
            if let Some(mut hit) = a.overlap(program, b) {
                let what = hit.detail;
                hit.detail = format!(
                    "`{obs}` stacks `{}` and `{}`, which both read {what}, so the stack would count it twice",
                    names[i], names[j]
                );
                return Some(hit);
            }
        }
    }
    None
}

fn direct_included_nuisances(
    program: &ElaboratedProgram,
    obs: &ResolvedObservable,
) -> BTreeMap<SymbolId, String> {
    let p = &program.resolved;
    let mut out = BTreeMap::new();
    for stage in &obs.stages {
        let Stage::Noise { model, .. } = &stage.node else {
            continue;
        };
        free_names(model, &mut Vec::new(), &mut |path, _| {
            let art_name = path.dotted();
            let Some(art) = p.artifacts.get(&art_name) else {
                return;
            };
            if !matches!(
                art.kind,
                ArtifactKind::Matrix | ArtifactKind::Fits | ArtifactKind::Csv
            ) {
                return;
            }
            for inc in &art.includes {
                let dotted = inc.dotted();
                out.entry(symbol_id(p, &dotted)).or_insert(dotted);
            }
        });
    }
    out
}

fn direct_shared_nuisances(
    p: &ResolvedProgram,
    obs: &ResolvedObservable,
) -> BTreeMap<SymbolId, String> {
    let mut out = BTreeMap::new();
    for stage in &obs.stages {
        if let Stage::Shared { nuisance, .. } = &stage.node {
            let dotted = nuisance.dotted();
            out.entry(symbol_id(p, &dotted)).or_insert(dotted);
        }
    }
    out
}

pub fn observable_nuisance_sets(
    program: &ElaboratedProgram,
    obs_name: &str,
) -> (BTreeMap<SymbolId, String>, BTreeMap<SymbolId, String>) {
    let p = &program.resolved;
    let mut included = BTreeMap::new();
    let mut shared = BTreeMap::new();
    let mut seen = BTreeSet::new();
    let mut todo = vec![obs_name.to_string()];
    while let Some(name) = todo.pop() {
        if !seen.insert(name.clone()) {
            continue;
        }
        if let Some((_, f, _)) = p.fit_target(&name) {
            todo.extend(f.decl.observed.iter().map(Path::dotted));
            todo.extend(f.decl.clauses.iter().filter_map(|c| {
                if let plumb_syntax::ast::FitClause::Pin(_, s) = &c.node {
                    Some(s.dotted())
                } else {
                    None
                }
            }));
        }
        let Some(o) = p.observables.get(&name) else {
            continue;
        };
        for (id, label) in direct_included_nuisances(program, o) {
            included.entry(id).or_insert(label);
        }
        for (id, label) in direct_shared_nuisances(p, o) {
            shared.entry(id).or_insert(label);
        }
        todo.extend(value_observables(p, o));
    }
    (included, shared)
}

fn first_included_overlap(
    a_name: &str,
    a_inc: &BTreeMap<SymbolId, String>,
    a_shared: &BTreeMap<SymbolId, String>,
    b_name: &str,
    b_inc: &BTreeMap<SymbolId, String>,
    b_shared: &BTreeMap<SymbolId, String>,
) -> Option<String> {
    for (id, label) in a_inc {
        if b_inc.contains_key(id) {
            return Some(format!(
                "`{a_name}` and `{b_name}` both use covariances that already include nuisance `{label}`, so their cross-covariance cannot be reconstructed"
            ));
        }
        if b_shared.contains_key(id) {
            return Some(format!(
                "`{a_name}` already includes nuisance `{label}` inside its covariance while `{b_name}` shares `{label}` explicitly, so their cross-covariance cannot be reconstructed"
            ));
        }
    }
    for (id, label) in b_inc {
        if a_shared.contains_key(id) {
            return Some(format!(
                "`{b_name}` already includes nuisance `{label}` inside its covariance while `{a_name}` shares `{label}` explicitly, so their cross-covariance cannot be reconstructed"
            ));
        }
    }
    None
}

fn stacked_included_nuisance_conflict(program: &ElaboratedProgram, obs: &str) -> Option<String> {
    let p = &program.resolved;
    let mut primitives = BTreeSet::new();
    let mut seen = BTreeSet::new();
    let mut todo = vec![obs.to_string()];
    while let Some(name) = todo.pop() {
        if !seen.insert(name.clone()) {
            continue;
        }
        let Some(o) = p.observables.get(&name) else {
            continue;
        };
        let ups = value_observables(p, o);
        if ups.is_empty() {
            if name != obs {
                primitives.insert(name);
            }
        } else {
            let own_shared = direct_shared_nuisances(p, o);
            if !own_shared.is_empty() {
                for up in &ups {
                    let (up_inc, _) = observable_nuisance_sets(program, up);
                    for (id, label) in &own_shared {
                        if up_inc.contains_key(id) {
                            return Some(format!(
                                "`{name}` shares nuisance `{label}` explicitly while stacked input `{up}` already includes `{label}` inside its covariance"
                            ));
                        }
                    }
                }
            }
            todo.extend(ups);
        }
    }
    let names: Vec<String> = primitives.into_iter().collect();
    let sets: Vec<_> = names
        .iter()
        .map(|n| observable_nuisance_sets(program, n))
        .collect();
    for (i, (ai, as_)) in sets.iter().enumerate() {
        for (j, (bi, bs)) in sets.iter().enumerate().skip(i + 1) {
            if let Some(detail) = first_included_overlap(&names[i], ai, as_, &names[j], bi, bs) {
                return Some(format!("in `{obs}`: {detail}"));
            }
        }
    }
    None
}

/// A nuisance baked into one covariance via `includes` has no explicit sensitivity vector, so
/// combining it with another observable that also includes or shares that nuisance omits their
/// cross-covariance (and cannot cancel it in a difference).
pub(crate) fn detect_unmodeled_included_nuisance(
    program: &ElaboratedProgram,
    compare: &ResolvedCompare,
) -> Option<String> {
    let p = &program.resolved;
    let names: Vec<String> = compare.observed.iter().map(Path::dotted).collect();
    let mut model_obs = Vec::new();
    match &compare.model.kind {
        ExprKind::Name(path) if p.observables.contains_key(&path.dotted()) => {
            model_obs.push(path.dotted());
        }
        ExprKind::Call { callee, args } if callee.builtin_ref() == Some("joint") => {
            for arg in args {
                if let ExprKind::Name(path) = &arg.value.kind
                    && p.observables.contains_key(&path.dotted())
                {
                    model_obs.push(path.dotted());
                }
            }
        }
        _ => {}
    }
    for n in names.iter().chain(&model_obs) {
        if let Some(detail) = stacked_included_nuisance_conflict(program, n) {
            return Some(detail);
        }
    }
    let obs_sets: Vec<_> = names
        .iter()
        .map(|n| observable_nuisance_sets(program, n))
        .collect();
    for (i, (ai, as_)) in obs_sets.iter().enumerate() {
        for (j, (bi, bs)) in obs_sets.iter().enumerate().skip(i + 1) {
            if let Some(detail) = first_included_overlap(&names[i], ai, as_, &names[j], bi, bs) {
                return Some(detail);
            }
        }
    }
    let model_sets: Vec<_> = model_obs
        .iter()
        .map(|n| observable_nuisance_sets(program, n))
        .collect();
    for (i, (ai, as_)) in obs_sets.iter().enumerate() {
        for (j, (bi, bs)) in model_sets.iter().enumerate() {
            if let Some(detail) = first_included_overlap(&names[i], ai, as_, &model_obs[j], bi, bs)
            {
                return Some(detail);
            }
        }
    }
    None
}

/// Two observations of one joint comparison, or two inputs stacked into one observation, that read the
/// same primitive data would count it twice.
pub fn detect_aliased_data_leaves<'p>(
    program: &'p ElaboratedProgram,
    compare: &'p ResolvedCompare,
) -> Option<OverlapRefusal> {
    let p = &program.resolved;
    let names: Vec<String> = compare.observed.iter().map(Path::dotted).collect();
    if let Some(detail) = names.iter().find_map(|n| stacked_alias(program, n)) {
        return Some(detail);
    }
    let mut model_obs = Vec::new();
    match &compare.model.kind {
        ExprKind::Name(path) if p.observables.contains_key(&path.dotted()) => {
            model_obs.push(path.dotted());
        }
        ExprKind::Call { callee, args } if callee.builtin_ref() == Some("joint") => {
            for arg in args {
                if let ExprKind::Name(path) = &arg.value.kind
                    && p.observables.contains_key(&path.dotted())
                {
                    model_obs.push(path.dotted());
                }
            }
        }
        _ => {}
    }
    if let Some(detail) = model_obs.iter().find_map(|n| stacked_alias(program, n)) {
        return Some(detail);
    }
    if !p.correlations.is_empty() {
        for (i, a) in names.iter().enumerate() {
            for b in names[..i].iter().chain(&model_obs) {
                if p.correlation(a, b).is_none()
                    && let Some(hit) = unpropagated_correlation(program, a, b)
                {
                    return Some(hit);
                }
            }
        }
    }
    if names.len() >= 2 {
        let sets: Vec<_> = names
            .iter()
            .map(|n| ObservationIdentity::new(program, n))
            .collect();
        for (i, a) in sets.iter().enumerate() {
            for (j, b) in sets.iter().enumerate().skip(i + 1) {
                if let Some(mut hit) = a.overlap(program, b) {
                    if hit.measures["overlap.class"] != "Duplicate"
                        && p.correlation(&names[i], &names[j]).is_some()
                        && matches!(
                            compare.method.name.text.as_str(),
                            "gaussian_ldlt"
                                | "bounded_gaussian"
                                | "consistency_graph"
                                | "validated_gls"
                        )
                    {
                        continue;
                    }
                    let what = hit.detail;
                    hit.detail = format!(
                        "`{}` and `{}` both read {what}, so the joint comparison would count it twice",
                        names[i], names[j]
                    );
                    return Some(hit);
                }
            }
        }
    }
    detect_unmodeled_included_nuisance(program, compare).map(|detail| OverlapRefusal {
        detail,
        measures: BTreeMap::new(),
    })
}

/// A model calibrated on the very data it is compared with cannot test that data.
pub fn detect_circular_calibration<'p>(
    program: &'p ElaboratedProgram,
    compare: &'p ResolvedCompare,
) -> Option<String> {
    let what = calibration_source(program, compare, &compare.observed)?;
    Some(format!(
        "the model side of `{}` reads {what}, which the observed side also measures",
        compare.name
    ))
}

/// Keep the prediction plan of `compare` while checking it against another block's data.
pub fn calibration_source(
    program: &ElaboratedProgram,
    compare: &ResolvedCompare,
    data_paths: &[Path],
) -> Option<String> {
    let mut observed = Leaves::new(program);
    for path in data_paths {
        observed.observable(&path.dotted(), |_| {});
    }
    let mut model = Leaves::new(program);
    model.matching = Some(&observed.out);
    model.model(compare);
    let hit = if model.has_fixed
        && observed.has_fixed
        && matches!(&compare.model.kind, ExprKind::Name(path)
            if program.resolved.observables.get(&path.dotted())
                .is_some_and(|o| o.layer != plumb_syntax::ast::Layer::Prediction))
    {
        let mut data = Leaves::stochastic(program);
        for path in data_paths {
            data.observable(&path.dotted(), |_| {});
        }
        let mut prediction = Leaves::stochastic(program);
        prediction.model(compare);
        let rhs = ObservationIdentity {
            full: model.out,
            stochastic: Some(prediction.out),
        };
        let lhs = ObservationIdentity {
            full: observed.out,
            stochastic: Some(data.out),
        };
        lhs.overlap(program, &rhs)
    } else {
        overlap(program, &model.out, &observed.out)
    }?;
    Some(hit.detail)
}
