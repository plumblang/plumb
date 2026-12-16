//! Which bridge or reduction arm produces each observable role for a theory.

use crate::compare::{box_narrowed, row_coordinate_names};
use crate::graph::{
    Lexical, Node, Target, bridge_maps, bridge_theory, prediction_grant_available, resolve,
    symbol_id,
};
use plumb_syntax::ast::{
    Arm, BinOp, Expr, ExprKind, Ident, NameUse, Param, Path, ScopeEntry, ScopePolicy, Type,
    TypeArg, expression_names,
};
use plumb_syntax::diag::{Code, Diagnostic};
use plumb_syntax::ir::{
    DimRatVec, ElaboratedProgram, LoadedArtifact, ResolvedBridge, ResolvedCompare,
    ResolvedObservable, ResolvedProgram, ResolvedReduction, ResolvedRole, ResolvedScope,
    ResolvedTheory, SymbolId, Units, role_type_dim,
};
use plumb_syntax::parser::dump_expr;
use plumb_syntax::span::Span;
use std::collections::{BTreeMap, BTreeSet};

/// The longest chain of reductions composed between a theory's bridges and a role.
pub const MAX_REDUCTION_HOPS: usize = 6;

/// Per loaded `Axes` artifact, the canonical role of every row.
pub(crate) type AxesRoles = BTreeMap<String, Vec<Option<String>>>;
type RowCoordinates = BTreeMap<String, BTreeSet<Vec<String>>>;

#[derive(Clone, Copy)]
pub enum Owner<'p> {
    Bridge(&'p ResolvedBridge),
    Reduction(&'p ResolvedReduction),
}

impl<'p> Owner<'p> {
    pub(crate) fn name(self) -> &'p str {
        match self {
            Owner::Bridge(b) => &b.name,
            Owner::Reduction(r) => &r.name,
        }
    }

    pub(crate) fn kind(self) -> &'static str {
        match self {
            Owner::Bridge(_) => "prediction",
            Owner::Reduction(_) => "rule",
        }
    }

    pub(crate) fn arms(self) -> &'p [Arm] {
        match self {
            Owner::Bridge(b) => &b.arms,
            Owner::Reduction(r) => &r.arms,
        }
    }

    pub(crate) fn arm(self, role: &str) -> Option<&'p Arm> {
        self.arms().iter().find(|arm| arm.label.dotted() == role)
    }

    pub(crate) fn grants(self) -> &'p [Path] {
        match self {
            Owner::Bridge(b) => &b.grants,
            Owner::Reduction(r) => &r.grants,
        }
    }

    fn same(self, other: Owner<'_>) -> bool {
        self.kind() == other.kind() && self.name() == other.name()
    }
}

/// The arm that produces one role.
#[derive(Clone, Copy)]
pub(crate) struct Producer<'p> {
    pub(crate) owner: Owner<'p>,
    pub(crate) arm: &'p Arm,
    /// Reductions composed between the theory's bridges and this role.
    hops: usize,
}

#[derive(Debug, Clone)]
pub enum PlanError {
    /// No producer reaches `role`, which the comparison or another arm reads.
    Missing { role: String, detail: String },
    Ambiguous {
        role: String,
        owners: Vec<String>,
        detail: String,
    },
}

/// The roles a comparison needs from one theory, each with the arm that produces it.
pub struct Plan<'p> {
    p: &'p ResolvedProgram,
    scopes: Vec<&'p ResolvedScope>,
    /// The theory whose parameters and defs every bridge arm reads, inherited bridges included.
    pub theory: Option<&'p ResolvedTheory>,
    producers: BTreeMap<String, Producer<'p>>,
    /// The roles the comparison asked for, in the order it reads them.
    needed: Vec<String>,
    arm_bindings: BTreeMap<String, BTreeSet<Vec<&'p str>>>,
    /// Inherited bridges that no longer vouch for their grants: the theory replaced something they read.
    stripped: BTreeSet<String>,
}

fn coordinate_locals<'a>(arm: &'a Arm, names: &[String]) -> Vec<&'a str> {
    let keys: Vec<_> = names.iter().map(String::as_str).collect();
    coordinate_binders(arm, &keys)
        .unwrap_or_default()
        .into_iter()
        .zip(&arm.binders)
        .filter_map(|(coordinate, binder)| coordinate.map(|_| binder.text.as_str()))
        .collect()
}

fn call_locals(arm: &Arm, call: bool) -> Vec<&str> {
    if call {
        arm.binders.iter().map(|b| b.text.as_str()).collect()
    } else {
        Vec::new()
    }
}

struct Search<'p, 's> {
    p: &'p ResolvedProgram,
    chain: Vec<&'p ResolvedTheory>,
    named: Option<&'p ResolvedBridge>,
    trusted_only: bool,
    choices: &'s BTreeMap<String, String>,
    memo: BTreeMap<String, Result<Producer<'p>, PlanError>>,
    active: Vec<String>,
}

/// The bridges declared for exactly `theory`, one per canonical symbol.
pub fn bridges_of<'p>(p: &'p ResolvedProgram, theory: &ResolvedTheory) -> Vec<&'p ResolvedBridge> {
    let mut seen = BTreeSet::new();
    p.bridges
        .values()
        .filter(|b| {
            let maps = if b.mixin.is_some() {
                b.theory == theory.name
            } else {
                bridge_maps(p, b, &theory.name)
            };
            maps && seen.insert(symbol_id(p, &b.name))
        })
        .collect()
}

#[doc(hidden)]
pub fn authority_scopes<'p>(p: &'p ResolvedProgram, obligation: &str) -> Vec<&'p ResolvedScope> {
    let Some(primary) = p.audit_scope.as_ref() else {
        return Vec::new();
    };
    // A named check used by multiple scopes has one disposition in the receipt.
    if let Some(scopes) = p.audit_obligation_scopes.get(obligation) {
        return scopes.iter().map(|scope| &p.scopes[scope]).collect();
    }
    obligation
        .rsplit_once("::")
        .and_then(|(scope, _)| p.scopes.get(scope))
        .or_else(|| p.scopes.get(primary))
        .into_iter()
        .collect()
}

#[doc(hidden)]
pub fn has_authority(p: &ResolvedProgram, scopes: &[&ResolvedScope], path: &Path) -> bool {
    if scopes.is_empty() || !p.candidate_files.contains(&path.span.file) {
        return true;
    }
    let name = path.dotted();
    let id = symbol_id(p, &name);
    p.candidate_grants.contains_key(&path.span)
        && !id.1.split('.').any(|part| part == "cand")
        && p.assumptions
            .get(&name)
            .is_some_and(|a| !p.candidate_files.contains(&a.span.file))
        && scopes.iter().all(|scope| {
            scope.entries.iter().any(|entry| {
                matches!(
                    &entry.node,
                    ScopeEntry::Policy(ScopePolicy::Allow(paths))
                        if paths.iter().any(|g| symbol_id(p, &g.dotted()) == id)
                )
            })
        })
}

pub fn theory_grant_authorized(
    p: &ResolvedProgram,
    scopes: &[&ResolvedScope],
    grant: &Path,
    theory_authorized: bool,
) -> bool {
    let own = p.candidate_files.contains(&grant.span.file);
    has_authority(p, scopes, grant) && (own || theory_authorized)
}

fn parameter<'p>(theory: &'p ResolvedTheory, name: &str) -> Option<&'p Param> {
    theory.params.iter().find(|p| p.name.text == name)
}

fn parameter_narrowed(
    program: &ElaboratedProgram,
    child: Option<&Param>,
    ancestor: Option<&Param>,
) -> bool {
    matches!((child, ancestor), (Some(c), Some(a))
        if same_parameter_type(&program.resolved.units, c, a)
            && c.backend.as_deref().map(dump_expr) == a.backend.as_deref().map(dump_expr)
            && box_narrowed(program, c, a))
}

fn same_parameter_type(units: &Units, child: &Param, parent: &Param) -> bool {
    match (&child.ty, &parent.ty) {
        (
            Type::Named {
                name: c, args: ca, ..
            },
            Type::Named {
                name: p, args: pa, ..
            },
        ) => {
            c.text == p.text
                && ca.len() == pa.len()
                && ca.iter().zip(pa).all(|(c, p)| match (c, p) {
                    (TypeArg::Unit(c), TypeArg::Unit(p)) => DimRatVec::from_unit_expr(units, c)
                        .is_some_and(|dim| Some(dim) == DimRatVec::from_unit_expr(units, p)),
                    (TypeArg::Name(c), TypeArg::Name(p)) => c.dotted() == p.dotted(),
                    _ => false,
                })
        }
        (c, p) => role_type_dim(units, c).is_some_and(|dim| Some(dim) == role_type_dim(units, p)),
    }
}

/// A parameter preserves evidence only if its type and backend are unchanged and its box narrows.
fn member_changed(
    program: &ElaboratedProgram,
    theory: &ResolvedTheory,
    ancestor: &ResolvedTheory,
    name: &str,
) -> bool {
    !same_origin(&program.resolved, theory, ancestor, name)
        && !parameter_narrowed(program, parameter(theory, name), parameter(ancestor, name))
}

pub(crate) fn replaced_binding(
    p: &ResolvedProgram,
    theory: &ResolvedTheory,
    name: &str,
) -> Option<String> {
    (theory.defs.contains_key(name)
        && p.theory_chain(theory).iter().any(|level| {
            p.reads_parameter(level, name, false)
                || level
                    .overridden_mixin_members
                    .get(name)
                    .is_some_and(|member| member.parameter.is_some())
        }))
    .then(|| {
        format!(
            "`at {name}` binds no parameter because `{}` replaces `{name}` with a definition",
            theory.name
        )
    })
}

fn same_origin(p: &ResolvedProgram, a: &ResolvedTheory, b: &ResolvedTheory, name: &str) -> bool {
    let origin = |t: &ResolvedTheory| t.origins.get(name).map(|key| symbol_id(p, key));
    origin(a) == origin(b)
}

fn preserves_member(
    program: &ElaboratedProgram,
    child: &ResolvedTheory,
    parent: &ResolvedTheory,
    name: &str,
) -> bool {
    if same_origin(&program.resolved, child, parent, name) {
        return true;
    }
    if member_changed(program, child, parent, name) {
        return false;
    }
    matches!(
        (parameter(child, name), parameter(parent, name)),
        (Some(child), Some(parent)) if child.backend.is_none() && parent.backend.is_none()
    )
}

fn preserves_constraints(program: &ElaboratedProgram, chain: &[&ResolvedTheory]) -> bool {
    // Rebind inherited clauses on the child. Explicit parent definitions stay lexical,
    // but their parameter reads, including those in guards, follow the instance.
    chain.windows(2).all(|edge| {
        let (child, parent) = (edge[0], edge[1]);
        let roots = constraint_roots(parent, child);
        let mut names = BTreeSet::new();
        member_references(&program.resolved, child, roots, |name, _, _| {
            names.insert(name);
        });
        names
            .into_iter()
            .all(|name| preserves_member(program, child, parent, name))
    })
}

pub fn has_theory_authority(program: &ElaboratedProgram, theory: &ResolvedTheory) -> bool {
    let p = &program.resolved;
    let Some(scope) = p.audit_scope.as_ref().and_then(|name| p.scopes.get(name)) else {
        return true;
    };
    let chain = p.theory_chain(theory);
    let Some(idx) = chain
        .iter()
        .position(|t| !p.candidate_files.contains(&t.span.file))
    else {
        return false;
    };
    let ancestor = chain[idx];
    if chain[..idx].iter().any(|step| !step.relaxations.is_empty()) {
        return false;
    }
    // Appending predicates only narrows the domain, as does narrowing a parameter box.
    if !theory.constraints.starts_with(&ancestor.constraints) {
        return false;
    }
    if !preserves_constraints(program, &chain[..=idx]) {
        return false;
    }
    if ancestor
        .origins
        .keys()
        .any(|name| !preserves_member(program, theory, ancestor, name))
    {
        return false;
    }
    if theory
        .origins
        .keys()
        .any(|name| !ancestor.origins.contains_key(name))
        && shadows_inherited_member(program, theory, &chain[idx..], scope)
    {
        return false;
    }
    let mut trusted_search = Search {
        p,
        chain: chain[idx..].to_vec(),
        named: None,
        trusted_only: true,
        choices: &BTreeMap::new(),
        memo: BTreeMap::new(),
        active: Vec::new(),
    };
    !chain
        .iter()
        .flat_map(|t| bridges_of(p, t))
        .filter(|b| p.candidate_files.contains(&b.span.file))
        .any(|b| {
            b.targets.iter().any(|r| {
                !matches!(
                    trusted_search.producer(&r.dotted()),
                    Err(PlanError::Missing { .. })
                )
            })
        })
}

fn shadows_inherited_member(
    program: &ElaboratedProgram,
    theory: &ResolvedTheory,
    trusted_chain: &[&ResolvedTheory],
    scope: &ResolvedScope,
) -> bool {
    let p = &program.resolved;
    let ancestor = trusted_chain[0];
    let shadows = |body, locals: &mut Vec<_>| {
        let mut shadowed = false;
        expression_names(body, locals, true, &mut |path, usage| {
            if !path.declaration
                && usage != NameUse::FoldSource
                && let [name] = path.segments.as_slice()
            {
                shadowed |= theory.origins.contains_key(&name.text)
                    && !ancestor.origins.contains_key(&name.text);
            }
        });
        shadowed
    };
    if ancestor.defs.values().any(|def| {
        def.expressions().any(|expr| {
            shadows(
                expr,
                &mut def.params.iter().map(|p| p.name.text.as_str()).collect(),
            )
        })
    }) {
        return true;
    }
    let arms: Vec<_> = trusted_chain
        .iter()
        .flat_map(|level| bridges_of(p, level))
        .flat_map(|bridge| bridge.arms.iter())
        .collect();
    let mut calls = BTreeMap::<_, BTreeSet<_>>::new();
    let rule_arms = reductions(p).into_iter().flat_map(|rule| &rule.arms);
    for arm in arms.iter().copied().chain(rule_arms) {
        role_calls(&arm.body, |role, call| {
            calls.entry(role.to_owned()).or_default().insert(call);
        });
    }
    let mut observations = Vec::new();
    for entry in &scope.entries {
        match &entry.node {
            ScopeEntry::AuditBlock {
                observed,
                replacements,
                ..
            } => {
                observations.extend(observed);
                observations.extend(
                    replacements
                        .iter()
                        .flat_map(|replacement| &replacement.observed),
                );
            }
            ScopeEntry::Obligation { target, .. } => {
                if let Some(compare) = p.compares.get(&target.dotted()) {
                    observations.extend(&compare.observed);
                }
            }
            _ => {}
        }
    }
    let (_, rows) = observation_coordinates(p, Some(program), observations);
    arms.into_iter().any(|arm| {
        let role = arm.label.dotted();
        let mut bindings = calls
            .get(&role)
            .into_iter()
            .flatten()
            .map(|&call| call_locals(arm, call))
            .chain(
                rows.get(&role)
                    .into_iter()
                    .flatten()
                    .map(|coordinate| coordinate_locals(arm, coordinate)),
            )
            .peekable();
        if bindings.peek().is_none() {
            shadows(&arm.body, &mut Vec::new())
        } else {
            bindings.any(|mut locals| shadows(&arm.body, &mut locals))
        }
    })
}

pub fn check_relaxations(program: &ElaboratedProgram) -> Vec<Diagnostic> {
    let p = &program.resolved;
    let mut diagnostics = Vec::new();
    let mut checked = BTreeSet::new();
    for theory in p.theories.values() {
        if theory.relaxations.is_empty() || !checked.insert(symbol_id(p, &theory.name)) {
            continue;
        }
        let Some(parent) = theory
            .extends
            .as_ref()
            .and_then(|(name, _)| p.theories.get(name))
        else {
            continue;
        };
        let grants = effective_theory_grants(program, parent);
        for relaxation in &theory.relaxations {
            let name = relaxation.dotted();
            if !grants.contains(&symbol_id(p, &name)) {
                let help = if grants.is_empty() {
                    "the base theory and its predictions grant no assumptions. Remove this `relax` clause".into()
                } else {
                    format!(
                        "the base theory and its predictions grant {}. Choose one of these assumptions or remove the clause",
                        grants
                            .iter()
                            .map(|(_, grant)| format!("`{grant}`"))
                            .collect::<Vec<_>>()
                            .join(", ")
                    )
                };
                diagnostics.push(Diagnostic::syntax_error(
                    Code::InvalidComposition,
                    relaxation.span,
                    format!("cannot relax assumption `{name}` because base theory `{}` and its predictions do not grant it", parent.name),
                    help,
                ));
            }
        }
    }
    diagnostics
}

fn reductions(p: &ResolvedProgram) -> Vec<&ResolvedReduction> {
    let mut seen = BTreeSet::new();
    p.reductions
        .values()
        .filter(|r| seen.insert(symbol_id(p, &r.name)))
        .collect()
}

fn role_refs(e: &Expr, out: &mut BTreeSet<String>) {
    role_calls(e, |role, _| {
        out.insert(role.to_owned());
    });
}

fn role_calls(expr: &Expr, mut visit: impl FnMut(&str, bool)) {
    expression_names(expr, &mut Vec::new(), false, &mut |path, call| {
        if let Some(role) = path.role_ref() {
            visit(role, call == NameUse::Call);
        }
    });
}

type MemberExpression<'p> = (Option<&'p ResolvedTheory>, &'p Expr, Vec<&'p str>);

/// Read names in their own lexical theory, including definitions entered through qualified paths.
fn member_references<'p>(
    p: &'p ResolvedProgram,
    active: &'p ResolvedTheory,
    roots: Vec<MemberExpression<'p>>,
    mut visit: impl FnMut(&'p str, bool, Option<Span>),
) {
    let mut visited = BTreeSet::new();
    let mut visited_tables = BTreeSet::new();
    let mut todo: Vec<_> = roots.into_iter().map(|root| (active, root)).collect();
    while let Some((instance, (theory, body, mut locals))) = todo.pop() {
        plumb_syntax::ast::walk_expression_names(
            body,
            &mut locals,
            true,
            Some(&|path| p.is_table_name(path, theory)),
            &mut |path, usage| {
                let call = usage == NameUse::Call;
                let member = match path.segments.as_slice() {
                    [name] if !path.declaration => theory.map(|t| (t, name.text.as_str())),
                    [owner, name] => p.theories.get(&owner.text).map(|t| (t, name.text.as_str())),
                    _ => None,
                };
                let lex = Lexical {
                    theory,
                    owner: None,
                };
                let mut target = resolve(p, lex, path, usage);
                let mut next = instance;
                if !matches!(usage, NameUse::FoldShape | NameUse::FoldSource)
                    && let Some((owner, name)) = member
                {
                    next = p.member_instance(Some(instance), Some(active), owner);
                    if owner.name != next.name && p.reads_parameter(owner, name, call) {
                        // An ancestor parameter reads the active instance, even after it
                        // becomes a definition. Follow its body and guard on that instance.
                        if next.name == active.name {
                            visit(name, false, Some(path.span));
                        }
                        if next.defs.contains_key(name) {
                            target = Some(Target::Node(Node::TheoryDef(
                                next.name.clone(),
                                name.into(),
                            )));
                        }
                    } else if owner.name == active.name {
                        visit(name, call, None);
                    }
                }
                let (owner, body, guard, params): (_, _, _, &[Param]) = match target {
                    Some(Target::Node(Node::TheoryDef(owner, name))) => {
                        let owner = &p.theories[&owner];
                        let def = &owner.defs[&name];
                        (Some(owner), &def.body, def.guard.as_ref(), &def.params)
                    }
                    Some(Target::Node(Node::Def(name))) => {
                        let def = &p.defs[&name].def;
                        (None, &def.body, def.guard.as_ref(), &def.params)
                    }
                    Some(Target::Node(Node::Convention(name))) if !call => {
                        (None, &p.conventions[&name].value, None, &[])
                    }
                    Some(Target::InlineTable(name, column))
                        if visited_tables.insert((&instance.name, name, column)) =>
                    {
                        todo.extend(
                            p.tables[name]
                                .cells(column)
                                .map(|cell| (instance, (None, cell, Vec::new()))),
                        );
                        return;
                    }
                    _ => return,
                };
                // Specialized copies of one definition share its spans.
                if visited.insert((
                    &next.name,
                    owner.map(|t| t.name.as_str()),
                    std::ptr::from_ref(body),
                )) {
                    let params: Vec<_> = params.iter().map(|p| p.name.text.as_str()).collect();
                    if let Some(guard) = guard {
                        todo.push((next, (owner, guard, params.clone())));
                    }
                    todo.push((next, (owner, body, params)));
                }
            },
        );
    }
}

/// Does the editor need an instance-specific view of any helper in this expression?
pub fn rebinds_parameters<'p>(
    p: &'p ResolvedProgram,
    active: &'p ResolvedTheory,
    body: &'p Expr,
    locals: &[&'p str],
) -> bool {
    if active.extends.is_none() {
        return false;
    }
    let mut rebound = false;
    let roots = vec![(Some(active), body, locals.to_vec())];
    member_references(p, active, roots, |_, _, site| rebound |= site.is_some());
    rebound
}

/// A row supplies a binder only by name. Remaining binders can come from the comparison.
pub(crate) fn coordinate_binders(arm: &Arm, keys: &[&str]) -> Result<Vec<Option<usize>>, String> {
    let binders = &arm.binders;
    if binders.is_empty() {
        return Ok(Vec::new());
    }
    let named: Vec<_> = binders
        .iter()
        .map(|b| keys.iter().position(|key| *key == b.text))
        .collect();
    if (keys.len() <= 1 || keys.len() == binders.len())
        && named.iter().flatten().collect::<BTreeSet<_>>().len() == keys.len()
    {
        Ok(named)
    } else {
        let binders: Vec<_> = binders.iter().map(|b| b.text.as_str()).collect();
        Err(format!(
            "coordinate keys [{}] must match arm binders [{}]",
            keys.join(", "),
            binders.join(", ")
        ))
    }
}

pub(crate) fn domain_parameters_read<'p>(
    p: &'p ResolvedProgram,
    theory: &'p ResolvedTheory,
) -> BTreeSet<&'p str> {
    let roots = constraint_roots(theory, theory);
    predicate_parameters(p, theory, roots)
}

fn predicate_parameters<'p>(
    p: &'p ResolvedProgram,
    theory: &'p ResolvedTheory,
    roots: Vec<MemberExpression<'p>>,
) -> BTreeSet<&'p str> {
    let mut read = BTreeSet::new();
    member_references(p, theory, roots, |name, call, _| {
        if p.reads_parameter(theory, name, call) {
            read.insert(name);
        }
    });
    read
}

/// Each conjunct can constrain a separate set of coordinates. A disjunction can couple them.
pub fn constraint_parameters<'p>(
    p: &'p ResolvedProgram,
    theory: &'p ResolvedTheory,
) -> Vec<BTreeSet<&'p str>> {
    let mut groups = Vec::new();
    let mut pending: Vec<_> = theory.constraints.iter().map(|c| &c.predicate).collect();
    let root = |expr| (Some(theory), expr, Vec::new());
    while let Some(expr) = pending.pop() {
        match &expr.kind {
            ExprKind::Binary {
                op: BinOp::And,
                lhs,
                rhs,
            } => {
                pending.extend([lhs.as_ref(), rhs.as_ref()]);
            }
            ExprKind::Chain { first, links } => {
                let mut left = first.as_ref();
                for (_, right) in links {
                    groups.push(predicate_parameters(
                        p,
                        theory,
                        vec![root(left), root(right)],
                    ));
                    left = right;
                }
            }
            _ => groups.push(predicate_parameters(p, theory, vec![root(expr)])),
        }
    }
    groups
}

fn constraint_roots<'p>(
    declared: &'p ResolvedTheory,
    instance: &'p ResolvedTheory,
) -> Vec<MemberExpression<'p>> {
    declared
        .constraints
        .iter()
        .map(|constraint| (Some(instance), &constraint.predicate, Vec::new()))
        .collect()
}

impl PlanError {
    fn missing(role: &str, detail: String) -> Self {
        Self::Missing {
            role: role.to_owned(),
            detail,
        }
    }
}

impl<'p> Search<'p, '_> {
    fn producer(&mut self, role: &str) -> Result<Producer<'p>, PlanError> {
        if let Some(hit) = self.memo.get(role) {
            return hit.clone();
        }
        let out = self.search(role);
        self.memo.insert(role.to_string(), out.clone());
        out
    }

    fn search(&mut self, role: &str) -> Result<Producer<'p>, PlanError> {
        let p = self.p;
        let choice = self.choices.get(role);
        let direct = |bridge: &'p ResolvedBridge, arm: &'p Arm| Producer {
            owner: Owner::Bridge(bridge),
            arm,
            hops: 0,
        };
        if let Some(bridge) = self.named {
            return match bridge.arm(role) {
                Some(arm) => Ok(direct(bridge, arm)),
                None => Err(PlanError::missing(
                    role,
                    format!("prediction `{}` does not target role `{role}`", bridge.name),
                )),
            };
        }
        // The nearest theory with a bridge onto the role decides: a child's bridge replaces its parent's.
        for level in &self.chain {
            let mut hits: Vec<_> = bridges_of(p, level)
                .into_iter()
                .filter(|b| !self.trusted_only || !p.candidate_files.contains(&b.span.file))
                .filter_map(|b| b.arm(role).map(|arm| (b, arm)))
                .collect();
            if hits.is_empty() {
                continue;
            }
            if let Some(owner) = choice {
                hits.retain(|(bridge, _)| &bridge.name == owner);
            }
            match hits.as_slice() {
                [] => {
                    return Err(PlanError::missing(
                        role,
                        format!("no selected prediction for `{role}`"),
                    ));
                }
                [(bridge, arm)] => return Ok(direct(bridge, arm)),
                [(first, _), (second, _), ..] => {
                    return Err(PlanError::Ambiguous {
                        role: role.to_owned(),
                        owners: hits.iter().map(|(bridge, _)| bridge.name.clone()).collect(),
                        detail: format!(
                            "predictions `{}` and `{}` both map theory `{}` onto role `{role}`",
                            first.name, second.name, level.name
                        ),
                    });
                }
            }
        }
        let theory = self.chain.first().map_or("?", |t| t.name.as_str());
        if self.active.iter().any(|r| r == role) {
            return Err(PlanError::missing(
                role,
                format!("role `{role}` is only reached through itself"),
            ));
        }
        self.active.push(role.to_string());
        let mut viable: Vec<(&'p ResolvedReduction, &'p Arm, usize)> = Vec::new();
        let mut ambiguous: Option<PlanError> = None;
        for reduction in reductions(p) {
            if choice.is_some_and(|owner| owner != &reduction.name) {
                continue;
            }
            let Some(arm) = reduction.arm(role) else {
                continue;
            };
            // A reduction is a route once every input is reached; reached ambiguously, it makes the
            // role ambiguous too, whatever other route exists.
            let mut hops = 0;
            let mut reached = true;
            let mut through = None;
            for input in &reduction.inputs {
                match self.producer(&input.dotted()) {
                    Ok(upstream) => hops = hops.max(upstream.hops),
                    Err(PlanError::Missing { .. }) => {
                        reached = false;
                        break;
                    }
                    Err(err @ PlanError::Ambiguous { .. }) => {
                        through.get_or_insert(err);
                    }
                }
            }
            if !reached {
                continue;
            }
            match through {
                Some(err) => {
                    ambiguous.get_or_insert(err);
                }
                None if hops < MAX_REDUCTION_HOPS => viable.push((reduction, arm, hops + 1)),
                None => {}
            }
        }
        self.active.pop();
        if let Some(err) = ambiguous {
            return Err(err);
        }
        match viable.as_slice() {
            [(reduction, arm, hops)] => Ok(Producer {
                owner: Owner::Reduction(reduction),
                arm,
                hops: *hops,
            }),
            [] => Err({
                PlanError::missing(
                    role,
                    format!(
                        "no prediction maps theory `{theory}` onto role `{role}`, and no chain of at most {MAX_REDUCTION_HOPS} rules reaches it"
                    ),
                )
            }),
            [(first, ..), (second, ..), ..] => Err(PlanError::Ambiguous {
                role: role.to_owned(),
                owners: viable.iter().map(|(rule, ..)| rule.name.clone()).collect(),
                detail: format!(
                    "rules `{}` and `{}` both reach role `{role}` from theory `{theory}`",
                    first.name, second.name
                ),
            }),
        }
    }
}

impl<'p> Plan<'p> {
    pub(crate) fn for_obligation(mut self, id: &str) -> Self {
        self.scopes = authority_scopes(self.p, id);
        self
    }

    /// The plan of a theory or a named prediction for `roles`, without observation coordinates.
    pub fn for_model(
        program: &'p ElaboratedProgram,
        model: ModelRef<'p>,
        roles: &[String],
    ) -> Result<Self, PlanError> {
        Self::build(
            &program.resolved,
            Some(program),
            model,
            roles,
            BTreeMap::new(),
            &BTreeMap::new(),
        )
    }

    fn build(
        p: &'p ResolvedProgram,
        program: Option<&ElaboratedProgram>,
        model: ModelRef<'p>,
        roles: &[String],
        row_coordinates: RowCoordinates,
        choices: &BTreeMap<String, String>,
    ) -> Result<Self, PlanError> {
        let (theory, named) = match model {
            ModelRef::Theory(theory) => (Some(theory), None),
            ModelRef::Bridge(bridge) => (bridge_theory(p, bridge), Some(bridge)),
        };
        let mut search = Search {
            p,
            chain: theory.map_or_else(Vec::new, |t| p.theory_chain(t)),
            named,
            trusted_only: false,
            choices,
            memo: BTreeMap::new(),
            active: Vec::new(),
        };
        let mut producers = BTreeMap::new();
        let mut needed = Vec::new();
        let mut todo: Vec<String> = Vec::new();
        for role in roles {
            if !needed.contains(role) {
                needed.push(role.clone());
                todo.push(role.clone());
            }
        }
        todo.reverse();
        while let Some(role) = todo.pop() {
            if producers.contains_key(&role) {
                continue;
            }
            let producer = search.producer(&role)?;
            let mut reads = BTreeSet::new();
            role_refs(&producer.arm.body, &mut reads);
            if let Owner::Reduction(r) = producer.owner {
                reads.extend(r.inputs.iter().map(Path::dotted));
            }
            producers.insert(role, producer);
            todo.extend(reads.into_iter().rev());
        }
        let mut arm_bindings = BTreeMap::<_, BTreeSet<_>>::new();
        if row_coordinates.is_empty() {
            // A role-only plan has no observations from which to infer coordinate binding.
            for role in &needed {
                let arm = producers[role].arm;
                let bound = call_locals(arm, true);
                arm_bindings.entry(role.clone()).or_default().insert(bound);
            }
        }
        for (role, coordinates) in row_coordinates {
            let arm = producers[&role].arm;
            if arm.binders.is_empty() {
                continue;
            }
            let bindings = arm_bindings.entry(role).or_default();
            for coordinate in coordinates {
                bindings.insert(coordinate_locals(arm, &coordinate));
            }
        }
        for producer in producers.values() {
            role_calls(&producer.arm.body, |role, call| {
                let arm = producers[role].arm;
                if arm.binders.is_empty() {
                    return;
                }
                let bound = call_locals(arm, call);
                arm_bindings
                    .entry(role.to_owned())
                    .or_default()
                    .insert(bound);
            });
        }
        let mut plan = Plan {
            p,
            scopes: authority_scopes(p, ""),
            theory,
            producers,
            needed,
            arm_bindings,
            stripped: BTreeSet::new(),
        };
        if let Some(program) = program {
            plan.stripped = plan.replaced_bridges(program, &mut search);
        }
        Ok(plan)
    }

    pub(crate) fn producer(&self, role: &str) -> Option<&Producer<'p>> {
        self.producers.get(role)
    }

    pub(crate) fn has_arm_binders(&self) -> bool {
        self.producers
            .values()
            .any(|producer| !producer.arm.binders.is_empty())
    }

    /// Every bridge and reduction the plan evaluates, once each, in role order.
    pub fn owners(&self) -> Vec<Owner<'p>> {
        let mut out: Vec<Owner<'p>> = Vec::new();
        for producer in self.producers.values() {
            if !out.iter().any(|o| o.same(producer.owner)) {
                out.push(producer.owner);
            }
        }
        out
    }

    pub fn domains_hold(&self, program: &ElaboratedProgram, compare: &ResolvedCompare) -> bool {
        crate::compare::rule_domains_hold(program, compare, self, &self.needed)
    }

    /// Visit input producers before their consumers so a failed guard names the source rule.
    pub(crate) fn closure_producers(&self, roles: &[String]) -> Vec<Producer<'p>> {
        let mut todo: Vec<_> = roles.iter().cloned().map(|role| (role, false)).collect();
        let mut seen = BTreeSet::new();
        let mut producers = Vec::new();
        while let Some((role, inputs_visited)) = todo.pop() {
            let Some(&producer) = self.producers.get(&role) else {
                continue;
            };
            if inputs_visited {
                producers.push(producer);
                continue;
            }
            if !seen.insert(role.clone()) {
                continue;
            }
            let mut inputs = BTreeSet::new();
            role_refs(&producer.arm.body, &mut inputs);
            if let Owner::Reduction(r) = producer.owner {
                inputs.extend(r.inputs.iter().map(Path::dotted));
            }
            todo.push((role, true));
            todo.extend(inputs.into_iter().rev().map(|input| (input, false)));
        }
        producers
    }

    pub(crate) fn closure_owners(&self, roles: &[String]) -> Vec<Owner<'p>> {
        let mut owners: Vec<Owner> = Vec::new();
        for producer in self.closure_producers(roles) {
            if !owners.iter().any(|o| o.same(producer.owner)) {
                owners.push(producer.owner);
            }
        }
        owners
    }

    pub(crate) fn effective_grants_for_roles(
        &self,
        roles: &[String],
    ) -> impl Iterator<Item = &'p Path> {
        self.closure_owners(roles)
            .into_iter()
            .flat_map(|owner| self.effective_grants(owner))
    }

    pub(crate) fn grants_for_roles(&self, roles: &[String]) -> BTreeSet<String> {
        self.effective_grants_for_roles(roles)
            .filter(|grant| has_authority(self.p, &self.scopes, grant))
            .map(Path::dotted)
            .collect()
    }

    pub(crate) fn uses_candidate_bridge(&self, roles: &[String]) -> bool {
        self.p.audit_scope.is_some()
            && self.closure_owners(roles).into_iter().any(|owner| {
                matches!(owner, Owner::Bridge(b) if self.p.candidate_files.contains(&b.span.file))
            })
    }

    /// The roles this plan produces, each with its producing arm.
    pub(crate) fn producers(&self) -> impl Iterator<Item = (&str, &Producer<'p>)> {
        self.producers.iter().map(|(role, p)| (role.as_str(), p))
    }

    /// The arms of `owner` the plan evaluates.
    pub fn arms_of(&self, owner: Owner<'p>) -> Vec<&'p Arm> {
        self.producers
            .values()
            .filter(|producer| producer.owner.same(owner))
            .map(|producer| producer.arm)
            .collect()
    }

    /// Inherited bridges whose arms, read in this theory, reach a member or role the theory replaced.
    fn replaced_bridges(
        &self,
        program: &ElaboratedProgram,
        search: &mut Search<'p, '_>,
    ) -> BTreeSet<String> {
        let mut out = BTreeSet::new();
        let Some(theory) = self.theory else {
            return out;
        };
        for owner in self.owners() {
            let Owner::Bridge(bridge) = owner else {
                continue;
            };
            let Some(declared) = bridge_theory(self.p, bridge) else {
                continue;
            };
            let inherited = !bridge_maps(self.p, bridge, &theory.name);
            if bridge.grants.is_empty() || (!inherited && bridge.mixin.is_none()) {
                continue;
            }
            let declaring_parent = declared
                .extends
                .as_ref()
                .and_then(|(parent, _)| self.p.theories.get(parent));
            let changed = |name: &str| {
                if inherited && member_changed(program, theory, declared, name) {
                    return true;
                }
                let Some(mixin) = &bridge.mixin else {
                    return false;
                };
                let same_mixin = |owner: &str| symbol_id(self.p, owner) == symbol_id(self.p, mixin);
                if let Some(original) = declared.overridden_mixin_members.get(name) {
                    let changed = !parameter_narrowed(
                        program,
                        parameter(theory, name),
                        original.parameter.as_ref().map(|original| &original.param),
                    );
                    if changed || same_mixin(&original.mixin) {
                        return changed;
                    }
                }
                // The host or a sibling mixin can replace a member read from the parent.
                declared.origins.get(name) == Some(&declared.name)
                    && !declared
                        .member_mixins
                        .get(name)
                        .is_some_and(|origin| same_mixin(&origin.mixin))
                    && declaring_parent.is_some_and(|parent| {
                        parent.origins.contains_key(name)
                            && member_changed(program, declared, parent, name)
                    })
            };
            let mut member = false;
            let mut checked = BTreeSet::new();
            let roots = bridge
                .arms
                .iter()
                .flat_map(|arm| self.arm_roots(Some(theory), arm));
            member_references(self.p, theory, roots.collect(), |name, _, _| {
                if !member && checked.insert(name) {
                    member = changed(name);
                }
            });
            let mut reads = BTreeSet::new();
            for arm in &bridge.arms {
                role_refs(&arm.body, &mut reads);
            }
            let role = reads.iter().any(|role| {
                !search
                    .producer(role)
                    .is_ok_and(|producer| producer.owner.same(owner))
            });
            let domain_changed = !bridge.grants.is_empty()
                && search
                    .chain
                    .iter()
                    .position(|t| bridge_maps(self.p, bridge, &t.name))
                    .is_some_and(|end| !preserves_constraints(program, &search.chain[..=end]));
            if member || role || domain_changed {
                out.insert(bridge.name.clone());
            }
        }
        out
    }

    fn effective_grants(&self, owner: Owner<'p>) -> impl Iterator<Item = &'p Path> {
        owner.grants().iter().filter(move |grant| match owner {
            Owner::Bridge(b) => {
                !self.stripped.contains(&b.name)
                    && prediction_grant_available(self.p, self.theory, b, grant)
            }
            Owner::Reduction(_) => true,
        })
    }

    fn authorized_grants(&self, owner: Owner<'p>) -> impl Iterator<Item = &'p Path> {
        self.effective_grants(owner)
            .filter(|g| has_authority(self.p, &self.scopes, g))
    }

    /// A requirement can use only premises supplied before its reduction is applied.
    pub(crate) fn missing_requirement(
        &self,
        compare_premises: &BTreeSet<String>,
        theory_premises: &BTreeSet<String>,
        candidate_allowed: &BTreeSet<String>,
    ) -> Option<(&'p ResolvedReduction, String)> {
        for owner in self.owners() {
            let Owner::Reduction(reduction) = owner else {
                continue;
            };
            let input_roles: Vec<_> = reduction.inputs.iter().map(Path::dotted).collect();
            let uses_candidate = self.uses_candidate_bridge(&input_roles);
            let mut missing: Vec<_> = reduction
                .requires
                .iter()
                .map(Path::dotted)
                .filter(|r| {
                    !compare_premises.contains(r)
                        && !candidate_allowed.contains(r)
                        && (uses_candidate || !theory_premises.contains(r))
                })
                .collect();
            let mut inputs: BTreeSet<_> = reduction.inputs.iter().map(Path::dotted).collect();
            let mut seen = BTreeSet::new();
            while !missing.is_empty()
                && let Some(role) = inputs.pop_first()
            {
                if !seen.insert(role.clone()) {
                    continue;
                }
                let upstream = &self.producers[&role];
                if upstream.owner.same(owner) {
                    continue;
                }
                for grant in self.authorized_grants(upstream.owner) {
                    let grant = grant.dotted();
                    missing.retain(|r| r != &grant);
                }
                role_refs(&upstream.arm.body, &mut inputs);
                if let Owner::Reduction(r) = upstream.owner {
                    inputs.extend(r.inputs.iter().map(Path::dotted));
                }
            }
            if let Some(missing) = missing.into_iter().next() {
                return Some((reduction, missing));
            }
        }
        None
    }

    /// Assumptions the plan's bridges and reductions vouch for, with the declaration that grants each.
    pub fn grants(&self) -> Vec<(&'p Path, &'p str)> {
        let mut out = Vec::new();
        for owner in self.owners() {
            out.extend(self.effective_grants(owner).map(|g| (g, owner.name())));
        }
        out
    }

    /// Parameters of the theory that the evaluated prediction and rule arms read.
    pub fn parameters_read(&self) -> BTreeSet<&'p str> {
        self.parameters_read_by(self.producers.values().copied())
    }

    /// Binders needed from the comparison in at least one reached row or role call.
    pub(crate) fn fallback_binders(
        &self,
    ) -> impl Iterator<Item = (&'p Ident, Option<&'p ResolvedRole>)> + '_ {
        self.producers.iter().flat_map(move |(role, producer)| {
            let bindings = self.arm_bindings.get(role);
            let inputs = &self.p.roles[role].coordinates;
            producer
                .arm
                .binders
                .iter()
                .enumerate()
                .filter_map(move |(i, binder)| {
                    if bindings.is_some_and(|rows| {
                        rows.iter().all(|row| row.contains(&binder.text.as_str()))
                    }) {
                        return None;
                    }
                    let coordinate = inputs
                        .get(i)
                        .map(|input| &self.p.roles[&input.role.dotted()]);
                    Some((binder, coordinate))
                })
        })
    }

    /// Declared physical coordinates that a row or an explicit role call did not supply.
    /// Unsigned arms can instead fall back to a theory parameter.
    pub fn scalar_coordinates(&self) -> BTreeSet<&'p str> {
        self.fallback_binders()
            .filter_map(|(b, role)| role.map(|_| b.text.as_str()))
            .collect()
    }

    /// The kernel has one value per free name. A physical input and an independent
    /// model read of its namesake cannot both use that slot.
    pub(crate) fn ambiguous_coordinate(&self, compare: &ResolvedCompare) -> Option<&'p str> {
        let theory = self.theory?;
        let coordinates = self.scalar_coordinates();
        let collisions: BTreeSet<_> = theory
            .params
            .iter()
            .filter(|p| coordinates.contains(p.name.text.as_str()))
            .map(|p| p.name.span)
            .collect();
        if collisions.is_empty() {
            return None;
        }
        // Audit points and seeds copy the parameter's declaration into their
        // generated bindings. They cannot supply a missing observation coordinate.
        for judge in &compare.judges {
            if let plumb_syntax::ast::Judge::At(bindings) = &judge.node
                && let Some(binding) = bindings.iter().find(|b| collisions.contains(&b.name.span))
            {
                return coordinates.get(binding.name.text.as_str()).copied();
            }
        }
        let fallback: BTreeSet<_> = self
            .fallback_binders()
            .filter_map(|(b, role)| role.is_none().then_some(b.span))
            .collect();
        let mut reads = self.parameter_dependencies(self.producers.values().copied(), |b| {
            fallback.contains(&b.span)
        });
        reads.extend(domain_parameters_read(self.p, theory));
        coordinates.intersection(&reads).next().copied()
    }

    pub(crate) fn parameters_read_for_selection(
        &self,
        roles: BTreeSet<String>,
        mut fallback_binders: BTreeSet<Span>,
    ) -> BTreeSet<&'p str> {
        let producers = self.closure_producers(&roles.into_iter().collect::<Vec<_>>());
        // A bare role reference invokes its arm without arguments. Explicit calls supply the binders.
        for producer in &producers {
            expression_names(
                &producer.arm.body,
                &mut Vec::new(),
                true,
                &mut |path, usage| {
                    if usage != NameUse::Call
                        && let Some(upstream) = path.role_ref().and_then(|role| self.producer(role))
                    {
                        fallback_binders.extend(upstream.arm.binders.iter().map(|b| b.span));
                    }
                },
            );
        }
        // A declared role input always has coordinate identity, even when a
        // comparison supplies it and the theory has a namesake parameter.
        for producer in &producers {
            let arm = producer.arm;
            let signature = &self.p.roles[&arm.label.dotted()].coordinates;
            for (binder, _) in arm.binders.iter().zip(signature) {
                fallback_binders.remove(&binder.span);
            }
        }
        self.parameter_dependencies(producers.into_iter(), |b| {
            fallback_binders.contains(&b.span)
        })
    }

    pub(crate) fn parameters_read_by(
        &self,
        producers: impl Iterator<Item = Producer<'p>>,
    ) -> BTreeSet<&'p str> {
        let Some(theory) = self.theory else {
            return BTreeSet::new();
        };
        let roots = producers
            .flat_map(|producer| {
                let lexical = match producer.owner {
                    Owner::Bridge(_) => Some(theory),
                    Owner::Reduction(_) => None,
                };
                self.arm_roots(lexical, producer.arm)
            })
            .collect();
        let mut read = BTreeSet::new();
        member_references(self.p, theory, roots, |name, call, _| {
            if self.p.reads_parameter(theory, name, call) {
                read.insert(name);
            }
        });
        read
    }

    fn parameter_dependencies(
        &self,
        producers: impl Iterator<Item = Producer<'p>>,
        binder_may_read_parameter: impl Fn(&Ident) -> bool,
    ) -> BTreeSet<&'p str> {
        let Some(theory) = self.theory else {
            return BTreeSet::new();
        };
        let mut read = BTreeSet::new();
        let mut roots = Vec::new();
        for producer in producers {
            let lexical = match producer.owner {
                Owner::Bridge(_) => Some(theory),
                Owner::Reduction(_) => {
                    // A rule has no theory members, but its row binders use the same parameter fallback.
                    read.extend(
                        producer
                            .arm
                            .binders
                            .iter()
                            .filter(|b| {
                                binder_may_read_parameter(b)
                                    && producer.arm.body.reads(&b.text)
                                    && self.p.reads_parameter(theory, &b.text, false)
                            })
                            .map(|b| b.text.as_str()),
                    );
                    None
                }
            };
            let locals = producer
                .arm
                .binders
                .iter()
                .filter(|b| {
                    !binder_may_read_parameter(b) || !self.p.reads_parameter(theory, &b.text, false)
                })
                .map(|b| b.text.as_str())
                .collect();
            roots.push((lexical, &producer.arm.body, locals));
        }
        member_references(self.p, theory, roots, |name, call, _| {
            if self.p.reads_parameter(theory, name, call) {
                read.insert(name);
            }
        });
        read
    }

    /// Binders supplied by a row coordinate or an explicit call, for each way the arm is reached.
    pub fn arm_locals(&self, arm: &'p Arm) -> Vec<Vec<&'p str>> {
        self.arm_bindings.get(&arm.label.dotted()).map_or_else(
            || vec![Vec::new()],
            |bindings| bindings.iter().cloned().collect(),
        )
    }

    fn arm_roots(
        &self,
        theory: Option<&'p ResolvedTheory>,
        arm: &'p Arm,
    ) -> impl Iterator<Item = MemberExpression<'p>> {
        self.arm_locals(arm)
            .into_iter()
            .map(move |locals| (theory, &arm.body, locals))
    }

    fn chain(&self, role: &str, out: &mut String) {
        let Some(producer) = self.producers.get(role) else {
            out.push('?');
            return;
        };
        out.push_str(producer.owner.name());
        if let Owner::Reduction(reduction) = producer.owner {
            out.push('(');
            for (i, input) in reduction.inputs.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                self.chain(&input.dotted(), out);
            }
            out.push(')');
        }
    }

    /// The composed chain behind every needed role: a bridge by name, a reduction as `name(inputs)`.
    pub(crate) fn id(&self) -> String {
        let mut chains: Vec<String> = Vec::new();
        for role in &self.needed {
            let mut chain = String::new();
            self.chain(role, &mut chain);
            if !chains.contains(&chain) {
                chains.push(chain);
            }
        }
        chains.join(",")
    }
}

/// The canonical role of every row of an observable: its own for a scalar, its axis manifest's for a
/// vector. `None` when the manifest is not loaded.
pub(crate) fn observable_roles(
    axes: Option<&AxesRoles>,
    obs: &ResolvedObservable,
) -> Option<Vec<Option<String>>> {
    let Type::Named { name, args, .. } = &obs.ty else {
        return None;
    };
    let TypeArg::Name(first) = args.first()? else {
        return None;
    };
    match name.text.as_str() {
        "Scalar" => Some(vec![Some(first.dotted())]),
        "Vector" => axes?.get(&first.dotted()).cloned(),
        _ => None,
    }
}

/// The model of a comparison when it is a theory or a bridge.
#[derive(Clone, Copy)]
pub enum ModelRef<'p> {
    Theory(&'p ResolvedTheory),
    Bridge(&'p ResolvedBridge),
}

pub(crate) fn prediction_targets(p: &ResolvedProgram, theory: &ResolvedTheory) -> BTreeSet<String> {
    p.theory_chain(theory)
        .into_iter()
        .flat_map(|level| bridges_of(p, level))
        .flat_map(|bridge| &bridge.targets)
        .map(Path::dotted)
        .collect()
}

/// Grants supplied by the theory's effective predictions, independent of the roles a scope tests.
pub fn theory_bridge_grants<'p>(
    program: &'p ElaboratedProgram,
    theory: &'p ResolvedTheory,
) -> Vec<&'p Path> {
    prediction_targets(&program.resolved, theory)
        .into_iter()
        .filter_map(|role| Plan::for_model(program, ModelRef::Theory(theory), &[role]).ok())
        .flat_map(|plan| {
            plan.owners()
                .into_iter()
                .filter(|owner| matches!(owner, Owner::Bridge(_)))
                .flat_map(|owner| plan.effective_grants(owner))
                .collect::<Vec<_>>()
        })
        .collect()
}

pub fn effective_theory_grants(
    program: &ElaboratedProgram,
    theory: &ResolvedTheory,
) -> BTreeSet<SymbolId> {
    let p = &program.resolved;
    theory
        .grants
        .iter()
        .chain(theory_bridge_grants(program, theory))
        .map(|grant| symbol_id(p, &grant.dotted()))
        .collect()
}

/// Premises available before a comparison evaluates any of its role producers.
pub struct ConditioningPremises {
    pub(crate) compare: BTreeSet<String>,
    pub(crate) theory: BTreeSet<String>,
    pub(crate) candidate: BTreeSet<String>,
}

impl ConditioningPremises {
    pub fn missing_rule<'p>(&self, plan: &Plan<'p>) -> Option<(&'p ResolvedReduction, String)> {
        plan.missing_requirement(&self.compare, &self.theory, &self.candidate)
    }

    fn available_without_arms(&self, uses_candidate: bool) -> BTreeSet<String> {
        let theory = if uses_candidate {
            &self.candidate
        } else {
            &self.theory
        };
        self.compare.union(theory).cloned().collect()
    }

    pub(crate) fn available(&self, plan: Option<(&Plan<'_>, &[String])>) -> BTreeSet<String> {
        let mut available = self.available_without_arms(
            plan.is_some_and(|(plan, roles)| plan.uses_candidate_bridge(roles)),
        );
        if let Some((plan, roles)) = plan {
            available.extend(plan.grants_for_roles(roles));
        }
        available
    }
}

/// Explore producer choices only to diagnose conditioning. Evaluation still requires a unique
/// plan. Grants from different choices for the same role cannot establish conditioning together.
/// With no requested roles, search independent grant producers. With requested roles, return
/// `None` if every alternative fails to produce them with its guards satisfied.
pub(crate) fn incomplete_plan_premises(
    program: &ElaboratedProgram,
    model: ModelRef<'_>,
    compare: &ResolvedCompare,
    roles: &[String],
    premises: &ConditioningPremises,
    required: &BTreeSet<String>,
) -> Option<BTreeSet<String>> {
    explore_plan_premises(program, model, compare, roles, premises, required)
        .map(|(common, _)| common)
}

/// The common premises of [`incomplete_plan_premises`], and the grants a rule actually evaluated
/// within its domain by one of the explored plans supplies.
fn explore_plan_premises(
    program: &ElaboratedProgram,
    model: ModelRef<'_>,
    compare: &ResolvedCompare,
    roles: &[String],
    premises: &ConditioningPremises,
    required: &BTreeSet<String>,
) -> Option<(BTreeSet<String>, BTreeSet<String>)> {
    let base = premises.available_without_arms(false);
    if roles.is_empty() && required.is_subset(&base) {
        return Some((base, BTreeSet::new()));
    }

    let p = &program.resolved;
    let scopes = authority_scopes(p, &compare.name);
    let mut grant_roles = BTreeSet::new();
    let relevant = |grants: &[Path]| {
        grants
            .iter()
            .any(|g| required.contains(&g.dotted()) && has_authority(p, &scopes, g))
    };
    if roles.is_empty() {
        match model {
            ModelRef::Theory(theory) => {
                for level in p.theory_chain(theory) {
                    for bridge in bridges_of(p, level)
                        .into_iter()
                        .filter(|b| relevant(&b.grants))
                    {
                        grant_roles.extend(bridge.targets.iter().map(Path::dotted));
                    }
                }
                for rule in reductions(p).into_iter().filter(|r| relevant(&r.grants)) {
                    grant_roles.extend(rule.targets.iter().map(Path::dotted));
                }
            }
            ModelRef::Bridge(bridge) if relevant(&bridge.grants) => {
                grant_roles.extend(bridge.targets.iter().map(Path::dotted));
            }
            ModelRef::Bridge(_) => {}
        }
    }
    let grant_roles: Vec<_> = grant_roles.into_iter().collect();
    let mut rule_supplied = BTreeSet::new();
    let mut pending = vec![(roles.to_vec(), BTreeMap::new(), 0, BTreeSet::new())];
    let mut maximal = BTreeMap::<BTreeSet<String>, BTreeSet<String>>::new();
    while let Some((selected, choices, next, previous)) = pending.pop() {
        let (available, arm_grants) = if selected.is_empty() {
            (base.clone(), BTreeSet::new())
        } else {
            let plan = match Plan::build(
                p,
                Some(program),
                model,
                &selected,
                BTreeMap::new(),
                &choices,
            )
            .map(|plan| plan.for_obligation(&compare.name))
            {
                Ok(plan)
                    if premises.missing_rule(&plan).is_none()
                        && plan.domains_hold(program, compare) =>
                {
                    plan
                }
                Ok(_) | Err(PlanError::Missing { .. }) => continue,
                Err(PlanError::Ambiguous { role, owners, .. }) => {
                    pending.extend(owners.into_iter().map(|owner| {
                        let mut alternate = choices.clone();
                        alternate.insert(role.clone(), owner);
                        (selected.clone(), alternate, next, previous.clone())
                    }));
                    continue;
                }
            };
            let mut available =
                premises.available_without_arms(plan.uses_candidate_bridge(&selected));
            let arm_grants = plan.grants_for_roles(&selected);
            available.extend(arm_grants.iter().cloned());
            for owner in plan.closure_owners(&selected) {
                if let Owner::Reduction(_) = owner {
                    rule_supplied.extend(
                        plan.effective_grants(owner)
                            .filter(|grant| has_authority(p, &plan.scopes, grant))
                            .map(Path::dotted),
                    );
                }
            }
            (available, arm_grants)
        };
        let supplied: BTreeSet<_> = required.intersection(&available).cloned().collect();
        let complete = supplied == *required;
        if let Some(common) = maximal.get_mut(&supplied) {
            common.retain(|grant| available.contains(grant));
        } else if !maximal.keys().any(|other| supplied.is_subset(other)) {
            maximal.retain(|other, _| !other.is_subset(&supplied));
            maximal.insert(supplied, available);
        }
        let arm_grants: BTreeSet<_> = arm_grants.intersection(required).cloned().collect();
        if !complete && (selected.is_empty() || !arm_grants.is_subset(&previous)) {
            for (i, role) in grant_roles.iter().enumerate().skip(next) {
                let mut extended = selected.clone();
                extended.push(role.clone());
                pending.push((extended, choices.clone(), i + 1, arm_grants.clone()));
            }
        }
    }
    // Rank by coverage of the explicit requirements and retain common grants for lineage checks.
    let complete = maximal.contains_key(required);
    let mut common = maximal.into_values().reduce(|mut a, b| {
        a.retain(|grant| b.contains(grant));
        a
    })?;
    if !complete {
        common.extend(base);
    }
    Some((common, rule_supplied))
}

pub fn routing_rule_grants(
    program: &ElaboratedProgram,
    theory: &ResolvedTheory,
    compare: &ResolvedCompare,
    premises: &ConditioningPremises,
    required: &BTreeSet<String>,
) -> BTreeSet<SymbolId> {
    let p = &program.resolved;
    let base = premises.available(None);
    let (available, rule_supplied) = explore_plan_premises(
        program,
        ModelRef::Theory(theory),
        compare,
        &[],
        premises,
        required,
    )
    .unwrap_or_default();
    rule_supplied
        .into_iter()
        .filter(|name| !base.contains(name) && required.contains(name) && available.contains(name))
        .map(|name| symbol_id(p, &name))
        .collect()
}

/// Premises a missing role's rule chain could supply if its inputs were reachable.
pub(crate) fn missing_role_grants(
    p: &ResolvedProgram,
    model: ModelRef<'_>,
    roles: &[String],
) -> BTreeSet<String> {
    let ModelRef::Theory(theory) = model else {
        return BTreeSet::new();
    };
    let mut search = Search {
        p,
        chain: p.theory_chain(theory),
        named: None,
        trusted_only: false,
        choices: &BTreeMap::new(),
        memo: BTreeMap::new(),
        active: Vec::new(),
    };
    let rules = reductions(p);
    let mut grants = BTreeSet::new();
    let mut pending: BTreeSet<_> = roles.iter().cloned().collect();
    let mut seen = BTreeSet::new();
    for _ in 0..MAX_REDUCTION_HOPS {
        if pending.is_empty() {
            break;
        }
        for role in std::mem::take(&mut pending) {
            if seen.insert(role.clone())
                && matches!(search.producer(&role), Err(PlanError::Missing { .. }))
            {
                for rule in rules.iter().filter(|rule| rule.arm(&role).is_some()) {
                    grants.extend(rule.grants.iter().map(Path::dotted));
                    pending.extend(rule.inputs.iter().map(Path::dotted));
                }
            }
        }
    }
    grants
}

pub fn standalone_bridge_grants<'p>(
    program: &'p ElaboratedProgram,
    bridge: &'p ResolvedBridge,
) -> Vec<&'p Path> {
    if bridge.mixin.is_none() {
        let p = &program.resolved;
        return bridge
            .grants
            .iter()
            .filter(|grant| {
                crate::graph::prediction_grant_available(p, bridge_theory(p, bridge), bridge, grant)
            })
            .collect();
    }
    let roles: Vec<_> = bridge.targets.iter().map(Path::dotted).collect();
    Plan::for_model(program, ModelRef::Bridge(bridge), &roles)
        .map(|plan| plan.grants().into_iter().map(|(grant, _)| grant).collect())
        .unwrap_or_default()
}

pub fn model_ref<'p>(p: &'p ResolvedProgram, compare: &ResolvedCompare) -> Option<ModelRef<'p>> {
    let mut model = &compare.model;
    if let ExprKind::Call { callee, args } = &model.kind
        && callee.builtin_ref() == Some("joint")
        && let [only] = args.as_slice()
    {
        model = &only.value;
    }
    let ExprKind::Name(path) = &model.kind else {
        return None;
    };
    let name = path.dotted();
    if p.observables.contains_key(&name) {
        return None;
    }
    if let Some(bridge) = p.bridges.get(&name) {
        return Some(ModelRef::Bridge(bridge));
    }
    p.theories.get(&name).map(ModelRef::Theory)
}

#[doc(hidden)]
pub fn comparison_theory<'p>(
    p: &'p ResolvedProgram,
    compare: &ResolvedCompare,
) -> Option<&'p ResolvedTheory> {
    match model_ref(p, compare)? {
        ModelRef::Theory(theory) => Some(theory),
        ModelRef::Bridge(bridge) => bridge_theory(p, bridge),
    }
}

fn observation_coordinates<'p>(
    p: &'p ResolvedProgram,
    program: Option<&'p ElaboratedProgram>,
    observations: impl IntoIterator<Item = &'p Path>,
) -> (Vec<String>, RowCoordinates) {
    let mut roles = Vec::new();
    let mut row_coordinates = BTreeMap::<_, BTreeSet<_>>::new();
    for path in observations {
        if let Some(obs) = p.observables.get(&path.dotted()) {
            let observed = observable_roles(program.map(|p| &p.axes_roles), obs);
            let axis_rows = if let Some(program) = program
                && let Type::Named { name, args, .. } = &obs.ty
                && name.text == "Vector"
                && let Some(TypeArg::Name(axes)) = args.first()
                && let Some(LoadedArtifact::Axes(manifest, _)) =
                    program.artifacts.get(&axes.dotted())
            {
                Some(&manifest.items)
            } else {
                None
            };
            for (index, role) in observed.into_iter().flatten().enumerate() {
                let Some(role) = role else { continue };
                let coordinate = axis_rows
                    .and_then(|rows| rows.get(index))
                    .or_else(|| program?.scalar_axis(&obs.name))
                    .map(|row| match row.typed_coordinates() {
                        Some(values) => values.iter().map(|c| c.name.clone()).collect(),
                        None => row_coordinate_names(&p.units, &row.coordinate),
                    })
                    .unwrap_or_default();
                row_coordinates
                    .entry(role.clone())
                    .or_default()
                    .insert(coordinate);
                roles.push(role);
            }
            for (_, _, role) in obs.stages.iter().filter_map(|s| s.node.model_coordinate()) {
                let role = role.dotted();
                row_coordinates
                    .entry(role.clone())
                    .or_default()
                    .insert(Vec::new());
                roles.push(role);
            }
        }
    }
    (roles, row_coordinates)
}

pub fn surviving_compare_grants<'p>(
    program: &'p ElaboratedProgram,
    compare: &ResolvedCompare,
    premises: &ConditioningPremises,
) -> Vec<&'p Path> {
    let p = &program.resolved;
    let Some(model) = model_ref(p, compare) else {
        return Vec::new();
    };
    let mut grants = Vec::new();
    let (roles, _) = observation_coordinates(p, Some(program), &compare.observed);
    for role in roles {
        let roles = [role];
        let mut pending = vec![BTreeMap::new()];
        let mut common: Option<BTreeMap<String, &Path>> = None;
        while let Some(choices) = pending.pop() {
            match Plan::build(p, Some(program), model, &roles, BTreeMap::new(), &choices)
                .map(|plan| plan.for_obligation(&compare.name))
            {
                Ok(plan)
                    if premises.missing_rule(&plan).is_none()
                        && plan.domains_hold(program, compare) =>
                {
                    let available = plan.grants_for_roles(&roles);
                    if let Some(common) = &mut common {
                        common.retain(|name, _| available.contains(name));
                    } else {
                        common = Some(
                            plan.effective_grants_for_roles(&roles)
                                .filter(|grant| has_authority(p, &plan.scopes, grant))
                                .map(|grant| (grant.dotted(), grant))
                                .collect(),
                        );
                    }
                }
                Err(PlanError::Ambiguous { role, owners, .. }) => {
                    pending.extend(owners.into_iter().map(|owner| {
                        let mut alternate = choices.clone();
                        alternate.insert(role.clone(), owner);
                        alternate
                    }));
                }
                _ => {}
            }
        }
        grants.extend(common.into_iter().flat_map(BTreeMap::into_values));
    }
    grants
}

fn incomplete_compare_grants<'p>(
    program: &'p ElaboratedProgram,
    compare: &ResolvedCompare,
) -> Vec<&'p Path> {
    let p = &program.resolved;
    let (theory, mut grants) = match model_ref(p, compare) {
        Some(ModelRef::Theory(theory)) => (Some(theory), Vec::new()),
        Some(ModelRef::Bridge(bridge)) => (
            bridge_theory(p, bridge),
            standalone_bridge_grants(program, bridge),
        ),
        None => (None, Vec::new()),
    };
    if let Some(theory) = theory {
        grants.extend(theory_bridge_grants(program, theory));
    }
    grants
}

/// Whether the checked comparison or its structurally incomplete model carries physical ontology.
pub fn compare_carries_ontology(program: &ElaboratedProgram, compare: &ResolvedCompare) -> bool {
    use plumb_domain::AssumptionKind::PhysicalOntology;
    let plan = compare_plan(&program.resolved, Some(program), compare);
    if matches!(&plan, Some(Err(_)))
        && incomplete_compare_grants(program, compare)
            .into_iter()
            .any(|grant| {
                program
                    .resolved
                    .assumptions
                    .get(&grant.dotted())
                    .is_some_and(|a| a.kind == PhysicalOntology)
            })
    {
        return true;
    }
    crate::ledger::planned_compare_ledger(program, compare, plan.and_then(Result::ok))
        .assumptions
        .values()
        .any(|a| a.kind == PhysicalOntology)
}

/// The plan of a comparison against a theory or a bridge, for the roles of the observations whose
/// rows are known. `None` for any other model.
pub fn compare_plan<'p>(
    p: &'p ResolvedProgram,
    program: Option<&ElaboratedProgram>,
    compare: &ResolvedCompare,
) -> Option<Result<Plan<'p>, PlanError>> {
    let model = model_ref(p, compare)?;
    let (roles, row_coordinates) = observation_coordinates(p, program, &compare.observed);
    let plan = Plan::build(p, program, model, &roles, row_coordinates, &BTreeMap::new());
    Some(plan.map(|plan| plan.for_obligation(&compare.name)))
}

/// Units for explicit bindings supplied to typed prediction arms after row alignment.
pub fn coordinate_dimensions(
    program: &ElaboratedProgram,
    compare: &ResolvedCompare,
) -> BTreeMap<String, plumb_syntax::ir::Dim> {
    let p = &program.resolved;
    let Some(Ok(plan)) = compare_plan(p, Some(program), compare) else {
        return BTreeMap::new();
    };
    plan.fallback_binders()
        .filter_map(|(binder, role)| Some((binder.text.clone(), role?.dim(&p.units))))
        .collect()
}

/// A role no prediction or rule chain of the compared model reaches.
pub struct MissingRole {
    pub observation: String,
    pub role: String,
    pub coordinate_axes: BTreeSet<String>,
}

/// Every role of the comparison's observations, and every role their arms read, that the model
/// cannot produce, probed one observed role at a time.
pub fn missing_roles(program: &ElaboratedProgram, compare: &ResolvedCompare) -> Vec<MissingRole> {
    let p = &program.resolved;
    let Some(model) = model_ref(p, compare) else {
        return Vec::new();
    };
    let mut missing = BTreeMap::<String, MissingRole>::new();
    for path in &compare.observed {
        let (roles, coordinates) = observation_coordinates(p, Some(program), [path]);
        for role in roles {
            let Err(PlanError::Missing { role: absent, .. }) =
                Plan::for_model(program, model, std::slice::from_ref(&role))
            else {
                continue;
            };
            let entry = missing
                .entry(absent.clone())
                .or_insert_with(|| MissingRole {
                    observation: path.dotted(),
                    role: absent.clone(),
                    coordinate_axes: BTreeSet::new(),
                });
            if let Some(decl) = p.roles.get(&absent)
                && !decl.coordinates.is_empty()
            {
                entry
                    .coordinate_axes
                    .extend(decl.coordinates.iter().map(|c| c.name.text.clone()));
            } else if absent == role {
                entry.coordinate_axes.extend(
                    coordinates
                        .get(&role)
                        .into_iter()
                        .flatten()
                        .flatten()
                        .cloned(),
                );
            }
        }
    }
    missing.into_values().collect()
}

/// What the model side of a comparison reads.
pub(crate) enum ModelReads<'p> {
    Planned(Plan<'p>),
    Possible {
        owners: Vec<Owner<'p>>,
        theory_defs: Vec<(&'p ResolvedTheory, &'p str)>,
    },
}

/// Every bridge and reduction the model side of a comparison may evaluate. Exact once the roles of
/// every observation are known and resolve; otherwise every bridge of the theory and its parents, and
/// every reduction.
pub(crate) fn compare_reads<'p>(
    p: &'p ResolvedProgram,
    program: Option<&ElaboratedProgram>,
    compare: &ResolvedCompare,
) -> ModelReads<'p> {
    let known = compare.observed.iter().all(|path| {
        p.observables
            .get(&path.dotted())
            .and_then(|obs| observable_roles(program.map(|p| &p.axes_roles), obs))
            .is_some_and(|rows| rows.iter().all(Option::is_some))
    });
    if known && let Some(Ok(plan)) = compare_plan(p, program, compare) {
        return ModelReads::Planned(plan);
    }
    let mut owners = Vec::new();
    let mut theory_defs = Vec::new();
    match model_ref(p, compare) {
        Some(ModelRef::Bridge(bridge)) => owners.push(Owner::Bridge(bridge)),
        Some(ModelRef::Theory(theory)) => {
            let chain = p.theory_chain(theory);
            if chain.len() > 1 {
                theory_defs.extend(theory.defs.keys().map(|d| (theory, d.as_str())));
            }
            owners = chain
                .into_iter()
                .flat_map(|level| bridges_of(p, level))
                .map(Owner::Bridge)
                .chain(reductions(p).into_iter().map(Owner::Reduction))
                .collect();
        }
        None => {}
    }
    ModelReads::Possible {
        owners,
        theory_defs,
    }
}
