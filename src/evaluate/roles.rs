//! Which bridge or reduction arm produces each observable role for a theory.

use crate::evaluate::compare::{box_narrowed, row_coordinate_name};
use crate::evaluate::graph::{
    Lexical, Node, Target, bridge_maps, bridge_theory, prediction_grant_available, resolve,
    symbol_id,
};
use crate::syntax::ast::{
    Arm, Expr, ExprKind, Ident, NameUse, Param, Path, ScopeEntry, ScopePolicy, Type, TypeArg,
    expression_names,
};
use crate::syntax::diag::{Code, Diagnostic};
use crate::syntax::ir::{
    ElaboratedProgram, LoadedArtifact, ResolvedBridge, ResolvedCompare, ResolvedObservable,
    ResolvedProgram, ResolvedReduction, ResolvedScope, ResolvedTheory,
};
use crate::syntax::parser::type_text;
use crate::syntax::span::Span;
use std::collections::{BTreeMap, BTreeSet};

/// The longest chain of reductions composed between a theory's bridges and a role.
pub(crate) const MAX_REDUCTION_HOPS: usize = 6;

/// Per loaded `Axes` artifact, the canonical role of every row.
pub(crate) type AxesRoles = BTreeMap<String, Vec<Option<String>>>;
type RowCoordinates<'a> = BTreeMap<String, BTreeSet<Option<&'a str>>>;

#[derive(Clone, Copy)]
pub(crate) enum Owner<'p> {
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
pub(crate) enum PlanError {
    Missing(String),
    Ambiguous(String),
}

/// The roles a comparison needs from one theory, each with the arm that produces it.
pub(crate) struct Plan<'p> {
    p: &'p ResolvedProgram,
    scopes: Vec<&'p ResolvedScope>,
    /// The theory whose parameters and defs every bridge arm reads, inherited bridges included.
    pub(crate) theory: Option<&'p ResolvedTheory>,
    producers: BTreeMap<String, Producer<'p>>,
    /// The roles the comparison asked for, in the order it reads them.
    needed: Vec<String>,
    arm_bindings: BTreeMap<String, BTreeSet<Vec<&'p str>>>,
    /// Inherited bridges that no longer vouch for their grants: the theory replaced something they read.
    stripped: BTreeSet<String>,
}

fn coordinate_locals<'a>(arm: &'a Arm, coordinate: Option<&str>) -> Vec<&'a str> {
    let coordinate = coordinate.and_then(row_coordinate_name);
    arm.binders
        .iter()
        .map(|binder| binder.text.as_str())
        .filter(|name| {
            coordinate
                .as_deref()
                .is_some_and(|c| arm.coordinate_binds(name, c))
        })
        .collect()
}

fn call_locals(arm: &Arm, call: bool) -> Vec<&str> {
    if call {
        arm.binders.iter().map(|b| b.text.as_str()).collect()
    } else {
        Vec::new()
    }
}

struct Search<'p> {
    p: &'p ResolvedProgram,
    chain: Vec<&'p ResolvedTheory>,
    named: Option<&'p ResolvedBridge>,
    trusted_only: bool,
    memo: BTreeMap<String, Result<Producer<'p>, PlanError>>,
    active: Vec<String>,
}

/// The bridges declared for exactly `theory`, one per canonical symbol.
pub(crate) fn bridges_of<'p>(
    p: &'p ResolvedProgram,
    theory: &ResolvedTheory,
) -> Vec<&'p ResolvedBridge> {
    let mut seen = BTreeSet::new();
    p.bridges
        .values()
        .filter(|b| bridge_maps(p, b, &theory.name) && seen.insert(symbol_id(p, &b.name)))
        .collect()
}

pub(crate) fn authority_scopes<'p>(
    p: &'p ResolvedProgram,
    obligation: &str,
) -> Vec<&'p ResolvedScope> {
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

pub(crate) fn has_authority(p: &ResolvedProgram, scopes: &[&ResolvedScope], path: &Path) -> bool {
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

pub(crate) fn theory_grant_authorized(
    p: &ResolvedProgram,
    scopes: &[&ResolvedScope],
    grant: &Path,
    theory_authorized: bool,
) -> bool {
    let own = p.candidate_files.contains(&grant.span.file);
    has_authority(p, scopes, grant) && (own || theory_authorized)
}

fn member_changed(
    program: &ElaboratedProgram,
    theory: &ResolvedTheory,
    ancestor: &ResolvedTheory,
    name: &str,
) -> bool {
    if theory.origins.get(name) == ancestor.origins.get(name) {
        return false;
    }
    let child = theory.params.iter().find(|p| p.name.text == name);
    let prior = ancestor.params.iter().find(|p| p.name.text == name);
    !matches!((child, prior), (Some(c), Some(a))
        if type_text(&c.ty) == type_text(&a.ty) && box_narrowed(program, c, a))
}

pub(crate) fn has_theory_authority(program: &ElaboratedProgram, theory: &ResolvedTheory) -> bool {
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
    if ancestor
        .origins
        .keys()
        .any(|name| member_changed(program, theory, ancestor, name))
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
                    Err(PlanError::Missing(_))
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
        expression_names(body, locals, true, &mut |path, _, usage| {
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
        shadows(
            &def.body,
            &mut def.params.iter().map(|p| p.name.text.as_str()).collect(),
        )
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
                    .map(|&coordinate| coordinate_locals(arm, coordinate)),
            )
            .peekable();
        if bindings.peek().is_none() {
            shadows(&arm.body, &mut Vec::new())
        } else {
            bindings.any(|mut locals| shadows(&arm.body, &mut locals))
        }
    })
}

pub(crate) fn check_variant_relaxations(program: &ElaboratedProgram) -> Vec<Diagnostic> {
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
        let roles: BTreeSet<_> = p
            .theory_chain(parent)
            .iter()
            .flat_map(|level| bridges_of(p, level))
            .flat_map(|bridge| bridge.targets.iter().map(Path::dotted))
            .collect();
        let mut grants: BTreeSet<_> = parent.grants.iter().map(Path::dotted).collect();
        for role in roles {
            if let Ok(plan) = Plan::for_theory(p, Some(program), parent, &[role]) {
                grants.extend(
                    plan.grants()
                        .into_iter()
                        .filter(|(_, owner)| p.bridges.contains_key(*owner))
                        .map(|(grant, _)| grant.dotted()),
                );
            }
        }
        for relaxation in &theory.relaxations {
            let name = relaxation.dotted();
            if !grants
                .iter()
                .any(|grant| symbol_id(p, grant) == symbol_id(p, &name))
            {
                let help = if grants.is_empty() {
                    "the base theory and its predictions grant no assumptions. Remove this `relax` clause".into()
                } else {
                    format!(
                        "the base theory and its predictions grant {}. Choose one of these assumptions or remove the clause",
                        grants
                            .iter()
                            .map(|grant| format!("`{grant}`"))
                            .collect::<Vec<_>>()
                            .join(", ")
                    )
                };
                diagnostics.push(Diagnostic::syntax_error(
                    Code::InvalidVariant,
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
    expression_names(expr, &mut Vec::new(), false, &mut |path, _, call| {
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
    mut todo: Vec<MemberExpression<'p>>,
    mut visit: impl FnMut(&'p ResolvedTheory, &'p str, bool),
) {
    let mut visited = BTreeSet::new();
    let mut visited_tables = BTreeSet::new();
    while let Some((theory, body, mut locals)) = todo.pop() {
        expression_names(body, &mut locals, true, &mut |path, _, usage| {
            let call = usage == NameUse::Call;
            let member = match path.segments.as_slice() {
                [name] if !path.declaration => theory.map(|t| (t, name.text.as_str())),
                [owner, name] => p.theories.get(&owner.text).map(|t| (t, name.text.as_str())),
                _ => None,
            };
            if usage != NameUse::FoldSource
                && let Some((owner, name)) = member
            {
                let is_parameter = p.reads_parameter(owner, name, call);
                if owner.name == active.name
                    || (is_parameter && p.theory_chain_contains(active, owner))
                {
                    visit(owner, name, call);
                }
            }
            let lex = Lexical {
                theory,
                owner: None,
            };
            let (owner, body, params): (_, _, &[Param]) = match resolve(p, lex, path, usage) {
                Some(Target::Node(Node::TheoryDef(owner, name))) => {
                    let owner = &p.theories[&owner];
                    let def = &owner.defs[&name];
                    (Some(owner), &def.body, &def.params)
                }
                Some(Target::Node(Node::Def(name))) => {
                    let def = &p.defs[&name].def;
                    (None, &def.body, &def.params)
                }
                Some(Target::Node(Node::Convention(name))) if !call => {
                    (None, &p.conventions[&name].value, &[])
                }
                Some(Target::InlineTable(name)) if visited_tables.insert(name) => {
                    todo.extend(
                        p.tables[name]
                            .rows
                            .iter()
                            .flat_map(|row| &row.cells)
                            .map(|cell| (None, cell, Vec::new())),
                    );
                    return;
                }
                _ => return,
            };
            if visited.insert((owner.map(|t| t.name.as_str()), body.span)) {
                let params = params.iter().map(|p| p.name.text.as_str()).collect();
                todo.push((owner, body, params));
            }
        });
    }
}

impl<'p> Search<'p> {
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
        let direct = |bridge: &'p ResolvedBridge, arm: &'p Arm| Producer {
            owner: Owner::Bridge(bridge),
            arm,
            hops: 0,
        };
        if let Some(bridge) = self.named {
            return match bridge.arm(role) {
                Some(arm) => Ok(direct(bridge, arm)),
                None => Err(PlanError::Missing(format!(
                    "prediction `{}` does not target role `{role}`",
                    bridge.name
                ))),
            };
        }
        // The nearest theory with a bridge onto the role decides: a child's bridge replaces its parent's.
        for level in &self.chain {
            let hits: Vec<_> = bridges_of(p, level)
                .into_iter()
                .filter(|b| !self.trusted_only || !p.candidate_files.contains(&b.span.file))
                .filter_map(|b| b.arm(role).map(|arm| (b, arm)))
                .collect();
            match hits.as_slice() {
                [] => {}
                [(bridge, arm)] => return Ok(direct(bridge, arm)),
                [(first, _), (second, _), ..] => {
                    return Err(PlanError::Ambiguous(format!(
                        "predictions `{}` and `{}` both map theory `{}` onto role `{role}`",
                        first.name, second.name, level.name
                    )));
                }
            }
        }
        let theory = self.chain.first().map_or("?", |t| t.name.as_str());
        if self.active.iter().any(|r| r == role) {
            return Err(PlanError::Missing(format!(
                "role `{role}` is only reached through itself"
            )));
        }
        self.active.push(role.to_string());
        let mut viable: Vec<(&'p ResolvedReduction, &'p Arm, usize)> = Vec::new();
        let mut ambiguous: Option<PlanError> = None;
        for reduction in reductions(p) {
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
                    Err(PlanError::Missing(_)) => {
                        reached = false;
                        break;
                    }
                    Err(err @ PlanError::Ambiguous(_)) => {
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
                PlanError::Missing(format!(
                    "no prediction maps theory `{theory}` onto role `{role}`, and no chain of at most {MAX_REDUCTION_HOPS} rules reaches it"
                ))
            }),
            [(first, ..), (second, ..), ..] => Err(PlanError::Ambiguous(format!(
                "rules `{}` and `{}` both reach role `{role}` from theory `{theory}`",
                first.name, second.name
            ))),
        }
    }
}

impl<'p> Plan<'p> {
    pub(crate) fn for_obligation(mut self, id: &str) -> Self {
        self.scopes = authority_scopes(self.p, id);
        self
    }

    /// The plan of `theory` for `roles`: its own and inherited bridges first, reviewed reductions after.
    pub(crate) fn for_theory(
        p: &'p ResolvedProgram,
        program: Option<&ElaboratedProgram>,
        theory: &'p ResolvedTheory,
        roles: &[String],
    ) -> Result<Self, PlanError> {
        Self::build(p, program, Some(theory), None, roles, BTreeMap::new())
    }

    fn build(
        p: &'p ResolvedProgram,
        program: Option<&ElaboratedProgram>,
        theory: Option<&'p ResolvedTheory>,
        named: Option<&'p ResolvedBridge>,
        roles: &[String],
        row_coordinates: RowCoordinates<'_>,
    ) -> Result<Self, PlanError> {
        let mut search = Search {
            p,
            chain: theory.map_or_else(Vec::new, |t| p.theory_chain(t)),
            named,
            trusted_only: false,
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
                bindings.insert(coordinate_locals(arm, coordinate));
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
    pub(crate) fn owners(&self) -> Vec<Owner<'p>> {
        let mut out: Vec<Owner<'p>> = Vec::new();
        for producer in self.producers.values() {
            if !out.iter().any(|o| o.same(producer.owner)) {
                out.push(producer.owner);
            }
        }
        out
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

    /// The arms of `owner` the plan evaluates.
    pub(crate) fn arms_of(&self, owner: Owner<'p>) -> Vec<&'p Arm> {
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
        search: &mut Search<'p>,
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
            if bridge.grants.is_empty() || bridge_maps(self.p, bridge, &theory.name) {
                continue;
            }
            let mut member = false;
            let mut checked = BTreeSet::new();
            let roots = bridge
                .arms
                .iter()
                .flat_map(|arm| self.arm_roots(Some(theory), arm));
            member_references(self.p, theory, roots.collect(), |owner, name, call| {
                let reads_member = owner.name == theory.name
                    || (self.p.reads_parameter(owner, name, call)
                        && self.p.reads_parameter(theory, name, false));
                if !member && reads_member && checked.insert(name) {
                    member = member_changed(program, theory, declared, name);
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
            if member || role {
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
    pub(crate) fn grants(&self) -> Vec<(&'p Path, &'p str)> {
        let mut out = Vec::new();
        for owner in self.owners() {
            out.extend(self.effective_grants(owner).map(|g| (g, owner.name())));
        }
        out
    }

    /// Parameters of the theory that the evaluated prediction and rule arms read.
    pub(crate) fn parameters_read(&self) -> BTreeSet<&'p str> {
        self.parameters_read_by(self.producers.values().copied())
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
                &mut |path, _, usage| {
                    if usage != NameUse::Call
                        && let Some(upstream) = path.role_ref().and_then(|role| self.producer(role))
                    {
                        fallback_binders.extend(upstream.arm.binders.iter().map(|b| b.span));
                    }
                },
            );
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
        member_references(self.p, theory, roots, |owner, name, call| {
            if self.p.reads_parameter(owner, name, call) {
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
        member_references(self.p, theory, roots, |owner, name, call| {
            if self.p.reads_parameter(owner, name, call) {
                read.insert(name);
            }
        });
        read
    }

    /// Binders supplied by a row coordinate or an explicit call, for each way the arm is reached.
    pub(crate) fn arm_locals(&self, arm: &'p Arm) -> Vec<Vec<&'p str>> {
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
pub(crate) enum ModelRef<'p> {
    Theory(&'p ResolvedTheory),
    Bridge(&'p ResolvedBridge),
}

pub(crate) fn model_ref<'p>(
    p: &'p ResolvedProgram,
    compare: &ResolvedCompare,
) -> Option<ModelRef<'p>> {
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

fn observation_coordinates<'p>(
    p: &'p ResolvedProgram,
    program: Option<&'p ElaboratedProgram>,
    observations: impl IntoIterator<Item = &'p Path>,
) -> (Vec<String>, RowCoordinates<'p>) {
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
                    .map(|row| row.coordinate.as_str());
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
                    .insert(None);
                roles.push(role);
            }
        }
    }
    (roles, row_coordinates)
}

/// The plan of a comparison against a theory or a bridge, for the roles of the observations whose
/// rows are known. `None` for any other model.
pub(crate) fn compare_plan<'p>(
    p: &'p ResolvedProgram,
    program: Option<&ElaboratedProgram>,
    compare: &ResolvedCompare,
) -> Option<Result<Plan<'p>, PlanError>> {
    let model = model_ref(p, compare)?;
    let (roles, row_coordinates) = observation_coordinates(p, program, &compare.observed);
    let result = match model {
        ModelRef::Theory(theory) => {
            Plan::build(p, program, Some(theory), None, &roles, row_coordinates)
        }
        ModelRef::Bridge(bridge) => Plan::build(
            p,
            program,
            bridge_theory(p, bridge),
            Some(bridge),
            &roles,
            row_coordinates,
        ),
    };
    Some(result.map(|plan| plan.for_obligation(&compare.name)))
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
