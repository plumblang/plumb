//! Which bridge or reduction arm produces each observable role for a theory.

use crate::evaluate::graph::{bridge_maps, bridge_theory, free_names, symbol_id};
use crate::syntax::ast::{
    Arm, Expr, ExprKind, Ident, Param, Path, ScopeEntry, ScopePolicy, Type, TypeArg,
    expression_names,
};
use crate::syntax::ir::{
    ResolvedBridge, ResolvedCompare, ResolvedObservable, ResolvedProgram, ResolvedReduction,
    ResolvedScope, ResolvedTheory,
};
use crate::syntax::parser::type_text;
use crate::syntax::span::Span;
use std::collections::{BTreeMap, BTreeSet};

/// The longest chain of reductions composed between a theory's bridges and a role.
pub(crate) const MAX_REDUCTION_HOPS: usize = 6;

/// Per loaded `Axes` artifact, the canonical role of every row.
pub(crate) type AxesRoles = BTreeMap<String, Vec<Option<String>>>;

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
    /// Inherited bridges that no longer vouch for their grants: the theory replaced something they read.
    stripped: BTreeSet<String>,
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

fn member_changed(theory: &ResolvedTheory, ancestor: &ResolvedTheory, name: &str) -> bool {
    if theory.origins.get(name) == ancestor.origins.get(name) {
        return false;
    }
    let param = |t: &ResolvedTheory| {
        t.params
            .iter()
            .find(|p| p.name.text == name)
            .map(|p| type_text(&p.ty))
    };
    // Redeclaring a parameter with the same type only narrows its default box.
    !matches!((param(theory), param(ancestor)), (Some(a), Some(b)) if a == b)
}

pub(crate) fn has_theory_authority(
    p: &ResolvedProgram,
    theory: &ResolvedTheory,
    box_narrowed: impl Fn(&Param, &Param) -> bool,
) -> bool {
    if p.audit_scope.is_none() {
        return true;
    }
    let chain = p.theory_chain(theory);
    let Some(idx) = chain
        .iter()
        .position(|t| !p.candidate_files.contains(&t.span.file))
    else {
        return false;
    };
    let ancestor = chain[idx];
    for name in ancestor.origins.keys() {
        if member_changed(theory, ancestor, name) {
            return false;
        }
        if theory.origins.get(name) != ancestor.origins.get(name) {
            let child_param = theory.params.iter().find(|param| param.name.text == *name);
            let ancestor_param = ancestor
                .params
                .iter()
                .find(|param| param.name.text == *name);
            let narrowed = matches!(
                (child_param, ancestor_param),
                (Some(child), Some(parent)) if box_narrowed(child, parent)
            );
            if !narrowed {
                return false;
            }
        }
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

fn reductions(p: &ResolvedProgram) -> Vec<&ResolvedReduction> {
    let mut seen = BTreeSet::new();
    p.reductions
        .values()
        .filter(|r| seen.insert(symbol_id(p, &r.name)))
        .collect()
}

fn role_refs(e: &Expr, out: &mut BTreeSet<String>) {
    free_names(e, &mut Vec::new(), &mut |p, _| {
        if let Some(key) = p.role_ref() {
            out.insert(key.to_string());
        }
    });
}

/// The parameters and defs of `theory` that the arms read, directly or through its defs.
fn members_read<'p>(
    theory: &'p ResolvedTheory,
    arms: &[&'p Arm],
    binder_may_read_parameter: impl Fn(&Ident) -> bool,
) -> BTreeSet<&'p str> {
    let mut out: BTreeSet<&'p str> = BTreeSet::new();
    let mut todo: Vec<(&'p Expr, Vec<&'p str>)> = arms
        .iter()
        .map(|arm| {
            (
                &arm.body,
                arm.binders
                    .iter()
                    .filter(|b| {
                        !binder_may_read_parameter(b)
                            || !theory.params.iter().any(|p| p.name.text == b.text)
                    })
                    .map(|b| b.text.as_str())
                    .collect(),
            )
        })
        .collect();
    while let Some((body, mut locals)) = todo.pop() {
        let mut names = Vec::new();
        free_names(body, &mut locals, &mut |path, _| names.push(path));
        for path in names {
            if path.declaration {
                continue;
            }
            let [segment] = path.segments.as_slice() else {
                continue;
            };
            if let Some(param) = theory.params.iter().find(|p| p.name.text == segment.text) {
                out.insert(param.name.text.as_str());
            } else if let Some((name, def)) = theory.defs.get_key_value(&segment.text)
                && out.insert(name.as_str())
            {
                let params = def.params.iter().map(|p| p.name.text.as_str()).collect();
                todo.push((&def.body, params));
            }
        }
    }
    out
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
        theory: &'p ResolvedTheory,
        roles: &[String],
    ) -> Result<Self, PlanError> {
        Self::build(p, Some(theory), None, roles)
    }

    /// The plan that reads every role through the one bridge the comparison names.
    pub(crate) fn for_bridge(
        p: &'p ResolvedProgram,
        bridge: &'p ResolvedBridge,
        roles: &[String],
    ) -> Result<Self, PlanError> {
        Self::build(p, bridge_theory(p, bridge), Some(bridge), roles)
    }

    fn build(
        p: &'p ResolvedProgram,
        theory: Option<&'p ResolvedTheory>,
        named: Option<&'p ResolvedBridge>,
        roles: &[String],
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
        let mut plan = Plan {
            p,
            scopes: authority_scopes(p, ""),
            theory,
            producers,
            needed,
            stripped: BTreeSet::new(),
        };
        plan.stripped = plan.replaced_bridges(&mut search);
        Ok(plan)
    }

    pub(crate) fn producer(&self, role: &str) -> Option<&Producer<'p>> {
        self.producers.get(role)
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
    fn replaced_bridges(&self, search: &mut Search<'p>) -> BTreeSet<String> {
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
            if bridge_maps(self.p, bridge, &theory.name) {
                continue;
            }
            let arms = bridge.arms.iter().collect::<Vec<_>>();
            let member = members_read(theory, &arms, |_| true)
                .into_iter()
                .any(|name| member_changed(theory, declared, name));
            let mut reads = BTreeSet::new();
            for arm in &arms {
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

    fn effective_grants(&self, owner: Owner<'p>) -> &'p [Path] {
        if matches!(owner, Owner::Bridge(b) if self.stripped.contains(&b.name)) {
            &[]
        } else {
            owner.grants()
        }
    }

    fn authorized_grants(&self, owner: Owner<'p>) -> impl Iterator<Item = &'p Path> {
        self.effective_grants(owner)
            .iter()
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
            out.extend(
                self.effective_grants(owner)
                    .iter()
                    .map(|g| (g, owner.name())),
            );
        }
        out
    }

    /// Parameters of the theory that the evaluated bridge arms read.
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
                &mut |path, _, call| {
                    if !call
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
        // Without a selected row, a binder can obtain its value from the parameter box.
        self.parameter_dependencies(producers, |_| true)
    }

    fn parameter_dependencies(
        &self,
        producers: impl Iterator<Item = Producer<'p>>,
        binder_may_read_parameter: impl Fn(&Ident) -> bool,
    ) -> BTreeSet<&'p str> {
        let Some(theory) = self.theory else {
            return BTreeSet::new();
        };
        let mut bridge_arms = Vec::new();
        let mut read = BTreeSet::new();
        for producer in producers {
            match producer.owner {
                Owner::Bridge(_) => bridge_arms.push(producer.arm),
                Owner::Reduction(_) => {
                    // A rule has no theory members, but its row binders use the same parameter fallback.
                    read.extend(
                        producer
                            .arm
                            .binders
                            .iter()
                            .filter(|b| {
                                binder_may_read_parameter(b) && producer.arm.body.reads(&b.text)
                            })
                            .map(|b| b.text.as_str()),
                    );
                }
            }
        }
        read.extend(members_read(
            theory,
            &bridge_arms,
            binder_may_read_parameter,
        ));
        read.retain(|name| theory.params.iter().any(|p| p.name.text == *name));
        read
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

/// The plan of a comparison against a theory or a bridge, for the roles of the observations whose
/// rows are known. `None` for any other model.
pub(crate) fn compare_plan<'p>(
    p: &'p ResolvedProgram,
    axes: Option<&AxesRoles>,
    compare: &ResolvedCompare,
) -> Option<Result<Plan<'p>, PlanError>> {
    let model = model_ref(p, compare)?;
    let mut roles = Vec::new();
    for path in &compare.observed {
        if let Some(obs) = p.observables.get(&path.dotted()) {
            roles.extend(observable_roles(axes, obs).into_iter().flatten().flatten());
            roles.extend(obs.stages.iter().filter_map(|stage| {
                stage
                    .node
                    .model_coordinate()
                    .map(|(_, _, role)| role.dotted())
            }));
        }
    }
    let plan = match model {
        ModelRef::Theory(theory) => Plan::for_theory(p, theory, &roles),
        ModelRef::Bridge(bridge) => Plan::for_bridge(p, bridge, &roles),
    };
    Some(plan.map(|plan| plan.for_obligation(&compare.name)))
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
    axes: Option<&AxesRoles>,
    compare: &ResolvedCompare,
) -> ModelReads<'p> {
    let known = compare.observed.iter().all(|path| {
        p.observables
            .get(&path.dotted())
            .and_then(|obs| observable_roles(axes, obs))
            .is_some_and(|rows| rows.iter().all(Option::is_some))
    });
    if known && let Some(Ok(plan)) = compare_plan(p, axes, compare) {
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
