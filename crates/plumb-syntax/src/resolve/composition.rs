use super::*;
use crate::ir::{MixinMemberOrigin, OverriddenMixinMember, OverriddenMixinParam, SymbolId};

pub(super) fn instantiate(declarations: &mut Declarations) {
    let p = &mut declarations.program;
    let mut resolver = Resolver::new(p, &declarations.names, &mut declarations.diagnostics);
    require_composition(&mut resolver);
    let rewrites = resolver.rewrites;
    apply_rewrites(&rewrites, &mut declarations.diagnostics, |apply| {
        for_each_path(p, apply);
    });

    let mut bodies = BTreeMap::new();
    for (name, item) in declarations.program.mixins.clone() {
        let ItemKind::Mixin {
            name: id, members, ..
        } = item.kind
        else {
            unreachable!();
        };
        let body = declarations.collect_theory(name.clone(), id.span, item.span, &members);
        bodies.insert(name, body);
    }
    let p = &mut declarations.program;
    let origins = &p.symbol_origins;
    let id = |name: &str| {
        origins
            .get(name)
            .cloned()
            .unwrap_or_else(|| (ENTRY.into(), name.into()))
    };
    let sort_includes = |paths: &mut [Path]| {
        paths.sort_by_cached_key(|path| id(&path.dotted()));
    };
    for body in bodies.values_mut() {
        sort_includes(&mut body.includes);
    }
    let includes = bodies.iter().map(|(name, body)| (name, &body.includes));
    check_cycles(
        includes,
        "mixin inclusion",
        &id,
        &mut declarations.diagnostics,
    );
    check_cycles(
        p.assumption_bundles.iter(),
        "assumption bundle",
        &id,
        &mut declarations.diagnostics,
    );

    for (host, theory) in &mut p.theories {
        sort_includes(&mut theory.includes);
        let mut seen = BTreeSet::new();
        let mut mixin_members = BTreeMap::new();
        let mut todo: Vec<_> = theory
            .includes
            .iter()
            .rev()
            .map(|path| (path, path.span))
            .collect();
        while let Some((path, site)) = todo.pop() {
            let mixin = path.dotted();
            let Some(body) = bodies.get(&mixin) else {
                continue;
            };
            if !seen.insert(id(&mixin)) {
                continue;
            }
            let source = &p.mixins[&mixin];
            let ItemKind::Mixin {
                name: mixin_name,
                predictions,
                ..
            } = &source.kind
            else {
                unreachable!();
            };
            // Referee inclusions resolve within the independently validated referee closure.
            if p.candidate_files.contains(&source.span.file)
                && !p.candidate_files.contains(&site.file)
            {
                declarations.diagnostics.push(error(
                    Code::CandidateShadowing,
                    site,
                    format!("referee inclusion resolves to candidate mixin `{mixin}`"),
                ));
                continue;
            }
            let origin = MixinMemberOrigin {
                mixin: mixin.clone(),
                site,
            };
            for param in &body.params {
                let name = &param.name.text;
                if !declare_mixin_member(
                    &mut mixin_members,
                    name,
                    &mixin,
                    site,
                    &mut declarations.diagnostics,
                ) {
                    continue;
                }
                if theory.params.iter().any(|p| p.name.text == *name)
                    || theory.defs.contains_key(name)
                {
                    theory.overridden_mixin_members.insert(
                        name.clone(),
                        OverriddenMixinMember {
                            mixin: mixin.clone(),
                            parameter: Some(OverriddenMixinParam {
                                key: format!("{host}::displaced({name})"),
                                param: param.clone(),
                            }),
                        },
                    );
                } else {
                    theory.params.push(param.clone());
                    theory.member_mixins.insert(name.clone(), origin.clone());
                }
            }
            for (name, def) in &body.defs {
                if !declare_mixin_member(
                    &mut mixin_members,
                    name,
                    &mixin,
                    site,
                    &mut declarations.diagnostics,
                ) {
                    continue;
                }
                let parameter = theory.params.iter().find(|p| p.name.text == *name);
                if parameter.is_some() || theory.defs.contains_key(name) {
                    if let Some(param) = parameter
                        && !def.params.is_empty()
                        && theory.overrides.contains(name)
                    {
                        declarations.diagnostics.push(error(
                            Code::DimensionMismatch,
                            param.name.span,
                            format!("parameter `{name}` replaces a member of mixin `{mixin}` that takes {} argument(s)", def.params.len()),
                        ));
                    }
                    theory.overridden_mixin_members.insert(
                        name.clone(),
                        OverriddenMixinMember {
                            mixin: mixin.clone(),
                            parameter: None,
                        },
                    );
                } else {
                    theory.defs.insert(name.clone(), def.clone());
                    theory.member_mixins.insert(name.clone(), origin.clone());
                }
            }
            declarations
                .mixin_grants
                .entry(host.clone())
                .or_default()
                .extend(
                    body.grants
                        .iter()
                        .map(|grant| Path::named(&grant.dotted(), site)),
                );
            let mut groups = BTreeMap::new();
            for prediction in predictions {
                let ItemKind::Predict {
                    name,
                    targets,
                    grants,
                    arms,
                    ..
                } = &prediction.kind
                else {
                    unreachable!();
                };
                let local = &name.text[mixin_name.text.len() + 1..];
                if !declare(&mut groups, local, name.span, &mut declarations.diagnostics) {
                    continue;
                }
                let name_key = format!("{host}::include({mixin}).{local}");
                let exposed = format!("{host}.{local}");
                if let Entry::Vacant(slot) = declarations.names.mixin_groups.entry(exposed.clone())
                {
                    slot.insert(name_key.clone());
                } else {
                    declarations.diagnostics.push(error(
                        Code::DuplicateDefinition,
                        site,
                        format!("mixins both declare prediction group `{exposed}`"),
                    ));
                }
                p.bridges.insert(
                    name_key.clone(),
                    ResolvedBridge {
                        is_override: false,
                        name: name_key,
                        theory: host.clone(),
                        theory_span: theory.name_span,
                        mixin: Some(mixin.clone()),
                        targets: targets.clone(),
                        grants: grants.as_ref().map_or_else(Vec::new, |g| g.node.clone()),
                        arms: arms.clone(),
                        span: site,
                        name_span: name.span,
                    },
                );
            }
            todo.extend(body.includes.iter().rev().map(|path| (path, site)));
        }
    }
}

pub(super) fn mixin_capture(
    p: &ResolvedProgram,
    theory: &ResolvedTheory,
    mixin: &str,
    site: Span,
    name: &str,
    span: Span,
) -> Diagnostic {
    let host = symbol_id(p, &theory.name).1;
    let mixin = symbol_id(p, mixin).1;
    let mut diagnostic = error(
        Code::DuplicateDefinition,
        span,
        format!(
            "host member `{name}` of theory `{host}` shadows a module definition used by mixin `{mixin}`; rename the member"
        ),
    );
    diagnostic.secondary.push(Label {
        span: site,
        text: format!("mixin `{mixin}` is included here"),
    });
    diagnostic
}

fn declare_mixin_member(
    members: &mut BTreeMap<String, String>,
    name: &str,
    mixin: &str,
    span: Span,
    diagnostics: &mut Vec<Diagnostic>,
) -> bool {
    match members.entry(name.to_owned()) {
        Entry::Vacant(entry) => {
            entry.insert(mixin.to_owned());
            true
        }
        Entry::Occupied(entry) => {
            diagnostics.push(error(
                Code::DuplicateDefinition,
                span,
                format!(
                    "mixins `{}` and `{mixin}` both declare member `{name}`",
                    entry.get()
                ),
            ));
            false
        }
    }
}

fn check_cycles<'a>(
    edges: impl Iterator<Item = (&'a String, &'a Vec<Path>)>,
    kind: &str,
    id: &impl Fn(&str) -> SymbolId,
    diagnostics: &mut Vec<Diagnostic>,
) {
    let edges: BTreeMap<_, _> = edges
        .map(|(name, paths)| (id(name), paths.as_slice()))
        .collect();
    let mut done = BTreeSet::new();
    let mut active = BTreeSet::new();
    for root in edges.keys() {
        if done.contains(root) {
            continue;
        }
        active.insert(root.clone());
        let mut stack = vec![(root.clone(), edges[root].iter())];
        while let Some((node, paths)) = stack.last_mut() {
            let Some(path) = paths.next() else {
                let finished = node.clone();
                active.remove(&finished);
                done.insert(finished);
                stack.pop();
                continue;
            };
            let next = id(&path.dotted());
            if active.contains(&next) {
                let route = stack
                    .iter()
                    .skip_while(|(node, _)| *node != next)
                    .map(|(node, _)| node.1.as_str())
                    .chain(std::iter::once(next.1.as_str()))
                    .collect::<Vec<_>>()
                    .join(" -> ");
                diagnostics.push(error(
                    Code::DependencyCycle,
                    path.span,
                    format!("{kind} cycle: {route}"),
                ));
            } else if let Some(paths) = edges.get(&next)
                && !done.contains(&next)
            {
                active.insert(next.clone());
                stack.push((next, paths.iter()));
            }
        }
    }
}

fn check_replacement(
    span: Span,
    kind: &str,
    name: &str,
    is_override: bool,
    exists: bool,
    diagnostics: &mut Vec<Diagnostic>,
) {
    if is_override == exists {
        return;
    }
    let (message, help) = if exists {
        (
            format!("`{name}` already belongs to the parent theory or an included mixin"),
            format!("write `override {kind} {name}` to replace it explicitly"),
        )
    } else {
        (
            format!(
                "cannot override `{name}` because the parent theory and included mixins do not supply it"
            ),
            format!(
                "use `{kind} {name}` for a new declaration or name an existing {}",
                if kind == "predict" {
                    "predicted role"
                } else {
                    "member"
                }
            ),
        )
    };
    diagnostics.push(Diagnostic::syntax_error(
        Code::InvalidComposition,
        span,
        message,
        help,
    ));
}

fn mixin_collision(site: Span, name: &str, diagnostics: &mut Vec<Diagnostic>) {
    diagnostics.push(Diagnostic::syntax_error(
        Code::InvalidComposition,
        site,
        format!("the included mixin would replace inherited `{name}`"),
        "include components with distinct names and write replacements explicitly in the theory using `override`",
    ));
}

pub(super) fn check_members(
    theory: &ResolvedTheory,
    parent: Option<&ResolvedTheory>,
    diagnostics: &mut Vec<Diagnostic>,
) {
    let params = theory.params.iter().map(|p| (&p.name, "param"));
    let defs = theory.defs.values().map(|d| (&d.name, "def"));
    for (id, kind) in params.chain(defs) {
        let name = &id.text;
        if name.contains('[') {
            // Generated multipole slots are covered by the source binding.
            continue;
        }
        let inherited = parent.is_some_and(|p| p.origins.contains_key(name));
        if let Some(origin) = theory.member_mixins.get(name) {
            if inherited {
                mixin_collision(origin.site, name, diagnostics);
            }
            continue;
        }
        check_replacement(
            id.span,
            kind,
            name,
            theory.overrides.contains(name),
            inherited || theory.overridden_mixin_members.contains_key(name),
            diagnostics,
        );
    }
}

fn check_predictions(
    p: &ResolvedProgram,
    diagnostics: &mut Vec<Diagnostic>,
) -> BTreeSet<(SymbolId, SymbolId)> {
    // Imports can expose one declaration through several aliases.
    let mut checked = BTreeSet::new();
    let mut direct = BTreeSet::new();
    let mut mixed = BTreeMap::new();
    let mut targets = Vec::new();
    for bridge in p.bridges.values() {
        let host = symbol_id(p, &bridge.theory);
        if !checked.insert((host.clone(), bridge.name_span)) {
            continue;
        }
        for target in &bridge.targets {
            let name = target.dotted();
            let key = (host.clone(), symbol_id(p, &name));
            if let Some(mixin) = &bridge.mixin {
                if let Some(previous) = mixed.insert(key.clone(), mixin) {
                    diagnostics.push(error(
                        Code::DuplicateDefinition,
                        target.span,
                        format!("predictions from mixins `{previous}` and `{mixin}` both target role `{name}` in `{}`", bridge.theory),
                    ));
                }
            } else {
                direct.insert(key.clone());
            }
            targets.push((bridge, target, key));
        }
    }
    let mut seen = BTreeMap::<SymbolId, BTreeMap<String, Span>>::new();
    for (bridge, target, key) in targets {
        let Some(theory) = p.theories.get(&bridge.theory) else {
            continue;
        };
        let inherited = p.theory_chain(theory).into_iter().skip(1).any(|ancestor| {
            let key = (symbol_id(p, &ancestor.name), key.1.clone());
            direct.contains(&key) || mixed.contains_key(&key)
        });
        let name = target.dotted();
        if bridge.mixin.is_some() {
            if inherited && !direct.contains(&key) {
                mixin_collision(bridge.span, &name, diagnostics);
            }
            continue;
        }
        let supplied = inherited || mixed.contains_key(&key);
        check_replacement(
            target.span,
            "predict",
            &name,
            bridge.is_override,
            supplied,
            diagnostics,
        );
        // Distinct new groups may provide competing routes. A replacement has a single owner.
        if supplied || bridge.is_override {
            declare(
                seen.entry(key.0).or_default(),
                name,
                target.span,
                diagnostics,
            );
        }
    }
    direct
}

fn check_relaxations(p: &ResolvedProgram, diagnostics: &mut Vec<Diagnostic>) {
    let mut checked = BTreeSet::new();
    for theory in p.theories.values().filter(|t| !t.relaxations.is_empty()) {
        let host = symbol_id(p, &theory.name);
        if !checked.insert(host.clone()) {
            continue;
        }
        if theory.extends.is_none() {
            diagnostics.push(Diagnostic::syntax_error(
                Code::InvalidComposition,
                theory.relaxations[0].span,
                "`relax` requires a parent theory",
                "write `theory Child extends Parent { relax assumption.name }`",
            ));
        }
        let mut relaxed = BTreeSet::new();
        for path in &theory.relaxations {
            let name = path.dotted();
            if !relaxed.insert(symbol_id(p, &name)) {
                diagnostics.push(error(
                    Code::DuplicateClause,
                    path.span,
                    format!("assumption `{name}` is relaxed more than once"),
                ));
            }
        }
        let prediction_grants = p
            .bridges
            .values()
            .filter(|b| symbol_id(p, &b.theory) == host)
            .flat_map(|b| &b.grants);
        for grant in theory.grants.iter().chain(prediction_grants) {
            let name = grant.dotted();
            if relaxed.contains(&symbol_id(p, &name)) {
                diagnostics.push(Diagnostic::syntax_error(
                    Code::InvalidComposition,
                    grant.span,
                    format!("this theory both relaxes `{name}` and assumes it"),
                    format!("remove `relax {name}` or remove `{name}` from the theory's grants"),
                ));
            }
        }
    }
}

pub(super) fn finish(declarations: &mut Declarations) {
    let p = &mut declarations.program;
    for theory in p.theories.values_mut() {
        theory.declared_grants.clone_from(&theory.grants);
    }
    for (host, grants) in std::mem::take(&mut declarations.mixin_grants) {
        p.theories.get_mut(&host).unwrap().grants.extend(grants);
    }

    // Keep original arm bodies through resolution so references to a replaced sibling role are
    // still recognized as role reads. The direct prediction supplies that role in the plan.
    let direct_roles = check_predictions(p, &mut declarations.diagnostics);
    let origins = &p.symbol_origins;
    let id = |name: &str| {
        origins
            .get(name)
            .cloned()
            .unwrap_or_else(|| (ENTRY.into(), name.into()))
    };
    p.bridges.retain(|_, bridge| {
        if bridge.mixin.is_none() {
            return true;
        }
        let host = id(&bridge.theory);
        let kept = |path: &Path| !direct_roles.contains(&(host.clone(), id(&path.dotted())));
        bridge.targets.retain(kept);
        bridge.arms.retain(|arm| kept(&arm.label));
        for grant in &mut bridge.grants {
            *grant = Path::named(&grant.dotted(), bridge.span);
        }
        !bridge.targets.is_empty()
    });
    if !p.assumption_bundles.is_empty() {
        expand_assumptions(p);
    }
    check_relaxations(p, &mut declarations.diagnostics);
    let own_grants =
        p.theories
            .values()
            .map(|t| (&t.name, &t.grants))
            .chain(p.bridges.values().map(|b| {
                let owner = if b.mixin.is_some() {
                    &b.theory
                } else {
                    &b.name
                };
                (owner, &b.grants)
            }));
    for (name, paths) in own_grants {
        for path in paths {
            if p.candidate_files.contains(&path.span.file) {
                p.candidate_grants.insert(path.span, name.clone());
            }
        }
    }
}

fn expand_assumptions(p: &mut ResolvedProgram) {
    let bundles = &p.assumption_bundles;
    let origins = &p.symbol_origins;
    let mut expand = |paths: &mut Vec<Path>| {
        let mut seen_bundles = BTreeSet::new();
        let mut seen_assumptions = BTreeSet::new();
        let old = std::mem::take(paths);
        let mut todo = old
            .iter()
            .rev()
            .map(|path| (path, path.span))
            .collect::<Vec<_>>();
        while let Some((path, site)) = todo.pop() {
            let name = path.dotted();
            let id = origins
                .get(&name)
                .cloned()
                .unwrap_or_else(|| (ENTRY.into(), name.clone()));
            if let Some(bundle) = bundles.get(&name) {
                if path.span == site {
                    p.bundle_sites.insert(site, name.clone());
                }
                // A repeat at a different use site can have different grant authority.
                if seen_bundles.insert((id, site)) {
                    todo.extend(bundle.iter().rev().map(|path| (path, site)));
                }
            } else if seen_assumptions.insert((id, p.candidate_files.contains(&site.file))) {
                paths.push(if path.span == site {
                    path.clone()
                } else {
                    Path::named(&name, site)
                });
            }
        }
    };
    for theory in p.theories.values_mut() {
        expand(&mut theory.grants);
        expand(&mut theory.declared_grants);
        theory.relaxations = std::mem::take(&mut theory.relaxations)
            .into_iter()
            .flat_map(|path| {
                let mut paths = vec![path];
                expand(&mut paths);
                paths
            })
            .collect();
    }
    for bridge in p.bridges.values_mut() {
        expand(&mut bridge.grants);
    }
    for reduction in p.reductions.values_mut() {
        expand(&mut reduction.requires);
        expand(&mut reduction.grants);
    }
    for nuisance in p.nuisances.values_mut() {
        expand(&mut nuisance.assuming);
    }
    for bounded in p.bounded.values_mut() {
        expand(&mut bounded.assuming);
    }
    for correlation in p.correlations.values_mut() {
        expand(&mut correlation.assuming);
    }
    for observable in p.observables.values_mut() {
        for stage in &mut observable.stages {
            match &mut stage.node {
                Stage::Assuming(paths)
                | Stage::NoNoise(paths)
                | Stage::Conditioned {
                    requires: paths, ..
                }
                | Stage::Noise {
                    assuming: paths, ..
                }
                | Stage::Supersedes { unless: paths, .. } => expand(paths),
                _ => {}
            }
        }
    }
    for judges in p
        .compares
        .values_mut()
        .map(|c| &mut c.judges)
        .chain(p.claims.values_mut().map(|c| &mut c.judges))
        .chain(p.fits.values_mut().map(|f| &mut f.decl.judges))
    {
        for judge in judges {
            if let Judge::Assuming(paths) = &mut judge.node {
                expand(paths);
            }
        }
    }
    for scope in p.scopes.values_mut() {
        for entry in &mut scope.entries {
            if let ScopeEntry::Policy(ScopePolicy::Allow(paths)) = &mut entry.node {
                expand(paths);
            }
        }
    }
}

/// Bundles, inclusions and mixin premises name declarations before mixins are instantiated.
pub(super) fn require_composition(resolver: &mut Resolver<'_>) {
    let p = resolver.program;
    for (name, paths) in &p.assumption_bundles {
        resolver.enter(name);
        resolver.require_all(paths, Reference::Assumption);
    }
    for (name, theory) in &p.theories {
        resolver.enter(name);
        resolver.require_all(&theory.includes, Reference::Mixin);
    }
    for (name, item) in &p.mixins {
        resolver.enter(name);
        let ItemKind::Mixin { members, .. } = &item.kind else {
            unreachable!();
        };
        for member in members {
            match &member.node {
                Member::Include(path) => resolver.require(path, Reference::Mixin),
                Member::Assume(paths) => resolver.require_all(paths, Reference::Assumption),
                _ => {}
            }
        }
    }
}
