use super::*;
use crate::ast::{Emission, FitClause, FitDecl, Ident};
use crate::ir::{AxesItem, ResolvedFit, ResolvedObservable};

fn manifest<'a>(
    artifacts: &'a BTreeMap<String, LoadedArtifact>,
    path: &Path,
) -> Option<&'a AxesArtifact> {
    if let LoadedArtifact::Axes(a, _) = artifacts.get(&path.dotted())? {
        Some(a)
    } else {
        None
    }
}

fn release(p: &ResolvedProgram, axis: &str) -> Option<SymbolId> {
    let release = p.artifacts.get(axis)?.release.as_ref()?;
    Some(symbol_id(p, &release.dotted()))
}

fn projection_id<'a>(f: &FitDecl, e: &'a Emission) -> Option<&'a str> {
    let ExprKind::Index { base, column } = &e.expr.kind else {
        return None;
    };
    if !matches!(&base.kind, ExprKind::Name(path) if path.dotted() == f.parameter_name()) {
        return None;
    }
    Some(&column.value)
}

// A signed output needs a direct projection of the declared role.
fn signed_projection<'a>(
    p: &ResolvedProgram,
    params: &'a AxesArtifact,
    f: &FitDecl,
    e: &Emission,
) -> Option<&'a AxesItem> {
    let id = projection_id(f, e)?;
    let row = params.items.iter().find(|r| r.id == id)?;
    let role = p.axis_item_role(row).ok()?;
    (symbol_id(p, role) == symbol_id(p, &e.role.dotted()) && row.typed_coordinates.is_some())
        .then_some(row)
}

// Only direct, label-preserving projections prove the original released object rows.
fn projects_objects_on(
    p: &ResolvedProgram,
    key: &str,
    view: &AxesArtifact,
    observations: &Path,
) -> bool {
    let Some((_, fit, _)) = p.fit_target(key) else {
        return false;
    };
    let f = &fit.decl;
    let Some(axis) = p
        .artifacts
        .get(&f.model.dotted())
        .and_then(|d| d.axes.first())
    else {
        return false;
    };
    if symbol_id(p, &axis.dotted()) != symbol_id(p, &observations.dotted()) {
        return false;
    }
    let projections = f
        .emissions()
        .filter_map(|e| projection_id(f, e).filter(|id| *id == e.label.text))
        .collect::<BTreeSet<_>>();
    view.items
        .iter()
        .all(|row| row.object.is_some() && projections.contains(row.id.as_str()))
}

pub(super) fn register(
    p: &mut ResolvedProgram,
    arts: &mut BTreeMap<String, LoadedArtifact>,
    diags: &mut Vec<Diagnostic>,
) {
    for (name, fit) in &p.fits {
        let f = &fit.decl;
        let span = f.name.span;
        let emissions = f.emissions().collect::<Vec<_>>();
        let mut projections = BTreeMap::new();
        if f.linear
            && let Some(design) = p.artifacts.get(&f.model.dotted())
            && let Some(params) = design.axes.first().and_then(|path| manifest(arts, path))
        {
            for e in &emissions {
                if p.roles
                    .get(&e.role.dotted())
                    .is_none_or(|r| r.coordinates.is_empty())
                {
                    continue;
                }
                if let Some(row) = signed_projection(p, params, f, e) {
                    projections.insert(&e.label.text, row.clone());
                } else {
                    diags.push(error(
                        Code::RoleMismatch,
                        e.expr.span,
                        format!(
                            "fit emission `{}` has no verified coordinates for `{}`",
                            e.label.text,
                            e.role.dotted()
                        ),
                        "project a named design parameter with the same role and coordinates",
                    ));
                }
            }
        }
        let mut views = vec![(name.clone(), emissions.clone(), false)];
        for c in &f.clauses {
            if let FitClause::View(label, ids) = &c.node {
                views.push((
                    format!("{name}.{}", label.text),
                    ids.iter()
                        .filter_map(|id| {
                            emissions.iter().copied().find(|e| e.label.text == id.text)
                        })
                        .collect(),
                    false,
                ));
            }
        }
        for e in &emissions {
            views.push((format!("{name}.{}", e.label.text), vec![*e], true));
        }
        for (key, labels, scalar) in views {
            let Some(first) = labels.first().and_then(|e| p.roles.get(&e.role.dotted())) else {
                continue;
            };
            if p.observables.contains_key(&key)
                || (key != *name && p.symbol_origins.contains_key(&key))
            {
                diags.push(error(
                    Code::DuplicateDefinition,
                    span,
                    format!("fit export `{key}` clashes with a declaration"),
                    "use distinct labels",
                ));
                continue;
            }
            let unit = match &first.ty {
                Type::Unit(u) => TypeArg::Unit(u.clone()),
                _ => TypeArg::Name(Path::named("Dimensionless", span)),
            };
            let first_arg = if scalar {
                labels[0].role.clone()
            } else {
                let mut rows = Vec::new();
                for e in &labels {
                    let key = e.role.dotted();
                    let Some(role) = p.roles.get(&key) else {
                        continue;
                    };
                    let unit = crate::parser::type_text(&role.ty);
                    let projection = projections.get(&e.label.text);
                    rows.push(AxesItem {
                        id: e.label.text.clone(),
                        role: Some(p.role_name(&key).to_owned()),
                        role_key: Some(key),
                        role_module: None,
                        unit: if unit == "Dimensionless" {
                            "1".into()
                        } else {
                            unit
                        },
                        coordinate: projection
                            .map(|row| row.coordinate.clone())
                            .unwrap_or_default(),
                        typed_coordinates: projection.and_then(|row| row.typed_coordinates.clone()),
                        object: projection.and_then(|row| row.object.clone()),
                        object_scope: projection.and_then(|row| row.object_scope.clone()),
                    });
                }
                let digest = sha256_hex(
                    sexpr(
                        "fit-view",
                        labels.iter().map(|e| {
                            sexpr(
                                "axis",
                                [e.label.text.clone(), e.role.dotted(), dump_expr(&e.expr)],
                            )
                        }),
                    )
                    .as_bytes(),
                );
                let axis = format!("#fit-axes:{key}");
                arts.insert(
                    axis.clone(),
                    LoadedArtifact::Axes(
                        AxesArtifact {
                            json_schema: None,
                            schema_version: AXES_SCHEMA.into(),
                            id: key.clone(),
                            items: rows,
                        },
                        digest,
                    ),
                );
                Path::named(&axis, span)
            };
            let ty = Type::Named {
                name: Ident {
                    text: if scalar { "Scalar" } else { "Vector" }.into(),
                    span,
                },
                args: vec![TypeArg::Name(first_arg), unit],
                span,
            };
            p.observables.insert(
                key.clone(),
                ResolvedObservable {
                    name: key,
                    layer: Layer::Inference,
                    ty,
                    stages: vec![],
                    span,
                    name_span: span,
                },
            );
        }
    }
}
pub(super) fn check(typer: &mut Typer<'_, '_>, artifacts: &BTreeMap<String, LoadedArtifact>) {
    let p = typer.p;
    for fit in p.fits.values() {
        check_fit(typer, fit, artifacts);
    }
}
fn check_fit(
    typer: &mut Typer<'_, '_>,
    fit: &ResolvedFit,
    arts: &BTreeMap<String, LoadedArtifact>,
) {
    let f = &fit.decl;
    let mut defect_seen = false;
    let mut projection_seen = false;
    for c in &f.clauses {
        if let FitClause::Defect(bound) = &c.node {
            if !f.linear || f.emissions().next().is_none() {
                typer.diags.push(error(
                    Code::MethodGoalMismatch,
                    c.span,
                    "a Gaussianity defect bound requires a linear fit with an emission",
                    "use `defect <= ...` on a `linear(design)` fit with `emit (...)`, or remove the clause",
                ));
            }
            if std::mem::replace(&mut defect_seen, true) {
                typer.diags.push(error(
                    Code::DuplicateClause,
                    c.span,
                    "a fit can declare one Gaussianity defect bound",
                    "keep one `defect <= ...` clause",
                ));
            }
            typer.expect_dim(
                bound,
                &Dim::dimensionless(),
                &mut Scope::default(),
                "Gaussianity defect bound",
            );
        }
        if let FitClause::Projected { rounding, .. } = &c.node {
            if !f.linear {
                typer.diags.push(error(
                    Code::MethodGoalMismatch,
                    c.span,
                    "covariance projection requires a linear design",
                    "use a `linear(design)` fit",
                ));
            }
            if std::mem::replace(&mut projection_seen, true) {
                typer.diags.push(error(
                    Code::DuplicateClause,
                    c.span,
                    "a fit can declare one covariance projection",
                    "keep one `projected by ...` clause",
                ));
            }
            if let Some(bound) = rounding {
                typer.expect_dim(
                    bound,
                    &Dim::dimensionless(),
                    &mut Scope::default(),
                    "covariance rounding bound in artifact coordinates",
                );
            }
        }
        if !f.linear && matches!(c.node, FitClause::Valid(..)) {
            typer.diags.push(error(
                Code::MethodGoalMismatch,
                c.span,
                "fit validity boxes require a linear design",
                "use a `linear(design)` fit to declare validity bounds on its design coordinates",
            ));
        }
    }
    if !f.linear {
        return;
    }
    let p = typer.p;
    let Some(design) = p.artifacts.get(&f.model.dotted()) else {
        return;
    };
    let bad = |path: &Path, msg: &str| {
        error(
            Code::ArtifactShapeMismatch,
            path.span,
            msg,
            "check the pinned row and parameter axes",
        )
    };
    let [params, observations] = design.axes.as_slice() else {
        typer.diags.push(bad(
            &f.model,
            "a linear design requires parameter and observation axes",
        ));
        return;
    };
    let observed = manifest(arts, observations);

    for c in &f.clauses {
        if let FitClause::Projected { basis: b, .. } = &c.node
            && let Some(basis) = typer.p.artifacts.get(&b.dotted())
            && (basis.axes.len() != 2
                || release(p, &basis.axes[0].dotted()) != release(p, &observations.dotted())
                || !matches!((manifest(arts, &basis.axes[0]), observed), (Some(a), Some(b)) if p.same_axis_rows(a, b)))
        {
            typer
                .diags
                .push(bad(b, "projection basis must have observation rows"));
        }
    }
    let Some(params) = manifest(arts, params) else {
        return;
    };
    let mut validity = BTreeSet::new();
    for c in &f.clauses {
        let FitClause::Valid(id, (lo, hi)) = &c.node else {
            continue;
        };
        if !validity.insert(&id.text) {
            typer.diags.push(error(
                Code::DuplicateClause,
                c.span,
                format!("duplicate validity bounds for `{}`", id.text),
                "give each design coordinate at most one validity interval",
            ));
        }
        let Some(axis) = params.items.iter().find(|axis| axis.id == id.text) else {
            typer.diags.push(error(
                Code::UnresolvedName,
                id.span,
                format!("unknown design parameter `{}`", id.text),
                "use a parameter axis ID",
            ));
            continue;
        };
        if let Ok(role) = typer.p.axis_item_role(axis) {
            let dim = typer.p.roles[role].dim(&typer.p.units);
            for endpoint in [lo, hi] {
                typer.expect_dim(
                    endpoint,
                    &dim,
                    &mut Scope::default(),
                    "fit validity endpoint",
                );
            }
        }
    }
    let mut checked = BTreeSet::new();
    for row in params
        .items
        .iter()
        .chain(observed.into_iter().flat_map(|a| &a.items))
    {
        if checked.insert((row.role.as_deref(), &row.unit)) {
            let role = match typer.p.axis_item_role(row) {
                Ok(role) => role,
                Err(why) => {
                    typer.diags.push(axis_role_diagnostic(
                        f.model.span,
                        &format!("fit axis row `{}`", row.id),
                        row.role.as_deref(),
                        why,
                    ));
                    continue;
                }
            };
            let dim = DimRatVec::from_unit_text(&typer.p.units, &row.unit).map(Dim::from_vec);
            if !dim.is_some_and(|d| d.compatible(&typer.p.roles[role].dim(&typer.p.units))) {
                typer.diags.push(error(
                    Code::DimensionMismatch,
                    f.model.span,
                    format!(
                        "unit `{}` on fit axis `{}` differs from role `{}`",
                        row.unit,
                        row.id,
                        row.role.as_deref().unwrap_or(role)
                    ),
                    "use a unit with the declared role's dimension",
                ));
            }
        }
    }
    let mut scope = Scope::default();
    scope.push("chi2", Bind::Val(Dim::dimensionless()));
    scope.push("dof", Bind::Val(Dim::dimensionless()));
    let binder = f.parameter_name();
    for item in &params.items {
        let dim = typer
            .p
            .axis_item_role(item)
            .ok()
            .map_or(Dim::Any, |k| typer.p.roles[k].dim(&typer.p.units));
        scope.push(&format!("{binder}[{}]", item.id), Bind::Val(dim));
    }
    for expr in f
        .emissions()
        .map(|e| &e.expr)
        .chain(f.judges.iter().filter_map(|j| match &j.node {
            Judge::Accept(e) => Some(e),
            _ => None,
        }))
    {
        crate::ast::free_names(expr, &mut Vec::new(), &mut |path, col| {
            if path.dotted() == binder
                && !col.is_some_and(|c| params.items.iter().any(|i| i.id == c))
            {
                typer.diags.push(error(
                    Code::UnresolvedName,
                    path.span,
                    "unknown or missing fitted axis item ID",
                    "address the parameter by its design-axis ID",
                ));
            }
        });
    }
    for e in f.emissions() {
        if let Some(role) = typer.p.roles.get(&e.role.dotted()) {
            typer.expect_dim(
                &e.expr,
                &role.dim(&typer.p.units),
                &mut scope,
                "fit emission",
            );
        }
    }
    for j in &f.judges {
        if let Judge::Accept(e) = &j.node {
            typer.infer(e, &mut scope);
        }
    }
}

/// Apply exact affine locations to every view before matching any downstream design.
pub fn bind_fit_coordinates(
    program: &mut ElaboratedProgram,
    projections: &BTreeMap<String, BTreeMap<String, AxesItem>>,
    diags: &mut Vec<Diagnostic>,
) {
    let p = &program.resolved;
    for (axis, data) in &mut program.artifacts {
        let Some(key) = axis.strip_prefix("#fit-axes:") else {
            continue;
        };
        let Some((name, _, _)) = p.fit_target(key) else {
            continue;
        };
        let (Some(projections), LoadedArtifact::Axes(view, _)) = (projections.get(name), data)
        else {
            continue;
        };
        for row in &mut view.items {
            if let Some(source) = projections.get(&row.id) {
                row.coordinate.clone_from(&source.coordinate);
                row.typed_coordinates.clone_from(&source.typed_coordinates);
                row.object.clone_from(&source.object);
                row.object_scope.clone_from(&source.object_scope);
            }
        }
    }
    for fit in p.fits.values() {
        let f = &fit.decl;
        if !f.linear {
            continue;
        }
        let Some(design) = p.artifacts.get(&f.model.dotted()) else {
            continue;
        };
        let [_, observations] = design.axes.as_slice() else {
            continue;
        };
        let observed = manifest(&program.artifacts, observations);
        let design_release = release(p, &observations.dotted());
        if let Some(design_rows) = observed {
            let mut rows = design_rows.items.iter();
            let valid = f.observed.iter().all(|o| {
                let key = o.dotted();
                match program.observable_shapes.get(&key) {
                    Some(ObservableShape::Vector { axes, .. }) => {
                        let Some(LoadedArtifact::Axes(a, _)) = program.artifacts.get(axes) else {
                            return false;
                        };
                        (design_release.is_none()
                            || release(p, axes) == design_release
                            || projects_objects_on(p, &key, a, observations))
                            && a.items.iter().all(|item| {
                                rows.next().is_some_and(|row| p.same_axis_row(row, item))
                            })
                    }
                    Some(ObservableShape::Scalar { role, .. }) => rows.next().is_some_and(|row| {
                        let local = key.rsplit(['.', ':']).next().unwrap_or(&key);
                        (row.id == key || row.id == local)
                            && p.axis_item_role(row).is_ok_and(|r| r == role)
                    }),
                    None => false,
                }
            });
            if !valid || rows.next().is_some() {
                diags.push(error(
                    Code::ArtifactShapeMismatch,
                    f.model.span,
                    "observation axis differs from the design",
                    "check the pinned row and parameter axes",
                ));
            }
        }
    }
}
