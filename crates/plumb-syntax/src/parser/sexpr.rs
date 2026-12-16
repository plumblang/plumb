use super::format::{
    decimal_text, method_arg_text, quantifier_spelling, quoted, select_spelling, unit_text,
    verb_spelling,
};
use super::{binary_spec, cmp_spelling, unary_spec};
use crate::ast::*;
use crate::span::Spanned;

pub fn dump(module: &Module) -> String {
    if let Some(study) = &module.study {
        let names =
            |datasets: &[StrLit]| sexpr("datasets", datasets.iter().map(|s| quoted(&s.value)));
        let entries = study.entries.iter().map(|entry| match &entry.node {
            StudyEntry::Datasets(datasets) => names(datasets),
            StudyEntry::Source { name, pin } => {
                sexpr("source", [name.text.clone(), quoted(&pin.value)])
            }
            StudyEntry::Fit {
                name,
                source,
                datasets,
            } => sexpr(
                "fit",
                [name.text.clone(), source.text.clone(), names(datasets)],
            ),
            StudyEntry::Identity { key, datasets } => {
                sexpr("identity", [key.dotted(), names(datasets)])
            }
            StudyEntry::Forecast(plan) => sexpr(
                "forecast",
                [
                    plan.minus.as_ref().map_or_else(
                        || plan.role.dotted(),
                        |rhs| sexpr("-", [plan.role.dotted(), rhs.dotted()]),
                    ),
                    plan.scope.dotted(),
                ]
                .into_iter()
                .chain(
                    plan.clauses
                        .iter()
                        .map(|c| quoted(&super::format::forecast_text(&c.node))),
                ),
            ),
            StudyEntry::Reviewed(key) => sexpr("reviewed", [key.dotted()]),
        });
        return sexpr(
            "module",
            [sexpr(
                "study",
                std::iter::once(study.name.text.clone()).chain(entries),
            )],
        );
    }
    let items = module.items.iter().map(|item| dump_item(&item.kind));
    sexpr(
        "module",
        module.imports.iter().map(dump_import).chain(items),
    )
}

fn dump_import(import: &Import) -> String {
    sexpr(
        "import",
        std::iter::once(import.path.dotted()).chain((!import.items.is_empty()).then(|| {
            sexpr(
                "items",
                import.items.iter().map(|item| match &item.alias {
                    Some(alias) => sexpr("as", [item.name.text.clone(), alias.text.clone()]),
                    None => item.name.text.clone(),
                }),
            )
        })),
    )
}

pub fn dump_binding(binding: &Binding) -> String {
    match &binding.value {
        BindingValue::Exact(value) => sexpr("=", [binding.name.text.clone(), dump_expr(value)]),
        BindingValue::Interval { lo, hi } => sexpr(
            "in",
            [binding.name.text.clone(), dump_expr(lo), dump_expr(hi)],
        ),
    }
}

fn expression_path(path: &Path) -> String {
    if path.declaration {
        sexpr("declaration", [path.dotted()])
    } else {
        path.dotted()
    }
}

pub fn dump_expr(expr: &Expr) -> String {
    match &expr.kind {
        ExprKind::Number(decimal) => decimal_text(decimal),
        ExprKind::Quantity { value, unit } => sexpr("qty", [decimal_text(value), unit_text(unit)]),
        ExprKind::Deriv { var, body } => sexpr("deriv", [var.dotted(), dump_expr(body)]),
        ExprKind::If { guard, yes, no } => {
            sexpr("if", [dump_expr(guard), dump_expr(yes), dump_expr(no)])
        }
        ExprKind::Let { var, value, body } => {
            sexpr("let", [var.text.clone(), dump_expr(value), dump_expr(body)])
        }
        ExprKind::Str(text) => quoted(text),
        ExprKind::Name(path) => expression_path(path),
        ExprKind::Unary { op, operand } => sexpr(unary_spec(*op).0, [dump_expr(operand)]),
        ExprKind::Binary { op, lhs, rhs } => {
            sexpr(binary_spec(*op).0, [dump_expr(lhs), dump_expr(rhs)])
        }
        ExprKind::Chain { first, links } => sexpr(
            "chain",
            std::iter::once(dump_expr(first)).chain(
                links
                    .iter()
                    .flat_map(|(op, rhs)| [cmp_spelling(*op).into(), dump_expr(rhs)]),
            ),
        ),
        ExprKind::Call { callee, args } => sexpr(
            "call",
            std::iter::once(expression_path(callee)).chain(args.iter().map(|arg| {
                arg.name.as_ref().map_or_else(
                    || dump_expr(&arg.value),
                    |name| sexpr("=", [name.text.clone(), dump_expr(&arg.value)]),
                )
            })),
        ),
        ExprKind::Fold {
            op,
            var,
            over,
            body,
        } => sexpr(
            "fold",
            [
                op.dotted(),
                var.text.clone(),
                dump_expr(over),
                dump_expr(body),
            ],
        ),
        ExprKind::Array(items) => sexpr("array", items.iter().map(dump_expr)),
        ExprKind::Subscript { base, index } => {
            sexpr("subscript", [dump_expr(base), dump_expr(index)])
        }
        ExprKind::Lookup {
            var,
            table,
            predicate,
            body,
        } => sexpr(
            "lookup",
            [
                var.text.clone(),
                dump_expr(table),
                dump_expr(predicate),
                dump_expr(body),
            ],
        ),
        ExprKind::RowIndex { table, index } => {
            sexpr("row-index", [dump_expr(table), dump_expr(index)])
        }
        ExprKind::Index { base, column } => {
            sexpr("index", [dump_expr(base), quoted(&column.value)])
        }
        ExprKind::Hole(_) => "(hole)".into(),
        ExprKind::Error => "(error)".into(),
    }
}

pub(crate) fn sexpr(tag: &str, fields: impl IntoIterator<Item = String>) -> String {
    let mut out = String::from("(");
    out.push_str(tag);
    for field in fields {
        out.push(' ');
        out.push_str(&field);
    }
    out.push(')');
    out
}

fn dump_replacement(is_override: bool, declaration: String) -> String {
    if is_override {
        sexpr("override", [declaration])
    } else {
        declaration
    }
}

fn dump_member(member: &Member) -> String {
    match member {
        Member::Param { param, is_override } => dump_replacement(*is_override, dump_param(param)),
        Member::Assume(paths) => dump_paths("grants", paths),
        Member::Relax(paths) => dump_paths("relax", paths),
        Member::Include(path) => sexpr("include", [path.dotted()]),
        Member::Where(expr) => sexpr("where", [dump_expr(expr)]),
        Member::Def { def, is_override } => dump_replacement(*is_override, dump_def(def)),
    }
}

pub(crate) fn dump_item(item: &ItemKind) -> String {
    match item {
        ItemKind::Assumption {
            name,
            kind,
            statement,
            states,
        } => sexpr(
            "assumption",
            [name.dotted(), kind.node.label().into()]
                .into_iter()
                .chain(statement.iter().map(|s| quoted(&s.value)))
                .chain(states.iter().map(|p| sexpr("states", [dump_prop(p)]))),
        ),
        ItemKind::Catalogue { name, statement } => {
            sexpr("catalogue", [name.text.clone(), quoted(&statement.value)])
        }
        ItemKind::Release {
            name,
            statement,
            objects,
            covariance,
        } => sexpr(
            "release",
            [
                name.text.clone(),
                quoted(&statement.value),
                sexpr("objects", objects.iter().map(Path::dotted)),
                sexpr("covariance", covariance.iter().map(Path::dotted)),
            ],
        ),
        ItemKind::Artifact { name, ty, pins } => sexpr(
            "artifact",
            [name.text.clone(), dump_type(ty)]
                .into_iter()
                .chain(pins.iter().map(|pin| dump_pin(&pin.node))),
        ),
        ItemKind::Table {
            name,
            columns,
            rows,
        } => sexpr(
            "table",
            [name.text.clone(), dump_idents("columns", columns)]
                .into_iter()
                .chain(rows.iter().map(|row| {
                    sexpr(
                        "row",
                        std::iter::once(row.label.text.clone())
                            .chain(row.cells.iter().map(dump_expr)),
                    )
                })),
        ),
        ItemKind::Nuisance {
            name,
            ty,
            prior,
            assuming,
        } => sexpr(
            "nuisance",
            [name.text.clone(), dump_type(ty), dump_expr(prior)]
                .into_iter()
                .chain(dump_optional_paths("assuming", assuming)),
        ),
        ItemKind::Convention {
            name,
            ty,
            value,
            authority,
        } => sexpr(
            "convention",
            [name.text.clone(), dump_type(ty), dump_expr(value)]
                .into_iter()
                .chain(authority.iter().map(|s| quoted(&s.value))),
        ),
        ItemKind::Unit {
            symbol,
            signature,
            scale,
            authority,
        } => sexpr(
            "unit",
            std::iter::once(symbol.text.clone())
                .chain(signature.iter().map(|s| {
                    sexpr(
                        "signature",
                        [
                            quoted(&s.name.value),
                            super::format::unit_text(&s.dimension),
                        ],
                    )
                }))
                .chain(scale.iter().map(dump_expr))
                .chain([quoted(&authority.value)]),
        ),
        ItemKind::Bounded {
            name,
            bound,
            assuming,
        } => sexpr(
            "bounded",
            [name.text.clone(), dump_expr(bound)]
                .into_iter()
                .chain(dump_optional_paths("assuming", assuming)),
        ),
        ItemKind::Observable {
            layer,
            name,
            ty,
            stages,
            ..
        } => sexpr(
            layer.keyword(),
            [name.text.clone(), dump_type(ty)]
                .into_iter()
                .chain(stages.iter().map(|stage| dump_stage(&stage.node))),
        ),
        ItemKind::Role {
            name,
            coordinates,
            ty,
            doc,
        } => sexpr(
            "role",
            [name.dotted(), dump_type(ty)]
                .into_iter()
                .chain((!coordinates.is_empty()).then(|| dump_coordinates(coordinates)))
                .chain(doc.iter().map(|s| quoted(&s.value))),
        ),
        ItemKind::AssumptionBundle { name, assumptions } => sexpr(
            "assumptions",
            [name.dotted(), dump_paths("members", assumptions)],
        ),
        ItemKind::Mixin {
            name,
            members,
            predictions,
        } => sexpr(
            "mixin",
            std::iter::once(name.text.clone())
                .chain(members.iter().map(|member| dump_member(&member.node)))
                .chain(predictions.iter().map(|item| dump_item(&item.kind))),
        ),
        ItemKind::Theory {
            name,
            extends,
            members,
        } => sexpr(
            "theory",
            std::iter::once(name.text.clone())
                .chain(
                    extends
                        .iter()
                        .map(|parent| sexpr("extends", [parent.dotted()])),
                )
                .chain(members.iter().map(|member| dump_member(&member.node))),
        ),
        ItemKind::Def(def) => dump_def(def),
        ItemKind::Predict {
            is_override,
            name,
            theory,
            targets,
            grants,
            arms,
        } => dump_replacement(
            *is_override,
            sexpr(
                "bridge",
                [
                    name.text.clone(),
                    theory.dotted(),
                    dump_paths("targets", targets),
                ]
                .into_iter()
                .chain(grants.as_ref().map(|g| dump_paths("grants", &g.node)))
                .chain(arms.iter().map(dump_arm)),
            ),
        ),
        ItemKind::Fit(fit) => {
            dump_obligation("fit", fit_header(fit), &fit.judges, Some(&fit.method))
        }
        ItemKind::Correlated {
            name,
            pair,
            cov,
            assuming,
        } => sexpr(
            "correlated",
            [
                name.text.clone(),
                dump_paths("pair", pair),
                dump_expr(cov),
                dump_paths("assuming", assuming),
            ],
        ),
        ItemKind::Rule {
            name,
            inputs,
            targets,
            requires,
            grants,
            valid_when,
            arms,
        } => sexpr(
            "reduction",
            [
                name.text.clone(),
                dump_paths("inputs", inputs),
                dump_paths("targets", targets),
            ]
            .into_iter()
            .chain(requires.as_ref().map(|r| dump_paths("requires", &r.node)))
            .chain(grants.as_ref().map(|g| dump_paths("grants", &g.node)))
            .chain(
                valid_when
                    .iter()
                    .map(|e| sexpr("valid_when", [dump_expr(e)])),
            )
            .chain(arms.iter().map(dump_arm)),
        ),
        ItemKind::Condition { name, params, body } => sexpr(
            "condition",
            [name.text.clone(), dump_params(params), dump_prop(body)],
        ),
        ItemKind::Claim {
            name,
            goal,
            discharges,
            judges,
            method,
        } => {
            let goal = match goal {
                None => "stated".to_owned(),
                Some(Goal::Prop(prop)) => dump_prop(prop),
                Some(Goal::Relation {
                    subject,
                    verb,
                    condition,
                }) => sexpr(
                    verb_spelling(*verb),
                    [dump_expr(subject), dump_expr(condition)],
                ),
            };
            let mut head = vec![name.text.clone(), goal];
            if !discharges.is_empty() {
                head.push(dump_paths("discharges", discharges));
            }
            dump_obligation("claim", head, judges, method.as_ref())
        }
        ItemKind::Compare {
            name,
            observed,
            model,
            judges,
            method,
        } => dump_obligation(
            "compare",
            [
                name.text.clone(),
                dump_paths("observed", observed),
                dump_expr(model),
            ],
            judges,
            method.as_ref(),
        ),
        ItemKind::Scope { name, entries } => sexpr(
            "scope",
            std::iter::once(name.dotted()).chain(entries.iter().map(|entry| {
                match &entry.node {
                    ScopeEntry::AuditBlock {
                        name,
                        observed,
                        accept,
                        replacements,
                        after,
                    } => sexpr(
                        "audit_block",
                        [
                            name.text.clone(),
                            dump_paths("observed", observed),
                            sexpr("accept", accept.iter().map(dump_expr)),
                        ]
                        .into_iter()
                        .chain(replacements.iter().map(dump_replacement_budget))
                        .chain(dump_optional_paths("after", after)),
                    ),
                    ScopeEntry::Obligation { target, after } => sexpr(
                        "obligation",
                        std::iter::once(target.dotted()).chain(dump_optional_paths("after", after)),
                    ),
                    ScopeEntry::Policy(policy) => sexpr("policy", [policy.text()]),
                    ScopeEntry::Open {
                        name,
                        response,
                        phenomenon,
                    } => crate::parser::dump_open(name, response.as_deref(), phenomenon),
                    ScopeEntry::Note { name, text } => sexpr(
                        "note",
                        name.iter().map(Path::dotted).chain([quoted(&text.value)]),
                    ),
                }
            })),
        ),
        ItemKind::Audit {
            theory,
            scope,
            experiment,
        } => {
            let mut fields = vec![theory.dotted(), scope.dotted()];
            if let Some(e) = experiment {
                fields.push(sexpr("case", [e.name.text.clone()]));
                fields.extend(e.clauses.iter().map(|c| match &c.node {
                    ExperimentClause::Free(id) => sexpr("free", [id.text.clone()]),
                    ExperimentClause::Fix(id, expr) => {
                        sexpr("fix", [id.text.clone(), dump_expr(expr)])
                    }
                    ExperimentClause::Witness { path, sha256 } => {
                        sexpr("witness", [quoted(&path.value), quoted(&sha256.value)])
                    }
                    ExperimentClause::Published(id) => sexpr("published", [id.text.clone()]),
                }));
            }
            sexpr("audit", fields)
        }
        ItemKind::Error => "(error)".into(),
    }
}

fn dump_arm(arm: &Arm) -> String {
    sexpr(
        "arm",
        [
            arm.label.dotted(),
            dump_idents("binders", &arm.binders),
            dump_expr(&arm.body),
        ]
        .into_iter()
        .chain(arm.shared.iter().map(|shift| {
            sexpr(
                "shared",
                [shift.systematic.dotted(), dump_expr(&shift.along)],
            )
        })),
    )
}

pub(crate) fn fit_header(fit: &FitDecl) -> Vec<String> {
    let mut head = vec![
        fit.name.text.clone(),
        dump_paths("observed", &fit.observed),
        sexpr(
            if fit.linear { "linear" } else { "model" },
            [fit.model.dotted()],
        ),
        sexpr("binder", [fit.parameter_name().into()]),
    ];
    head.extend(fit.offset.iter().map(|e| sexpr("offset", [dump_expr(e)])));
    head.extend(
        fit.clauses
            .iter()
            .map(|c| super::format::fit_clause_text(&c.node)),
    );
    head
}

fn dump_obligation(
    tag: &str,
    header: impl IntoIterator<Item = String>,
    judges: &[Spanned<Judge>],
    method: Option<&Method>,
) -> String {
    sexpr(
        tag,
        header
            .into_iter()
            .chain(judges.iter().map(|judge| dump_judge(&judge.node)))
            .chain(method.map(|method| {
                sexpr(
                    "by",
                    std::iter::once(method.name.text.clone())
                        .chain(method.arg.iter().map(method_arg_text)),
                )
            })),
    )
}

fn dump_judge(judge: &Judge) -> String {
    match judge {
        Judge::At(bindings) | Judge::Witness(bindings) => {
            let tag = if matches!(judge, Judge::At(_)) {
                "at"
            } else {
                "witness"
            };
            sexpr(tag, bindings.iter().map(dump_binding))
        }
        Judge::Accept(expr) => sexpr("accept", [dump_expr(expr)]),
        Judge::Assuming(paths) => dump_paths("assuming", paths),
        Judge::Expect { class, detail, by } => sexpr(
            "expect",
            std::iter::once(class.text.clone())
                .chain(detail.iter().map(|ident| ident.text.clone()))
                .chain(dump_optional_paths("by", by)),
        ),
    }
}

pub(crate) fn dump_coordinates(coordinates: &[Coordinate]) -> String {
    sexpr(
        "coordinates",
        coordinates.iter().map(|c| {
            sexpr(
                "coordinate",
                [c.name.text.clone(), c.role.dotted()]
                    .into_iter()
                    .chain(c.source.iter().map(|s| quoted(&s.value))),
            )
        }),
    )
}

pub(crate) fn dump_provenance_file(tag: &str, file: &plumb_domain::ProvenanceFile) -> String {
    sexpr(
        tag,
        [
            if file.supplied { "from" } else { "declared" }.into(),
            quoted(&file.path),
            quoted(&file.sha256),
        ],
    )
}

fn dump_pin(pin: &Pin) -> String {
    match pin {
        Pin::Producer(file) => dump_provenance_file("producer", file),
        Pin::Input(file) => dump_provenance_file("input", file),
        Pin::Delimiter(s) => sexpr("delimiter", [quoted(&s.value)]),
        Pin::Objects(s) => sexpr("objects", [quoted(&s.value)]),
        Pin::Hdu(HduPin::Index(index)) => sexpr("hdu", [index.to_string()]),
        Pin::Hdu(HduPin::Name(s)) => sexpr("hdu", [quoted(&s.value)]),
        Pin::Labels(v) => sexpr("labels", v.iter().map(|s| quoted(&s.value))),
        Pin::Layout(l) => sexpr("layout", [l.text.clone()]),
        Pin::From(path) => sexpr("from", [quoted(&path.value)]),
        Pin::Release(path) => sexpr("release", [path.dotted()]),
        Pin::Axes(path) => sexpr("axes", path.iter().map(Path::dotted)),
        Pin::Coordinates(coordinates) => dump_coordinates(coordinates),
        Pin::Rows(count) => sexpr("rows", [count.to_string()]),
        Pin::Includes(paths) => dump_paths("includes", paths),
    }
}

pub fn dump_stage(stage: &Stage) -> String {
    match stage {
        Stage::Value(expr) => sexpr("value", [dump_expr(expr)]),
        Stage::Transform { var, body } => sexpr("transform", [var.text.clone(), dump_expr(body)]),
        Stage::Shared { nuisance, along } => sexpr("shared", [nuisance.dotted(), dump_expr(along)]),
        Stage::Bounded { name, bound, along } => sexpr(
            "bounded",
            [name.text.clone(), dump_expr(bound), dump_expr(along)],
        ),
        Stage::NoNoise(paths) => dump_paths("noise-none-assuming", paths),
        Stage::Noise { model, assuming } => sexpr(
            "noise",
            std::iter::once(dump_expr(model)).chain(dump_optional_paths("assuming", assuming)),
        ),
        Stage::Select { mode, predicate } => sexpr(
            "select",
            select_spelling(*mode)
                .split_whitespace()
                .map(str::to_owned)
                .chain([dump_expr(predicate)]),
        ),
        Stage::Conditioned {
            on,
            requires,
            valid_when,
        } => sexpr(
            "conditioned",
            [on.text.clone(), dump_paths("requires", requires)]
                .into_iter()
                .chain(
                    valid_when
                        .iter()
                        .map(|expr| sexpr("valid-when", [dump_expr(expr)])),
                ),
        ),
        Stage::DerivedFrom(paths) => dump_paths("derived-from", paths),
        Stage::Assuming(paths) => dump_paths("assuming", paths),
        Stage::Supersedes { target, unless } => sexpr(
            "supersedes",
            [target.dotted(), dump_paths("when-not", unless)],
        ),
    }
}

fn dump_prop(prop: &Prop) -> String {
    match prop {
        Prop::Forall { var, domain, body } | Prop::Exists { var, domain, body } => sexpr(
            quantifier_spelling(prop),
            [var.text.clone(), dump_domain(domain), dump_prop(body)],
        ),
        Prop::Limit { var, to, lhs, rhs } => sexpr(
            "limit",
            [
                var.text.clone(),
                dump_expr(to),
                dump_expr(lhs),
                dump_expr(rhs),
            ],
        ),
        Prop::Invariant {
            target,
            vars,
            images,
        } => sexpr(
            "invariant",
            [
                target.dotted(),
                dump_idents("vars", vars),
                sexpr("images", images.iter().map(dump_expr)),
            ],
        ),
        Prop::Ode(ode) => sexpr(
            "ode",
            [ode.var.text.clone(), dump_domain(&ode.domain)]
                .into_iter()
                .chain(dump_ode(ode)),
        ),
        Prop::Holds(expr) => dump_expr(expr),
    }
}

/// The equations and pieces of an `ode`, shared by the syntax dump and the canonical IR.
pub(crate) fn dump_ode(ode: &Ode) -> [String; 2] {
    let bounds = |b: &Option<OdeBounds>| {
        sexpr(
            "bounds",
            b.iter()
                .flat_map(|b| [dump_expr(&b.residual), dump_expr(&b.error)]),
        )
    };
    [
        sexpr(
            "equations",
            ode.equations.iter().map(|eq| {
                sexpr(
                    "equation",
                    [
                        eq.state.text.clone(),
                        dump_expr(&eq.rhs),
                        dump_expr(&eq.initial),
                        sexpr("within", eq.within.iter().map(dump_expr)),
                    ],
                )
            }),
        ),
        sexpr(
            "pieces",
            ode.pieces.iter().map(|piece| {
                sexpr(
                    "piece",
                    [
                        sexpr(
                            "on",
                            piece
                                .on
                                .iter()
                                .flat_map(|on| [dump_expr(&on.lo), dump_expr(&on.hi)]),
                        ),
                        sexpr(
                            "surrogates",
                            piece.surrogates.iter().map(|s| {
                                sexpr(
                                    "approx",
                                    [s.state.text.clone(), dump_expr(&s.value), bounds(&s.bounds)],
                                )
                            }),
                        ),
                        bounds(&piece.bounds),
                    ],
                )
            }),
        ),
    ]
}

fn dump_domain(domain: &Domain) -> String {
    match domain {
        Domain::Interval {
            lo,
            lo_closed,
            hi,
            hi_closed,
        } => sexpr(
            "interval",
            [
                if *lo_closed { "closed" } else { "open" }.into(),
                dump_expr(lo),
                dump_expr(hi),
                if *hi_closed { "closed" } else { "open" }.into(),
            ],
        ),
        Domain::Family(path) => sexpr("family", [path.dotted()]),
    }
}

fn dump_def(def: &Def) -> String {
    sexpr(
        "def",
        [def.name.text.clone(), dump_params(&def.params)]
            .into_iter()
            .chain(def.ty.as_ref().map(|ty| sexpr("returns", [dump_type(ty)])))
            .chain(
                def.guard
                    .as_ref()
                    .map(|guard| sexpr("when", [dump_expr(guard)])),
            )
            .chain([dump_expr(&def.body)])
            .chain(
                def.fixed
                    .iter()
                    .map(|f| sexpr("fixed", [f.source.dotted(), f.premise.dotted()])),
            ),
    )
}

fn dump_params(params: &[Param]) -> String {
    sexpr("params", params.iter().map(dump_param))
}

fn dump_param(param: &Param) -> String {
    sexpr(
        "param",
        [param.name.text.clone(), dump_type(&param.ty)]
            .into_iter()
            .chain(
                param
                    .axis
                    .iter()
                    .map(|axis| sexpr("axis", [axis.var.text.clone(), dump_expr(&axis.range)])),
            )
            .chain(
                param
                    .bounds
                    .iter()
                    .map(|(lo, hi)| sexpr("in", [dump_expr(lo), dump_expr(hi)])),
            ),
    )
}

fn dump_type(ty: &Type) -> String {
    match ty {
        Type::Named { name, args, .. } => sexpr(
            "type",
            std::iter::once(name.text.clone()).chain(args.iter().map(|arg| {
                match arg {
                    TypeArg::Name(path) => path.dotted(),
                    TypeArg::Unit(unit) => sexpr("unit", [unit_text(unit)]),
                    TypeArg::Scaled(scaled) => sexpr(
                        "scaled",
                        [
                            decimal_text(&scaled.scale),
                            scaled
                                .unit
                                .as_ref()
                                .map_or_else(|| "Dimensionless".to_owned(), unit_text),
                        ],
                    ),
                }
            })),
        ),
        Type::Unit(unit) => sexpr("unit", [unit_text(unit)]),
    }
}

fn dump_idents(tag: &str, idents: &[Ident]) -> String {
    sexpr(tag, idents.iter().map(|ident| ident.text.clone()))
}

pub(crate) fn dump_replacement_budget(budget: &ReplacementBudget) -> String {
    sexpr(
        "when",
        [
            dump_paths("observed", &budget.observed),
            dump_expr(&budget.accept),
        ],
    )
}

pub(crate) fn dump_open(
    name: &Path,
    response: Option<&OpenResponse>,
    phenomenon: &StrLit,
) -> String {
    sexpr(
        "open",
        std::iter::once(name.dotted())
            .chain(response.map(|r| {
                sexpr(
                    "response",
                    [
                        r.kind.as_str().into(),
                        dump_paths("inputs", &r.inputs),
                        r.output.dotted(),
                        dump_paths("requires", &r.requires),
                    ],
                )
            }))
            .chain([quoted(&phenomenon.value)]),
    )
}

fn dump_paths(tag: &str, paths: &[Path]) -> String {
    sexpr(tag, paths.iter().map(Path::dotted))
}

fn dump_optional_paths(tag: &str, paths: &[Path]) -> Option<String> {
    (!paths.is_empty()).then(|| dump_paths(tag, paths))
}
