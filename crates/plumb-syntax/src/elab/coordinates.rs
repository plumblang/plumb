use super::*;
use crate::ast::Coordinate;
use crate::coordinates::{Value, parse};
use crate::ir::ResolvedRole;

pub(super) fn check_manifest(
    p: &ResolvedProgram,
    art: &ResolvedArtifact,
    manifest: &mut AxesArtifact,
    diags: &mut Vec<Diagnostic>,
) {
    let declared = art.coordinates();
    for row in &mut manifest.items {
        let role = match p.axis_item_role(row) {
            Ok(key) => &p.roles[key],
            Err(why) if !declared.is_empty() => {
                diags.push(axis_role_diagnostic(
                    art.name_span,
                    &format!("axis row `{}` of `{}`", row.id, art.name),
                    row.role.as_deref(),
                    why,
                ));
                return;
            }
            Err(_) => continue,
        };
        if role.coordinates.is_empty() && declared.is_empty() {
            continue;
        }
        match check_row(p, role, declared, &row.coordinate) {
            Ok(values) => row.typed_coordinates = Some(values),
            Err((code, detail)) => {
                diags.push(error(
                    code,
                    art.name_span,
                    format!("axis row `{}` of `{}` for role `{}`: {detail}", row.id, art.name, role.name),
                    "match the declared coordinate names, physical roles and units. For a different source label, write `coordinates (z: cosmo.redshift from \"z_eff\")` on the Axes artifact",
                ));
                return;
            }
        }
    }
}

fn check_row(
    p: &ResolvedProgram,
    role: &ResolvedRole,
    declared: &[Coordinate],
    text: &str,
) -> Result<Vec<Value>, (Code, String)> {
    let signature = &role.coordinates;
    let values = parse(text, declared).map_err(|detail| (Code::RoleMismatch, detail))?;
    if values.len() != signature.len()
        || (!declared.is_empty() && values.len() != declared.len())
        || signature
            .iter()
            .any(|c| !values.iter().any(|v| v.name == c.name.text))
    {
        let actual = values
            .iter()
            .map(|v| &*v.name)
            .collect::<Vec<_>>()
            .join(", ");
        let expected = signature
            .iter()
            .map(|c| &*c.name.text)
            .collect::<Vec<_>>()
            .join(", ");
        return Err((
            Code::RoleMismatch,
            format!(
                "coordinate keys [{actual}] must match the role signature [{expected}] and the declared axis keys"
            ),
        ));
    }
    for value in &values {
        let Some(expected) = signature.iter().find(|c| c.name.text == value.name) else {
            return Err((
                Code::RoleMismatch,
                format!("unexpected coordinate `{}`", value.name),
            ));
        };
        let key = expected.role.dotted();
        if let Some(actual) = declared.iter().find(|c| c.name.text == value.name)
            && actual.role.dotted() != key
        {
            return Err((
                Code::RoleMismatch,
                format!(
                    "coordinate `{}` has role `{}`, expected `{key}`",
                    value.name,
                    actual.role.dotted()
                ),
            ));
        }
        if let Some(coordinate) = p.roles.get(&key)
            && coordinate.dim() != Dim::from_vec(value.dim)
        {
            return Err((
                Code::DimensionMismatch,
                format!(
                    "coordinate `{}` has dimension {}, but `{key}` requires {}",
                    value.name,
                    dim_text(&Dim::from_vec(value.dim)),
                    dim_text(&coordinate.dim())
                ),
            ));
        }
    }
    Ok(values)
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum Identity {
    Role(String),
    Label(String),
}

pub(super) fn identity(expr: &Expr, scope: &Scope<'_>) -> Option<Identity> {
    match &expr.kind {
        ExprKind::Name(path) => {
            if let Some(role) = path.role_ref() {
                return Some(Identity::Role(role.into()));
            }
            if !path.declaration
                && let [name] = path.segments.as_slice()
                && let Some(Bind::Coordinate(key, _)) = scope.local(&name.text)
            {
                return Some(key.clone());
            }
            None
        }
        ExprKind::Call { callee, .. } => callee.role_ref().map(|role| Identity::Role(role.into())),
        ExprKind::If { yes, no, .. } => {
            let yes = identity(yes, scope)?;
            (identity(no, scope).as_ref() == Some(&yes)).then_some(yes)
        }
        _ => None,
    }
}

fn literal(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::Number(_) | ExprKind::Quantity { .. } => true,
        ExprKind::Unary {
            op: UnOp::Neg,
            operand,
        } => literal(operand),
        ExprKind::Binary {
            op: BinOp::Div,
            lhs,
            rhs,
        } => literal(lhs) && literal(rhs),
        _ => false,
    }
}

impl<'p> Typer<'p, '_> {
    pub(super) fn arm_scope(&mut self, role: &str, arm: &Arm, scope: &mut Scope<'p>) {
        let signature = self
            .p
            .roles
            .get(role)
            .map_or(&[][..], |decl| decl.coordinates.as_slice());
        if !arm.binders.is_empty()
            && !signature.is_empty()
            && !arm
                .binders
                .iter()
                .map(|b| &b.text)
                .eq(signature.iter().map(|c| &c.name.text))
        {
            let expected = signature
                .iter()
                .map(|c| &*c.name.text)
                .collect::<Vec<_>>()
                .join(", ");
            self.diags.push(error(
                Code::RoleMismatch,
                arm.label.span,
                format!("the arm for `{role}` must bind ({expected}) in declaration order"),
                format!("write `{role}({expected})` or omit all binders for a prediction independent of the row"),
            ));
        }
        for binder in &arm.binders {
            let bind = signature
                .iter()
                .find(|c| c.name.text == binder.text)
                .and_then(|c| self.p.roles.get(&c.role.dotted()))
                .map_or(Bind::Val(Dim::Any), |input| {
                    Bind::Coordinate(Identity::Role(input.name.clone()), input.dim())
                });
            scope.push(&binder.text, bind);
        }
    }

    pub(super) fn check_role_arguments(
        &mut self,
        path: &Path,
        args: &[Arg],
        dims: &[Dim],
        scope: &Scope<'p>,
    ) {
        let Some(role) = path.role_ref().and_then(|key| self.p.roles.get(key)) else {
            return;
        };
        if role.coordinates.is_empty() || self.role_arms.is_some() || self.coordinate_arms.is_some()
        {
            return;
        }
        let mut unused = role.coordinates.iter().collect::<Vec<_>>();
        let usage = || {
            format!(
                "pass each coordinate of `{}{}` once. Use a typed rule for a change of physical coordinate",
                role.name,
                crate::parser::coordinates_text(&role.coordinates)
            )
        };
        for (arg, dim) in args.iter().zip(dims) {
            let slot = match &arg.name {
                Some(name) => unused.iter().position(|c| c.name.text == name.text),
                None => (!unused.is_empty()).then_some(0),
            };
            let Some(slot) = slot else {
                self.diags.push(error(
                    Code::RoleMismatch,
                    arg.value.span,
                    format!("unknown or repeated coordinate argument to `{}`", role.name),
                    usage(),
                ));
                return;
            };
            let expected = unused.remove(slot);
            let name = &expected.name.text;
            let key = expected.role.dotted();
            let Some(expected_role) = self.p.roles.get(&key) else {
                continue;
            };
            let want = expected_role.dim();
            if *dim != want {
                self.dim_error(
                    arg.value.span,
                    format!(
                        "coordinate `{name}` of `{}` requires {} for `{key}`, got {}",
                        role.name,
                        dim_text(&want),
                        dim_text(dim)
                    ),
                );
                continue;
            }
            if arg.name.is_some() && literal(&arg.value) {
                continue;
            }
            let actual = identity(&arg.value, scope);
            if !matches!(&actual, Some(Identity::Role(role)) if role == &key) {
                let got = match actual {
                    Some(Identity::Role(name)) => format!("role `{name}`"),
                    _ => "an untyped expression".into(),
                };
                self.diags.push(error(
                    Code::RoleMismatch,
                    arg.value.span,
                    format!(
                        "coordinate `{name}` of `{}` requires role `{key}`, got {got}",
                        role.name
                    ),
                    format!(
                        "{} or pass a fixed number with the required units by name (`{name} = …`)",
                        usage()
                    ),
                ));
            }
        }
        if let Some(missing) = unused.first() {
            self.diags.push(error(
                Code::RoleMismatch,
                path.span,
                format!(
                    "missing coordinate `{}` of `{}`",
                    missing.name.text, role.name
                ),
                usage(),
            ));
        }
    }
}

pub(super) fn alias(expr: &Expr, scope: &Scope<'_>, dim: &Dim) -> Option<Bind> {
    identity(expr, scope).map(|key| Bind::Coordinate(key, dim.clone()))
}
