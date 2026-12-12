use super::*;
use crate::ast::Coordinate;
use crate::coordinates::{Value, parse};

// Aligned axes agree on physical binders but can print different source keys.
pub(super) fn column_binder<'a>(
    p: &'a ResolvedProgram,
    table: &str,
    column: &'a str,
) -> Option<&'a str> {
    let [source] = p.artifacts.get(table)?.axes.as_slice() else {
        return None;
    };
    let declared = p.artifacts.get(&source.dotted())?.coordinates();
    if declared.is_empty() {
        return Some(column);
    }
    declared
        .iter()
        .find(|c| c.source_key() == column)
        .map(|c| c.name.text.as_str())
}

pub(super) fn check_manifest(
    p: &ResolvedProgram,
    art: &ResolvedArtifact,
    manifest: &mut AxesArtifact,
    diags: &mut Vec<Diagnostic>,
) {
    let declared = art.coordinates();
    let mut roles = BTreeMap::new();
    for row in &mut manifest.items {
        let resolved = roles
            .entry(row.role.as_deref())
            .or_insert_with(|| p.axis_item_role(row));
        let role = match resolved.as_ref() {
            Ok(key) => Some(&p.roles[*key]),
            // Lookup tables can declare an input axis without measuring an output role.
            Err(AxesRoleError::Missing) => None,
            Err(why) if !declared.is_empty() => {
                diags.push(axis_role_diagnostic(
                    art.name_span,
                    &format!("axis row `{}` of `{}`", row.id, art.name),
                    row.role.as_deref(),
                    why.clone(),
                ));
                return;
            }
            Err(_) => continue,
        };
        let signature = role
            .filter(|role| !role.coordinates.is_empty())
            .map_or(declared, |role| role.coordinates.as_slice());
        if signature.is_empty() {
            continue;
        }
        match check_row(p, signature, declared, &row.coordinate) {
            Ok(values) => row.typed_coordinates = Some(values),
            Err((code, detail)) => {
                let context =
                    role.map_or_else(String::new, |role| format!(" for role `{}`", role.name));
                diags.push(error(
                    code,
                    art.name_span,
                    format!("axis row `{}` of `{}`{context}: {detail}", row.id, art.name),
                    "match the declared coordinate names, roles and units. Map a different source label with `from` in the Axes artifact's `coordinates` clause",
                ));
                return;
            }
        }
    }
}

fn check_row(
    p: &ResolvedProgram,
    signature: &[Coordinate],
    declared: &[Coordinate],
    text: &str,
) -> Result<Vec<Value>, (Code, String)> {
    let mut values =
        parse(&p.units, text, declared).map_err(|detail| (Code::RoleMismatch, detail))?;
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
                "coordinate keys [{actual}] must match the declared signature [{expected}] and the axis keys"
            ),
        ));
    }
    for value in &mut values {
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
            && coordinate.dim(&p.units) != Dim::from_vec(value.dim)
        {
            return Err((
                Code::DimensionMismatch,
                format!(
                    "coordinate `{}` has dimension {}, but `{key}` requires {}",
                    value.name,
                    dim_text(&Dim::from_vec(value.dim)),
                    dim_text(&coordinate.dim(&p.units))
                ),
            ));
        }
        value.role = Some(key);
    }
    Ok(values)
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum Identity {
    Role(String),
    Labels(BTreeSet<String>),
}

// A role is guaranteed only on both branches. A forwarded label needs
// to match its receiving binder on either branch.
fn combined(left: Option<Identity>, right: Option<Identity>) -> Option<Identity> {
    match (left, right) {
        (Some(Identity::Labels(mut a)), Some(Identity::Labels(b))) => {
            a.extend(b);
            Some(Identity::Labels(a))
        }
        (label @ Some(Identity::Labels(_)), _) | (_, label @ Some(Identity::Labels(_))) => label,
        (a, b) if a == b => a,
        _ => None,
    }
}

// A calculation does not prove a coordinate role. For an unsigned callee
// it still matters which positional binders the calculation forwarded.
fn forwarded<'e>(
    inputs: impl IntoIterator<Item = &'e Expr>,
    scope: &Scope<'_>,
) -> Option<Identity> {
    if !scope
        .locals
        .iter()
        .any(|(_, bind)| matches!(bind, Bind::Coordinate(Identity::Labels(_), _)))
    {
        return None;
    }
    let mut labels = BTreeSet::new();
    for input in inputs {
        if let Some(Identity::Labels(names)) = identity(input, scope) {
            labels.extend(names);
        }
    }
    (!labels.is_empty()).then_some(Identity::Labels(labels))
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
        ExprKind::Call { callee, args } => callee
            .role_ref()
            .map(|role| Identity::Role(role.into()))
            .or_else(|| forwarded(args.iter().map(|a| &a.value), scope)),
        ExprKind::Binary { lhs, rhs, .. } => forwarded([lhs.as_ref(), rhs.as_ref()], scope),
        ExprKind::Unary { operand, .. } => forwarded([operand.as_ref()], scope),
        ExprKind::Array(elements) => forwarded(elements, scope),
        ExprKind::Subscript { base, .. } => forwarded([base.as_ref()], scope),
        ExprKind::Deriv { body, .. } => forwarded([body.as_ref()], scope),
        ExprKind::Fold {
            var, over, body, ..
        } => {
            let mut inner = scope.clone();
            inner.push(&var.text, Bind::Val(Dim::Any));
            combined(
                forwarded([over.as_ref()], scope),
                forwarded([body.as_ref()], &inner),
            )
        }
        ExprKind::Lookup { var, body, .. } => {
            let mut inner = scope.clone();
            inner.push(&var.text, Bind::Val(Dim::Any));
            forwarded([body.as_ref()], &inner)
        }
        ExprKind::Let { var, value, body } => {
            let mut inner = scope.clone();
            let bind = alias(value, scope, &Dim::Any).unwrap_or(Bind::Val(Dim::Any));
            inner.push(&var.text, bind);
            identity(body, &inner)
        }
        ExprKind::If { yes, no, .. } => combined(identity(yes, scope), identity(no, scope)),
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
    pub(super) fn check_model_coordinate(&mut self, cell: &Expr, table: &Path, role: &Path) {
        let ExprKind::Index { column, .. } = &cell.kind else {
            return;
        };
        let Some(axis) = self
            .p
            .artifacts
            .get(&table.dotted())
            .and_then(|a| a.axes.first())
        else {
            return;
        };
        let Some(LoadedArtifact::Axes(axis, _)) = self.artifacts.get(&axis.dotted()) else {
            return;
        };
        let key = role.dotted();
        for row in &axis.items {
            let Some(values) = row.typed_coordinates() else {
                continue;
            };
            if !values
                .iter()
                .any(|v| v.name == column.value && v.role.as_ref() == Some(&key))
            {
                self.diags.push(error(
                    Code::RoleMismatch,
                    cell.span,
                    format!("model coordinate column `{}` does not denote `{key}` on axis row `{}`", column.value, row.id),
                    "select the column named by the axis coordinate and compare it with the same physical role",
                ));
                break;
            }
        }
    }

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
                    Bind::Coordinate(Identity::Role(input.name.clone()), input.dim(&self.p.units))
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
            let want = expected_role.dim(&self.p.units);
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
