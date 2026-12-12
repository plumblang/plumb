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
    Sources(BTreeSet<Source>),
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Source {
    Binder(String),
    Role(String),
}

// A role is guaranteed only on both branches. A forwarded label needs
// to match its receiving binder on either branch.
fn combined(left: Option<Identity>, right: Option<Identity>) -> Option<Identity> {
    match (left, right) {
        (Some(Identity::Sources(mut a)), Some(Identity::Sources(b))) => {
            a.extend(b);
            Some(Identity::Sources(a))
        }
        (label @ Some(Identity::Sources(_)), _) | (_, label @ Some(Identity::Sources(_))) => label,
        (a, b) if a == b => a,
        _ => None,
    }
}

impl<'p> Typer<'p, '_> {
    pub(super) fn source_column_dim(&self, table: &str, column: &str) -> Option<Dim> {
        let [source] = self.p.artifacts.get(table)?.axes.as_slice() else {
            return None;
        };
        let LoadedArtifact::Axes(axis, _) = self.artifacts.get(&source.dotted())? else {
            return None;
        };
        let coordinate = |row: &crate::ir::AxesItem| {
            let value = row
                .typed_coordinates()?
                .iter()
                .find(|c| c.source.as_deref().unwrap_or(&c.name) == column)?;
            Some((self.p.canonical_role(value.role.as_deref()?)?, value.dim))
        };
        let (first, rest) = axis.items.split_first()?;
        let (role, dim) = coordinate(first)?;
        rest.iter()
            .all(|row| coordinate(row) == Some((role, dim)))
            .then(|| Dim::from_vec(dim))
    }

    fn bound_inputs<'a>(&'a self, role: &str, binder: &'a str) -> Option<&'a BTreeSet<&'p str>> {
        self.coordinate_calls
            .as_ref()?
            .bound_roles
            .get(&(self.p.canonical_role(role)?, binder))
    }

    pub(super) fn binder_identity(&self, role: &str, binder: &str) -> Identity {
        let mut sources = BTreeSet::from([Source::Binder(binder.to_owned())]);
        if let Some(key) = self
            .p
            .roles
            .get(role)
            .and_then(|decl| decl.coordinates.iter().find(|c| c.name.text == binder))
            .and_then(|c| self.p.canonical_role(&c.role.dotted()))
        {
            sources.insert(Source::Role(key.to_owned()));
        } else if let Some(inputs) = self.bound_inputs(role, binder) {
            sources.extend(inputs.iter().map(|r| Source::Role((*r).to_owned())));
        }
        Identity::Sources(sources)
    }

    pub(super) fn check_positional_input(
        &mut self,
        role: &str,
        input: &str,
        expr: &Expr,
        scope: &Scope<'p>,
    ) {
        let Some(Identity::Sources(sources)) = self.coordinate_identity(expr, scope) else {
            return;
        };
        let expected = self.bound_inputs(role, input);
        for source in sources {
            let mismatch = match source {
                Source::Binder(label) if label != input => format!("coordinate `{label}`"),
                Source::Role(output)
                    if expected.is_some_and(|roles| roles.iter().any(|r| *r != output)) =>
                {
                    format!("coordinate role `{output}`")
                }
                _ => continue,
            };
            self.call_error(expr.span, format!("{mismatch} cannot supply `{input}` of `{role}` by position. Declare the physical input roles or map the coordinate explicitly"));
            break;
        }
    }

    pub(super) fn remember_coordinate(
        &mut self,
        key: &(String, String),
        expr: &Expr,
        scope: &Scope<'p>,
    ) {
        if self.coordinate_calls.is_some()
            && let Some(id) = self.coordinate_identity(expr, scope)
            && let Some(calls) = &mut self.coordinate_calls
        {
            calls.definitions.insert(key.clone(), id);
        }
    }

    fn defined_coordinate(&self, path: &Path, scope: &Scope<'p>) -> Option<Identity> {
        let calls = self.coordinate_calls.as_ref()?;
        let key = match self.callee(path, scope) {
            Callee::Def(owner, def) => (
                owner.map(|t| t.name.clone()).unwrap_or_default(),
                def.name.text.clone(),
            ),
            Callee::Opaque if self.p.conventions.contains_key(&path.dotted()) => {
                ("@convention".into(), path.dotted())
            }
            _ => return None,
        };
        calls.definitions.get(&key).cloned()
    }

    // A calculation does not prove a coordinate role. For an unsigned callee
    // it still matters which positional binders the calculation forwarded.
    fn forwarded<'e>(
        &self,
        inputs: impl IntoIterator<Item = &'e Expr>,
        scope: &Scope<'p>,
    ) -> Option<Identity> {
        self.coordinate_calls.as_ref()?;
        let mut labels = BTreeSet::new();
        for input in inputs {
            if let Some(Identity::Sources(names)) = self.coordinate_identity(input, scope) {
                labels.extend(names);
            }
        }
        (!labels.is_empty()).then_some(Identity::Sources(labels))
    }

    pub(super) fn coordinate_identity(&self, expr: &Expr, scope: &Scope<'p>) -> Option<Identity> {
        match &expr.kind {
            ExprKind::Name(path) => {
                if let Some(role) = path.role_ref() {
                    return self.role_identity(role, &[], scope);
                }
                if !path.declaration
                    && let [name] = path.segments.as_slice()
                    && let Some(Bind::Coordinate(key, _)) = scope.local(&name.text)
                {
                    return Some(key.clone());
                }
                self.defined_coordinate(path, scope)
            }
            ExprKind::Index { base, column } => {
                let ExprKind::Name(path) = &base.kind else {
                    return None;
                };
                let table = path.dotted();
                if !path.declaration && scope.local(&table).is_some() {
                    return None;
                }
                let root = self.coordinate_calls.as_ref()?.root;
                let binder = column_binder(self.p, &table, &column.value)?;
                self.coordinate_row
                    .as_ref()?
                    .coordinates
                    .contains_key(binder)
                    .then(|| self.binder_identity(root, binder))
            }
            ExprKind::Call { callee, args } => {
                if let Some(role) = callee.role_ref() {
                    return self.role_identity(role, args, scope);
                }
                combined(
                    self.forwarded(args.iter().map(|a| &a.value), scope),
                    self.defined_coordinate(callee, scope),
                )
            }
            ExprKind::Binary { lhs, rhs, .. } => {
                self.forwarded([lhs.as_ref(), rhs.as_ref()], scope)
            }
            ExprKind::Unary { operand, .. } => self.forwarded([operand.as_ref()], scope),
            ExprKind::Array(elements) => self.forwarded(elements, scope),
            ExprKind::Subscript { base, .. } => self.forwarded([base.as_ref()], scope),
            ExprKind::Deriv { body, .. } => self.forwarded([body.as_ref()], scope),
            ExprKind::Fold {
                var, over, body, ..
            } => {
                let mut inner = scope.clone();
                inner.push(&var.text, Bind::Val(Dim::Any));
                combined(
                    self.forwarded([over.as_ref()], scope),
                    self.forwarded([body.as_ref()], &inner),
                )
            }
            ExprKind::Lookup { var, body, .. } => {
                let mut inner = scope.clone();
                inner.push(&var.text, Bind::Val(Dim::Any));
                self.forwarded([body.as_ref()], &inner)
            }
            ExprKind::Let { var, value, body } => {
                let mut inner = scope.clone();
                let bind = self
                    .coordinate_identity(value, scope)
                    .map_or(Bind::Val(Dim::Any), |id| Bind::Coordinate(id, Dim::Any));
                inner.push(&var.text, bind);
                self.coordinate_identity(body, &inner)
            }
            ExprKind::If { yes, no, .. } => combined(
                self.coordinate_identity(yes, scope),
                self.coordinate_identity(no, scope),
            ),
            _ => None,
        }
    }

    fn role_identity(&self, role: &str, args: &[Arg], scope: &Scope<'p>) -> Option<Identity> {
        if self.coordinate_calls.is_none() {
            return Some(Identity::Role(role.into()));
        }
        let output = self.p.canonical_role(role)?;
        let result = Some(Identity::Sources(BTreeSet::from([Source::Role(
            output.to_owned(),
        )])));
        // A typed change of coordinate establishes its own role. An
        // unsigned call or same-role relay still forwards its inputs.
        let inputs = &self.p.roles.get(role)?.coordinates;
        if !inputs.is_empty()
            && inputs
                .iter()
                .all(|c| self.p.canonical_role(&c.role.dotted()) != Some(output))
        {
            return result;
        }
        combined(result, self.forwarded(args.iter().map(|a| &a.value), scope))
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
        if role.coordinates.is_empty()
            || self.role_arms.is_some()
            || self.coordinate_calls.is_some()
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
            let actual = self.coordinate_identity(&arg.value, scope);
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
