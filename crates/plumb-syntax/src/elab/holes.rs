//! Authoring only. The parser's inventory is authoritative even when a declaration
//! has no typing rule, has been lowered, or fails to resolve.
use super::*;
use crate::ast::{ExperimentClause, Module};
use crate::diag::{HoleInfo, HoleLocal};
use crate::span::FileId;

pub fn hole_diagnostics(p: &ResolvedProgram, modules: &[Module]) -> Vec<Diagnostic> {
    let mut index = Index {
        units: &p.units,
        files: BTreeSet::new(),
        slots: BTreeMap::new(),
        targets: BTreeMap::new(),
        bindings: BTreeMap::new(),
        dims: BTreeMap::new(),
    };
    for span in modules.iter().flat_map(|m| &m.holes) {
        index.files.insert(span.file);
        index.slots.entry(*span).or_default();
        index.targets.insert(*span, *span);
    }
    let shapes = p
        .observables
        .iter()
        .filter_map(|(name, obs)| shape_of(&p.units, &obs.ty).map(|shape| (name.clone(), shape)))
        .collect();
    let mut memo = DefDimensions::new();
    let tables = BTreeMap::new();
    let artifacts = BTreeMap::new();
    let mut typer = Typer::new(p, &tables, &artifacts, &shapes, &mut memo);
    typer.holes = Some(Box::new(index));
    // Collect the ordinary typer's lexical bindings and dimensions. Never use
    // tentative results or cascading type errors to elaborate an unfinished module.
    typer.run();
    for premise in p.assumptions.values() {
        if let Some(discharge) = &premise.discharge {
            typer.prop(&discharge.states, &mut Scope::default());
        }
    }
    for theory in p.theories.values() {
        for constraint in &theory.constraints {
            if !is_predicate(&constraint.predicate) {
                typer.infer(&constraint.predicate, &mut Scope::in_theory(Some(theory)));
            }
        }
    }
    for item in modules.iter().flat_map(|m| &m.items) {
        let ItemKind::Audit {
            theory,
            experiment: Some(experiment),
            ..
        } = &item.kind
        else {
            continue;
        };
        let Some(theory) = p.theories.get(&theory.dotted()) else {
            continue;
        };
        for clause in &experiment.clauses {
            if let ExperimentClause::Fix(name, value) = &clause.node
                && let Some(param) = theory.params.iter().find(|p| p.name.text == name.text)
            {
                typer.infer(value, &mut Scope::default());
                let index = typer.holes.as_mut().unwrap();
                index.declared(value, &param.ty);
                index.signature(value.span, || {
                    format!(
                        "audit {} fix {} : {}",
                        experiment.name.text,
                        name.text,
                        type_text(&param.ty)
                    )
                });
            }
        }
    }
    let mut index = typer.holes.take().unwrap();
    index.declarations(p, &memo);
    index
        .slots
        .into_iter()
        .map(|(span, slot)| Diagnostic::hole(span, slot.finish()))
        .collect()
}

pub(super) struct Index<'p> {
    units: &'p Units,
    files: BTreeSet<FileId>,
    slots: BTreeMap<Span, Slot>,
    // Both direct holes and reads of a let-bound draft can carry expectations.
    targets: BTreeMap<Span, Span>,
    bindings: BTreeMap<Span, Expected>,
    dims: BTreeMap<Span, Dim>,
}

#[derive(Default)]
struct Slot {
    info: HoleInfo,
    want: Option<Expected>,
    inconsistent: bool,
    theory: Option<String>,
    locals: BTreeMap<String, Local>,
}

struct Local {
    label: Option<String>,
    ty: Option<SignatureType>,
    position: Option<usize>,
}

#[derive(Clone)]
struct Expected {
    ty: SignatureType,
    label: String,
}

impl Expected {
    fn dim(dim: &Dim) -> Option<Self> {
        Some(Self {
            ty: SignatureType::Scalar(dim.clone()),
            label: dimension_label(dim)?,
        })
    }

    fn declared(units: &Units, ty: &Type) -> Self {
        Self {
            ty: SignatureType::from_type(units, ty),
            label: type_text(ty),
        }
    }

    fn argument(arg: &SignatureArg) -> Option<Self> {
        match arg {
            SignatureArg::Dimension(dim) => Self::dim(dim),
            SignatureArg::Name(name) => Some(Self {
                ty: SignatureType::Named(name.clone(), vec![]),
                label: name.clone(),
            }),
        }
    }

    fn predicate() -> Self {
        Self {
            ty: SignatureType::Named("Predicate".into(), vec![]),
            label: "Predicate".into(),
        }
    }

    fn scalar(&self) -> Option<&Dim> {
        match &self.ty {
            SignatureType::Scalar(dim @ Dim::Known { .. }) => Some(dim),
            _ => None,
        }
    }
}

fn dimension_label(dim: &Dim) -> Option<String> {
    match dim {
        Dim::Any => None,
        Dim::Array { len, element } => Some(format!("[{}; {len}]", dimension_label(element)?)),
        Dim::Known {
            base,
            sym,
            log_scale,
        } => {
            if !sym.is_empty() {
                return None;
            }
            if *log_scale {
                return Some(dim_text(dim));
            }
            if base.is_zero() {
                return Some("Dimensionless".into());
            }
            let mut out = String::new();
            for (name, mut power) in [
                ("kg", base.m),
                ("m", base.l),
                ("s", base.t),
                ("A", base.current),
                ("K", base.temp),
                ("mol", base.amount),
                ("arcsec", base.angle),
                ("mag", base.mag),
            ] {
                if power.is_zero() {
                    continue;
                }
                if !out.is_empty() {
                    if power.num < 0 && power.num != i32::MIN {
                        out.push('/');
                        power.num = -power.num;
                    } else {
                        out.push('*');
                    }
                }
                out.push_str(&frac_text(name, power));
            }
            Some(out)
        }
    }
}

impl Slot {
    fn capture(&mut self, units: &Units, scope: &Scope<'_>) {
        self.locals.clear();
        if let Some(theory) = scope.theory {
            self.theory = Some(theory.name.clone());
            for param in &theory.params {
                if !param.name.text.contains('[') {
                    self.locals.insert(
                        param.name.text.clone(),
                        Local {
                            label: Some(type_text(&param.ty)),
                            ty: Some(SignatureType::from_type(units, &param.ty)),
                            position: None,
                        },
                    );
                }
            }
        }
        for (position, (name, bind)) in scope.locals.iter().enumerate() {
            let (label, ty) = match bind {
                Bind::BareZero => (Some("0".to_owned()), None),
                Bind::Coordinate(_, dim) | Bind::Val(dim) => (
                    dimension_label(dim),
                    Some(SignatureType::Scalar(dim.clone())),
                ),
                Bind::Named(ty) => (Some(ty.text()), Some(ty.clone())),
                Bind::Row(table) => (Some(format!("row of {table}")), None),
            };
            self.locals.insert(
                name.clone(),
                Local {
                    label,
                    ty,
                    position: Some(position),
                },
            );
        }
    }

    fn constrain(&mut self, want: Expected) {
        if matches!(want.ty, SignatureType::Scalar(Dim::Any)) {
            return;
        }
        if self
            .want
            .as_ref()
            .is_some_and(|prev| !prev.ty.compatible(&want.ty))
        {
            self.inconsistent = true;
        }
        self.want = Some(want);
    }

    fn finish(mut self) -> HoleInfo {
        if self.inconsistent {
            self.want = None;
        }
        if let Some(want) = &self.want {
            self.info.expected_type = Some(want.label.clone());
            if matches!(
                want.scalar(),
                Some(Dim::Known {
                    log_scale: false,
                    ..
                })
            ) {
                self.info.expected_unit = Some(want.label.clone());
            }
        }
        for (name, local) in self.locals {
            if let (Some(want), Some(ty)) = (&self.want, &local.ty)
                && local.label.is_some()
                && want.ty == *ty
            {
                self.info.candidates.push(name.clone());
            }
            self.info.locals.push(HoleLocal {
                name,
                ty: local.label,
            });
        }
        self.info
    }
}

impl Index<'_> {
    fn contains(&self, span: Span) -> bool {
        self.targets
            .range(Span::new(span.file, span.start, span.start)..)
            .next()
            .is_some_and(|(s, _)| s.file == span.file && s.end <= span.end)
    }

    fn within(&mut self, span: Span) -> impl Iterator<Item = &mut Slot> {
        self.slots
            .range_mut(Span::new(span.file, span.start, span.start)..)
            .take_while(move |(s, _)| s.file == span.file && s.end <= span.end)
            .map(|(_, slot)| slot)
    }

    fn dim(&self, expr: &Expr) -> &Dim {
        self.dims.get(&expr.span).unwrap_or(&Dim::Any)
    }

    pub(super) fn let_binding(&mut self, name: &str, value: &Expr, body: &Expr) {
        if self.contains(value.span) {
            visit_names(body, &mut |path| {
                if matches!(path.segments.as_slice(), [id] if id.text == name) && !path.declaration
                {
                    self.targets.insert(path.span, value.span);
                }
            });
        }
    }

    pub(super) fn inferred(&mut self, expr: &Expr, scope: &Scope<'_>, dim: &Dim) {
        if !self.files.contains(&expr.span.file) {
            return;
        }
        // The checker retypes inherited bodies in each descendant. Only the
        // declaration's lexical environment is available at its source token.
        if let Some(t) = scope.theory
            && (t.span.file != expr.span.file
                || t.span.start > expr.span.start
                || t.span.end < expr.span.end)
        {
            return;
        }
        self.dims.insert(expr.span, dim.clone());
        if let ExprKind::Hole(span) = expr.kind
            && let Some(slot) = self.slots.get_mut(&span)
        {
            slot.capture(self.units, scope);
        }
        if self.contains(expr.span) {
            if let ExprKind::Call { callee, args } = &expr.kind
                && let [name] = callee.segments.as_slice()
                && !callee.declaration
                && let Some(Bind::Named(ty)) = scope.local(&name.text).cloned().or_else(|| {
                    scope
                        .theory?
                        .params
                        .iter()
                        .find(|param| param.name.text == name.text)
                        .map(|param| type_bind(self.units, &param.ty))
                })
                && ty.function_result().is_some()
            {
                self.function_args(&ty, args);
            }
            self.propagate(expr, None);
        }
    }

    fn function_args(&mut self, signature: &SignatureType, args: &[Arg]) {
        if let SignatureType::Named(_, types) = signature
            && types.len() == args.len() + 1
            && args.iter().all(|arg| arg.name.is_none())
        {
            for (arg, ty) in args.iter().zip(types) {
                self.propagate(&arg.value, Expected::argument(ty));
            }
        }
    }

    pub(super) fn derivative(&mut self, var: &Path, dim: &Dim) {
        if self.files.contains(&var.span.file) {
            self.dims.insert(var.span, dim.clone());
        }
    }

    pub(super) fn predicate(&mut self, expr: &Expr) {
        self.propagate(expr, Some(Expected::predicate()));
    }

    pub(super) fn declared(&mut self, expr: &Expr, ty: &Type) {
        if self.contains(expr.span) {
            self.propagate(expr, Some(Expected::declared(self.units, ty)));
        }
    }

    pub(super) fn expect_dim(&mut self, expr: &Expr, want: &Dim) {
        if self.contains(expr.span) {
            self.propagate(expr, Expected::dim(want));
        }
    }

    // Only invert dimension equations with enough information. In particular,
    // Any is compatible with every scalar in the checker, but proves no unit here.
    fn propagate(&mut self, expr: &Expr, want: Option<Expected>) {
        if !self.contains(expr.span) {
            return;
        }
        let scalar = want.as_ref().and_then(Expected::scalar);
        match &expr.kind {
            ExprKind::Hole(span) => {
                if let Some(slot) = self.slots.get_mut(span)
                    && let Some(want) = want
                {
                    slot.constrain(want);
                }
            }
            ExprKind::Name(path) => {
                if let Some(&value) = self.targets.get(&path.span)
                    && let Some(want) = want
                {
                    if self
                        .bindings
                        .get(&value)
                        .is_some_and(|prev| !prev.ty.compatible(&want.ty))
                    {
                        for slot in self.within(value) {
                            slot.inconsistent = true;
                        }
                    }
                    self.bindings.insert(value, want);
                }
            }
            ExprKind::Let { value, body, .. } => {
                self.propagate(body, want);
                if let Some(expected) = self.bindings.get(&value.span).cloned() {
                    self.propagate(value, Some(expected));
                }
            }
            ExprKind::Unary {
                op: UnOp::Neg,
                operand,
            } => self.propagate(operand, want),
            ExprKind::Lookup {
                predicate, body, ..
            } => {
                self.predicate(predicate);
                self.propagate(body, want);
            }
            ExprKind::Unary {
                op: UnOp::Not,
                operand,
            } => self.predicate(operand),
            ExprKind::Deriv { var, body } => {
                if let Some(result) = scalar
                    && let Some(dim) = self.dims.get(&var.span)
                {
                    self.expect_dim(body, &result.mul_dim(dim));
                }
            }
            ExprKind::If { guard, yes, no } => {
                self.predicate(guard);
                self.common([yes.as_ref(), no].into_iter(), want);
            }
            ExprKind::Binary { op, lhs, rhs } => match op {
                BinOp::Add | BinOp::Sub => self.common([lhs.as_ref(), rhs].into_iter(), want),
                BinOp::Mul | BinOp::Div => {
                    let Some(result) = scalar else { return };
                    let (left, right) = if *op == BinOp::Mul {
                        (result.div_dim(self.dim(rhs)), result.div_dim(self.dim(lhs)))
                    } else {
                        (result.mul_dim(self.dim(rhs)), self.dim(lhs).div_dim(result))
                    };
                    self.expect_dim(lhs, &left);
                    self.expect_dim(rhs, &right);
                }
                BinOp::Pow => {
                    self.expect_dim(rhs, &Dim::dimensionless());
                    if let Some(result) = scalar
                        && let Some(power) = const_frac(rhs)
                        && let Some(inverse) = Frac::try_new(power.den.into(), power.num.into())
                    {
                        self.expect_dim(lhs, &result.pow_const(inverse));
                    }
                }
                BinOp::And | BinOp::Or => {
                    self.predicate(lhs);
                    self.predicate(rhs);
                }
            },
            ExprKind::Chain { first, links } => {
                self.common(
                    std::iter::once(first.as_ref()).chain(links.iter().map(|(_, e)| e)),
                    None,
                );
            }
            ExprKind::Array(items) => self.common(items.iter(), None),
            ExprKind::Call { callee, args } => match (callee.builtin_ref(), args.as_slice()) {
                (Some("sqrt"), [arg]) => {
                    if let Some(result) = scalar {
                        self.expect_dim(&arg.value, &result.pow_const(Frac::from_int(2)));
                    }
                }
                (Some("abs"), [arg]) => self.propagate(&arg.value, want),
                (Some("min" | "max"), [a, b]) => {
                    self.common([&a.value, &b.value].into_iter(), want)
                }
                (Some("sin" | "cos" | "tan"), [arg]) => {
                    self.expect_dim(&arg.value, &Dim::from_vec(DimRatVec::ANGLE))
                }
                (Some("asin" | "acos" | "atan" | "sinh" | "cosh" | "tanh"), [arg]) => {
                    self.expect_dim(&arg.value, &Dim::dimensionless())
                }
                _ => {}
            },
            ExprKind::Fold { op, body, over, .. } => match op.dotted().as_str() {
                "sum" => self.propagate(body, want),
                "prod" => self.expect_dim(body, &Dim::dimensionless()),
                "integral" => {
                    if let Some(result) = scalar
                        && let Some((lo, hi)) = over.positional_range()
                        && let Some(dim) = self.dim(lo).unify_additive(self.dim(hi))
                    {
                        self.expect_dim(body, &result.div_dim(&dim));
                    }
                }
                _ => {}
            },
            _ => {}
        }
    }

    fn common<'a>(
        &mut self,
        exprs: impl Iterator<Item = &'a Expr> + Clone,
        mut want: Option<Expected>,
    ) {
        for expr in exprs.clone() {
            let Some(known) = Expected::dim(self.dim(expr)) else {
                continue;
            };
            if want.as_ref().is_some_and(|w| !w.ty.compatible(&known.ty)) {
                for expr in exprs {
                    for slot in self.within(expr.span) {
                        slot.inconsistent = true;
                    }
                }
                return;
            }
            want.get_or_insert(known);
        }
        for expr in exprs {
            self.propagate(expr, want.clone());
        }
    }

    fn signature(&mut self, span: Span, describe: impl Fn() -> String) {
        for slot in self.within(span) {
            slot.info.signature.get_or_insert_with(&describe);
        }
    }

    fn declarations(&mut self, p: &ResolvedProgram, memo: &DefDimensions) {
        for def in p.defs.values() {
            self.definition(&def.def, None);
        }
        for bridge in p.bridges.values() {
            for arm in &bridge.arms {
                self.arm(p, arm, &format!("predict {}.", bridge.theory));
            }
        }
        for rule in p.reductions.values() {
            for arm in &rule.arms {
                self.arm(p, arm, &format!("rule {} -> ", rule.name));
                for slot in self.within(arm.body.span) {
                    for input in &rule.inputs {
                        let key = input.dotted();
                        if let Some(role) = p.roles.get(&key)
                            && key != arm.label.dotted()
                        {
                            slot.locals
                                .entry(p.role_name(&key).to_owned())
                                .or_insert_with(|| Local {
                                    label: Some(type_text(&role.ty)),
                                    ty: Some(SignatureType::from_type(&p.units, &role.ty)),
                                    position: None,
                                });
                        }
                    }
                }
            }
        }
        for mixin in p.mixins.values() {
            if let ItemKind::Mixin {
                name,
                members,
                predictions,
            } = &mixin.kind
            {
                for member in members {
                    if let Member::Def { def, .. } = &member.node {
                        self.definition(def, Some(&name.text));
                    }
                }
                for prediction in predictions {
                    if let ItemKind::Predict { arms, .. } = &prediction.kind {
                        for arm in arms {
                            self.arm(p, arm, &format!("predict {}.", name.text));
                        }
                    }
                }
            }
        }
        for theory in p.theories.values() {
            if self.contains(theory.span) {
                self.theory(p, theory, memo);
            }
        }
        for claim in p.claims.values() {
            self.signature(claim.span, || {
                format!("claim {} by {}", claim.name, claim.method.name.text)
            });
        }
        for compare in p.compares.values() {
            self.signature(compare.span, || {
                format!("compare {} by {}", compare.name, compare.method.name.text)
            });
            for judge in &compare.judges {
                if let Judge::Accept(expr) = &judge.node {
                    self.predicate(expr);
                }
            }
        }
        for premise in p.assumptions.values() {
            self.signature(premise.span, || {
                format!("assumption {} states", premise.name)
            });
        }
        for convention in p.conventions.values() {
            self.declared(&convention.value, &convention.ty);
            self.signature(convention.span, || {
                format!(
                    "convention {} : {}",
                    convention.name,
                    type_text(&convention.ty)
                )
            });
        }
        for obs in p.observables.values() {
            let Some(ObservableShape::Scalar { role, .. }) = shape_of(&p.units, &obs.ty) else {
                continue;
            };
            for stage in &obs.stages {
                for slot in self.within(stage.span) {
                    slot.info.role = Some(p.role_name(&role).to_owned());
                    slot.info.signature = Some(format!("{} : {}", obs.name, type_text(&obs.ty)));
                }
                if let Stage::Value(expr) | Stage::Transform { body: expr, .. } = &stage.node
                    && let Some(decl) = p.roles.get(&role)
                {
                    self.declared(expr, &decl.ty);
                }
            }
        }
    }

    fn theory(&mut self, p: &ResolvedProgram, theory: &ResolvedTheory, memo: &DefDimensions) {
        for constraint in &theory.constraints {
            self.predicate(&constraint.predicate);
            for slot in self.within(constraint.predicate.span) {
                if slot.theory.as_ref() == Some(&theory.name) {
                    slot.info.signature = Some(format!("theory {} where", theory.name));
                }
            }
        }
        for param in &theory.params {
            if let Some((lo, hi)) = &param.bounds
                && theory.origins.get(&param.name.text) == Some(&theory.name)
            {
                self.declared(lo, &param.ty);
                self.declared(hi, &param.ty);
                self.signature(lo.span.merge(hi.span), || {
                    format!(
                        "{}.{} : {}",
                        theory.name,
                        param.name.text,
                        type_text(&param.ty)
                    )
                });
            }
        }
        for (name, def) in &theory.defs {
            if name.contains('[') || def.expressions().any(|e| self.contains(e.span)) {
                if theory.origins.get(name) == Some(&theory.name) {
                    self.definition(def, Some(&theory.name));
                }
                continue;
            }
            let result = def
                .ty
                .as_ref()
                .map(|ty| Expected::declared(self.units, ty))
                .or_else(|| Expected::dim(memo.get(&(theory.name.clone(), name.clone()))?));
            let Some(result) = result else { continue };
            let label = if def.params.is_empty() {
                result.label.clone()
            } else {
                let mut parts = def
                    .params
                    .iter()
                    .map(|p| type_text(&p.ty))
                    .collect::<Vec<_>>();
                parts.push(result.label.clone());
                format!("Function[{}]", parts.join(", "))
            };
            let shadowed_by_role = p
                .roles
                .keys()
                .any(|key| crate::ast::role_leaf(p.role_name(key)) == name);
            for slot in self.within(theory.span) {
                if slot.theory.as_ref() != Some(&theory.name)
                    || slot.locals.contains_key(name)
                    || slot.info.role.is_some() && shadowed_by_role
                {
                    continue;
                }
                slot.locals.insert(
                    name.clone(),
                    Local {
                        label: Some(label.clone()),
                        ty: (slot.info.role.is_some() && def.params.is_empty())
                            .then(|| result.ty.clone()),
                        position: None,
                    },
                );
            }
        }
    }

    fn definition(&mut self, def: &Def, owner: Option<&str>) {
        if !def.expressions().any(|e| self.contains(e.span)) {
            return;
        }
        let name = owner.map_or_else(
            || def.name.text.clone(),
            |t| format!("{t}.{}", def.name.text),
        );
        let mut signature = format!("def {name}");
        if !def.params.is_empty() {
            let params = def
                .params
                .iter()
                .map(|p| format!("{} : {}", p.name.text, type_text(&p.ty)))
                .collect::<Vec<_>>()
                .join(", ");
            signature.push_str(&format!("({params})"));
        }
        if let Some(ty) = &def.ty {
            signature.push_str(&format!(" : {}", type_text(ty)));
            self.declared(&def.body, ty);
        }
        if let Some(guard) = &def.guard {
            self.predicate(guard);
        }
        for expr in def.expressions() {
            for slot in self.within(expr.span) {
                slot.info.signature = Some(signature.clone());
                for (i, param) in def.params.iter().enumerate() {
                    if let Some(local) = slot.locals.get_mut(&param.name.text)
                        && local.position == Some(i)
                    {
                        local.label = Some(type_text(&param.ty));
                    }
                }
            }
        }
    }

    fn arm(&mut self, p: &ResolvedProgram, arm: &Arm, prefix: &str) {
        if !self.contains(arm.span) {
            return;
        }
        let key = arm.label.dotted();
        let role = p.role_name(&key);
        let mut signature = format!("{prefix}{role}");
        if !arm.binders.is_empty() {
            let names = arm
                .binders
                .iter()
                .map(|b| b.text.as_str())
                .collect::<Vec<_>>()
                .join(", ");
            signature.push_str(&format!("({names})"));
        }
        if let Some(decl) = p.roles.get(&key) {
            signature.push_str(&format!(" : {}", type_text(&decl.ty)));
            self.declared(&arm.body, &decl.ty);
        }
        for slot in self.within(arm.span) {
            slot.info.signature = Some(signature.clone());
            slot.info.role = Some(role.to_owned());
        }
    }
}
