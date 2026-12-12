use super::*;

#[derive(Default)]
pub(crate) struct CalculusTheories<'p> {
    pub lexical: Option<&'p ResolvedTheory>,
    pub instance: Option<&'p ResolvedTheory>,
    pub selected: Option<&'p ResolvedTheory>,
}

pub(crate) fn calculus<'p>(
    program: &'p ResolvedProgram,
    typed_tables: Option<&'p BTreeMap<String, TypedTable>>,
    artifacts: Option<&'p BTreeMap<String, LoadedArtifact>>,
    theories: CalculusTheories<'p>,
    expr: &Expr,
    locals: CalculusLocals,
    ranges: BTreeMap<String, Interval>,
) -> Result<Scalar, Option<(bool, String)>> {
    let mut scope = locals.scope(program, Rc::new(ranges)).ok_or(None)?;
    scope.theory = theories.lexical;
    scope.instance = theories.instance;
    scope.parameters = theories.selected.map(|decl| Theory {
        decl,
        params: Rc::default(),
    });
    expand_expr(
        program,
        typed_tables,
        artifacts,
        &scope,
        expr,
        Expansion::Calculus,
    )
}

fn calculus_scope<'p>(
    lexical: Option<&'p ResolvedTheory>,
    active: Option<&'p ResolvedTheory>,
    locals: impl Iterator<Item = String>,
) -> Scope<'p> {
    Scope {
        theory: lexical,
        parameters: active.map(|decl| Theory {
            decl,
            params: Rc::default(),
        }),
        locals: locals.map(|n| (n.clone(), Scalar::Variable(n))).collect(),
        ..Scope::default()
    }
}

#[derive(PartialEq, Eq)]
enum Expansion {
    Calculus,
    Pricing,
    Reading,
}

fn expand_expr<'p>(
    program: &'p ResolvedProgram,
    typed_tables: Option<&'p BTreeMap<String, TypedTable>>,
    artifacts: Option<&'p BTreeMap<String, LoadedArtifact>>,
    scope: &Scope<'p>,
    expr: &Expr,
    purpose: Expansion,
) -> Result<Scalar, Option<(bool, String)>> {
    let expand = expression_expander(program, typed_tables, artifacts, purpose);
    let value = if scope.captured_lets.is_empty() {
        expand.scalar(expr, scope)
    } else {
        // Evaluator locals already have distinct coordinates shared by their captured scopes.
        expand
            .expr(expr, scope, 128)
            .filter(|value| expand.check_size(value, 192).is_some())
    };
    if let Some(failure) = expand.guards.failure() {
        return Err(Some(failure));
    }
    value.ok_or(None)
}

fn expression_expander<'p>(
    program: &'p ResolvedProgram,
    typed_tables: Option<&'p BTreeMap<String, TypedTable>>,
    artifacts: Option<&'p BTreeMap<String, LoadedArtifact>>,
    purpose: Expansion,
) -> Expand<'p> {
    Expand {
        typed_tables,
        artifacts,
        share_lets: false,
        candidate_only: purpose == Expansion::Pricing,
        exact_pi: false,
        check_arguments: Cell::new(false),
        program,
        bindings: Symbols::new(),
        parameter_bindings: None,
        nodes: Cell::new(32768),
        definitions: Cell::new(128),
        exhausted: Cell::new(None),
        guards: GuardChecks {
            identity_only: purpose == Expansion::Reading,
            ..GuardChecks::default()
        },
        track_ranges: program.has_def_guards(),
    }
}

#[derive(Clone, Copy)]
pub(super) struct Statistic<'a> {
    program: &'a ElaboratedProgram,
    is_reading: &'a dyn Fn(Option<&str>, &str) -> bool,
    level: u32,
}

impl<'a> Statistic<'a> {
    pub(super) fn bind(self, receiver: Option<&str>, name: &str, def: &Def) -> Option<Scalar> {
        if (self.is_reading)(receiver, name) {
            return Some(Scalar::Variable("@reading".into()));
        }
        let mut dependent = false;
        plumb_syntax::ast::visit_names(&def.body, &mut |_| dependent = true);
        (def.fixed.is_some() || !dependent).then(|| {
            let span = def.name.span;
            Scalar::Variable(format!("@input:{}:{}", span.file.0, span.start))
        })
    }

    fn table(self, over: &Expr) -> Option<(String, Option<&'a TypedTable>, usize)> {
        let p = &self.program.resolved;
        let table = Table::get(over, p, Some(&self.program.typed_tables))?;
        let name = Table::name(over);
        match table {
            Table::Artifact(table) => {
                let (LoadedArtifact::Table(_, source) | LoadedArtifact::Dense(_, source, _)) =
                    self.program.artifacts.get(&name)?
                else {
                    return None;
                };
                Some((
                    source.dataset_sha256().into_owned(),
                    Some(table),
                    table.nrows,
                ))
            }
            Table::Inline(table) => Some((
                format!("inline:{:?}", plumb_syntax::ir::symbol_id(p, &name)),
                None,
                table.rows.len(),
            )),
        }
    }

    // Nested folds and lookups can bind different rows of the same table.
    pub(super) fn with_row(
        self,
        over: &Expr,
        var: &str,
        scope: &Scope<'a>,
    ) -> Option<(String, usize, Scope<'a>)> {
        let (source, table, len) = self.table(over)?;
        let mut inner = scope.clone();
        inner.statistic = Some(Self {
            level: self.level + 1,
            ..self
        });
        inner.rows.insert(
            var.into(),
            BoundRow::Formal {
                level: self.level,
                table,
            },
        );
        Some((source, len, inner))
    }

    pub(super) fn indexed_cell(self, over: &Expr, index: Scalar, column: &str) -> Option<Scalar> {
        let (source, table, len) = self.table(over)?;
        if let Some(i) = index.exact() {
            row_index(&source, Some(&i), len).ok()?;
        }
        formal_cell(&self.program.resolved.units, table, column, |key| {
            Scalar::call(
                Function::Opaque(format!("@cell:{source}:{key}")),
                vec![index],
            )
        })
    }

    pub(super) fn tables(self) -> &'a BTreeMap<String, TypedTable> {
        &self.program.typed_tables
    }

    fn raw(self, expr: &Expr) -> Option<Scalar> {
        let scope = Scope {
            statistic: Some(self),
            ..Scope::default()
        };
        expand_expr(
            &self.program.resolved,
            None,
            None,
            &scope,
            expr,
            Expansion::Reading,
        )
        .ok()
    }

    fn expand(self, expr: &Expr) -> Option<Scalar> {
        deep(
            &self.raw(expr)?,
            Reduction::Reading,
            &mut CallArguments::new(),
        )
    }
}

// Keep the raw cell symbolic. Its printed scale multiplies the symbol in coherent units.
pub(super) fn formal_cell(
    units: &Units,
    table: Option<&TypedTable>,
    name: &str,
    symbol: impl FnOnce(&str) -> Scalar,
) -> Option<Scalar> {
    use plumb_syntax::{ast::TypeArg, ir::DimRatVec};

    let Some(table) = table else {
        return Some(symbol(name));
    };
    let (unit, _) = table.columns.get(name)?;
    let scale = type_arg_scale(units, unit)?;
    let dimension = match unit {
        TypeArg::Unit(u) => Some(u),
        TypeArg::Scaled(s) => s.unit.as_ref(),
        TypeArg::Name(_) => None,
    }
    .map_or(Some(DimRatVec::ZERO), |u| {
        DimRatVec::from_unit_expr(units, u)
    })?;
    let cell = symbol(&format!("{dimension:?}:{name}"));
    Some(mul(cell, Scalar::quantity(q_one(), scale)))
}

fn identical(a: &Scalar, b: &Scalar) -> bool {
    a == b || Ratio::difference(a, b).is_some_and(|r| r.num.is_zero())
}

// As for argument independence, the original evaluation still checks the domain.
pub(crate) fn returns_reading(
    program: &ElaboratedProgram,
    expr: &Expr,
    is_reading: impl Fn(Option<&str>, &str) -> bool,
) -> bool {
    let statistic = Statistic {
        program,
        is_reading: &is_reading,
        level: 0,
    };
    statistic
        .expand(expr)
        .is_some_and(|value| identical(&value, &Scalar::Variable("@reading".into())))
}

pub(crate) fn same_reduction(program: &ElaboratedProgram, a: &Expr, b: &Expr) -> bool {
    let statistic = Statistic {
        program,
        is_reading: &|_, _| false,
        level: 0,
    };
    let Some(left) = statistic.expand(a) else {
        return false;
    };
    reads_cell(&left)
        && statistic.expand(b).is_some_and(|right| {
            left == right
                || (reads_cell(&right)
                    && Ratio::difference(&left, &right).is_some_and(|r| cells_cancel(r.num)))
        })
}

fn reads_cell(value: &Scalar) -> bool {
    let (mut bound, mut indexed) = (false, false);
    value.visit(&mut |node| {
        bound |= matches!(node, Scalar::Variable(name) if name.starts_with("@row:"));
        indexed |=
            matches!(node, Scalar::Call(Function::Opaque(name), _) if name.starts_with("@cell:"));
    });
    // Subtracting every cell from its sum can leave a pure constant.
    if bound
        && indexed
        && let Some(mut poly) = Ratio::normalize(value, true).and_then(Ratio::into_poly)
    {
        poly.0.remove(&Monomial::new());
        return !cells_cancel(poly);
    }
    bound || indexed
}

// A complete column sum can also be spelled out as indexed terms. Work only
// on the residual terms, so a large table never forces a symbolic unrolling.
fn cells_cancel(mut residual: Poly) -> bool {
    let mut columns = Vec::new();
    residual.0.retain(|term, coefficient| {
        if term.len() == 1
            && let Some((Scalar::Call(Function::Opaque(op), args), 1)) = term.first_key_value()
            && let Some(source) = op.strip_prefix("@sum:")
            && let [Scalar::Number(len), Scalar::Variable(row)] = args.as_slice()
            && let Some(column) = row.strip_prefix("@row:0:")
            && let Some(len) = len.to_usize()
        {
            columns.push((
                format!("@cell:{source}:{column}"),
                len,
                -coefficient.clone(),
            ));
            return false;
        }
        true
    });
    for (column, len, expected) in columns {
        if len == 0 || len > residual.0.len() {
            return false;
        }
        for i in 0..len {
            let cell = Scalar::call(
                Function::Opaque(column.clone()),
                vec![Scalar::int(i as i128)],
            );
            if residual.0.remove(&Monomial::from([(cell, 1)])).as_ref() != Some(&expected) {
                return false;
            }
        }
    }
    residual.is_zero()
}

/// A first-order expansion f(c) + f'(c)(x-c) has zero partial derivative
/// in c at x=c. A subtraction x-c does not. Keep the two formal inputs
/// distinct until after differentiation, even if their printed values agree.
pub(crate) fn stationary_centres(
    p: &ResolvedProgram,
    expr: &Expr,
    operands: &BTreeSet<String>,
    held: &BTreeSet<String>,
) -> Option<()> {
    let expand = expression_expander(p, None, None, Expansion::Calculus);
    let mut formal = Symbols::new();
    let mut at_centre = Symbols::new();
    let mut variables = BTreeMap::new();
    for (index, name) in operands.iter().enumerate() {
        let x = format!("@reading:{index}");
        formal.insert(name.clone(), Scalar::Variable(x.clone()));
        if held.contains(name) {
            let c = format!("@centre:{index}");
            at_centre.insert(x, Scalar::Variable(c.clone()));
            variables.insert(name.clone(), c);
        }
    }
    if variables.len() != held.len() || held.is_empty() {
        return None;
    }
    for (name, def) in &p.defs {
        if let Some(fixed) = &def.def.fixed
            && let Some(c) = variables.get(&fixed.source.dotted())
        {
            formal.insert(name.clone(), Scalar::Variable(c.clone()));
        }
    }
    let scope = Scope {
        formal_readings: Some(&formal),
        ..Scope::default()
    };
    let value = expand.scalar(expr, &scope)?;
    if expand.guards.failure().is_some() {
        return None;
    }
    for c in variables.values() {
        let slope = expand.derivative(&value, c)?;
        let diagonal = expand.substitute(&slope, &at_centre)?;
        if !matches!(simplify_deep(&diagonal, false)?, Scalar::Number(v) if v.is_zero()) {
            return None;
        }
    }
    Some(())
}

// Keep each independent input symbolic. Two reductions of equal-valued
// counts need not be the same estimate, even when their formulas agree.
pub(crate) fn repeats_estimate(
    program: &ElaboratedProgram,
    estimate: &Expr,
    expressions: &[&Expr],
    decision: bool,
) -> bool {
    let statistic = Statistic {
        program,
        is_reading: &|_, _| false,
        level: 0,
    };
    let Some(centre) = statistic.expand(estimate) else {
        return false;
    };
    let mut measured = false;
    centre.visit(&mut |node| {
        measured |= matches!(node, Scalar::Variable(name) if name.starts_with("@input:"));
    });
    if !measured {
        return false;
    }
    let mut pending = expressions.to_vec();
    while let Some(expr) = pending.pop() {
        // Test a calibration before normalization distributes surrounding
        // coefficients through its sum and loses the intermediate quantity.
        if let Some(value) = statistic.raw(expr) {
            let mut found = false;
            value.visit_while(&mut |part| {
                if !found && !matches!(part, Scalar::Number(_)) {
                    found = identical(part, &centre);
                }
                decision && !found
            });
            if found {
                return true;
            }
        } else if decision {
            // A fit output or a validity guard can have a local input with
            // no scalar expansion. Keep the separately decidable operands.
            match &expr.kind {
                ExprKind::Chain { first, links } => {
                    pending.push(first);
                    pending.extend(links.iter().map(|(_, term)| term));
                }
                ExprKind::Binary { lhs, rhs, .. } => pending.extend([lhs.as_ref(), rhs.as_ref()]),
                ExprKind::Unary { operand, .. } => pending.push(operand),
                ExprKind::Call { args, .. } => pending.extend(args.iter().map(|arg| &arg.value)),
                ExprKind::Array(items) => pending.extend(items),
                ExprKind::If { guard, yes, no } => {
                    pending.extend([guard.as_ref(), yes.as_ref(), no.as_ref()])
                }
                ExprKind::Let { value, .. } => pending.push(value),
                _ => {}
            }
        }
    }
    false
}

fn global_ranges(
    theory: Option<&str>,
    ranges: Option<&BTreeMap<String, Interval>>,
) -> BTreeMap<String, Interval> {
    ranges
        .into_iter()
        .flatten()
        .map(|(name, range)| {
            (
                format!("@param:{}.{name}", theory.unwrap_or("")),
                range.clone(),
            )
        })
        .collect()
}

#[doc(hidden)]
pub fn simplify_deep(s: &Scalar, project_arrays: bool) -> Option<Scalar> {
    let mode = if project_arrays {
        Reduction::ProjectArrays
    } else {
        Reduction::Scalar
    };
    deep(s, mode, &mut CallArguments::new())
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Reduction {
    Scalar,
    ProjectArrays,
    Reading,
}

// A sum and a unique lookup are linear in their result, never in the query.
fn linear_reduction(f: &Function, selector: Scalar, body: Scalar) -> Scalar {
    let fold = |term| Scalar::call(f.clone(), vec![selector.clone(), term]);
    let Some(mut ratio) = Ratio::normalize(&body, true) else {
        return fold(body);
    };
    // Avoid duplicating predicates or denominators across many terms.
    if matches!(f, Function::Opaque(name) if name.starts_with("@lookup:")) || !ratio.den.is_one() {
        let Some((_, coefficient)) = ratio.num.0.first_key_value() else {
            return fold(body);
        };
        if coefficient.is_one() {
            return fold(body);
        }
        let factor = coefficient.clone();
        let Some(normalized) = ratio.num.mul(&Poly::constant(factor.recip())) else {
            return fold(body);
        };
        ratio.num = normalized;
        return mul(Scalar::Number(factor), fold(ratio.expression()));
    }
    let terms = ratio
        .num
        .0
        .into_iter()
        .map(|(monomial, coefficient)| {
            let term = Poly::term(monomial, q_one()).expression();
            mul(Scalar::Number(coefficient), fold(term))
        })
        .collect();
    Scalar::balanced(BinOp::Add, terms).unwrap_or_else(|| Scalar::int(0))
}

fn deep(s: &Scalar, mode: Reduction, arguments: &mut CallArguments) -> Option<Scalar> {
    let mut simplify = |s: &Scalar| deep(s, mode, arguments);
    let folded = match s {
        Scalar::Sum(a, b) => Scalar::binary(BinOp::Add, simplify(a)?, simplify(b)?),
        Scalar::Difference(a, b) => Scalar::binary(BinOp::Sub, simplify(a)?, simplify(b)?),
        Scalar::Product(a, b) => Scalar::binary(BinOp::Mul, simplify(a)?, simplify(b)?),
        Scalar::Quotient(a, b) => Scalar::binary(BinOp::Div, simplify(a)?, simplify(b)?),
        Scalar::Power(a, b) => {
            let (base, exponent) = (simplify(a)?, simplify(b)?);
            if mode == Reduction::Reading
                && exponent
                    .number()
                    .is_some_and(|q| q.is_integer() && q.abs() > q_int(i128::from(MAX_POWER)))
            {
                // Identical powers can cancel even when expanding them exceeds the degree limit.
                Scalar::call(Function::Opaque("@power".into()), vec![base, exponent])
            } else {
                Scalar::binary(BinOp::Pow, base, exponent)
            }
        }
        Scalar::Integral {
            variable,
            lo,
            hi,
            body,
        } => {
            let lo = simplify(lo)?;
            let hi = simplify(hi)?;
            let body = simplify(body)?;
            if let Some(poly) = polynomial_integral(variable, &lo, &hi, &body) {
                poly
            } else {
                Scalar::Integral {
                    variable: variable.clone(),
                    lo: Rc::new(lo),
                    hi: Rc::new(hi),
                    body: Rc::new(body),
                }
            }
        }
        Scalar::Call(f, args)
            if (matches!(f, Function::Choice) && args.len() == 3)
                || (mode == Reduction::Reading && matches!(f, Function::Index)) =>
        {
            let (selector, arms) = args.split_first()?;
            let selector = simplify(selector)?;
            if matches!(f, Function::Index)
                && let Some(index) = selector.exact()
            {
                let i = structured::index(&Interval::point(index), arms.len()).ok()?;
                simplify(&arms[i])?
            } else {
                let arms = arms.iter().map(simplify).collect::<Option<Vec<_>>>()?;
                let first = arms.first()?;
                if arms.iter().all(|arm| arm == first) {
                    first.clone()
                } else {
                    Scalar::call(f.clone(), std::iter::once(selector).chain(arms).collect())
                }
            }
        }
        Scalar::Call(Function::Index, args)
            if mode == Reduction::ProjectArrays
                && let [index, items @ ..] = args.as_slice()
                && let Some(index) = index.exact()
                && let Ok(i) = structured::index(&Interval::point(index), items.len())
                && items
                    .iter()
                    .enumerate()
                    .all(|(j, item)| i == j || defined_on(item, &[])) =>
        {
            simplify(&items[i])?
        }
        Scalar::Call(Function::Len, items)
            if mode == Reduction::Reading
                || (mode == Reduction::ProjectArrays
                    && items.iter().all(|item| defined_on(item, &[]))) =>
        {
            Scalar::int(items.len() as i128)
        }
        Scalar::Call(Function::CheckDomain, args) if mode == Reduction::Reading => {
            simplify(args.last()?)?
        }
        Scalar::Call(f @ Function::Opaque(name), args)
            if mode == Reduction::Reading
                && (name.starts_with("@sum:") || name.starts_with("@lookup:"))
                && let [selector, body] = args.as_slice() =>
        {
            linear_reduction(f, simplify(selector)?, simplify(body)?)
        }
        Scalar::Call(f, args) => {
            Scalar::call(f.clone(), args.iter().map(simplify).collect::<Option<_>>()?)
        }
        _ => s.clone(),
    };
    let ratio = Ratio::normalize_with(&folded, false, arguments)?;
    if mode == Reduction::Reading && !ratio.den.is_one() && ratio.num.0.len() == ratio.den.0.len() {
        let factor = ratio.num.0.first_key_value()?.1 / ratio.den.0.first_key_value()?.1;
        if ratio.num == ratio.den.scale(factor.clone()) {
            return Some(Scalar::Number(factor));
        }
    }
    Some(ratio.expression())
}

#[doc(hidden)]
pub fn simplify_pricing(s: &Scalar) -> Option<Ratio> {
    let simplify = |s| Some(simplify_pricing(s)?.expression());
    let (op, a, b) = match s {
        Scalar::Sum(a, b) => (BinOp::Add, a, b),
        Scalar::Difference(a, b) => (BinOp::Sub, a, b),
        Scalar::Product(a, b) => (BinOp::Mul, a, b),
        Scalar::Quotient(a, b) => (BinOp::Div, a, b),
        Scalar::Power(a, b) => {
            return Ratio::normalize(
                &Scalar::binary(BinOp::Pow, simplify(a)?, simplify(b)?),
                true,
            );
        }
        Scalar::Call(Function::Choice, args) if args.len() == 3 => {
            let guard = simplify(&args[0])?;
            let yes = simplify(&args[1])?;
            let no = simplify(&args[2])?;
            let value = if yes == no {
                yes
            } else {
                Scalar::call(Function::Choice, vec![guard, yes, no])
            };
            return Ratio::normalize(&value, true);
        }
        Scalar::Call(f, args) => {
            let args = args.iter().map(simplify).collect::<Option<_>>()?;
            return Ratio::normalize(&Scalar::call(f.clone(), args), true);
        }
        Scalar::Integral { .. } => return Ratio::of(&simplify_deep(s, false)?),
        _ => return Ratio::of(s),
    };
    let (a, b) = (simplify_pricing(a)?, simplify_pricing(b)?);
    if [&a.num, &a.den, &b.num, &b.den]
        .iter()
        .any(|p| p.0.keys().any(|m| m.values().any(|d| *d > MAX_POWER)))
    {
        // Re-expanding a child would hit the power limit in the general normalizer.
        return None;
    }
    let scalar = |r: &Ratio| r.den.is_one().then(|| r.num.scalar()).flatten();
    if let Some((a, b)) = scalar(&a).zip(scalar(&b)) {
        return Ratio::of(&Scalar::binary(op, Scalar::Number(a), Scalar::Number(b)));
    }
    match op {
        BinOp::Add | BinOp::Sub => a.sum(b, op == BinOp::Sub),
        _ => a.product(b, op == BinOp::Div),
    }
}

// This is an identity check on the domain of the function. Evaluation must
// still establish that the domain contains the supplied arguments.
pub(crate) fn independent_of_arguments<'p>(
    program: &'p ResolvedProgram,
    owner: Option<&'p ResolvedTheory>,
    def: &Def,
) -> bool {
    independent_of_inputs(
        program,
        owner,
        &def.body,
        def.params.iter().map(|p| p.name.text.as_str()),
    )
}

pub(crate) fn independent_of_inputs<'p, 'a>(
    program: &'p ResolvedProgram,
    owner: Option<&'p ResolvedTheory>,
    body: &Expr,
    inputs: impl IntoIterator<Item = &'a str>,
) -> bool {
    let mut scope = calculus_scope(owner, owner, std::iter::empty());
    for (i, name) in inputs.into_iter().enumerate() {
        scope
            .locals
            .insert(name.to_owned(), Scalar::Variable(format!("@argument:{i}")));
    }
    let Ok(value) = expand_expr(program, None, None, &scope, body, Expansion::Reading) else {
        return false;
    };
    let Some(simplified) = deep(&value, Reduction::Reading, &mut CallArguments::new()) else {
        return false;
    };
    let mut uses_argument = false;
    let mut other_atoms = false;
    simplified.visit(&mut |node| match node {
        Scalar::Variable(name) if name.starts_with("@argument:") => uses_argument = true,
        Scalar::Variable(_) | Scalar::Call(..) | Scalar::Integral { .. } => other_atoms = true,
        _ => {}
    });
    // Proportionality already settles rational functions of the arguments alone.
    if !uses_argument || !other_atoms {
        return !uses_argument;
    }
    // Compare independent tuples of formal arguments, leaving all other symbols shared.
    let other = rewrite(&simplified, &|node| match node {
        Scalar::Variable(name) if name.starts_with("@argument:") => {
            Some(Scalar::Variable(format!("@other:{name}")))
        }
        _ => None,
    });
    (matches!(simplified, Scalar::Quotient(..))
        && Ratio::difference(&simplified, &other).is_some_and(|r| r.num.is_zero()))
        || prove_pair(&simplified, CmpOp::Eq, &other, &[]).is_some()
}

/// Theory parameters that remain after exact rational/algebraic simplification of `expr`.
/// Returns `None` when the expression is outside the symbolic fragment so callers can fall back
/// conservatively to syntactic reads without false positives.
#[doc(hidden)]
pub fn effective_parameters<'p>(
    program: &'p ResolvedProgram,
    theory: &'p str,
    expr: &Expr,
    binders: impl Iterator<Item = String>,
    ranges: &BTreeMap<String, Interval>,
    bindings: &Symbols,
) -> Option<BTreeSet<String>> {
    let active = program.theories.get(theory)?;
    let term = calculus(
        program,
        None,
        None,
        CalculusTheories {
            lexical: Some(active),
            selected: Some(active),
            ..Default::default()
        },
        expr,
        CalculusLocals {
            names: binders.map(|n| (n.clone(), n)).collect(),
            ..Default::default()
        },
        global_ranges(Some(theory), Some(ranges)),
    )
    .ok()?;
    // Differentiate in the original coordinates before applying the audit slice.
    let term = if bindings.is_empty() {
        term
    } else {
        let bound = expression_expander(program, None, None, Expansion::Calculus)
            .substitute(&term, bindings)?;
        // A tie can decide a nested guard even when neither operand is a constant.
        let domain = std::cell::LazyCell::new(|| global_ranges(Some(theory), Some(ranges)));
        rewrite(&bound, &|node| match node {
            Scalar::Call(Function::Compare(_), args)
                if args.iter().all(Scalar::is_guard_polynomial) =>
            {
                node.truth_in(&domain)
                    .map(|result| Scalar::int(i128::from(result)))
            }
            _ => None,
        })
    };
    remaining_parameters(program, active, &term)
}

pub(crate) fn bridge_parameters<'p>(
    program: &'p ResolvedProgram,
    active: &'p ResolvedTheory,
    bridge: &'p ResolvedBridge,
    expr: &Expr,
    binders: impl Iterator<Item = String>,
    ranges: &BTreeMap<String, Interval>,
    normalize: impl FnOnce(&mut Scalar),
) -> Option<BTreeSet<String>> {
    let mut scope = calculus_scope(Some(active), Some(active), binders);
    scope.bridge = Some(bridge);
    scope.ranges = Rc::new(global_ranges(Some(&active.name), Some(ranges)));
    let mut term = expand_expr(program, None, None, &scope, expr, Expansion::Calculus).ok()?;
    normalize(&mut term);
    remaining_parameters(program, active, &term)
}

fn remaining_parameters(
    program: &ResolvedProgram,
    active: &ResolvedTheory,
    term: &Scalar,
) -> Option<BTreeSet<String>> {
    let simplified = simplify_deep(term, true)?;
    let mut used = BTreeSet::new();
    simplified.visit(&mut |node| {
        let parameter = match node {
            Scalar::Variable(name) => parameter_symbol(name),
            Scalar::Call(Function::Parameter(owner, member), _) => {
                Some((owner.as_str(), member.as_str()))
            }
            _ => None,
        };
        if let Some((owner, member)) = parameter
            && program
                .theories
                .get(owner)
                .is_some_and(|t| program.supplies_parameter(active, t, member))
        {
            used.insert(member.to_owned());
        }
    });
    Some(used)
}

fn is_structural_rational(q: &Q) -> bool {
    if q.is_zero() {
        return true;
    }
    let abs = q.abs();
    abs == q_one() || abs == q_int(2) || abs == q_rat(1, 2)
}

fn has_free_symbol(s: &Scalar) -> bool {
    match s {
        Scalar::Variable(_) | Scalar::Call(Function::Pi | Function::UnitPi, _) => true,
        // Parameterized library calls with constant-only arguments (e.g. `scale(scale(1))`)
        // are constant expressions and must be priced rather than treated as free symbols.
        Scalar::Call(Function::Parameter(..), args) => {
            args.is_empty() || args.iter().any(has_free_symbol)
        }
        Scalar::Call(_, args) => args.iter().any(has_free_symbol),
        Scalar::Sum(a, b)
        | Scalar::Difference(a, b)
        | Scalar::Product(a, b)
        | Scalar::Quotient(a, b)
        | Scalar::Power(a, b) => has_free_symbol(a) || has_free_symbol(b),
        Scalar::Integral { lo, hi, body, .. } => {
            has_free_symbol(lo) || has_free_symbol(hi) || has_free_symbol(body)
        }
        Scalar::Number(_) | Scalar::Unsupported => false,
    }
}

/// Keeps symbolic powers with integer exponent `|n| >= 3` unexpanded so `Ratio::of` does not
/// synthesize extra binomial coefficients (e.g. `(1 + z)^4` charges only `4`, not `4` and `6`).
fn shield_high_powers(s: &Scalar) -> Scalar {
    match s {
        Scalar::Power(a, b) => {
            let a = shield_high_powers(a);
            let b = shield_high_powers(b);
            if has_free_symbol(&a)
                && let Some((q, 0)) = b.exact_pi(&Symbols::new())
                && q.is_integer()
                && q.abs() >= q_int(3)
            {
                return Scalar::call(Function::Opaque("pow".into()), vec![a, b]);
            }
            Scalar::binary(BinOp::Pow, a, b)
        }
        Scalar::Sum(a, b) => {
            Scalar::binary(BinOp::Add, shield_high_powers(a), shield_high_powers(b))
        }
        Scalar::Difference(a, b) => {
            Scalar::binary(BinOp::Sub, shield_high_powers(a), shield_high_powers(b))
        }
        Scalar::Product(a, b) => {
            Scalar::binary(BinOp::Mul, shield_high_powers(a), shield_high_powers(b))
        }
        Scalar::Quotient(a, b) => {
            Scalar::binary(BinOp::Div, shield_high_powers(a), shield_high_powers(b))
        }
        Scalar::Call(f, args) => {
            Scalar::call(f.clone(), args.iter().map(shield_high_powers).collect())
        }
        Scalar::Integral {
            variable,
            lo,
            hi,
            body,
        } => Scalar::Integral {
            variable: variable.clone(),
            lo: Rc::new(shield_high_powers(lo)),
            hi: Rc::new(shield_high_powers(hi)),
            body: Rc::new(shield_high_powers(body)),
        },
        _ => s.clone(),
    }
}

/// Expands a candidate expression into rational/algebraic normal form (inlining candidate `let`s
/// and candidate `def`s while keeping library symbols opaque) and inserts every distinct
/// non-structural rational coefficient or constant subterm into `out`.
pub fn collect_non_structural_terms<'p>(
    program: &'p ResolvedProgram,
    theory: Option<&'p str>,
    expr: &Expr,
    binders: impl Iterator<Item = String>,
    ranges: Option<&BTreeMap<String, Interval>>,
    out: &mut BTreeSet<String>,
) -> bool {
    let theory = theory.and_then(|n| program.theories.get(n));
    let mut scope = calculus_scope(theory, theory, binders);
    scope.ranges = Rc::new(global_ranges(theory.map(|t| t.name.as_str()), ranges));
    let Ok(term) = expand_expr(program, None, None, &scope, expr, Expansion::Pricing) else {
        return false;
    };
    let shielded = shield_high_powers(&term);
    let mut scalar_only = true;
    shielded.visit_while(&mut |node| {
        scalar_only &= node.items().is_none();
        scalar_only
    });
    let fast = scalar_only
        .then(|| simplify_pricing(&shielded))
        .flatten()
        .map(|r| r.expression());
    let (term, normalized_calls) = match fast.or_else(|| simplify_deep(&shielded, false)) {
        Some(simplified) => (simplified, true),
        None => (shielded, false),
    };
    Walker {
        out,
        seen: BTreeMap::new(),
        normalized_calls,
    }
    .walk(&term, 128);
    normalized_calls
}

/// Prices the non-structural rational coefficients and constant subterms of an expression.
struct Walker<'a> {
    out: &'a mut BTreeSet<String>,
    /// The deepest remaining depth each subterm was explored at.
    seen: BTreeMap<Scalar, u32>,
    normalized_calls: bool,
}

impl Walker<'_> {
    fn walk(&mut self, s: &Scalar, depth: u32) {
        let Some(depth) = depth.checked_sub(1) else {
            return;
        };
        // Repeated subterms add nothing unless they now have more depth to explore.
        if self.seen.get(s).is_some_and(|explored| *explored >= depth) {
            return;
        }
        self.seen.insert(s.clone(), depth);
        if !has_free_symbol(s) {
            if let Some((q, pi_pow)) = s.exact_pi(&Symbols::new())
                && (q.is_zero() || (pi_pow == 0 && is_structural_rational(&q)))
            {
                return;
            }
            self.out.insert(format!("{s:?}"));
            return;
        }
        let Some(ratio) = Ratio::normalize(s, self.normalized_calls) else {
            self.visit_children(s, depth);
            return;
        };
        for (monomial, coeff) in ratio.num.0.iter().chain(ratio.den.0.iter()) {
            if !is_structural_rational(coeff) {
                self.out
                    .insert(format!("coeff:{}", q_canonical(&coeff.abs())));
            }
            for atom in monomial.keys() {
                if has_free_symbol(atom) {
                    self.visit_children(atom, depth);
                } else {
                    self.walk(atom, depth);
                }
            }
        }
    }

    fn visit_children(&mut self, s: &Scalar, depth: u32) {
        match s {
            Scalar::Sum(a, b)
            | Scalar::Difference(a, b)
            | Scalar::Product(a, b)
            | Scalar::Quotient(a, b)
            | Scalar::Power(a, b) => {
                self.walk(a, depth);
                self.walk(b, depth);
            }
            Scalar::Call(_, args) => {
                for arg in args {
                    self.walk(arg, depth);
                }
            }
            Scalar::Integral { lo, hi, body, .. } => {
                self.walk(lo, depth);
                self.walk(hi, depth);
                self.walk(body, depth);
            }
            Scalar::Number(_) | Scalar::Variable(_) | Scalar::Unsupported => {}
        }
    }
}

fn bin(op: BinOp, a: Scalar, b: Scalar) -> Scalar {
    Scalar::binary(op, a, b)
}
fn mul(a: Scalar, b: Scalar) -> Scalar {
    bin(BinOp::Mul, a, b)
}
fn sub(a: Scalar, b: Scalar) -> Scalar {
    bin(BinOp::Sub, a, b)
}
fn sum(a: Scalar, b: Scalar) -> Scalar {
    bin(BinOp::Add, a, b)
}
fn compare(op: CmpOp, a: Scalar, b: Scalar) -> Scalar {
    Scalar::call(Function::Compare(op), vec![a, b])
}

fn stable(guard: &Scalar) -> Option<Scalar> {
    match guard {
        Scalar::Number(_) => Some(Scalar::int(1)),
        Scalar::Call(Function::Compare(_), xs) => match xs.as_slice() {
            [a, b] => Some(compare(CmpOp::Ne, a.clone(), b.clone())),
            _ => None,
        },
        Scalar::Call(Function::And | Function::Or, xs) => Some(Scalar::call(
            Function::And,
            xs.iter().map(stable).collect::<Option<_>>()?,
        )),
        Scalar::Call(Function::Not, xs) => stable(xs.first()?),
        _ => None,
    }
}

pub(crate) fn polynomial_integral(
    variable: &str,
    lo: &Scalar,
    hi: &Scalar,
    body: &Scalar,
) -> Option<Scalar> {
    // Normalizing a polynomial cannot justify removing holes in the original integrand.
    if !defined_on(body, &[]) {
        return None;
    }
    let poly = Ratio::of(body)?.into_poly()?;
    let z = Scalar::Variable(variable.to_owned());
    let mut terms = Vec::new();
    for (mut m, c) in poly.0 {
        let n = m.remove(&z).unwrap_or(0) + 1;
        // All remaining factors must be independent of the integration coordinate.
        for term in m.keys() {
            let mut depends = false;
            term.visit(&mut |v| depends |= v == &z);
            if depends {
                return None;
            }
        }
        let k = Scalar::int(i128::from(n));
        let span = sub(
            bin(BinOp::Pow, hi.clone(), k.clone()),
            bin(BinOp::Pow, lo.clone(), k),
        );
        terms.push(mul(
            Poly::term(m, c / q_int(i128::from(n))).expression(),
            span,
        ));
    }
    let bounds_domain = mul(Scalar::int(0), sum(lo.clone(), hi.clone()));
    terms.push(bounds_domain);
    Scalar::balanced(BinOp::Add, terms)
}

// The guard's value is discarded. Only its domain must persist as the coordinate varies.
fn guard_has_open_domain(check: &Scalar, coordinate: &str) -> bool {
    match check {
        Scalar::Sum(a, b) | Scalar::Difference(a, b) | Scalar::Product(a, b) => {
            guard_has_open_domain(a, coordinate) && guard_has_open_domain(b, coordinate)
        }
        Scalar::Call(Function::CheckDomain, args) => args
            .iter()
            .all(|arg| guard_has_open_domain(arg, coordinate)),
        _ => {
            let mut varies = false;
            check.visit_while(&mut |node| {
                varies |= matches!(node, Scalar::Variable(name) if name == coordinate);
                !varies
            });
            !varies || defined_on(check, &[])
        }
    }
}

/// A derivative under construction with a bound on its depth, carried bottom-up so that
/// differentiation never re-walks the subtrees it has already built.
#[derive(Clone)]
struct Sized {
    value: Scalar,
    depth: u32,
}

#[derive(Default)]
struct SlopeMemo {
    slopes: BTreeMap<Scalar, Sized>,
    depths: BTreeMap<Scalar, u32>,
}

const MAX_DERIVATIVE_INPUT_DEPTH: u32 = 96;
const MAX_SLOPE_DEPTH: u32 = 128;

impl Sized {
    fn leaf(value: Scalar) -> Self {
        Self { value, depth: 1 }
    }
}

impl Expand<'_> {
    pub(super) fn derivative(&self, value: &Scalar, coordinate: &str) -> Option<Scalar> {
        self.check_size_limit(
            value,
            MAX_DERIVATIVE_INPUT_DEPTH,
            LoweringLimit::DerivativeDepth(MAX_DERIVATIVE_INPUT_DEPTH),
        )?;
        let mut memo = SlopeMemo::default();
        let slope = self.slope(value, coordinate, &mut memo)?;
        // Multiplication by zero preserves the domain of the original expression.
        let zero = self.node(
            BinOp::Mul,
            Sized::leaf(Scalar::int(0)),
            self.copy(value, &mut memo)?,
        )?;
        let result = self.node(BinOp::Add, zero, slope)?.value;
        // One walk bounds the work of every later traversal of the shared result.
        self.check_size_limit(
            &result,
            MAX_SLOPE_DEPTH,
            LoweringLimit::DerivativeDepth(MAX_SLOPE_DEPTH),
        )?;
        Some(result)
    }

    fn slope(&self, e: &Scalar, x: &str, memo: &mut SlopeMemo) -> Option<Sized> {
        self.spend_nodes(1)?;
        if let Some(d) = memo.slopes.get(e) {
            return Some(d.clone());
        }
        let out = match e {
            Scalar::Sum(a, b) => {
                let (da, db) = (self.slope(a, x, memo)?, self.slope(b, x, memo)?);
                self.node(BinOp::Add, da, db)?
            }
            Scalar::Difference(a, b) => {
                let (da, db) = (self.slope(a, x, memo)?, self.slope(b, x, memo)?);
                self.node(BinOp::Sub, da, db)?
            }
            Scalar::Product(a, b) => self.slope_product(a, b, false, x, memo)?,
            Scalar::Quotient(a, b) => self.slope_product(a, b, true, x, memo)?,
            _ => self.slope_term(e, x, memo)?,
        };
        memo.slopes.insert(e.clone(), out.clone());
        Some(out)
    }

    #[cfg_attr(debug_assertions, inline(never))]
    fn slope_product(
        &self,
        a: &Scalar,
        b: &Scalar,
        divide: bool,
        x: &str,
        memo: &mut SlopeMemo,
    ) -> Option<Sized> {
        let (da, db) = (self.slope(a, x, memo)?, self.slope(b, x, memo)?);
        let left = self.node(BinOp::Mul, da, self.copy(b, memo)?)?;
        let right = self.node(BinOp::Mul, self.copy(a, memo)?, db)?;
        if !divide {
            return self.node(BinOp::Add, left, right);
        }
        let numerator = self.node(BinOp::Sub, left, right)?;
        let denominator =
            self.node(BinOp::Pow, self.copy(b, memo)?, Sized::leaf(Scalar::int(2)))?;
        self.node(BinOp::Div, numerator, denominator)
    }

    #[cfg_attr(debug_assertions, inline(never))]
    fn slope_term(&self, e: &Scalar, x: &str, memo: &mut SlopeMemo) -> Option<Sized> {
        let int = |k| Sized::leaf(Scalar::int(k));
        Some(match e {
            Scalar::Number(_) | Scalar::Call(Function::Pi | Function::UnitPi, _) => int(0),
            Scalar::Variable(n) => int(i128::from(n == x)),
            Scalar::Power(a, b) => {
                if let Some(k) = b.exact() {
                    if k.is_zero() {
                        int(0)
                    } else if k.is_one() {
                        self.slope(a, x, memo)?
                    } else {
                        let da = self.slope(a, x, memo)?;
                        let lowered = Sized::leaf(Scalar::Number(k.clone() - q_one()));
                        let power = self.node(BinOp::Pow, self.copy(a, memo)?, lowered)?;
                        let scaled =
                            self.node(BinOp::Mul, Sized::leaf(Scalar::Number(k)), power)?;
                        self.node(BinOp::Mul, scaled, da)?
                    }
                } else {
                    let (da, db) = (self.slope(a, x, memo)?, self.slope(b, x, memo)?);
                    let log = self.apply(Function::Ln, vec![self.copy(a, memo)?])?;
                    let left = self.node(BinOp::Mul, db, log)?;
                    let scaled = self.node(BinOp::Mul, self.copy(b, memo)?, da)?;
                    let right = self.node(BinOp::Div, scaled, self.copy(a, memo)?)?;
                    let rate = self.node(BinOp::Add, left, right)?;
                    self.node(BinOp::Mul, self.copy(e, memo)?, rate)?
                }
            }
            Scalar::Call(Function::Let(name), args) => {
                let [value, body] = args.as_slice() else {
                    return None;
                };
                let unfolded =
                    self.substitute(body, &Symbols::from([(name.clone(), value.clone())]))?;
                self.slope(&unfolded, x, memo)?
            }
            Scalar::Call(Function::Choice, args) => {
                let [g, a, b] = args.as_slice() else {
                    return None;
                };
                let (da, db) = (self.slope(a, x, memo)?, self.slope(b, x, memo)?);
                let branch = self.apply(Function::Choice, vec![self.copy(g, memo)?, da, db])?;
                let stable = self.copy(&stable(g)?, memo)?;
                self.apply(
                    Function::Choice,
                    vec![stable, branch, Sized::leaf(Scalar::Unsupported)],
                )?
            }
            Scalar::Call(Function::Index, args) => {
                let (index, items) = args.split_first()?;
                let i = structured::index(&Interval::point(index.exact()?), items.len()).ok()?;
                self.slope(&items[i], x, memo)?
            }
            Scalar::Call(Function::Len, _) => int(0),
            Scalar::Call(Function::CheckDomain, args) => {
                let (body, checks) = args.split_last()?;
                if !checks.iter().all(|check| guard_has_open_domain(check, x)) {
                    return None;
                }
                let mut guarded = checks
                    .iter()
                    .map(|check| self.copy(check, memo))
                    .collect::<Option<Vec<_>>>()?;
                guarded.push(self.slope(body, x, memo)?);
                let depth = 1 + guarded.iter().map(|g| g.depth).max().unwrap_or(0);
                self.charge(depth)?;
                Sized {
                    value: Scalar::Call(
                        Function::CheckDomain,
                        guarded.into_iter().map(|g| g.value).collect(),
                    ),
                    depth,
                }
            }
            Scalar::Call(Function::TableError(_), _) => self.copy(e, memo)?,
            // Equal arguments are a kink: their derivative is left undefined.
            Scalar::Call(f @ (Function::Max | Function::Min), args) => {
                let [a, b] = args.as_slice() else {
                    return None;
                };
                let op = if *f == Function::Max {
                    CmpOp::Gt
                } else {
                    CmpOp::Lt
                };
                let first = compare(op, a.clone(), b.clone());
                let (da, db) = (self.slope(a, x, memo)?, self.slope(b, x, memo)?);
                let branch =
                    self.apply(Function::Choice, vec![self.copy(&first, memo)?, da, db])?;
                let stable = self.copy(&stable(&first)?, memo)?;
                self.apply(
                    Function::Choice,
                    vec![stable, branch, Sized::leaf(Scalar::Unsupported)],
                )?
            }
            // Static selections are lowered before differentiation. A varying selection
            // needs a proof of local constancy before its derivative is defined.
            Scalar::Call(
                Function::Lookup(_) | Function::RowIndex(_) | Function::IntegerFold(..),
                _,
            ) => {
                return None;
            }
            Scalar::Call(f, args) => {
                let [a] = args.as_slice() else { return None };
                let (a_copy, e_copy) = (self.copy(a, memo)?, self.copy(e, memo)?);
                let arg = || Some(a_copy.clone());
                let fun = |op| self.apply(Function::Elementary(op), vec![arg()?]);
                let square = |v: Sized| self.node(BinOp::Pow, v, int(2));
                let factor = match f {
                    Function::Elementary(op) => match op {
                        Elementary::Sin => fun(Elementary::Cos)?,
                        Elementary::Cos => self.node(BinOp::Mul, int(-1), fun(Elementary::Sin)?)?,
                        Elementary::Tan => {
                            self.node(BinOp::Div, int(1), square(fun(Elementary::Cos)?)?)?
                        }
                        Elementary::Sinh => fun(Elementary::Cosh)?,
                        Elementary::Cosh => fun(Elementary::Sinh)?,
                        Elementary::Tanh => {
                            self.node(BinOp::Div, int(1), square(fun(Elementary::Cosh)?)?)?
                        }
                        Elementary::Atan => {
                            let base = self.node(BinOp::Add, int(1), square(arg()?)?)?;
                            self.node(BinOp::Div, int(1), base)?
                        }
                        Elementary::Asin | Elementary::Acos => {
                            let gap = self.node(BinOp::Sub, int(1), square(arg()?)?)?;
                            let root = self.apply(Function::Sqrt, vec![gap])?;
                            let f = self.node(BinOp::Div, int(1), root)?;
                            if *op == Elementary::Acos {
                                self.node(BinOp::Mul, int(-1), f)?
                            } else {
                                f
                            }
                        }
                    },
                    Function::Exp => e_copy.clone(),
                    Function::Ln => self.node(BinOp::Div, int(1), arg()?)?,
                    Function::Log10 => {
                        let ln10 = self.apply(Function::Ln, vec![int(10)])?;
                        let scaled = self.node(BinOp::Mul, arg()?, ln10)?;
                        self.node(BinOp::Div, int(1), scaled)?
                    }
                    Function::Sqrt => {
                        let twice = self.node(BinOp::Mul, int(2), e_copy.clone())?;
                        self.node(BinOp::Div, int(1), twice)?
                    }
                    Function::Abs => self.node(BinOp::Div, arg()?, e_copy.clone())?,
                    _ => return None,
                };
                let da = self.slope(a, x, memo)?;
                self.node(BinOp::Mul, factor, da)?
            }
            Scalar::Integral {
                variable,
                lo,
                hi,
                body,
            } => {
                if let Some(integrated) = polynomial_integral(variable, lo, hi, body) {
                    self.check_size_limit(
                        &integrated,
                        MAX_DERIVATIVE_INPUT_DEPTH,
                        LoweringLimit::DerivativeDepth(MAX_DERIVATIVE_INPUT_DEPTH),
                    )?;
                    self.slope(&integrated, x, memo)?
                } else {
                    // Leibniz rule; a fixed limit adds no term. Quadrature of the differentiated
                    // integrand fails wherever it is undefined, including at an unstable guard.
                    let moving = |limit: &Scalar, memo: &mut SlopeMemo| -> Option<Sized> {
                        let rate = self.slope(limit, x, memo)?;
                        if rate.value.number().is_some_and(|q| q.is_zero()) {
                            return Some(int(0));
                        }
                        let symbols = Symbols::from([(variable.clone(), limit.clone())]);
                        let at = self.substitute(body, &symbols)?;
                        self.node(BinOp::Mul, self.copy(&at, memo)?, rate)
                    };
                    let upper = moving(hi, memo)?;
                    let lower = moving(lo, memo)?;
                    let (lo_size, hi_size) = (self.copy(lo, memo)?, self.copy(hi, memo)?);
                    let inner_body = self.slope(body, x, memo)?;
                    let depth = 1 + lo_size.depth.max(hi_size.depth).max(inner_body.depth);
                    self.charge(depth)?;
                    let inner = Sized {
                        value: Scalar::Integral {
                            variable: variable.clone(),
                            lo: lo.clone(),
                            hi: hi.clone(),
                            body: Rc::new(inner_body.value),
                        },
                        depth,
                    };
                    let added = self.node(BinOp::Add, inner, upper)?;
                    self.node(BinOp::Sub, added, lower)?
                }
            }
            Scalar::Sum(..)
            | Scalar::Difference(..)
            | Scalar::Product(..)
            | Scalar::Quotient(..)
            | Scalar::Unsupported => return None,
        })
    }

    /// An input subtree, shared rather than copied, with its depth measured once per distinct node.
    fn copy(&self, value: &Scalar, memo: &mut SlopeMemo) -> Option<Sized> {
        Some(Sized {
            value: value.clone(),
            depth: self.depth(value, &mut memo.depths)?,
        })
    }

    fn depth(&self, value: &Scalar, depths: &mut BTreeMap<Scalar, u32>) -> Option<u32> {
        if let Some(depth) = depths.get(value) {
            return Some(*depth);
        }
        self.spend_nodes(1)?;
        let mut deepest = 0;
        let mut child = |c: &Scalar| -> Option<()> {
            deepest = deepest.max(self.depth(c, depths)?);
            Some(())
        };
        match value {
            Scalar::Sum(a, b)
            | Scalar::Difference(a, b)
            | Scalar::Product(a, b)
            | Scalar::Quotient(a, b)
            | Scalar::Power(a, b) => {
                child(a)?;
                child(b)?;
            }
            Scalar::Integral { lo, hi, body, .. } => {
                child(lo)?;
                child(hi)?;
                child(body)?;
            }
            Scalar::Call(_, args) => {
                for arg in args {
                    child(arg)?;
                }
            }
            _ => {}
        }
        let depth = 1 + deepest;
        if depth > MAX_SLOPE_DEPTH {
            return self.exhaust(LoweringLimit::DerivativeDepth(MAX_SLOPE_DEPTH));
        }
        depths.insert(value.clone(), depth);
        Some(depth)
    }

    fn charge(&self, depth: u32) -> Option<()> {
        if depth > MAX_SLOPE_DEPTH {
            return self.exhaust(LoweringLimit::DerivativeDepth(MAX_SLOPE_DEPTH));
        }
        self.spend_nodes(1)
    }

    // `Scalar::binary` may fold constants to a leaf or rewrite a half-integer power through `sqrt`.
    fn node(&self, op: BinOp, a: Sized, b: Sized) -> Option<Sized> {
        let extra = 1 + u32::from(op == BinOp::Pow);
        let bound = extra + a.depth.max(b.depth);
        let value = Scalar::binary(op, a.value, b.value);
        let depth = if matches!(value, Scalar::Number(_)) {
            1
        } else {
            bound
        };
        self.charge(depth)?;
        Some(Sized { value, depth })
    }

    fn apply(&self, f: Function, args: Vec<Sized>) -> Option<Sized> {
        let depth = 1 + args.iter().map(|a| a.depth).max().unwrap_or(0);
        self.charge(depth)?;
        Some(Sized {
            value: Scalar::call(f, args.into_iter().map(|a| a.value).collect()),
            depth,
        })
    }
}
