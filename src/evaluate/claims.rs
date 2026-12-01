use crate::domain::{
    AssumptionKind, AssumptionLedger, ConflictKind, Disposition, EvidenceMethod, ExecutionState,
    Finding, Outcome, PremiseAdmissibility, RefusalReason, UnassessedReason, UnresolvedReason,
};
use crate::evaluate::ledger::collect_claim_ledger;
use crate::evaluate::num::{
    Elementary, Interval, Jet6, Q, QuadTolerance, UnitScale, pc_pi_metres, pc_si_interval,
    q_canonical, q_from_decimal, q_int, q_mod, q_one, q_pow_i32, q_rat, q_zero, quadrature,
    unit_scale,
};
use crate::syntax::ast::{
    Arg, BinOp, CmpOp, Domain, Expr, ExprKind, Goal, Judge, Param, Path, Prop, Type, UnOp, Verb,
};
use crate::syntax::ir::{ElaboratedProgram, ResolvedBridge, ResolvedClaim, ResolvedProgram};
use crate::syntax::{parser::parse_expr, span::SourceFile};
use num_traits::{One, Signed, ToPrimitive, Zero};
use std::cell::Cell;
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

const EXACT: ConflictKind = ConflictKind::ExactWitness;
const ENCLOSURE: ConflictKind = ConflictKind::CertifiedEnclosure;
const ANALYTIC: EvidenceMethod = EvidenceMethod::ReviewedAnalytic;
const MAX_LOWERING_NODES: usize = 750_000;
const MAX_DEF_EXPANSIONS: usize = 4_096;
const MAX_POLY_TERMS: usize = 2_048;
const MAX_POWER: u32 = 64;
const MAX_RATIONAL_BITS: u64 = 65_536;
type Measures = BTreeMap<String, String>;
type Symbols = BTreeMap<String, Scalar>;

pub fn evaluate_claim(program: &ElaboratedProgram, claim: &ResolvedClaim) -> Finding {
    let assumptions = collect_claim_ledger(&program.resolved, claim);
    let mut measures = BTreeMap::new();
    let checker = Checker {
        program: &program.resolved,
        claim,
        assumptions: &assumptions,
    };
    let disposition = checker.run(&mut measures);
    let (execution, premise_admissibility) = match &disposition {
        Disposition::Evaluated {
            outcome: Outcome::ConditionalResult { detail, .. },
        } => (
            ExecutionState::Completed,
            PremiseAdmissibility::Witnessed {
                witness: detail.clone(),
            },
        ),
        Disposition::Evaluated {
            outcome: Outcome::Conflict { witness, .. },
        } => (
            ExecutionState::Completed,
            PremiseAdmissibility::Witnessed {
                witness: witness.clone(),
            },
        ),
        Disposition::Evaluated { .. } => {
            (ExecutionState::Completed, PremiseAdmissibility::Unchecked)
        }
        _ => (ExecutionState::NotRun, PremiseAdmissibility::Unchecked),
    };
    Finding {
        obligation_id: claim.name.clone(),
        execution,
        premise_admissibility,
        disposition,
        assumptions,
        active_biases: Vec::new(),
        checker_id: Some(claim.method.name.text.clone()),
        bridge_id: None,
        measures,
    }
}

fn evaluated(outcome: Outcome) -> Disposition {
    Disposition::Evaluated { outcome }
}

fn conditional(detail: &str) -> Disposition {
    evaluated(Outcome::ConditionalResult {
        method: ANALYTIC,
        detail: detail.into(),
    })
}

fn conflict(kind: ConflictKind, witness: String) -> Disposition {
    evaluated(Outcome::Conflict {
        kind,
        method: ANALYTIC,
        witness,
    })
}

fn unresolved(reason: UnresolvedReason, detail: &str) -> Disposition {
    evaluated(Outcome::Unresolved {
        reason,
        detail: detail.into(),
    })
}

fn blocked(reason: RefusalReason, detail: &str) -> Disposition {
    Disposition::Blocked {
        reason,
        blocked_by: None,
        detail: detail.into(),
    }
}

fn measure(measures: &mut Measures, name: &str, value: &Q) {
    measures.insert(name.into(), q_canonical(value));
}

fn enclosure(measures: &mut Measures, name: &str, value: &Interval) {
    let rounded = value.round_for_measure();
    measure(measures, &format!("{name}.lo"), &rounded.lo);
    measure(measures, &format!("{name}.hi"), &rounded.hi);
}

#[derive(Clone, Default)]
struct Scope<'a> {
    locals: Symbols,
    rows: BTreeMap<String, BTreeMap<String, Q>>,
    theories: BTreeMap<String, Theory<'a>>,
    theory: Option<Theory<'a>>,
    bridge: Option<&'a ResolvedBridge>,
}

#[derive(Clone)]
struct Theory<'a> {
    name: &'a str,
    params: Rc<Symbols>,
}

struct Expand<'a> {
    share_lets: bool,
    program: &'a ResolvedProgram,
    bindings: Symbols,
    nodes: Cell<usize>,
    definitions: Cell<usize>,
}

enum Arguments<'a> {
    Reference,
    Call(&'a [Arg]),
}

impl<'a> Expand<'a> {
    fn spend(budget: &Cell<usize>) -> Option<()> {
        budget.set(budget.get().checked_sub(1)?);
        Some(())
    }

    fn clone_scalar(&self, value: &Scalar) -> Option<Scalar> {
        self.check_size(value, 192)?;
        Some(value.clone())
    }

    fn check_size(&self, value: &Scalar, depth: u32) -> Option<()> {
        let depth = depth.checked_sub(1)?;
        Self::spend(&self.nodes)?;
        match value {
            Scalar::Sum(a, b)
            | Scalar::Difference(a, b)
            | Scalar::Product(a, b)
            | Scalar::Quotient(a, b)
            | Scalar::Power(a, b) => {
                self.check_size(a, depth)?;
                self.check_size(b, depth)?;
            }
            Scalar::Integral { lo, hi, body, .. } => {
                self.check_size(lo, depth)?;
                self.check_size(hi, depth)?;
                self.check_size(body, depth)?;
            }
            Scalar::Call(_, args) => {
                for arg in args {
                    self.check_size(arg, depth)?;
                }
            }
            _ => {}
        }
        Some(())
    }

    fn expr(&self, expr: &Expr, scope: &Scope<'a>, depth: u32) -> Option<Scalar> {
        Self::spend(&self.nodes)?;
        let depth = depth.checked_sub(1)?;
        Some(match &expr.kind {
            ExprKind::Number(value) => Scalar::Number(q_from_decimal(value)?),
            ExprKind::Quantity { value, unit } => {
                Scalar::quantity(q_from_decimal(value)?, unit_scale(unit)?)
            }
            ExprKind::Name(path) => self.reference(path, Arguments::Reference, scope, depth)?,
            ExprKind::Call { callee, args } => {
                self.reference(callee, Arguments::Call(args), scope, depth)?
            }
            ExprKind::Unary {
                op: UnOp::Neg,
                operand,
            } => Scalar::binary(
                BinOp::Mul,
                Scalar::int(-1),
                self.expr(operand, scope, depth)?,
            ),
            ExprKind::Binary { op, lhs, rhs } => Scalar::binary(
                *op,
                self.expr(lhs, scope, depth)?,
                self.expr(rhs, scope, depth)?,
            ),
            ExprKind::Index { base, column } => {
                let ExprKind::Name(path) = &base.kind else {
                    return None;
                };
                Scalar::Number(scope.rows.get(&path.dotted())?.get(&column.value)?.clone())
            }
            ExprKind::Deriv { var, body } => {
                let coordinate = self.reference(var, Arguments::Reference, scope, depth)?;
                let Scalar::Variable(symbol) = coordinate else {
                    return None;
                };
                let value = self.expr(body, scope, depth)?;
                self.derivative(&value, &symbol)?
            }
            ExprKind::If { guard, yes, no } => Scalar::call(
                Function::Choice,
                vec![
                    self.predicate(guard, scope, depth)?,
                    self.expr(yes, scope, depth).unwrap_or(Scalar::Unsupported),
                    self.expr(no, scope, depth).unwrap_or(Scalar::Unsupported),
                ],
            ),
            ExprKind::Let { var, value, body } => {
                if !body.reads(&var.text) {
                    return self.expr(body, scope, depth);
                }
                let mut inner = scope.clone();
                let rhs = self
                    .expr(value, scope, depth)
                    .unwrap_or(Scalar::Unsupported);
                if self.share_lets
                    && !body.contains_derivative()
                    && !matches!(rhs, Scalar::Number(_) | Scalar::Variable(_))
                {
                    let symbol = format!("@let:{}:{}", var.span.start, self.nodes.get());
                    inner
                        .locals
                        .insert(var.text.clone(), Scalar::Variable(symbol.clone()));
                    Scalar::Call(
                        Function::Let(symbol),
                        vec![rhs, self.expr(body, &inner, depth)?],
                    )
                } else {
                    inner.locals.insert(var.text.clone(), rhs);
                    self.expr(body, &inner, depth)?
                }
            }
            ExprKind::Fold {
                op,
                var,
                over,
                body,
            } => {
                if op.dotted() == "integral" {
                    let ExprKind::Call { callee, args } = &over.kind else {
                        return None;
                    };
                    let [lo, hi] = args.as_slice() else {
                        return None;
                    };
                    if callee.dotted() != "range" {
                        return None;
                    }
                    let lo = self.expr(&lo.value, scope, depth)?;
                    let hi = self.expr(&hi.value, scope, depth)?;
                    let variable = format!("@{}:{}", var.span.file.0, var.span.start);
                    let mut inner = scope.clone();
                    inner
                        .locals
                        .insert(var.text.clone(), Scalar::Variable(variable.clone()));
                    Scalar::Integral {
                        variable,
                        lo: Box::new(lo),
                        hi: Box::new(hi),
                        body: Box::new(self.expr(body, &inner, depth)?),
                    }
                } else {
                    let ExprKind::Name(table) = &over.kind else {
                        return None;
                    };
                    let (bin_op, identity) = match op.dotted().as_str() {
                        "sum" => (BinOp::Add, 0),
                        "prod" => (BinOp::Mul, 1),
                        _ => return None,
                    };
                    let mut inner = scope.clone();
                    let mut values = Vec::new();
                    for row in self.rows(table, depth)? {
                        inner.rows.insert(var.text.clone(), row);
                        values.push(self.expr(body, &inner, depth)?);
                    }
                    Scalar::balanced(bin_op, values).unwrap_or_else(|| Scalar::int(identity))
                }
            }
            _ => return None,
        })
    }

    fn predicate(&self, expr: &Expr, scope: &Scope<'a>, depth: u32) -> Option<Scalar> {
        let depth = depth.checked_sub(1)?;
        Self::spend(&self.nodes)?;
        match &expr.kind {
            ExprKind::Chain { first, links } => {
                let mut lhs = self.expr(first, scope, depth)?;
                let mut terms = Vec::new();
                for (op, rhs) in links {
                    let right = self.expr(rhs, scope, depth)?;
                    terms.push(Scalar::call(
                        Function::Compare(*op),
                        vec![lhs, self.clone_scalar(&right)?],
                    ));
                    lhs = right;
                }
                terms
                    .into_iter()
                    .reduce(|a, b| Scalar::call(Function::And, vec![a, b]))
            }
            ExprKind::Unary {
                op: UnOp::Not,
                operand,
            } => Some(Scalar::call(
                Function::Not,
                vec![self.predicate(operand, scope, depth)?],
            )),
            ExprKind::Binary {
                op: op @ (BinOp::And | BinOp::Or),
                lhs,
                rhs,
            } => Some(Scalar::call(
                if *op == BinOp::And {
                    Function::And
                } else {
                    Function::Or
                },
                vec![
                    self.predicate(lhs, scope, depth)?,
                    self.predicate(rhs, scope, depth)?,
                ],
            )),
            _ => None,
        }
    }

    fn framed(&self, body: &Expr, scope: &Scope<'a>, depth: u32) -> Option<Scalar> {
        if !body.contains_derivative() {
            return self.expr(body, scope, depth);
        }
        let mut frame = scope.clone();
        let mut actuals = Symbols::new();
        let mut fresh = |name: &str, v: &Scalar| {
            let id = format!("@formal:{}:{}:{name}", self.nodes.get(), actuals.len());
            actuals.insert(id.clone(), v.clone());
            Scalar::Variable(id)
        };
        for (name, value) in &mut frame.locals {
            *value = fresh(name, value);
        }
        if let Some(t) = &mut frame.theory {
            let mut params = (*t.params).clone();
            for (name, value) in &mut params {
                *value = fresh(name, value);
            }
            t.params = Rc::new(params);
        }
        let value = self.expr(body, &frame, depth)?;
        self.substitute(&value, &actuals)
    }

    fn substitute(&self, value: &Scalar, actuals: &Symbols) -> Option<Scalar> {
        // Charge every replacement before allocating the expanded tree.
        let mut fits = Some(());
        value.visit(&mut |node| {
            if fits.is_some() {
                fits = Self::spend(&self.nodes);
                if let Scalar::Variable(n) = node
                    && let Some(v) = actuals.get(n)
                {
                    fits = self.check_size(v, 128);
                }
            }
        });
        fits?;
        Some(rewrite(value, &|node| {
            if let Scalar::Variable(n) = node {
                actuals.get(n).cloned()
            } else {
                None
            }
        }))
    }

    fn rows(&self, path: &Path, depth: u32) -> Option<Vec<BTreeMap<String, Q>>> {
        let table = self.program.tables.get(&path.dotted())?;
        let scope = Scope::default();
        table
            .rows
            .iter()
            .map(|row| {
                Self::spend(&self.nodes)?;
                if row.cells.len() != table.columns.len() {
                    return None;
                }
                table
                    .columns
                    .iter()
                    .zip(&row.cells)
                    .map(|(col, cell)| {
                        Some((col.text.clone(), self.expr(cell, &scope, depth)?.exact()?))
                    })
                    .collect()
            })
            .collect()
    }

    fn scalar(&self, expr: &Expr, scope: &Scope<'a>) -> Option<Scalar> {
        let value = self.framed(expr, scope, 128)?;
        self.check_size(&value, 192)?;
        Some(value)
    }

    fn bind(
        &self,
        params: &[&str],
        args: &[Arg],
        caller: &Scope<'a>,
        depth: u32,
    ) -> Option<Symbols> {
        let mut bindings = BTreeMap::new();
        let mut positional = params.iter();
        for arg in args {
            let name = match &arg.name {
                Some(name) if params.contains(&name.text.as_str()) => name.text.as_str(),
                Some(_) => return None,
                None => positional.find(|name| !bindings.contains_key(**name))?,
            };
            if bindings
                .insert(name.into(), self.expr(&arg.value, caller, depth)?)
                .is_some()
            {
                return None;
            }
        }
        Some(bindings)
    }

    fn theory(&self, name: &str, params: Symbols) -> Option<Theory<'a>> {
        let theory = self.program.theories.get(name)?;
        Some(Theory {
            name: &theory.name,
            params: Rc::new(params),
        })
    }

    fn subject(&self, expr: &Expr, scope: &Scope<'a>) -> Option<Theory<'a>> {
        let (name, args) = match &expr.kind {
            ExprKind::Name(path) => (path.dotted(), [].as_slice()),
            ExprKind::Call { callee, args } => (callee.dotted(), args.as_slice()),
            _ => return None,
        };
        let theory = self.program.theories.get(&name)?;
        let params = self.bind(&param_names(&theory.params), args, scope, 128)?;
        self.theory(&name, params)
    }

    fn reference(
        &self,
        path: &Path,
        arguments: Arguments<'_>,
        caller: &Scope<'a>,
        depth: u32,
    ) -> Option<Scalar> {
        // A role read in a bridge arm is the sibling arm that produces it.
        let role = path.role_ref();
        let (theory, bridge, name) = match path.segments.as_slice() {
            _ if role.is_some() => (caller.theory.clone(), caller.bridge, ""),
            [name] => (caller.theory.clone(), caller.bridge, name.text.as_str()),
            [prefix, name] => (
                Some(
                    caller
                        .theories
                        .get(&prefix.text)
                        .cloned()
                        .or_else(|| self.theory(&prefix.text, Symbols::new()))?,
                ),
                None,
                name.text.as_str(),
            ),
            _ => return None,
        };
        let args = match arguments {
            Arguments::Reference => &[][..],
            Arguments::Call(args) => args,
        };
        let unqualified = path.segments.len() == 1;
        if unqualified
            && matches!(arguments, Arguments::Reference)
            && let Some(value) = caller.locals.get(name)
        {
            return self.clone_scalar(value);
        }
        if let Some(role) = role {
            let arm = bridge?.arm(role)?;
            let bridge = bridge?;
            Self::spend(&self.definitions)?;
            let names: Vec<_> = arm
                .binders
                .iter()
                .map(|binder| binder.text.as_str())
                .collect();
            let locals = self.bind(&names, args, caller, depth)?;
            if locals.len() != names.len() {
                return None;
            }
            return self.framed(
                &arm.body,
                &Scope {
                    locals,
                    theory,
                    bridge: Some(bridge),
                    ..Scope::default()
                },
                depth,
            );
        }
        if let Some(theory) = theory {
            let decl = self.program.theories.get(theory.name)?;
            if let Some(param) = decl.params.iter().find(|param| param.name.text == name) {
                if matches!(arguments, Arguments::Call(_)) && type_is(&param.ty, "Function") {
                    let args = self.call_args(args, caller, depth)?;
                    return Some(Scalar::Call(
                        Function::Parameter(theory.name.into(), name.into()),
                        args,
                    ));
                }
                if !matches!(arguments, Arguments::Reference) {
                    return None;
                }
                return match theory.params.get(name).or_else(|| self.bindings.get(name)) {
                    Some(value) => self.clone_scalar(value),
                    None => Some(Scalar::Variable(format!("{}.{name}", theory.name))),
                };
            }
            if let Some(def) = decl.defs.get(name) {
                Self::spend(&self.definitions)?;
                let locals = self.bind(&param_names(&def.params), args, caller, depth)?;
                if locals.len() != def.params.len() {
                    return None;
                }
                return self.framed(
                    &def.body,
                    &Scope {
                        locals,
                        theory: Some(theory),
                        ..Scope::default()
                    },
                    depth,
                );
            }
        }
        if !unqualified {
            return None;
        }
        if let Some(def) = self.program.defs.get(name) {
            Self::spend(&self.definitions)?;
            let locals = self.bind(&param_names(&def.def.params), args, caller, depth)?;
            if locals.len() != def.def.params.len() {
                return None;
            }
            return self.framed(
                &def.def.body,
                &Scope {
                    locals,
                    ..Scope::default()
                },
                depth,
            );
        }
        if matches!(arguments, Arguments::Reference)
            && let Some(convention) = self.program.conventions.get(name)
        {
            Self::spend(&self.definitions)?;
            return self.expr(&convention.value, &Scope::default(), depth);
        }
        match arguments {
            Arguments::Reference => self
                .bindings
                .get(name)
                .cloned()
                .or_else(|| (name == "pi").then(|| Scalar::Call(Function::Pi, Vec::new()))),
            Arguments::Call(_) => Some(Scalar::builtin(name, self.call_args(args, caller, depth)?)),
        }
    }

    fn call_args(&self, args: &[Arg], caller: &Scope<'a>, depth: u32) -> Option<Vec<Scalar>> {
        args.iter()
            .map(|arg| self.expr(&arg.value, caller, depth))
            .collect()
    }
}

fn param_names(params: &[Param]) -> Vec<&str> {
    params
        .iter()
        .map(|param| param.name.text.as_str())
        .collect()
}

fn type_is(ty: &Type, expected: &str) -> bool {
    matches!(ty, Type::Named { name, .. } if name.text == expected)
}

// Expanded expressions keep lexical bindings and source spans out of algebraic comparisons.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Scalar {
    Number(Q),
    Variable(String),
    Sum(Box<Self>, Box<Self>),
    Difference(Box<Self>, Box<Self>),
    Product(Box<Self>, Box<Self>),
    Quotient(Box<Self>, Box<Self>),
    Power(Box<Self>, Box<Self>),
    Call(Function, Vec<Self>),
    Integral {
        variable: String,
        lo: Box<Self>,
        hi: Box<Self>,
        body: Box<Self>,
    },
    Unsupported,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Function {
    Let(String),
    Choice,
    Compare(CmpOp),
    And,
    Or,
    Not,
    Elementary(Elementary),
    Sqrt,
    Abs,
    Min,
    Max,
    Mod,
    Exp,
    Ln,
    Log10,
    Pi,
    Parsec,
    Opaque(String),
    Parameter(String, String),
}

#[path = "derivative.rs"]
mod derivative;
pub(in crate::evaluate) use derivative::{calculus, polynomial_integral};

fn integer(value: &Q) -> Option<i32> {
    value.is_integer().then(|| value.numer().to_i32()).flatten()
}

fn exact_sqrt(value: &Q) -> Option<Q> {
    if value.is_negative() {
        return None;
    }
    let root = Q::new(value.numer().sqrt(), value.denom().sqrt());
    (&root * &root == *value).then_some(root)
}

fn rational_bits(value: &Q) -> u64 {
    value.numer().bits().max(value.denom().bits())
}

fn power_fits(bits: u64, power: u64) -> bool {
    power <= u64::from(MAX_POWER) && bits.saturating_mul(power) <= MAX_RATIONAL_BITS
}

fn interval_bits(value: &Interval) -> u64 {
    rational_bits(&value.lo).max(rational_bits(&value.hi))
}

fn exact_power(base: &Q, power: &Q) -> Option<Q> {
    let n = power.numer().to_i32()?;
    if !power_fits(rational_bits(base), u64::from(n.unsigned_abs())) {
        return None;
    }
    match power.denom().to_u32()? {
        1 => q_pow_i32(base, n),
        2 => q_pow_i32(&exact_sqrt(base)?, n),
        _ => None,
    }
}

fn jet_exp(a: &Jet6) -> Option<Jet6> {
    let mut out = Jet6::constant(a.c[0].try_exp()?);
    for k in 1..out.c.len() {
        let sum = (1..=k).fold(Interval::from_int(0), |sum, j| {
            let term = a.c[j]
                .mul(&out.c[k - j])
                .mul(&Interval::from_int(j as i128));
            sum.add(&term)
        });
        out.c[k] = sum.mul(&Interval::point(q_rat(1, k as i128)));
    }
    Some(out)
}

impl Scalar {
    fn int(value: i128) -> Self {
        Self::Number(q_int(value))
    }

    /// `value * exact * pc^pc_pow` metres, the parsec an atom so its powers cancel exactly and only meet
    /// the metre through the certified IAU 2015 B2 enclosure `648000 / pi` au.
    fn quantity(value: Q, scale: UnitScale) -> Self {
        let number = Self::Number(value * scale.exact);
        let p = scale.pc_pow;
        if p == 0 {
            return number;
        }
        let pc = Self::Call(Function::Parsec, Vec::new());
        let pc = if p.unsigned_abs() == 1 {
            pc
        } else {
            Self::binary(BinOp::Pow, pc, Self::int(i128::from(p.unsigned_abs())))
        };
        Self::binary(if p > 0 { BinOp::Mul } else { BinOp::Div }, number, pc)
    }

    fn number(&self) -> Option<&Q> {
        if let Self::Number(value) = self {
            Some(value)
        } else {
            None
        }
    }

    fn balanced(op: BinOp, values: Vec<Self>) -> Option<Self> {
        fn combine(op: BinOp, values: &mut std::vec::IntoIter<Scalar>, len: usize) -> Scalar {
            if len == 1 {
                return values.next().expect("one term");
            }
            let left = combine(op, values, len / 2);
            let right = combine(op, values, len - len / 2);
            Scalar::binary(op, left, right)
        }
        let len = values.len();
        (len > 0).then(|| combine(op, &mut values.into_iter(), len))
    }

    fn binary(op: BinOp, lhs: Self, rhs: Self) -> Self {
        if let (Some(a), Some(b)) = (lhs.number(), rhs.number()) {
            let value = match op {
                BinOp::Add => Some(a + b),
                BinOp::Sub => Some(a - b),
                BinOp::Mul => Some(a * b),
                BinOp::Div if !b.is_zero() => Some(a / b),
                BinOp::Pow => exact_power(a, b),
                _ => None,
            };
            if let Some(value) = value {
                return if rational_bits(&value) <= MAX_RATIONAL_BITS {
                    Self::Number(value)
                } else {
                    Self::Unsupported
                };
            }
        }
        match op {
            BinOp::Add => Self::Sum(Box::new(lhs), Box::new(rhs)),
            BinOp::Sub => Self::Difference(Box::new(lhs), Box::new(rhs)),
            BinOp::Mul => Self::Product(Box::new(lhs), Box::new(rhs)),
            BinOp::Div => Self::Quotient(Box::new(lhs), Box::new(rhs)),
            BinOp::Pow => {
                if let Some(p) = rhs.number()
                    && p.denom() == &2.into()
                {
                    let sqrt = Self::builtin("sqrt", vec![lhs]);
                    return Self::binary(
                        BinOp::Pow,
                        sqrt,
                        Self::Number(Q::from_integer(p.numer().clone())),
                    );
                }
                Self::Power(Box::new(lhs), Box::new(rhs))
            }
            _ => Self::Unsupported,
        }
    }

    fn in_radians(self, rad: &Self) -> Self {
        let cancel = |x: &Self| {
            let (q, p) = x.exact_pc(&Symbols::new())?;
            if p != 1 {
                return None;
            }
            Some(Self::Number(
                q / super::num::unit_symbol_scale("rad")?.exact,
            ))
        };
        if let Some(x) = cancel(&self) {
            return x;
        }
        match self {
            Self::Product(a, b) if let Some(x) = cancel(&a) => Self::binary(BinOp::Mul, x, *b),
            Self::Product(a, b) if let Some(x) = cancel(&b) => Self::binary(BinOp::Mul, *a, x),
            x => Self::binary(BinOp::Div, x, rad.clone()),
        }
    }

    fn builtin(name: &str, args: Vec<Self>) -> Self {
        if let Some(op) = Elementary::named(name) {
            let Ok([x]) = <[Self; 1]>::try_from(args) else {
                return Self::Unsupported;
            };
            if let Some(value) = x.exact().and_then(|q| op.exact_value(&q)) {
                return Self::Number(value);
            }
            let rad = Self::quantity(
                q_one(),
                super::num::unit_symbol_scale("rad").expect("radian scale"),
            );
            if !op.circular() {
                let value = Self::call(Function::Elementary(op), vec![x]);
                return if op.inverse() {
                    Self::binary(BinOp::Mul, value, rad)
                } else {
                    value
                };
            }
            let radians = x.in_radians(&rad);
            let radians = radians.exact().map(Self::Number).unwrap_or(radians);
            return Self::call(Function::Elementary(op), vec![radians]);
        }
        let function = match name {
            "sqrt" => Function::Sqrt,
            "abs" => Function::Abs,
            "min" => Function::Min,
            "max" => Function::Max,
            "mod" => Function::Mod,
            "exp" => Function::Exp,
            "ln" => Function::Ln,
            "log10" => Function::Log10,
            name => Function::Opaque(name.into()),
        };
        Self::call(function, args)
    }

    fn call(function: Function, args: Vec<Self>) -> Self {
        if let (Function::Choice, [Self::Number(test), _, _]) = (&function, args.as_slice()) {
            let index = if test.is_zero() { 2 } else { 1 };
            return args.into_iter().nth(index).expect("choice arm");
        }
        if let Some(values) = args.iter().map(Self::number).collect::<Option<Vec<_>>>()
            && let Some(value) = exact_call(&function, &values)
        {
            return Self::Number(value);
        }
        Self::Call(function, args)
    }

    fn exact(&self) -> Option<Q> {
        self.exact_at(&Symbols::new())
    }

    fn exact_at(&self, points: &Symbols) -> Option<Q> {
        self.exact_pc(points)
            .and_then(|(value, pc)| (pc == 0).then_some(value))
    }

    /// The exact rational `q` and parsec power `p` of `q * pc^p`, when the parsec powers of every sum agree.
    fn exact_pc(&self, points: &Symbols) -> Option<(Q, i32)> {
        self.exact_with(&|name| Some((points.get(name)?.number()?.clone(), 0)))
    }

    fn exact_with(&self, vars: &dyn Fn(&str) -> Option<(Q, i32)>) -> Option<(Q, i32)> {
        let rational = |e: &Scalar| {
            let (q, p) = e.exact_with(vars)?;
            (p == 0 || q.is_zero()).then_some(q)
        };
        let same = |a: (Q, i32), b: (Q, i32), add: bool| -> Option<(Q, i32)> {
            let b = if add { b } else { (-b.0, b.1) };
            if a.0.is_zero() {
                Some(b)
            } else if b.0.is_zero() || a.1 == b.1 {
                Some((a.0 + b.0, a.1))
            } else {
                None
            }
        };
        let value = match self {
            Self::Number(q) => Some((q.clone(), 0)),
            Self::Variable(name) => vars(name),
            Self::Sum(a, b) => same(a.exact_with(vars)?, b.exact_with(vars)?, true),
            Self::Difference(a, b) => same(a.exact_with(vars)?, b.exact_with(vars)?, false),
            Self::Product(a, b) => {
                let ((a, p), (b, r)) = (a.exact_with(vars)?, b.exact_with(vars)?);
                Some((a * b, p.checked_add(r)?))
            }
            Self::Quotient(a, b) => {
                let ((a, p), (b, r)) = (a.exact_with(vars)?, b.exact_with(vars)?);
                (!b.is_zero()).then_some(())?;
                Some((a / b, p.checked_sub(r)?))
            }
            Self::Power(a, b) => {
                let ((base, p), power) = (a.exact_with(vars)?, rational(b)?);
                let scaled = &power * q_int(i128::from(p));
                let pc = scaled.is_integer().then(|| scaled.numer().to_i32())??;
                Some((exact_power(&base, &power)?, pc))
            }
            Self::Call(Function::Let(name), args) => {
                let [value, body] = args.as_slice() else {
                    return None;
                };
                let cached = std::cell::OnceCell::new();
                body.exact_with(&|n| {
                    if n == name {
                        cached.get_or_init(|| value.exact_with(vars)).clone()
                    } else {
                        vars(n)
                    }
                })
            }
            Self::Call(Function::Choice, args) => {
                let [g, a, b] = args.as_slice() else {
                    return None;
                };
                if rational(g)?.is_zero() {
                    b.exact_with(vars)
                } else {
                    a.exact_with(vars)
                }
            }
            Self::Call(Function::Parsec, args) if args.is_empty() => Some((q_one(), 1)),
            Self::Call(f, args) => {
                let values: Vec<_> = args
                    .iter()
                    .map(|arg| arg.exact_with(vars))
                    .collect::<Option<_>>()?;
                let pc = values.first().map_or(0, |(_, p)| *p);
                let keeps = matches!(f, Function::Abs | Function::Min | Function::Max);
                if values.iter().any(|(_, p)| *p != pc) || (pc != 0 && !keeps) {
                    return None;
                }
                let values: Vec<&Q> = values.iter().map(|(q, _)| q).collect();
                Some((exact_call(f, &values)?, pc))
            }
            Self::Integral {
                variable,
                lo,
                hi,
                body,
            } => {
                let lo = rational(lo)?;
                let hi = rational(hi)?;
                Some((integrate_poly(body, variable, &lo, &hi)?, 0))
            }
            Self::Unsupported => None,
        }?;
        (rational_bits(&value.0) <= MAX_RATIONAL_BITS).then_some(value)
    }

    fn interval(&self, vars: &BTreeMap<String, Interval>) -> Option<Interval> {
        self.interval_with(&|n| vars.get(n).cloned())
    }

    fn interval_with(&self, vars: &dyn Fn(&str) -> Option<Interval>) -> Option<Interval> {
        let value = match self {
            Self::Number(q) => Some(Interval::point(q.clone())),
            Self::Variable(name) => vars(name),
            Self::Sum(a, b) => Some(a.interval_with(vars)?.add(&b.interval_with(vars)?)),
            Self::Difference(a, b) => Some(a.interval_with(vars)?.sub(&b.interval_with(vars)?)),
            Self::Product(a, b) => Some(a.interval_with(vars)?.mul(&b.interval_with(vars)?)),
            Self::Quotient(a, b) => a.interval_with(vars)?.div(&b.interval_with(vars)?),
            Self::Power(a, b) => {
                let (base, power) = (a.interval_with(vars)?, b.interval_with(vars)?);
                if power.is_point()
                    && let Some(d @ (1 | 2)) = power.lo.denom().to_i64()
                {
                    let n = power.lo.numer().to_i64()?;
                    power_fits(interval_bits(&base), n.unsigned_abs())
                        .then(|| base.pow_rat(n, d))?
                } else {
                    base.ln()?.mul(&power).try_exp()
                }
            }
            Self::Call(Function::Let(name), args) => {
                let [value, body] = args.as_slice() else {
                    return None;
                };
                let cached = std::cell::OnceCell::new();
                body.interval_with(&|n| {
                    if n == name {
                        cached.get_or_init(|| value.interval_with(vars)).clone()
                    } else {
                        vars(n)
                    }
                })
            }
            Self::Call(Function::Choice, args) => {
                let [g, a, b] = args.as_slice() else {
                    return None;
                };
                let t = g.interval_with(vars)?;
                if t.is_point() {
                    return if t.is_zero() { b } else { a }.interval_with(vars);
                }
                let arm = |e: &Self, yes| {
                    if let Self::Call(Function::Compare(op), xs) = g
                        && let [Self::Variable(n), rhs] = xs.as_slice()
                        && let Some(x) = vars(n)
                        && let Some(k) = rhs.exact()
                    {
                        let panel = x.restrict(*op, &k, yes);
                        return e.interval_with(&|key| {
                            if key == n {
                                Some(panel.clone())
                            } else {
                                vars(key)
                            }
                        });
                    }
                    e.interval_with(vars)
                };
                Some(arm(a, true)?.hull(&arm(b, false)?))
            }
            Self::Call(f, args) => {
                let values = args
                    .iter()
                    .map(|arg| arg.interval_with(vars))
                    .collect::<Option<Vec<_>>>()?;
                interval_call(f, &values)
            }
            Self::Integral {
                variable,
                lo,
                hi,
                body,
            } => {
                let lo = lo.exact()?;
                let hi = hi.exact()?;
                if let Some(value) = integrate_poly(body, variable, &lo, &hi) {
                    return Some(Interval::point(value));
                }
                quadrature(
                    &lo,
                    &hi,
                    8,
                    &QuadTolerance::standard(),
                    &|x| {
                        body.interval_with(&|n| {
                            if n == variable {
                                Some(x.clone())
                            } else {
                                vars(n)
                            }
                        })
                    },
                    &|jet| {
                        body.jet_with(&|n| {
                            if n == variable {
                                Some(jet.clone())
                            } else {
                                Some(Jet6::constant(vars(n)?))
                            }
                        })
                    },
                )
            }
            Self::Unsupported => None,
        }?;
        (interval_bits(&value) <= MAX_RATIONAL_BITS).then_some(value)
    }

    fn jet(&self, vars: &BTreeMap<String, Jet6>) -> Option<Jet6> {
        self.jet_with(&|n| vars.get(n).cloned())
    }
    fn jet_with(&self, vars: &dyn Fn(&str) -> Option<Jet6>) -> Option<Jet6> {
        match self {
            Self::Number(q) => Some(Jet6::constant(Interval::point(q.clone()))),
            Self::Variable(name) => vars(name),
            Self::Sum(a, b) => Some(a.jet_with(vars)?.add(&b.jet_with(vars)?)),
            Self::Difference(a, b) => Some(a.jet_with(vars)?.sub(&b.jet_with(vars)?)),
            Self::Product(a, b) => Some(a.jet_with(vars)?.mul(&b.jet_with(vars)?)),
            Self::Quotient(a, b) => a.jet_with(vars)?.div(&b.jet_with(vars)?),
            Self::Power(a, b) => {
                let p = b.exact()?;
                let base = a.jet_with(vars)?;
                match p.denom().to_i64()? {
                    d @ (1 | 2) => {
                        let n = p.numer().to_i64()?;
                        let bits = base.c.iter().map(interval_bits).max()?;
                        power_fits(bits, n.unsigned_abs()).then(|| base.pow_rat(n, d))?
                    }
                    _ => jet_exp(&base.ln()?.mul(&Jet6::constant(Interval::point(p)))),
                }
            }
            Self::Call(f, args) => match (f, args.as_slice()) {
                (Function::Let(name), [value, body]) => {
                    let cached = std::cell::OnceCell::new();
                    body.jet_with(&|n| {
                        if n == name {
                            cached.get_or_init(|| value.jet_with(vars)).clone()
                        } else {
                            vars(n)
                        }
                    })
                }
                (Function::Choice, [g, a, b]) => {
                    let t = g.jet_with(vars)?.c[0].clone();
                    if !t.is_point() {
                        return None;
                    }
                    if t.is_zero() { b } else { a }.jet_with(vars)
                }
                (Function::Compare(op), [a, b]) => {
                    let (a, b) = (a.jet_with(vars)?, b.jet_with(vars)?);
                    if a.c[0].hi >= b.c[0].lo && b.c[0].hi >= a.c[0].lo {
                        return None;
                    }
                    Some(Jet6::constant(Interval::from_int(i128::from(
                        a.c[0].compare(*op, &b.c[0])?,
                    ))))
                }
                (Function::And | Function::Or | Function::Not, _) => {
                    let values = args
                        .iter()
                        .map(|a| Some(a.jet_with(vars)?.c[0].clone()))
                        .collect::<Option<Vec<_>>>()?;
                    Some(Jet6::constant(interval_call(f, &values)?))
                }
                (Function::Elementary(op), [a]) => op.jet(&a.jet_with(vars)?),
                (Function::Abs, [a]) => a.jet_with(vars)?.abs(),
                (Function::Sqrt, [a]) => a.jet_with(vars)?.sqrt(),
                (Function::Exp, [a]) => jet_exp(&a.jet_with(vars)?),
                (Function::Ln, [a]) => a.jet_with(vars)?.ln(),
                (Function::Log10, [a]) => a
                    .jet_with(vars)?
                    .ln()?
                    .div(&Jet6::constant(Interval::from_int(10).ln()?)),
                (Function::Pi | Function::Parsec, []) => {
                    Some(Jet6::constant(interval_call(f, &[])?))
                }
                _ => None,
            },
            _ => None,
        }
    }

    fn children(&self) -> &[Self] {
        if let Self::Call(_, args) = self {
            args
        } else {
            &[]
        }
    }

    fn visit(&self, f: &mut impl FnMut(&Self)) {
        self.visit_while(&mut |v| {
            f(v);
            true
        });
    }

    fn visit_while(&self, f: &mut impl FnMut(&Self) -> bool) {
        if !f(self) {
            return;
        }
        match self {
            Self::Sum(a, b)
            | Self::Difference(a, b)
            | Self::Product(a, b)
            | Self::Quotient(a, b)
            | Self::Power(a, b) => {
                a.visit_while(f);
                b.visit_while(f);
            }
            Self::Integral { lo, hi, body, .. } => {
                lo.visit_while(f);
                hi.visit_while(f);
                body.visit_while(f);
            }
            _ => {
                for arg in self.children() {
                    arg.visit_while(f);
                }
            }
        }
    }

    fn contains_integral(&self) -> bool {
        let mut contains = false;
        self.visit(&mut |value| contains |= matches!(value, Self::Integral { .. }));
        contains
    }
}

fn exact_call(f: &Function, args: &[&Q]) -> Option<Q> {
    match (f, args) {
        (Function::Compare(op), [a, b]) => Some(q_int(i128::from(exact_comparison(a, *op, b)))),
        (Function::And, [a, b]) => Some((*a).min(*b).clone()),
        (Function::Or, [a, b]) => Some((*a).max(*b).clone()),
        (Function::Not, [a]) => Some(q_one() - *a),
        (Function::Sqrt, [a]) => exact_sqrt(a),
        (Function::Abs, [a]) => Some(a.abs()),
        (Function::Min, [a, b]) => Some((*a).min(*b).clone()),
        (Function::Max, [a, b]) => Some((*a).max(*b).clone()),
        (Function::Mod, [a, b]) => q_mod(a, b),
        (Function::Exp, [a]) if a.is_zero() => Some(q_one()),
        (Function::Ln | Function::Log10, [a]) if a.is_one() => Some(q_zero()),
        _ => None,
    }
}

fn interval_call(f: &Function, args: &[Interval]) -> Option<Interval> {
    if args.iter().all(Interval::is_point)
        && let Some(value) = exact_call(f, &args.iter().map(|a| &a.lo).collect::<Vec<_>>())
    {
        return Some(Interval::point(value));
    }
    match (f, args) {
        (Function::Compare(op), [a, b]) => Some(match a.compare(*op, b) {
            Some(t) => Interval::from_int(i128::from(t)),
            None => Interval::new(q_zero(), q_one()),
        }),
        (Function::And, [a, b]) => Some(a.min(b)),
        (Function::Or, [a, b]) => Some(a.max(b)),
        (Function::Not, [a]) => Some(Interval::from_int(1).sub(a)),
        (Function::Elementary(op), [a]) => op.interval(a),
        (Function::Sqrt, [a]) => a.sqrt(),
        (Function::Abs, [a]) => Some(a.abs()),
        (Function::Min, [a, b]) => Some(a.min(b)),
        (Function::Max, [a, b]) => Some(a.max(b)),
        (Function::Exp, [a]) => a.try_exp(),
        (Function::Ln, [a]) => a.ln(),
        (Function::Log10, [a]) => a.log10(),
        (Function::Pi, []) => Some(Interval::pi()),
        (Function::Parsec, []) => Some(pc_si_interval()),
        _ => None,
    }
}

type Monomial = BTreeMap<Scalar, u32>;

#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct Poly(BTreeMap<Monomial, Q>);

impl Poly {
    fn constant(coefficient: Q) -> Self {
        Self::term(Monomial::new(), coefficient)
    }

    fn atom(atom: Scalar) -> Self {
        Self::term(BTreeMap::from([(atom, 1)]), q_one())
    }

    fn term(monomial: Monomial, coefficient: Q) -> Self {
        let mut poly = Self::default();
        poly.insert(monomial, coefficient);
        poly
    }

    fn insert(&mut self, monomial: Monomial, coefficient: Q) -> u64 {
        use std::collections::btree_map::Entry;
        match self.0.entry(monomial) {
            Entry::Occupied(mut entry) => {
                *entry.get_mut() += coefficient;
                let bits = rational_bits(entry.get());
                if entry.get().is_zero() {
                    entry.remove();
                }
                bits
            }
            Entry::Vacant(entry) if !coefficient.is_zero() => {
                rational_bits(entry.insert(coefficient))
            }
            _ => 0,
        }
    }

    fn scalar(&self) -> Option<Q> {
        match self.0.len() {
            0 => Some(q_zero()),
            1 => self.0.get(&Monomial::new()).cloned(),
            _ => None,
        }
    }

    fn is_zero(&self) -> bool {
        self.0.is_empty()
    }

    fn is_one(&self) -> bool {
        self.0.len() == 1 && self.0.get(&Monomial::new()).is_some_and(One::is_one)
    }

    fn scale(&self, factor: Q) -> Self {
        if factor.is_zero() {
            return Self::default();
        }
        Self(
            self.0
                .iter()
                .map(|(m, c)| (m.clone(), c * &factor))
                .collect(),
        )
    }

    fn add(mut self, other: Self) -> Option<Self> {
        for (monomial, coefficient) in other.0 {
            let bits = self.insert(monomial, coefficient);
            if self.0.len() > MAX_POLY_TERMS || bits > MAX_RATIONAL_BITS {
                return None;
            }
        }
        Some(self)
    }

    fn mul(&self, other: &Self) -> Option<Self> {
        if self.0.len() * other.0.len() > MAX_POLY_TERMS * 16 {
            return None;
        }
        let mut product = Self::default();
        for (left, a) in &self.0 {
            for (right, b) in &other.0 {
                let mut monomial = left.clone();
                let mut radicals = Vec::new();
                for (atom, degree) in right {
                    let count = monomial.entry(atom.clone()).or_default();
                    *count = count.checked_add(*degree)?;
                    if *count >= 2
                        && let Scalar::Call(Function::Sqrt, args) = atom
                        && let [radicand] = args.as_slice()
                        && radicand.number().is_some_and(|q| !q.is_negative())
                        && let Some(poly) = Ratio::of(radicand)?.into_poly()
                    {
                        radicals.push(poly.pow(*count / 2)?);
                        *count %= 2;
                    }
                }
                monomial.retain(|_, degree| *degree != 0);
                let mut term = Self::term(monomial, a * b);
                for radical in radicals {
                    term = term.mul(&radical)?;
                }
                product = product.add(term)?;
            }
        }
        Some(product)
    }

    fn pow(&self, mut power: u32) -> Option<Self> {
        if power > MAX_POWER {
            return None;
        }
        let mut result = Self::constant(q_one());
        let mut base = self.clone();
        while power != 0 {
            if power & 1 == 1 {
                result = result.mul(&base)?;
            }
            power >>= 1;
            if power != 0 {
                base = base.mul(&base)?;
            }
        }
        Some(result)
    }

    fn common_factor(&self) -> Monomial {
        let Some((first, _)) = self.0.first_key_value() else {
            return Monomial::new();
        };
        let mut common = first.clone();
        for term in self.0.keys() {
            common.retain(|atom, count| {
                *count = (*count).min(term.get(atom).copied().unwrap_or(0));
                *count != 0
            });
        }
        common
    }

    fn divide_monomial(self, divisor: &Monomial) -> Self {
        if divisor.is_empty() {
            return self;
        }
        Self(
            self.0
                .into_iter()
                .map(|(mut monomial, c)| {
                    for (atom, count) in divisor {
                        *monomial.get_mut(atom).expect("common monomial") -= count;
                    }
                    monomial.retain(|_, count| *count != 0);
                    (monomial, c)
                })
                .collect(),
        )
    }

    fn expression(&self) -> Scalar {
        let terms = self
            .0
            .iter()
            .map(|(monomial, coefficient)| {
                let factors = monomial
                    .iter()
                    .map(|(atom, degree)| {
                        if *degree == 1 {
                            atom.clone()
                        } else {
                            Scalar::binary(
                                BinOp::Pow,
                                atom.clone(),
                                Scalar::int(i128::from(*degree)),
                            )
                        }
                    })
                    .collect();
                let term = Scalar::balanced(BinOp::Mul, factors);
                match term {
                    None => Scalar::Number(coefficient.clone()),
                    Some(term) if coefficient.is_one() => term,
                    Some(term) => {
                        Scalar::binary(BinOp::Mul, Scalar::Number(coefficient.clone()), term)
                    }
                }
            })
            .collect();
        Scalar::balanced(BinOp::Add, terms).unwrap_or_else(|| Scalar::int(0))
    }

    fn univariate(&self, variable: &str) -> Option<Polynomial> {
        let atom = Scalar::Variable(variable.into());
        let mut result = Vec::new();
        for (monomial, coefficient) in &self.0 {
            let power = match monomial.len() {
                0 => 0,
                1 => usize::try_from(*monomial.get(&atom)?).ok()?,
                _ => return None,
            };
            if power > MAX_POWER as usize {
                return None;
            }
            if power >= result.len() {
                result.resize(power + 1, q_zero());
            }
            result[power] = coefficient.clone();
        }
        Some(Polynomial(result))
    }
}

#[derive(Clone)]
struct Ratio {
    num: Poly,
    den: Poly,
}

impl Ratio {
    fn new(num: Poly, den: Poly) -> Option<Self> {
        let leading = den.0.first_key_value()?.1.recip();
        let mut common = num.common_factor();
        let den_factor = den.common_factor();
        common.retain(|atom, count| {
            *count = (*count).min(den_factor.get(atom).copied().unwrap_or(0));
            *count != 0
        });
        let num = num.divide_monomial(&common).scale(leading.clone());
        let den = den.divide_monomial(&common).scale(leading);
        if num.is_zero() || num == den {
            return Some(Self::polynomial(Poly::constant(if num.is_zero() {
                q_zero()
            } else {
                q_one()
            })));
        }
        Some(Self { num, den })
    }

    fn polynomial(num: Poly) -> Self {
        Self {
            num,
            den: Poly::constant(q_one()),
        }
    }

    fn into_poly(self) -> Option<Poly> {
        self.den.is_one().then_some(self.num)
    }

    fn expression(&self) -> Scalar {
        if self.den.is_one() {
            self.num.expression()
        } else {
            Scalar::binary(BinOp::Div, self.num.expression(), self.den.expression())
        }
    }

    fn of(value: &Scalar) -> Option<Self> {
        Some(match value {
            Scalar::Number(q) => Self::polynomial(Poly::constant(q.clone())),
            Scalar::Sum(a, b) | Scalar::Difference(a, b) => {
                let a = Self::of(a)?;
                let mut b = Self::of(b)?;
                if matches!(value, Scalar::Difference(..)) {
                    b.num = b.num.scale(q_int(-1));
                }
                if a.den == b.den {
                    return Self::new(a.num.add(b.num)?, a.den);
                }
                let num = a.num.mul(&b.den)?.add(b.num.mul(&a.den)?)?;
                return Self::new(num, a.den.mul(&b.den)?);
            }
            Scalar::Product(a, b) => {
                let (a, b) = (Self::of(a)?, Self::of(b)?);
                return Self::new(a.num.mul(&b.num)?, a.den.mul(&b.den)?);
            }
            Scalar::Quotient(a, b) => {
                let (a, b) = (Self::of(a)?, Self::of(b)?);
                return Self::new(a.num.mul(&b.den)?, a.den.mul(&b.num)?);
            }
            Scalar::Power(base, exp) => {
                let exp = Self::of(exp)?;
                if exp.den.is_one()
                    && let Some(q) = exp.num.scalar()
                    && q.is_integer()
                {
                    return Self::power(base, integer(&q)?);
                }
                Self::atom(Scalar::binary(
                    BinOp::Pow,
                    Self::of(base)?.expression(),
                    exp.expression(),
                ))
            }
            Scalar::Call(f, args) => {
                let args = args
                    .iter()
                    .map(|arg| Some(Self::of(arg)?.expression()))
                    .collect::<Option<_>>()?;
                Self::atom(Scalar::call(f.clone(), args))
            }
            Scalar::Unsupported => return None,
            value => Self::atom(value.clone()),
        })
    }

    fn power(base: &Scalar, n: i32) -> Option<Self> {
        if n.unsigned_abs() > MAX_POWER {
            return None;
        }
        if let Scalar::Call(Function::Sqrt, args) = base
            && let [radicand] = args.as_slice()
            && radicand
                .number()
                .is_some_and(|q| q.is_positive() || (q.is_zero() && n >= 0))
            && n % 2 == 0
        {
            return Self::power(radicand, n / 2);
        }
        if let Scalar::Product(a, b) | Scalar::Quotient(a, b) = base {
            let (a, b) = (Self::power(a, n)?, Self::power(b, n)?);
            return if matches!(base, Scalar::Product(..)) {
                Self::new(a.num.mul(&b.num)?, a.den.mul(&b.den)?)
            } else {
                Self::new(a.num.mul(&b.den)?, a.den.mul(&b.num)?)
            };
        }
        let base = Self::of(base)?;
        let (num, den) = if n < 0 {
            (base.den, base.num)
        } else {
            (base.num, base.den)
        };
        Self::new(num.pow(n.unsigned_abs())?, den.pow(n.unsigned_abs())?)
    }

    fn atom(value: Scalar) -> Self {
        Self::polynomial(match value {
            Scalar::Number(q) => Poly::constant(q),
            atom => Poly::atom(atom),
        })
    }

    fn difference(a: &Scalar, b: &Scalar) -> Option<Self> {
        let mut radicands = BTreeSet::new();
        let mut collect = |value: &Scalar| {
            if let Scalar::Call(Function::Sqrt, args) = value
                && let [Scalar::Number(d)] = args.as_slice()
                && d.is_positive()
            {
                radicands.insert(d.clone());
            }
        };
        a.visit(&mut collect);
        b.visit(&mut collect);
        let mut representatives = Vec::new();
        let mut replacements = BTreeMap::new();
        for d in radicands {
            if let Some((base, factor)) = representatives
                .iter()
                .find_map(|base| Some((base, exact_sqrt(&(&d / base))?)))
            {
                let root = |d| Scalar::call(Function::Sqrt, vec![Scalar::Number(d)]);
                replacements.insert(
                    root(d),
                    Scalar::binary(BinOp::Mul, Scalar::Number(factor), root(Q::clone(base))),
                );
            } else {
                representatives.push(d);
            }
        }
        // The parsec is `pc_pi_metres / pi` metres by definition, so it cancels against explicit pi forms.
        replacements.insert(
            Scalar::Call(Function::Parsec, Vec::new()),
            Scalar::binary(
                BinOp::Div,
                Scalar::Number(pc_pi_metres()),
                Scalar::Call(Function::Pi, Vec::new()),
            ),
        );
        let difference = Scalar::binary(BinOp::Sub, a.clone(), b.clone());
        Self::of(&rewrite(&difference, &|value| {
            replacements.get(value).cloned()
        }))
    }
}

fn integrate_poly(body: &Scalar, variable: &str, lo: &Q, hi: &Q) -> Option<Q> {
    let poly = Ratio::of(body)?.into_poly()?.univariate(variable)?;
    let range = Range {
        lo: Some(lo.min(hi).clone()),
        hi: Some(lo.max(hi).clone()),
        lo_closed: true,
        hi_closed: true,
    };
    let bound = BoundVariable {
        kind: QuantifierKind::Forall,
        name: variable.into(),
        symbol: variable.into(),
        range,
    };
    if !defined_on(body, &[bound]) {
        return None;
    }
    poly.0
        .iter()
        .enumerate()
        .try_fold(q_zero(), |sum, (power, coefficient)| {
            let exp = i32::try_from(power).ok()?.checked_add(1)?;
            Some(
                sum + coefficient * (q_pow_i32(hi, exp)? - q_pow_i32(lo, exp)?)
                    / q_int(i128::from(exp)),
            )
        })
}

#[derive(Clone)]
struct Range {
    lo: Option<Q>,
    hi: Option<Q>,
    lo_closed: bool,
    hi_closed: bool,
}

impl Range {
    fn from_domain(expand: &Expand<'_>, scope: &Scope<'_>, domain: &Domain) -> Option<Self> {
        let Domain::Interval {
            lo,
            hi,
            lo_closed,
            hi_closed,
        } = domain
        else {
            return None;
        };
        // Quantifier probes require exact endpoints in canonical units. In particular,
        // a nonzero radian endpoint cannot be replaced by a rational approximation.
        let lo = if matches!(&lo.kind, ExprKind::Unary { op: UnOp::Neg, operand } if is_inf(operand))
        {
            None
        } else {
            Some(expand.scalar(lo, scope)?.exact()?)
        };
        let hi = if is_inf(hi) {
            None
        } else {
            Some(expand.scalar(hi, scope)?.exact()?)
        };
        Some(Self {
            lo,
            hi,
            lo_closed: *lo_closed,
            hi_closed: *hi_closed,
        })
    }

    fn contains(&self, value: &Q) -> bool {
        self.lo
            .as_ref()
            .is_none_or(|lo| value > lo || (value == lo && self.lo_closed))
            && self
                .hi
                .as_ref()
                .is_none_or(|hi| value < hi || (value == hi && self.hi_closed))
    }

    fn is_empty(&self) -> bool {
        self.lo
            .as_ref()
            .zip(self.hi.as_ref())
            .is_some_and(|(lo, hi)| lo > hi || (lo == hi && !(self.lo_closed && self.hi_closed)))
    }

    fn probes(&self) -> Vec<Q> {
        let mut points = Vec::new();
        if let (Some(lo), Some(hi)) = (&self.lo, &self.hi) {
            for fraction in [
                q_one(),
                q_rat(1, 2),
                q_rat(1, 4),
                q_rat(1, 10),
                q_rat(1, 100),
                q_zero(),
            ] {
                points.push(lo + (hi - lo) * fraction);
            }
        } else if let Some(lo) = &self.lo {
            points.extend([0, 1, 2, 3, 10].into_iter().map(|i| lo + q_int(i)));
        } else if let Some(hi) = &self.hi {
            points.extend([0, 1, 2, 3, 10].into_iter().map(|i| hi - q_int(i)));
        } else {
            points.extend([0, 1, -1, 2, -2].into_iter().map(q_int));
        }
        points.retain(|q| self.contains(q));
        points.dedup();
        points
    }

    fn interval(&self) -> Option<Interval> {
        let (lo, hi) = (self.lo.as_ref()?, self.hi.as_ref()?);
        (lo <= hi).then(|| Interval::new(lo.clone(), hi.clone()))
    }
}

fn is_inf(expr: &Expr) -> bool {
    matches!(&expr.kind, ExprKind::Name(path) if path.dotted() == "inf")
}

#[derive(Clone)]
struct BoundVariable {
    kind: QuantifierKind,
    name: String,
    symbol: String,
    range: Range,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum QuantifierKind {
    Forall,
    Exists,
}

struct Comparison {
    first: Scalar,
    links: Vec<(CmpOp, Scalar)>,
    first_is_mod: bool,
}

impl Comparison {
    fn from_expr(expand: &Expand<'_>, scope: &Scope<'_>, expr: &Expr) -> Option<Self> {
        let ExprKind::Chain { first, links } = &expr.kind else {
            return None;
        };
        let first_is_mod =
            matches!(&first.kind, ExprKind::Call { callee, .. } if callee.dotted() == "mod");
        Some(Self {
            first: expand.scalar(first, scope)?,
            links: links
                .iter()
                .map(|(op, rhs)| Some((*op, expand.scalar(rhs, scope)?)))
                .collect::<Option<_>>()?,
            first_is_mod,
        })
    }

    fn pairs(&self) -> impl Iterator<Item = (&Scalar, CmpOp, &Scalar)> {
        let left = std::iter::once(&self.first).chain(self.links.iter().map(|(_, rhs)| rhs));
        left.zip(&self.links)
            .map(|(lhs, (op, rhs))| (lhs, *op, rhs))
    }

    /// Exact comparisons of rational multiples of one parsec power (positive, so order-preserving); the
    /// value is the first side's, when it is a plain SI rational.
    fn exact(&self, vars: &Symbols) -> Option<(Option<Q>, bool, String)> {
        let (mut lhs, pc) = self.first.exact_pc(vars)?;
        let first = (pc == 0).then(|| lhs.clone());
        let mut failure = String::new();
        for (op, rhs) in &self.links {
            let (rhs, r) = rhs.exact_pc(vars)?;
            if r != pc && !(lhs.is_zero() && rhs.is_zero()) {
                return None;
            }
            if !exact_comparison(&lhs, *op, &rhs) && failure.is_empty() {
                failure = format_comparison(&lhs, *op, &rhs);
                if pc != 0 {
                    failure = format!("{failure} (in pc^{pc})");
                }
            }
            lhs = rhs;
        }
        Some((first, failure.is_empty(), failure))
    }
}

fn exact_comparison(a: &Q, op: CmpOp, b: &Q) -> bool {
    match op {
        CmpOp::Eq => a == b,
        CmpOp::Ne => a != b,
        CmpOp::Lt => a < b,
        CmpOp::Le => a <= b,
        CmpOp::Gt => a > b,
        CmpOp::Ge => a >= b,
    }
}

fn format_comparison(a: &Q, op: CmpOp, b: &Q) -> String {
    let comparator = match op {
        CmpOp::Eq => "==",
        CmpOp::Ne => "!=",
        CmpOp::Lt => "<",
        CmpOp::Le => "<=",
        CmpOp::Gt => ">",
        CmpOp::Ge => ">=",
    };
    format!("{} {comparator} {}", q_canonical(a), q_canonical(b))
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Certificate {
    Holds,
    Fails,
    Unknown,
}

fn interval_comparison(a: &Interval, op: CmpOp, b: &Interval) -> Certificate {
    let disjoint = a.hi < b.lo || b.hi < a.lo;
    let equal = a.is_point() && b.is_point() && a.lo == b.lo;
    let (holds, fails) = match op {
        CmpOp::Eq => (equal, disjoint),
        CmpOp::Ne => (disjoint, equal),
        CmpOp::Lt => (a.hi < b.lo, a.lo >= b.hi),
        CmpOp::Le => (a.hi <= b.lo, a.lo > b.hi),
        CmpOp::Gt => (a.lo > b.hi, a.hi <= b.lo),
        CmpOp::Ge => (a.lo >= b.hi, a.hi < b.lo),
    };
    match (holds, fails) {
        (true, _) => Certificate::Holds,
        (_, true) => Certificate::Fails,
        _ => Certificate::Unknown,
    }
}

fn format_box(value: &Interval) -> String {
    format!("[{}, {}]", q_canonical(&value.lo), q_canonical(&value.hi))
}

fn point_intervals(points: &Symbols) -> BTreeMap<String, Interval> {
    points
        .iter()
        .filter_map(|(name, scalar)| {
            Some((name.clone(), Interval::point(scalar.number()?.clone())))
        })
        .collect()
}

fn coordinate_witness(vars: &BTreeMap<String, Interval>) -> String {
    vars.iter()
        .map(|(name, value)| format!("{name} = {}", format_box(value)))
        .collect::<Vec<_>>()
        .join(", ")
}

fn check_points(comparison: &Comparison, points: &Symbols) -> Option<(Certificate, String)> {
    let vars = point_intervals(points);
    let mut result = Certificate::Holds;
    let mut detail = String::new();
    for (a, op, b) in comparison.pairs() {
        let (Some(a_iv), Some(b_iv)) = (a.interval(&vars), b.interval(&vars)) else {
            result = Certificate::Unknown;
            continue;
        };
        let mut certificate = interval_comparison(&a_iv, op, &b_iv);
        if certificate == Certificate::Unknown
            && let Some(difference) = Ratio::difference(a, b)
            && let Some(value) = difference.expression().exact_at(points)
        {
            if !exact_comparison(&value, op, &q_zero()) {
                return Some((
                    Certificate::Fails,
                    format!(
                        "{} for the difference at {}",
                        format_comparison(&value, op, &q_zero()),
                        coordinate_witness(&vars)
                    ),
                ));
            }
            certificate = Certificate::Holds;
        }
        let (a, b) = (a_iv, b_iv);
        if certificate == Certificate::Fails {
            return Some((
                certificate,
                format!(
                    "{} {op:?} {} at {}",
                    format_box(&a),
                    format_box(&b),
                    coordinate_witness(&vars)
                ),
            ));
        }
        if certificate == Certificate::Unknown {
            result = certificate;
        }
        detail = format!("{} {op:?} {}", format_box(&a), format_box(&b));
    }
    Some((result, detail))
}

struct Problem {
    bounds: Vec<BoundVariable>,
    comparison: Comparison,
}

impl Problem {
    fn has_exists(&self) -> bool {
        self.bounds
            .iter()
            .any(|bound| bound.kind == QuantifierKind::Exists)
    }
}

struct Checker<'a> {
    program: &'a ResolvedProgram,
    claim: &'a ResolvedClaim,
    assumptions: &'a AssumptionLedger,
}

impl<'a> Checker<'a> {
    fn run(&self, measures: &mut Measures) -> Disposition {
        let method = self.claim.method.name.text.as_str();
        if !matches!(
            method,
            "exact_rational"
                | "exact_enumeration"
                | "exact_symbolic"
                | "exact_scaling"
                | "exact_witness"
                | "sos_certificate"
                | "finite_monotone_bound"
                | "interval_enclosure"
                | "exact_quadrature"
                | "certified_quadrature"
                | "asymptotic_ratio"
        ) {
            return Disposition::Unassessed {
                reason: UnassessedReason::NoApplicableChecker,
            };
        }
        let Some((expand, witnesses)) = self.bindings() else {
            return unresolved(
                UnresolvedReason::OptimizerInconclusive,
                "claim bindings are not exact scalars",
            );
        };
        let result = match method {
            "exact_scaling" => self.scaling(&expand),
            "asymptotic_ratio" => self.asymptotic(&expand, measures),
            _ => self.problems(&expand).and_then(|(verb, problems)| {
                if problems
                    .iter()
                    .any(|p| p.bounds.iter().any(|b| b.range.is_empty()))
                {
                    return Some(blocked(
                        RefusalReason::DomainViolation,
                        "quantifier interval is empty",
                    ));
                }
                if method != "exact_witness" && problems.iter().any(Problem::has_exists) {
                    return None;
                }
                match method {
                    "exact_rational" | "exact_enumeration" | "exact_quadrature" => {
                        rational_claim(method, &problems, measures)
                    }
                    "exact_symbolic" => symbolic_claim(verb, &problems, &witnesses),
                    "exact_witness" => witness_claim(verb, &problems, &witnesses, measures),
                    "sos_certificate" => sos_claim(&problems, measures),
                    "finite_monotone_bound" => finite_claim(verb, &problems, &witnesses, measures),
                    "interval_enclosure" | "certified_quadrature" => {
                        interval_claim(method == "certified_quadrature", &problems, measures)
                    }
                    _ => None,
                }
            }),
        };
        let accepts = self.check_accepts(&expand);
        if matches!(
            result,
            Some(Disposition::Evaluated {
                outcome: Outcome::ConditionalResult { .. }
            })
        ) && let Some(disposition) = accepts
        {
            return disposition;
        }
        result.unwrap_or_else(|| {
            let reason = match method {
                "interval_enclosure" | "certified_quadrature" | "finite_monotone_bound" => {
                    UnresolvedReason::BoundTooLoose
                }
                _ => UnresolvedReason::OptimizerInconclusive,
            };
            unresolved(
                reason,
                "claim could not be certified by the selected method",
            )
        })
    }

    fn check_accepts(&self, expand: &Expand<'a>) -> Option<Disposition> {
        let mut unknown = false;
        let mut failure = None;
        for judge in &self.claim.judges {
            let Judge::Accept(expr) = &judge.node else {
                continue;
            };
            let checked =
                Comparison::from_expr(expand, &Scope::default(), expr).and_then(|comparison| {
                    let points = Symbols::new();
                    if let Some((_, holds, detail)) = comparison.exact(&points) {
                        return Some((holds, EXACT, detail));
                    }
                    let (certificate, detail) = check_points(&comparison, &points)?;
                    match certificate {
                        Certificate::Holds => Some((true, ENCLOSURE, detail)),
                        Certificate::Fails => Some((false, ENCLOSURE, detail)),
                        Certificate::Unknown => None,
                    }
                });
            match checked {
                Some((false, kind, detail)) => {
                    failure
                        .get_or_insert_with(|| conflict(kind, format!("accept clause: {detail}")));
                }
                Some((true, _, _)) => {}
                None => unknown = true,
            }
        }
        failure.or_else(|| {
            unknown.then(|| {
                unresolved(
                    UnresolvedReason::OptimizerInconclusive,
                    "an accept clause could not be certified",
                )
            })
        })
    }

    fn bindings(&self) -> Option<(Expand<'a>, Symbols)> {
        let mut expand = Expand {
            share_lets: matches!(
                self.claim.method.name.text.as_str(),
                "exact_rational" | "exact_witness" | "interval_enclosure" | "certified_quadrature"
            ),
            program: self.program,
            bindings: Symbols::new(),
            nodes: Cell::new(MAX_LOWERING_NODES),
            definitions: Cell::new(MAX_DEF_EXPANSIONS),
        };
        let scope = Scope::default();
        let mut witnesses = Symbols::new();
        for judge in &self.claim.judges {
            if let Judge::At(bindings) | Judge::Witness(bindings) = &judge.node {
                for binding in bindings {
                    let value = binding.value.exact()?;
                    let value = Scalar::Number(expand.scalar(value, &scope)?.exact()?);
                    expand
                        .bindings
                        .insert(binding.name.text.clone(), value.clone());
                    if matches!(judge.node, Judge::Witness(_)) {
                        witnesses.insert(binding.name.text.clone(), value);
                    }
                }
            }
        }
        Some((expand, witnesses))
    }

    fn goal(&self, expand: &Expand<'a>) -> Option<(Option<Verb>, &'a Prop, Scope<'a>)> {
        let scope = Scope::default();
        match &self.claim.goal {
            Goal::Prop(prop) => Some((None, prop, scope)),
            Goal::Relation {
                subject,
                verb,
                condition,
            } => {
                let (path, args) = match &condition.kind {
                    ExprKind::Call { callee, args } => (callee, args.as_slice()),
                    ExprKind::Name(path) => (path, &[][..]),
                    _ => return None,
                };
                let condition = self.program.conditions.get(&path.dotted())?;
                let subject = expand.subject(subject, &scope)?;
                let mut names = Vec::new();
                let mut theories = BTreeMap::new();
                for param in &condition.params {
                    if type_is(&param.ty, "Theory") {
                        theories.insert(param.name.text.clone(), subject.clone());
                    } else {
                        names.push(param.name.text.as_str());
                    }
                }
                let locals = expand.bind(&names, args, &scope, 128)?;
                if locals.len() != names.len() {
                    return None;
                }
                Some((
                    Some(*verb),
                    &condition.body,
                    Scope {
                        locals,
                        theories,
                        ..scope
                    },
                ))
            }
        }
    }

    fn problems(&self, expand: &Expand<'a>) -> Option<(Option<Verb>, Vec<Problem>)> {
        let (verb, prop, scope) = self.goal(expand)?;
        let mut problems = Vec::new();
        collect_problems(expand, prop, scope, Vec::new(), &mut problems, 128)?;
        Some((verb, problems))
    }
}

fn collect_problems<'a>(
    expand: &Expand<'a>,
    prop: &Prop,
    mut scope: Scope<'a>,
    bounds: Vec<BoundVariable>,
    result: &mut Vec<Problem>,
    depth: u32,
) -> Option<()> {
    let depth = depth.checked_sub(1)?;
    Expand::spend(&expand.nodes)?;
    match prop {
        Prop::Holds(expr) => {
            result.push(Problem {
                bounds,
                comparison: Comparison::from_expr(expand, &scope, expr)?,
            });
        }
        Prop::Forall { var, domain, body } | Prop::Exists { var, domain, body } => match domain {
            Domain::Family(table) => {
                if matches!(prop, Prop::Exists { .. })
                    || bounds
                        .iter()
                        .any(|bound| bound.kind == QuantifierKind::Exists)
                {
                    return None;
                }
                let first = result.len();
                for row in expand.rows(table, 128)? {
                    scope.rows.insert(var.text.clone(), row);
                    collect_problems(expand, body, scope.clone(), bounds.clone(), result, depth)?;
                }
                if result[first..].iter().any(Problem::has_exists) {
                    return None;
                }
            }
            Domain::Interval { .. } => {
                let range = Range::from_domain(expand, &scope, domain)?;
                let symbol = if bounds.iter().any(|bound| bound.symbol == var.text) {
                    format!("{}@{}", var.text, bounds.len())
                } else {
                    var.text.clone()
                };
                scope
                    .locals
                    .insert(var.text.clone(), Scalar::Variable(symbol.clone()));
                let mut bounds = bounds;
                bounds.push(BoundVariable {
                    kind: if matches!(prop, Prop::Exists { .. }) {
                        QuantifierKind::Exists
                    } else {
                        QuantifierKind::Forall
                    },
                    name: var.text.clone(),
                    symbol,
                    range,
                });
                collect_problems(expand, body, scope, bounds, result, depth)?;
            }
        },
        _ => return None,
    }
    Some(())
}

fn rational_claim(
    method: &str,
    problems: &[Problem],
    measures: &mut Measures,
) -> Option<Disposition> {
    let mut maximum: Option<Q> = None;
    let mut failure: Option<String> = None;
    let mut key = "value";
    for problem in problems {
        if !problem.bounds.is_empty() {
            return None;
        }
        let (value, holds, witness) = problem.comparison.exact(&Symbols::new())?;
        if let Some(value) = value {
            maximum = Some(maximum.map_or_else(|| value.clone(), |max| max.max(value.clone())));
        }
        if problem.comparison.first_is_mod
            && method == "exact_rational"
            && matches!(problem.comparison.links.first(), Some((CmpOp::Eq, _)))
        {
            key = "residual";
        }
        if !holds {
            failure =
                Some(failure.map_or_else(|| witness.clone(), |first| first.min(witness.clone())));
        }
    }
    if let Some(value) = maximum {
        measure(measures, key, &value);
    }
    Some(match failure {
        Some(witness) => conflict(EXACT, witness),
        None => conditional("the exact rational comparisons hold on the declared inputs"),
    })
}

enum WitnessPoints {
    Bound(Symbols),
    Missing,
    Outside,
}

fn witness_points(bounds: &[BoundVariable], witnesses: &Symbols) -> WitnessPoints {
    let mut points = Symbols::new();
    for bound in bounds {
        let Some(value) = witnesses.get(&bound.name) else {
            return WitnessPoints::Missing;
        };
        if !value.number().is_some_and(|q| bound.range.contains(q)) {
            return WitnessPoints::Outside;
        }
        points.insert(bound.symbol.clone(), value.clone());
    }
    WitnessPoints::Bound(points)
}

fn witness_claim(
    verb: Option<Verb>,
    problems: &[Problem],
    witnesses: &Symbols,
    measures: &mut Measures,
) -> Option<Disposition> {
    let [problem] = problems else { return None };
    let existential = problem.has_exists();
    if existential
        && problem
            .bounds
            .iter()
            .any(|bound| bound.kind == QuantifierKind::Forall)
    {
        return None;
    }
    let points = match witness_points(&problem.bounds, witnesses) {
        WitnessPoints::Bound(points) => points,
        WitnessPoints::Missing => {
            return Some(blocked(
                RefusalReason::MissingAssumption,
                "a quantified variable has no declared witness",
            ));
        }
        WitnessPoints::Outside => {
            return Some(blocked(
                RefusalReason::DomainViolation,
                "the witness lies outside the quantified domain",
            ));
        }
    };
    let (value, holds, failure) = problem.comparison.exact(&points)?;
    if let Some(value) = value {
        measure(measures, "value", &value);
    }
    Some(if !(holds || existential || verb == Some(Verb::Supports)) {
        let detail = if points.is_empty() {
            failure
        } else {
            format!(
                "{failure} at {}",
                coordinate_witness(&point_intervals(&points))
            )
        };
        conflict(EXACT, detail)
    } else if holds && (existential || (verb.is_none() && problem.bounds.is_empty())) {
        conditional("the declared witness satisfies the comparison")
    } else {
        unresolved(
            UnresolvedReason::OptimizerInconclusive,
            "the declared witness does not establish the requested result",
        )
    })
}

fn interval_claim(
    certified_quadrature: bool,
    problems: &[Problem],
    measures: &mut Measures,
) -> Option<Disposition> {
    let [Problem { bounds, comparison }] = problems else {
        return None;
    };
    if certified_quadrature && !bounds.is_empty() {
        return None;
    }
    let vars = bounds
        .iter()
        .map(|b| {
            if b.kind != QuantifierKind::Forall || b.range.is_empty() {
                return None;
            }
            Some((b.symbol.clone(), b.range.interval()?))
        })
        .collect::<Option<BTreeMap<_, _>>>()?;
    let (mut left, first) = if certified_quadrature
        && let Scalar::Call(Function::Abs, args) = &comparison.first
        && let [Scalar::Difference(value, target)] = args.as_slice()
    {
        let first = value.interval(&vars)?;
        let target = target.interval(&vars)?;
        (first.sub(&target).abs(), first)
    } else {
        let first = comparison.first.interval(&vars)?;
        (first.clone(), first)
    };
    enclosure(measures, "value", &first);
    let mut all_hold = true;
    let mut quadrature_overlap = false;
    for (index, (lhs, op, rhs)) in comparison.pairs().enumerate() {
        let right = rhs.interval(&vars)?;
        let mut result = interval_comparison(&left, op, &right);
        if certified_quadrature && op == CmpOp::Eq && result == Certificate::Unknown {
            let certified = if lhs.contains_integral() || rhs.contains_integral() {
                let enclosure = left.hull(&right);
                let width = enclosure.width();
                let tolerance = QuadTolerance::standard().width_for(&enclosure);
                if width <= tolerance {
                    measure(
                        measures,
                        &format!("equality.{index}.max_separation"),
                        &width,
                    );
                    measure(measures, &format!("equality.{index}.tolerance"), &tolerance);
                    quadrature_overlap = true;
                    true
                } else {
                    false
                }
            } else {
                prove_pair(lhs, op, rhs, bounds).is_some()
            };
            if certified {
                result = Certificate::Holds;
            }
        }
        if result == Certificate::Fails {
            return Some(conflict(
                ENCLOSURE,
                format!("{} {op:?} {}", format_box(&left), format_box(&right)),
            ));
        }
        all_hold &= result == Certificate::Holds;
        left = right;
    }
    Some(if all_hold && quadrature_overlap {
        conditional(
            "the quadrature enclosures overlap and bound the separation within the reported tolerance",
        )
    } else if all_hold {
        conditional("the validated enclosures meet the declared comparison")
    } else {
        unresolved(
            UnresolvedReason::BoundTooLoose,
            "the enclosures do not decide the comparison",
        )
    })
}

fn probe_points(bounds: &[BoundVariable], test: &mut impl FnMut(&Symbols) -> bool) -> bool {
    fn recurse(
        bounds: &[BoundVariable],
        points: &mut Symbols,
        test: &mut impl FnMut(&Symbols) -> bool,
        remaining: &mut usize,
    ) -> bool {
        if *remaining == 0 {
            return false;
        }
        let Some((bound, rest)) = bounds.split_first() else {
            *remaining -= 1;
            return test(points);
        };
        for point in bound.range.probes() {
            points.insert(bound.symbol.clone(), Scalar::Number(point));
            if recurse(rest, points, test, remaining) {
                return true;
            }
        }
        points.remove(&bound.symbol);
        false
    }
    recurse(bounds, &mut Symbols::new(), test, &mut 256)
}

fn probe_conflict(problem: &Problem) -> Option<String> {
    let mut witness = None;
    probe_points(&problem.bounds, &mut |points| {
        if let Some((Certificate::Fails, detail)) = check_points(&problem.comparison, points) {
            witness = Some(detail);
            true
        } else {
            false
        }
    });
    witness
}

fn symbolic_claim(
    verb: Option<Verb>,
    problems: &[Problem],
    witnesses: &Symbols,
) -> Option<Disposition> {
    if verb == Some(Verb::Conflicts) {
        let [problem] = problems else { return None };
        let points = match witness_points(&problem.bounds, witnesses) {
            WitnessPoints::Bound(points) => points,
            WitnessPoints::Outside => {
                return Some(blocked(
                    RefusalReason::DomainViolation,
                    "the witness lies outside the quantified domain",
                ));
            }
            WitnessPoints::Missing => {
                return probe_conflict(problem).map(|witness| conflict(EXACT, witness));
            }
        };
        return match check_points(&problem.comparison, &points)? {
            (Certificate::Fails, witness) => Some(conflict(EXACT, witness)),
            _ => None,
        };
    }
    let mut proven = true;
    for problem in problems {
        for (left, op, right) in problem.comparison.pairs() {
            proven &= prove_pair(left, op, right, &problem.bounds) == Some(());
        }
        if !proven && let Some(witness) = probe_conflict(problem) {
            return Some(conflict(EXACT, witness));
        }
    }
    proven.then(|| conditional("the algebraic comparisons hold throughout the declared domains"))
}

fn prove_pair(left: &Scalar, op: CmpOp, right: &Scalar, bounds: &[BoundVariable]) -> Option<()> {
    let (lhs, rhs) = match op {
        CmpOp::Lt | CmpOp::Le => (right, left),
        _ => (left, right),
    };
    if !defined_on(lhs, bounds) || !defined_on(rhs, bounds) {
        return None;
    }
    if bounds.is_empty()
        && let (Some(a), Some(b)) = (
            left.interval(&BTreeMap::new()),
            right.interval(&BTreeMap::new()),
        )
        && interval_comparison(&a, op, &b) == Certificate::Holds
    {
        return Some(());
    }
    if rhs.number().is_some_and(Zero::is_zero)
        && matches!(lhs, Scalar::Call(Function::Exp, _))
        && matches!(
            op,
            CmpOp::Gt | CmpOp::Lt | CmpOp::Ge | CmpOp::Le | CmpOp::Ne
        )
    {
        return Some(());
    }
    let mut budget = MAX_LOWERING_NODES;
    let lhs = guarded_normal_form(lhs, bounds, &mut budget)?;
    let rhs = guarded_normal_form(rhs, bounds, &mut budget)?;
    let ratio = Ratio::difference(&lhs, &rhs)?;
    if ratio.num.is_zero() {
        return matches!(op, CmpOp::Eq | CmpOp::Le | CmpOp::Ge).then_some(());
    }
    if op == CmpOp::Eq {
        return None;
    }
    let strict = matches!(op, CmpOp::Lt | CmpOp::Gt | CmpOp::Ne);
    let has_sign = |negative| {
        let sign = if negative { q_int(-1) } else { q_one() };
        prove_poly_sign(&ratio.den.scale(sign.clone()), bounds, false)
            && prove_poly_sign(&ratio.num.scale(sign), bounds, strict)
    };
    (has_sign(false)
        || has_sign(true)
        || (op == CmpOp::Ne && {
            prove_poly_sign(&ratio.num, bounds, true)
                || prove_poly_sign(&ratio.num.scale(q_int(-1)), bounds, true)
        }))
    .then_some(())
}

// Both inputs to this normalization have already been proved defined on the whole domain.
fn guarded_normal_form(e: &Scalar, bounds: &[BoundVariable], budget: &mut usize) -> Option<Scalar> {
    *budget = budget.checked_sub(1)?;
    let norm = |v: &Scalar, budget: &mut usize| guarded_normal_form(v, bounds, budget);
    let binary =
        |op, a, b, budget: &mut usize| Some(Scalar::binary(op, norm(a, budget)?, norm(b, budget)?));
    match e {
        Scalar::Sum(a, b) => binary(BinOp::Add, a, b, budget),
        Scalar::Difference(a, b) => binary(BinOp::Sub, a, b, budget),
        Scalar::Product(a, b) => binary(BinOp::Mul, a, b, budget),
        Scalar::Quotient(a, b) => binary(BinOp::Div, a, b, budget),
        Scalar::Power(a, k) => {
            let a = norm(a, budget)?;
            let k = norm(k, budget)?;
            if let Some(n) = k
                .number()
                .and_then(integer)
                .filter(|n| n.unsigned_abs() <= MAX_POWER && n % 2 == 0)
            {
                return Some(guarded_even_power(a, n));
            }
            Some(Scalar::binary(BinOp::Pow, a, k))
        }
        Scalar::Call(f, args) => {
            let args = args
                .iter()
                .map(|a| norm(a, budget))
                .collect::<Option<Vec<_>>>()?;
            if let [a] = args.as_slice() {
                match (f, a) {
                    (Function::Exp, Scalar::Call(Function::Ln, inner))
                    | (Function::Ln, Scalar::Call(Function::Exp, inner))
                        if inner.len() == 1 =>
                    {
                        return Some(inner[0].clone());
                    }
                    (Function::Ln, Scalar::Power(u, k))
                        if k.number()
                            .and_then(integer)
                            .is_some_and(|k| k.unsigned_abs() <= MAX_POWER)
                            && prove_scalar_sign(u, bounds, true) =>
                    {
                        return Some(Scalar::binary(
                            BinOp::Mul,
                            *k.clone(),
                            Scalar::call(Function::Ln, vec![*u.clone()]),
                        ));
                    }
                    (Function::Sqrt, Scalar::Power(u, k)) if k.number() == Some(&q_int(2)) => {
                        return Some(if prove_scalar_sign(u, bounds, false) {
                            *u.clone()
                        } else {
                            Scalar::call(Function::Abs, vec![*u.clone()])
                        });
                    }
                    (Function::Abs, u) if prove_scalar_sign(u, bounds, false) => {
                        return Some(u.clone());
                    }
                    _ => {}
                }
            }
            Some(Scalar::call(f.clone(), args))
        }
        _ => Some(e.clone()),
    }
}

// Squaring a product of radicals is valid only after checking its source domain.
fn guarded_even_power(a: Scalar, n: i32) -> Scalar {
    let mut root = false;
    a.visit(&mut |node| root |= matches!(node, Scalar::Call(Function::Sqrt, _)));
    if !root {
        return Scalar::binary(BinOp::Pow, a, Scalar::int(i128::from(n)));
    }
    match a {
        Scalar::Call(Function::Sqrt, mut xs) if xs.len() == 1 => {
            Scalar::binary(BinOp::Pow, xs.remove(0), Scalar::int(i128::from(n / 2)))
        }
        Scalar::Product(a, b) => Scalar::binary(
            BinOp::Mul,
            guarded_even_power(*a, n),
            guarded_even_power(*b, n),
        ),
        Scalar::Quotient(a, b) => Scalar::binary(
            BinOp::Div,
            guarded_even_power(*a, n),
            guarded_even_power(*b, n),
        ),
        a => Scalar::binary(BinOp::Pow, a, Scalar::int(i128::from(n))),
    }
}

fn prove_poly_sign(poly: &Poly, bounds: &[BoundVariable], strict: bool) -> bool {
    let positive = |q: &Q| q.is_positive() || (!strict && q.is_zero());
    if let Some(q) = poly.scalar() {
        return positive(&q);
    }
    if let [bound] = bounds {
        if let Some(p) = poly.univariate(&bound.symbol) {
            return p.has_sign(&bound.range, strict);
        }
        if let Some(range) = bound.range.interval() {
            let scale = poly
                .0
                .values()
                .map(Signed::abs)
                .max()
                .expect("nonzero polynomial");
            return prove_box_sign(
                &poly.scale(scale.recip()).expression(),
                &bound.symbol,
                range,
                strict,
            );
        }
    }
    poly.0.iter().all(|(monomial, coefficient)| {
        positive(coefficient)
            && monomial.iter().all(|(atom, power)| {
                if !strict && power % 2 == 0 {
                    return true;
                }
                matches!(atom, Scalar::Variable(name) if bounds.iter().any(|bound| {
                    bound.symbol == *name && bound.range.lo.as_ref().is_some_and(|lo| {
                        lo.is_positive() || (lo.is_zero() && (!strict || !bound.range.lo_closed))
                    })
                }))
            })
    })
}

fn defined_on(value: &Scalar, bounds: &[BoundVariable]) -> bool {
    let strict_sign = |expr: &Scalar| {
        expr.interval(&BTreeMap::new())
            .is_some_and(|iv| !iv.contains_zero())
            || prove_scalar_sign(expr, bounds, true)
            || prove_scalar_sign(
                &Scalar::binary(BinOp::Mul, Scalar::int(-1), expr.clone()),
                bounds,
                true,
            )
    };
    match value {
        Scalar::Number(_) | Scalar::Variable(_) => true,
        Scalar::Sum(a, b) | Scalar::Difference(a, b) | Scalar::Product(a, b) => {
            defined_on(a, bounds) && defined_on(b, bounds)
        }
        Scalar::Quotient(a, b) => defined_on(a, bounds) && defined_on(b, bounds) && strict_sign(b),
        Scalar::Power(a, b) => {
            defined_on(a, bounds)
                && defined_on(b, bounds)
                && match b.exact() {
                    Some(power) if power.is_integer() && !power.is_negative() => true,
                    Some(power) if power.is_integer() => strict_sign(a),
                    _ => prove_scalar_sign(a, bounds, true),
                }
        }
        Scalar::Call(Function::Sqrt, args) => {
            matches!(args.as_slice(), [a] if defined_on(a, bounds) && prove_scalar_sign(a, bounds, false))
        }
        Scalar::Call(Function::Ln | Function::Log10, args) => {
            matches!(args.as_slice(), [a] if defined_on(a, bounds) && prove_scalar_sign(a, bounds, true))
        }
        Scalar::Call(
            Function::Elementary(
                Elementary::Sin
                | Elementary::Cos
                | Elementary::Sinh
                | Elementary::Cosh
                | Elementary::Tanh
                | Elementary::Atan,
            )
            | Function::Abs
            | Function::Not
            | Function::Exp,
            args,
        ) => matches!(args.as_slice(), [a] if defined_on(a, bounds)),
        Scalar::Call(
            Function::Min | Function::Max | Function::Compare(_) | Function::And | Function::Or,
            args,
        ) => {
            matches!(args.as_slice(), [a, b] if defined_on(a, bounds) && defined_on(b, bounds))
        }
        Scalar::Call(Function::Mod, args) => {
            matches!(args.as_slice(), [a, b] if defined_on(a, bounds) && defined_on(b, bounds) && strict_sign(b))
        }
        Scalar::Call(Function::Pi | Function::Parsec, args) => args.is_empty(),
        Scalar::Call(Function::Choice, args) if matches!(args.as_slice(), [g,a,b] if defined_on(g, bounds) && defined_on(a, bounds) && defined_on(b, bounds)) => {
            true
        }
        Scalar::Call(Function::Choice | Function::Elementary(_), _) | Scalar::Integral { .. } => {
            let vars = bounds
                .iter()
                .map(|b| Some((b.symbol.clone(), b.range.interval()?)))
                .collect::<Option<BTreeMap<_, _>>>();
            vars.and_then(|vars| value.interval(&vars)).is_some()
        }
        _ => false,
    }
}

fn prove_scalar_sign(value: &Scalar, bounds: &[BoundVariable], strict: bool) -> bool {
    if let Scalar::Call(Function::Exp, args) = value
        && let [u] = args.as_slice()
    {
        return defined_on(u, bounds);
    }
    let Some(ratio) = Ratio::of(value) else {
        return false;
    };
    if prove_poly_sign(&ratio.num, bounds, strict) && prove_poly_sign(&ratio.den, bounds, true) {
        return true;
    }
    let vars = bounds
        .iter()
        .map(|bound| Some((bound.symbol.clone(), bound.range.interval()?)))
        .collect::<Option<BTreeMap<_, _>>>();
    vars.and_then(|vars| value.interval(&vars))
        .is_some_and(|iv| iv.lo.is_positive() || (!strict && iv.lo.is_zero()))
}

fn prove_box_sign(value: &Scalar, symbol: &str, range: Interval, strict: bool) -> bool {
    let positive = |iv: &Interval| iv.lo.is_positive() || (!strict && iv.lo.is_zero());
    let mut pending = vec![(range, 0)];
    let mut remaining = 2048;
    while let Some((panel, depth)) = pending.pop() {
        if remaining == 0 {
            return false;
        }
        remaining -= 1;
        let vars = BTreeMap::from([(symbol.to_string(), panel.clone())]);
        if value.interval(&vars).as_ref().is_some_and(positive) {
            continue;
        }
        if depth == 18 || panel.is_point() {
            return false;
        }
        let mid = (&panel.lo + &panel.hi) / q_int(2);
        let mid_vars = BTreeMap::from([(symbol.to_string(), Interval::point(mid.clone()))]);
        if value
            .interval(&mid_vars)
            .is_some_and(|iv| iv.hi.is_negative())
        {
            return false;
        }
        let jets = BTreeMap::from([(symbol.to_string(), Jet6::var(panel.clone()))]);
        if let Some(jet) = value.jet(&jets)
            && (taylor_sign(value, symbol, &panel, &jet, false, strict)
                || taylor_sign(value, symbol, &panel, &jet, true, strict))
        {
            continue;
        }
        pending.push((Interval::new(mid.clone(), panel.hi), depth + 1));
        pending.push((Interval::new(panel.lo, mid), depth + 1));
    }
    true
}

fn taylor_sign(
    value: &Scalar,
    symbol: &str,
    panel: &Interval,
    derivative: &Jet6,
    reverse: bool,
    strict: bool,
) -> bool {
    let endpoint = if reverse { &panel.hi } else { &panel.lo };
    let vars = BTreeMap::from([(
        symbol.to_string(),
        Jet6::var(Interval::point(endpoint.clone())),
    )]);
    let Some(at) = value.jet(&vars) else {
        return false;
    };
    let step = Interval::new(q_zero(), panel.width());
    // The Taylor remainder uses the derivative enclosure over the entire panel.
    let mut coefficients = at.c;
    coefficients[6] = derivative.c[6].clone();
    let first = if strict {
        0
    } else {
        coefficients
            .iter()
            .position(|c| !(c.is_point() && c.lo.is_zero()))
            .unwrap_or(6)
    };
    let mut residual = coefficients[6].clone();
    for i in (first..6).rev() {
        let coefficient = if reverse && i % 2 == 1 {
            coefficients[i].neg()
        } else {
            coefficients[i].clone()
        };
        residual = coefficient.add(&step.mul(&residual));
    }
    residual.lo.is_positive() || (!strict && residual.lo.is_zero())
}

fn finite_claim(
    verb: Option<Verb>,
    problems: &[Problem],
    witnesses: &Symbols,
    measures: &mut Measures,
) -> Option<Disposition> {
    if verb == Some(Verb::Conflicts) {
        let [problem] = problems else { return None };
        let points = match witness_points(&problem.bounds, witnesses) {
            WitnessPoints::Bound(points) => points,
            WitnessPoints::Outside => {
                return Some(blocked(
                    RefusalReason::DomainViolation,
                    "the witness lies outside the quantified domain",
                ));
            }
            WitnessPoints::Missing => {
                return Some(blocked(
                    RefusalReason::MissingAssumption,
                    "a quantified variable has no declared witness",
                ));
            }
        };
        let value = middle(&problem.comparison).interval(&point_intervals(&points))?;
        enclosure(measures, "value", &value);
        return Some(match check_points(&problem.comparison, &points)? {
            (Certificate::Fails, detail) => conflict(ENCLOSURE, detail),
            _ => unresolved(
                UnresolvedReason::BoundTooLoose,
                "the witness does not certify a violation of the envelope",
            ),
        });
    }

    let mut upper: Option<Interval> = None;
    for problem in problems {
        let vars: BTreeMap<_, _> = problem
            .bounds
            .iter()
            .map(|bound| {
                Some((
                    bound.symbol.clone(),
                    Interval::point(bound.range.hi.clone()?),
                ))
            })
            .collect::<Option<_>>()?;
        let (_, bound) = problem.comparison.links.last()?;
        let bound = bound
            .exact_at(
                &vars
                    .iter()
                    .map(|(name, iv)| (name.clone(), Scalar::Number(iv.lo.clone())))
                    .collect(),
            )
            .map(Interval::point)
            .or_else(|| bound.interval(&vars))?;
        upper = Some(upper.map_or_else(|| bound.clone(), |iv| iv.max(&bound)));
    }
    if let Some(upper) = &upper {
        if upper.is_point() {
            measure(measures, "bound", &upper.lo);
        } else {
            enclosure(measures, "bound", upper);
        }
    }

    for problem in problems {
        if let Some(witness) = probe_conflict(problem) {
            return Some(conflict(ENCLOSURE, witness));
        }
    }

    let mut proved = true;
    for problem in problems {
        if monotone_envelope(problem) {
            continue;
        }
        for (left, op, right) in problem.comparison.pairs() {
            proved &= prove_pair(left, op, right, &problem.bounds) == Some(());
        }
    }
    Some(if proved {
        conditional("the finite envelope holds throughout the declared domains")
    } else {
        unresolved(
            UnresolvedReason::BoundTooLoose,
            "the finite envelope could not be certified throughout the declared domains",
        )
    })
}

fn middle(comparison: &Comparison) -> &Scalar {
    if let [(_, value), (_, _)] = comparison.links.as_slice() {
        value
    } else {
        &comparison.first
    }
}

fn rewrite(value: &Scalar, replace: &impl Fn(&Scalar) -> Option<Scalar>) -> Scalar {
    if let Some(value) = replace(value) {
        return value;
    }
    let binary = |op, a, b| Scalar::binary(op, rewrite(a, replace), rewrite(b, replace));
    match value {
        Scalar::Sum(a, b) => binary(BinOp::Add, a, b),
        Scalar::Difference(a, b) => binary(BinOp::Sub, a, b),
        Scalar::Product(a, b) => binary(BinOp::Mul, a, b),
        Scalar::Quotient(a, b) => binary(BinOp::Div, a, b),
        Scalar::Power(a, b) => binary(BinOp::Pow, a, b),
        Scalar::Call(f, args) => Scalar::call(
            f.clone(),
            args.iter().map(|arg| rewrite(arg, replace)).collect(),
        ),
        Scalar::Integral {
            variable,
            lo,
            hi,
            body,
        } => Scalar::Integral {
            variable: variable.clone(),
            lo: Box::new(rewrite(lo, replace)),
            hi: Box::new(rewrite(hi, replace)),
            body: Box::new(rewrite(body, replace)),
        },
        _ => value.clone(),
    }
}

fn monotone_envelope(problem: &Problem) -> bool {
    let ([bound], [(CmpOp::Le, mid), (CmpOp::Le, upper)]) = (
        problem.bounds.as_slice(),
        problem.comparison.links.as_slice(),
    ) else {
        return false;
    };
    let Some(panel) = bound.range.interval() else {
        return false;
    };
    let lower = &problem.comparison.first;
    let depends = |value: &Scalar| {
        let mut depends = false;
        value.visit(&mut |expr| {
            depends |= matches!(expr, Scalar::Variable(name) if name == &bound.symbol);
        });
        depends
    };
    if depends(lower) || depends(upper) {
        return false;
    }
    let endpoint = |at: &Q| {
        rewrite(mid, &|value| {
            matches!(value, Scalar::Variable(name) if name == &bound.symbol)
                .then(|| Scalar::Number(at.clone()))
        })
    };
    let certified = |lhs: &Scalar, rhs: &Scalar| {
        lhs.interval(&BTreeMap::new())
            .zip(rhs.interval(&BTreeMap::new()))
            .is_some_and(|(a, b)| {
                a.hi <= b.lo || Ratio::difference(lhs, rhs).is_some_and(|d| d.num.is_zero())
            })
    };
    if !certified(lower, &endpoint(&panel.lo)) || !certified(&endpoint(&panel.hi), upper) {
        return false;
    }
    let step = panel.width() / q_int(16);
    (0..16).all(|i| {
        let lo = &panel.lo + &step * q_int(i);
        let hi = &lo + &step;
        let jets = BTreeMap::from([(bound.symbol.clone(), Jet6::var(Interval::new(lo, hi)))]);
        mid.jet(&jets).is_some_and(|j| !j.c[1].lo.is_negative())
    })
}

impl Checker<'_> {
    fn scaling(&self, expand: &Expand<'_>) -> Option<Disposition> {
        let (None, mut prop, mut scope) = self.goal(expand)? else {
            return None;
        };
        let mut scales = Vec::new();
        while let Prop::Forall { var, domain, body } = prop {
            let range = Range::from_domain(expand, &scope, domain)?;
            if range.is_empty() {
                return Some(blocked(
                    RefusalReason::DomainViolation,
                    "scaling domain is empty",
                ));
            }
            let symbol = format!("@scale:{}", scales.len());
            scope
                .locals
                .insert(var.text.clone(), Scalar::Variable(symbol.clone()));
            scales.push(BoundVariable {
                kind: QuantifierKind::Forall,
                name: var.text.clone(),
                symbol,
                range,
            });
            prop = body;
        }
        let Prop::Invariant {
            target,
            vars,
            images,
        } = prop
        else {
            return None;
        };
        if vars.len() != images.len() {
            return None;
        }
        let target_name = target.dotted();
        let theory_name = self
            .program
            .bridges
            .get(&target_name)
            .map_or(target_name.as_str(), |bridge| bridge.theory.as_str());
        let parameters = self
            .program
            .theories
            .get(theory_name)
            .map(|theory| &theory.params)
            .or_else(|| {
                self.program
                    .defs
                    .get(&target_name)
                    .map(|def| &def.def.params)
            })?;
        let mut original = Symbols::new();
        for param in parameters {
            let name = &param.name.text;
            let value = if vars.iter().any(|var| var.text == *name) {
                Scalar::Variable(name.clone())
            } else {
                expand
                    .bindings
                    .get(name)
                    .cloned()
                    .unwrap_or_else(|| Scalar::Variable(name.clone()))
            };
            original.insert(name.clone(), value);
        }
        scope.locals.extend(original.clone());
        let mut transformed = original.clone();
        let mut identities = true;
        for (var, image) in vars.iter().zip(images) {
            let image = expand.scalar(image, &scope)?;
            match scaling_domain(&image, &scales, true) {
                Certificate::Fails => return Some(singular_scaling()),
                Certificate::Unknown => identities = false,
                Certificate::Holds => {}
            }
            transformed.insert(var.text.clone(), image);
        }
        let scaled: BTreeSet<String> = vars
            .iter()
            .map(|var| var.text.clone())
            .chain(scales.iter().map(|scale| scale.symbol.clone()))
            .collect();
        let collect = |parameters| scaling_outputs(expand, target, parameters);
        let outputs = collect(original)?;
        let changed = collect(transformed)?;
        if outputs.is_empty() {
            return None;
        }
        for ((label, before), (_, after)) in outputs.iter().zip(&changed) {
            let domain = scaling_domain(after, &scales, false);
            if domain == Certificate::Fails {
                return Some(singular_scaling());
            }
            let identical =
                Ratio::difference(before, after).is_some_and(|difference| difference.num.is_zero());
            let mut probes_passed = 0;
            for seed in [2, 3] {
                let mut assigned = BTreeMap::new();
                for BoundVariable { symbol, range, .. } in &scales {
                    let preferred = q_int(seed);
                    let point = if range.contains(&preferred) {
                        preferred
                    } else {
                        range.probes().into_iter().next()?
                    };
                    assigned.insert(symbol.clone(), point);
                }
                let mut probe = ScalingProbe {
                    values: assigned,
                    functions: BTreeMap::new(),
                    seed,
                    scaled: &scaled,
                    atoms: BTreeMap::new(),
                    bound: Vec::new(),
                };
                if let (Some(a), Some(b)) = (probe.apply(before), probe.apply(after)) {
                    if let (Some(a), Some(b)) = (a.exact(), b.exact()) {
                        if a != b {
                            return Some(conflict(
                                EXACT,
                                format!(
                                    "{label} changes from {} to {} at probe {seed}",
                                    q_canonical(&a),
                                    q_canonical(&b)
                                ),
                            ));
                        }
                        probes_passed += 1;
                    } else if let Some(factor) = probe_factor(&a, &b)
                        && interval_comparison(&factor, CmpOp::Eq, &Interval::from_int(1))
                            == Certificate::Fails
                    {
                        return Some(conflict(
                            EXACT,
                            format!(
                                "{label} changes by a factor {} at probe {seed}",
                                format_box(&factor)
                            ),
                        ));
                    } else if let (Some(a), Some(b)) =
                        (a.interval(&BTreeMap::new()), b.interval(&BTreeMap::new()))
                    {
                        if interval_comparison(&a, CmpOp::Eq, &b) == Certificate::Fails {
                            return Some(conflict(
                                EXACT,
                                format!(
                                    "{label} changes from {} to {} at probe {seed}",
                                    format_box(&a),
                                    format_box(&b)
                                ),
                            ));
                        }
                        if identical {
                            probes_passed += 1;
                        }
                    }
                }
            }
            identities &= domain == Certificate::Holds && identical && probes_passed == 2;
        }
        identities.then(|| conditional("every output is invariant under the declared scaling"))
    }

    fn asymptotic(&self, expand: &Expand<'_>, measures: &mut Measures) -> Option<Disposition> {
        let (None, Prop::Limit { var, to, lhs, rhs }, mut scope) = self.goal(expand)? else {
            return None;
        };
        if !is_inf(to) {
            return None;
        }
        scope
            .locals
            .insert(var.text.clone(), Scalar::Variable(var.text.clone()));
        let lhs = expand.scalar(lhs, &scope)?;
        let mut functions = BTreeSet::new();
        let mut direct_arguments = true;
        lhs.visit(&mut |value| {
            if let Scalar::Call(Function::Parameter(_, name), args) = value {
                functions.insert(name.clone());
                direct_arguments &= matches!(
                    args.as_slice(),
                    [Scalar::Variable(argument)] if *argument == var.text
                );
            }
        });
        if !direct_arguments
            || functions
                .iter()
                .any(|name| !self.remainder_is_bounded(name, &var.text))
        {
            return Some(blocked(
                RefusalReason::MissingAssumption,
                "no applicable boundedness premise for the remainder function",
            ));
        }
        if !asymptotically_defined(&lhs, &var.text) {
            return None;
        }
        let ratio = Ratio::of(&lhs)?;
        let (den_order, den_lead) = leading_order(&ratio.den, &var.text)??;
        // A leading denominator with only an upper bound can oscillate through zero.
        let den_lead = den_lead?;
        let limit = match leading_order(&ratio.num, &var.text)? {
            None => q_zero(),
            Some((order, _)) if order < den_order => q_zero(),
            Some((order, coefficient)) if order == den_order => coefficient? / den_lead,
            _ => return None,
        };
        let rhs = expand.scalar(rhs, &scope)?.exact()?;
        measure(measures, "limit", &limit);
        Some(if limit == rhs {
            conditional("the leading asymptotic ratio equals the declared limit")
        } else {
            conflict(
                EXACT,
                format!(
                    "the exact limit is {}, expected {}",
                    q_canonical(&limit),
                    q_canonical(&rhs)
                ),
            )
        })
    }

    fn remainder_is_bounded(&self, name: &str, variable: &str) -> bool {
        self.assumptions
            .by_kind(AssumptionKind::MathematicalPremise)
            .iter()
            .any(|assumption| bounded_remainder_statement(&assumption.statement, name, variable))
    }
}

fn bounded_remainder_statement(statement: &str, name: &str, variable: &str) -> bool {
    let statement = statement.split_whitespace().collect::<Vec<_>>().join(" ");
    let statement = statement.strip_suffix('.').unwrap_or(&statement);
    let lower = statement.to_ascii_lowercase();
    if ["not ", "unbounded", "diverg", "unrestricted"]
        .iter()
        .any(|word| lower.contains(word))
    {
        return false;
    }
    let constant =
        |text, nonnegative| constant_premise_expression(text, name, variable, nonnegative);
    let bound = if let Some((call, inequality)) = statement
        .strip_prefix('|')
        .and_then(|rest| rest.split_once('|'))
    {
        if call.replace(' ', "") != format!("{name}({variable})") {
            return false;
        }
        inequality
            .trim_start()
            .strip_prefix("<=")
            .or_else(|| inequality.trim_start().strip_prefix('≤'))
    } else {
        lower.find(" is bounded by ").and_then(|i| {
            let subject = &statement[..i];
            let subject = if lower[..i].starts_with("the remainder ") {
                &subject["the remainder ".len()..]
            } else {
                subject
            };
            (subject == name).then(|| &statement[i + " is bounded by ".len()..])
        })
    };
    let Some(bound) = bound else { return false };
    if let Some((bound, threshold)) = bound.split_once(" beyond ") {
        return constant(bound, true) && constant(threshold, false);
    }
    if let Some((bound, tail)) = bound.split_once(" for all ") {
        let threshold = tail.strip_prefix(variable).and_then(|tail| {
            let tail = tail.trim_start();
            tail.strip_prefix(">=")
                .or_else(|| tail.strip_prefix('≥'))
                .or_else(|| tail.strip_prefix('>'))
        });
        return constant(bound, true) && threshold.is_some_and(|text| constant(text, false));
    }
    constant(bound, true)
}

fn constant_premise_expression(text: &str, name: &str, variable: &str, nonnegative: bool) -> bool {
    fn lower(expr: &Expr, name: &str, variable: &str) -> Option<Scalar> {
        match &expr.kind {
            ExprKind::Number(number) => Some(Scalar::Number(q_from_decimal(number)?)),
            ExprKind::Name(path) if path.segments.len() == 1 => {
                let symbol = &path.segments[0].text;
                (symbol != variable
                    && symbol != name
                    && !matches!(
                        symbol.to_ascii_lowercase().as_str(),
                        "inf" | "infinity" | "nan"
                    ))
                .then(|| Scalar::Variable(symbol.clone()))
            }
            ExprKind::Unary {
                op: UnOp::Neg,
                operand,
            } => Some(Scalar::binary(
                BinOp::Mul,
                Scalar::int(-1),
                lower(operand, name, variable)?,
            )),
            ExprKind::Binary {
                op: op @ (BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Pow),
                lhs,
                rhs,
            } => Some(Scalar::binary(
                *op,
                lower(lhs, name, variable)?,
                lower(rhs, name, variable)?,
            )),
            _ => None,
        }
    }
    if text.len() > 256 || text.contains("--") {
        return false;
    }
    let (expr, diagnostics) = parse_expr(&SourceFile::new("remainder_bound.plumb", text));
    diagnostics.is_empty()
        && lower(&expr, name, variable).is_some_and(|value| {
            defined_on(&value, &[])
                && value
                    .exact()
                    .is_none_or(|q| !nonnegative || !q.is_negative())
        })
}

fn singular_scaling() -> Disposition {
    blocked(
        RefusalReason::DomainViolation,
        "a scaling denominator vanishes in the declared domain",
    )
}

fn scaling_domain(value: &Scalar, scales: &[BoundVariable], image: bool) -> Certificate {
    let depends = |value: &Scalar| {
        let mut dependent = false;
        value.visit(&mut |expr| {
            if let Scalar::Variable(name) = expr {
                dependent |= scales.iter().any(|scale| scale.symbol == *name);
            }
        });
        dependent
    };
    let nonzero = |poly: &Poly| {
        prove_poly_sign(poly, scales, true) || prove_poly_sign(&poly.scale(q_int(-1)), scales, true)
    };
    let mut result = Certificate::Holds;
    value.visit_while(&mut |expr| {
        if result == Certificate::Fails {
            return false;
        }
        if let Scalar::Call(f, _) = expr
            && matches!(
                f,
                Function::Choice
                    | Function::Elementary(Elementary::Tan | Elementary::Asin | Elementary::Acos)
                    | Function::Ln
                    | Function::Log10
                    | Function::Sqrt
            )
        {
            if (image || depends(expr)) && !defined_on(expr, scales) {
                result = Certificate::Unknown;
            }
            if *f == Function::Choice {
                return false;
            }
        }
        let den = match expr {
            Scalar::Quotient(_, den) => den,
            Scalar::Power(base, exp) if exp.exact().is_some_and(|p| p.is_negative()) => base,
            _ => return true,
        };
        if scales
            .iter()
            .filter(|scale| scale.range.contains(&q_zero()))
            .any(|scale| {
                let at_zero = rewrite(den, &|term| {
                    matches!(term, Scalar::Variable(name) if *name == scale.symbol)
                        .then(|| Scalar::int(0))
                });
                Ratio::of(&at_zero).is_some_and(|ratio| ratio.num.is_zero())
                    || at_zero
                        .interval(&BTreeMap::new())
                        .is_some_and(|iv| iv.is_zero())
            })
        {
            result = Certificate::Fails;
            return false;
        }
        if !depends(den) {
            return true;
        }
        let Some(ratio) = Ratio::of(den) else {
            result = Certificate::Unknown;
            return false;
        };
        if ratio.num.is_zero() {
            result = Certificate::Fails;
            return false;
        }
        // Scale-independent factors retain the original output's domain requirements.
        let common = ratio.num.common_factor();
        let rest = ratio.num.divide_monomial(&common);
        if common
            .into_keys()
            .any(|atom| depends(&atom) && !nonzero(&Poly::atom(atom)))
            || (rest.0.keys().any(|term| term.keys().any(depends)) && !nonzero(&rest))
        {
            result = Certificate::Unknown;
        }
        true
    });
    result
}

fn scaling_outputs(
    expand: &Expand<'_>,
    target: &Path,
    parameters: Symbols,
) -> Option<Vec<(String, Scalar)>> {
    let target = target.dotted();
    let binders = |names: Vec<&str>| -> Symbols {
        names
            .into_iter()
            .map(|name| {
                (
                    name.into(),
                    parameters
                        .get(name)
                        .cloned()
                        .unwrap_or_else(|| Scalar::Variable(name.into())),
                )
            })
            .collect()
    };
    if let Some(bridge) = expand.program.bridges.get(&target) {
        let theory = expand.theory(&bridge.theory, parameters.clone())?;
        return bridge
            .arms
            .iter()
            .map(|arm| {
                let locals = binders(arm.binders.iter().map(|b| b.text.as_str()).collect());
                let scope = Scope {
                    locals,
                    theory: Some(theory.clone()),
                    bridge: Some(bridge),
                    ..Scope::default()
                };
                Some((arm.label.dotted(), expand.scalar(&arm.body, &scope)?))
            })
            .collect();
    }
    if let Some(theory) = expand.program.theories.get(&target) {
        let instance = expand.theory(&target, parameters.clone())?;
        return theory
            .defs
            .iter()
            .map(|(name, def)| {
                let scope = Scope {
                    locals: binders(param_names(&def.params)),
                    theory: Some(instance.clone()),
                    ..Scope::default()
                };
                Some((name.clone(), expand.scalar(&def.body, &scope)?))
            })
            .collect();
    }
    let def = &expand.program.defs.get(&target)?.def;
    let scope = Scope {
        locals: binders(param_names(&def.params)),
        ..Scope::default()
    };
    Some(vec![(target, expand.scalar(&def.body, &scope)?)])
}

struct ScalingProbe<'s> {
    values: BTreeMap<String, Q>,
    functions: BTreeMap<Function, BTreeMap<Vec<Scalar>, FunctionProbe>>,
    seed: i128,
    scaled: &'s BTreeSet<String>,
    /// Integrals that read no scaled symbol are untouched by the scaling and probe as shared atoms.
    atoms: BTreeMap<Scalar, Q>,
    bound: Vec<String>,
}

struct FunctionProbe {
    arguments: Vec<Interval>,
    value: Q,
}

impl ScalingProbe<'_> {
    fn reads_scaled(&self, value: &Scalar) -> bool {
        let mut reads = false;
        value.visit(&mut |expr| {
            if let Scalar::Variable(name) = expr {
                reads |= self.scaled.contains(name);
            }
        });
        reads
    }

    fn integral(&mut self, value: &Scalar) -> Option<Scalar> {
        let Scalar::Integral {
            variable,
            lo,
            hi,
            body,
        } = value
        else {
            return None;
        };
        if !self.reads_scaled(value) {
            let next = q_rat(2 * self.seed + 1 + 2 * self.atoms.len() as i128, 3);
            return Some(Scalar::Number(
                self.atoms.entry(value.clone()).or_insert(next).clone(),
            ));
        }
        let lo = self.apply(lo)?;
        let hi = self.apply(hi)?;
        self.bound.push(variable.clone());
        let body = self.apply(body);
        self.bound.pop();
        let body = body?;
        // Interval arithmetic rounds on an absolute grid, so SI-sized coefficients are brought to unit size.
        let (scale, body) = unit_sized(&body).unwrap_or_else(|| (q_one(), body));
        let integral = Scalar::Integral {
            variable: variable.clone(),
            lo: Box::new(lo),
            hi: Box::new(hi),
            body: Box::new(body),
        };
        Some(Scalar::binary(BinOp::Mul, Scalar::Number(scale), integral))
    }

    fn opaque(&mut self, function: &Function, args: &[Scalar]) -> Option<Scalar> {
        let args_enclosed = args
            .iter()
            .map(|arg| arg.interval(&BTreeMap::new()))
            .collect::<Option<Vec<_>>>()?;
        let normalized = args
            .iter()
            .zip(&args_enclosed)
            .map(|(arg, enclosure)| {
                if enclosure.is_point() {
                    Some(Scalar::Number(enclosure.lo.clone()))
                } else {
                    Some(Ratio::of(arg)?.expression())
                }
            })
            .collect::<Option<Vec<_>>>()?;
        let points = self.functions.entry(function.clone()).or_default();
        if let Some(point) = points.get(&normalized) {
            return Some(Scalar::Number(point.value.clone()));
        }
        if points.len() >= 64 {
            return None;
        }
        for (earlier, point) in points.iter() {
            if earlier.len() != normalized.len()
                || args_enclosed
                    .iter()
                    .zip(&point.arguments)
                    .any(|(a, b)| interval_comparison(a, CmpOp::Eq, b) == Certificate::Fails)
            {
                continue;
            }
            // Distinct expressions can denote the same argument.
            return earlier
                .iter()
                .zip(&normalized)
                .all(|(a, b)| prove_pair(a, CmpOp::Eq, b, &[]).is_some())
                .then(|| Scalar::Number(point.value.clone()));
        }
        let value = q_int(self.seed + points.len() as i128);
        points.insert(
            normalized,
            FunctionProbe {
                arguments: args_enclosed,
                value: value.clone(),
            },
        );
        Some(Scalar::Number(value))
    }

    fn apply(&mut self, value: &Scalar) -> Option<Scalar> {
        let binary =
            |probe: &mut Self, op, a, b| Some(Scalar::binary(op, probe.apply(a)?, probe.apply(b)?));
        match value {
            Scalar::Number(_) => Some(value.clone()),
            Scalar::Variable(name) if self.bound.contains(name) => Some(value.clone()),
            Scalar::Variable(name) => {
                let value = q_rat(self.seed + self.values.len() as i128, 64);
                Some(Scalar::Number(
                    self.values.entry(name.clone()).or_insert(value).clone(),
                ))
            }
            Scalar::Sum(a, b) => binary(self, BinOp::Add, a, b),
            Scalar::Difference(a, b) => binary(self, BinOp::Sub, a, b),
            Scalar::Product(a, b) => binary(self, BinOp::Mul, a, b),
            Scalar::Quotient(a, b) => binary(self, BinOp::Div, a, b),
            Scalar::Power(a, b) => binary(self, BinOp::Pow, a, b),
            Scalar::Call(f, args) => {
                let args = args
                    .iter()
                    .map(|arg| self.apply(arg))
                    .collect::<Option<Vec<_>>>()?;
                if matches!(f, Function::Opaque(_) | Function::Parameter(..)) {
                    return self.opaque(f, &args);
                }
                Some(Scalar::call(f.clone(), args))
            }
            Scalar::Integral { .. } => self.integral(value),
            Scalar::Unsupported => None,
        }
    }
}

// SI-scaled probe values sit below the absolute interval grid, so outputs are compared by their ratio.
fn probe_factor(before: &Scalar, after: &Scalar) -> Option<Interval> {
    // The quotient normalization may cancel singular factors. Both source outputs
    // must exist at this probe before their normalized ratio can be a witness.
    if !defined_on(before, &[]) || !defined_on(after, &[]) {
        return None;
    }
    let (scale, ratio) = unit_sized(&Scalar::binary(BinOp::Div, before.clone(), after.clone()))?;
    Some(
        ratio
            .interval(&BTreeMap::new())?
            .mul(&Interval::point(scale)),
    )
}

fn unit_sized(value: &Scalar) -> Option<(Q, Scalar)> {
    let ratio = Ratio::of(value)?;
    let magnitude = |poly: &Poly| {
        let largest = poly.0.values().map(Signed::abs).max()?;
        let bits = largest.numer().bits() as i64 - largest.denom().bits() as i64;
        q_pow_i32(&q_int(2), i32::try_from(bits).ok()?)
    };
    let (num, den) = (magnitude(&ratio.num)?, magnitude(&ratio.den)?);
    let normalized = Ratio {
        num: ratio.num.scale(num.recip()),
        den: ratio.den.scale(den.recip()),
    };
    Some((num / den, normalized.expression()))
}

fn asymptotically_defined(value: &Scalar, variable: &str) -> bool {
    let eventual_sign = |value: &Scalar| {
        let ratio = Ratio::of(value)?;
        let denominator = leading_order(&ratio.den, variable)??.1?;
        let Some((_, numerator)) = leading_order(&ratio.num, variable)? else {
            return Some(q_zero());
        };
        Some((numerator? / denominator).signum())
    };
    let mut defined = true;
    value.visit(&mut |value| {
        defined &= match value {
            Scalar::Quotient(_, den) => eventual_sign(den).is_some_and(|s| !s.is_zero()),
            Scalar::Power(base, exp) => exp.exact().is_some_and(|power| {
                if power.is_integer() {
                    !power.is_negative() || eventual_sign(base).is_some_and(|s| !s.is_zero())
                } else {
                    eventual_sign(base).is_some_and(|s| s.is_positive())
                }
            }),
            Scalar::Call(Function::Ln | Function::Sqrt | Function::Log10, args) => {
                matches!(args.as_slice(), [arg] if eventual_sign(arg).is_some_and(|s| s.is_positive()))
            }
            Scalar::Call(Function::Elementary(Elementary::Tan | Elementary::Asin | Elementary::Acos), _) | Scalar::Integral { .. } | Scalar::Unsupported => false,
            _ => true,
        };
    });
    defined
}

type Order = (u32, u32);

fn leading_order(poly: &Poly, variable: &str) -> Option<Option<(Order, Option<Q>)>> {
    let mut orders: BTreeMap<Order, (Q, bool)> = BTreeMap::new();
    for (monomial, coefficient) in &poly.0 {
        let mut power = 0u32;
        let mut log = 0u32;
        let mut unknown = false;
        for (atom, degree) in monomial {
            match atom {
                Scalar::Variable(name) if name == variable => power = power.checked_add(*degree)?,
                Scalar::Call(Function::Ln, args) if matches!(args.as_slice(), [Scalar::Variable(name)] if name == variable) =>
                {
                    log = log.checked_add(*degree)?;
                }
                Scalar::Call(Function::Parameter(..), args) if matches!(args.as_slice(), [Scalar::Variable(name)] if name == variable) =>
                {
                    unknown = true;
                }
                _ => return None,
            }
        }
        let entry = orders
            .entry((power, log))
            .or_insert_with(|| (q_zero(), false));
        if unknown {
            entry.1 = true;
        } else {
            entry.0 += coefficient;
        }
    }
    Some(
        orders
            .into_iter()
            .rev()
            .find_map(|(order, (coefficient, unknown))| {
                if unknown {
                    Some((order, None))
                } else if coefficient.is_zero() {
                    None
                } else {
                    Some((order, Some(coefficient)))
                }
            }),
    )
}

#[derive(Clone)]
struct Polynomial(Vec<Q>);

impl Polynomial {
    fn new(mut coefficients: Vec<Q>) -> Self {
        while coefficients.last().is_some_and(Zero::is_zero) {
            coefficients.pop();
        }
        Self(coefficients)
    }

    fn zero() -> Self {
        Self(Vec::new())
    }

    fn is_zero(&self) -> bool {
        self.0.is_empty()
    }

    fn constant(value: Q) -> Self {
        Self::new(vec![value])
    }

    fn eval(&self, x: &Q) -> Q {
        self.0
            .iter()
            .rev()
            .fold(q_zero(), |sum, coefficient| sum * x + coefficient)
    }

    fn derivative(&self) -> Self {
        Self(
            self.0
                .iter()
                .enumerate()
                .skip(1)
                .map(|(i, coefficient)| coefficient * q_int(i as i128))
                .collect(),
        )
    }

    fn add(&self, other: &Self) -> Self {
        let mut terms = self.0.clone();
        terms.resize(terms.len().max(other.0.len()), q_zero());
        for (coefficient, addend) in terms.iter_mut().zip(&other.0) {
            *coefficient += addend;
        }
        Self::new(terms)
    }

    fn scale(&self, factor: &Q) -> Self {
        if factor.is_zero() {
            return Self::zero();
        }
        Self(self.0.iter().map(|c| c * factor).collect())
    }

    fn sub(&self, other: &Self) -> Self {
        self.add(&other.scale(&q_int(-1)))
    }

    fn mul(&self, other: &Self) -> Self {
        if self.is_zero() || other.is_zero() {
            return Self::zero();
        }
        let mut terms = vec![q_zero(); self.0.len() + other.0.len() - 1];
        for (i, a) in self.0.iter().enumerate() {
            for (j, b) in other.0.iter().enumerate() {
                terms[i + j] += a * b;
            }
        }
        Self(terms)
    }

    fn div_rem(&self, other: &Self) -> Option<(Self, Self)> {
        let leading = other.0.last()?;
        let degree = other.0.len() - 1;
        if self.0.len() <= degree {
            return Some((Self::zero(), self.clone()));
        }
        let mut remainder = self.0.clone();
        let mut quotient = vec![q_zero(); self.0.len() - degree];
        for (i, coefficient) in quotient.iter_mut().enumerate().rev() {
            *coefficient = &remainder[i + degree] / leading;
            for (j, divisor) in other.0.iter().enumerate() {
                remainder[i + j] -= &*coefficient * divisor;
            }
        }
        Some((Self::new(quotient), Self::new(remainder)))
    }

    fn divide(&self, other: &Self) -> Option<Self> {
        let (quo, rem) = self.div_rem(other)?;
        rem.is_zero().then_some(quo)
    }

    fn gcd(&self, other: &Self) -> Self {
        let mut a = self.clone();
        let mut b = other.clone();
        while !b.is_zero() {
            let (_, r) = a.div_rem(&b).expect("nonzero divisor");
            a = b;
            b = r;
        }
        a.0.last()
            .map_or_else(Self::zero, |leading| a.scale(&leading.recip()))
    }

    fn side_is_positive(&self, x: &Q, from_right: bool) -> Option<bool> {
        let mut derivative = self.clone();
        let mut odd = false;
        while !derivative.is_zero() {
            let value = derivative.eval(x);
            if !value.is_zero() {
                return Some(value.is_positive() ^ (!from_right && odd));
            }
            derivative = derivative.derivative();
            odd = !odd;
        }
        None
    }

    fn sturm(&self) -> Sturm {
        let mut sequence = Vec::new();
        if !self.is_zero() {
            let square_free = self
                .divide(&self.gcd(&self.derivative()))
                .expect("exact gcd");
            let mut a = square_free;
            let mut b = a.derivative();
            sequence.push(a.clone());
            while !b.is_zero() {
                let (_, r) = a.div_rem(&b).expect("nonzero Sturm divisor");
                sequence.push(b.clone());
                a = b;
                b =
                    r.0.last()
                        .map_or_else(Self::zero, |leading| r.scale(&(-leading.abs().recip())));
            }
        }
        Sturm(sequence)
    }

    fn odd_part(&self) -> Option<Self> {
        let mut repeated = self.gcd(&self.derivative());
        let mut simple = self.divide(&repeated)?;
        let mut result = Self::constant(q_one());
        let mut odd = true;
        while simple.0.len() > 1 {
            let gcd = simple.gcd(&repeated);
            if odd {
                result = result.mul(&simple.divide(&gcd)?);
            }
            simple = gcd;
            repeated = repeated.divide(&simple)?;
            odd = !odd;
        }
        Some(result)
    }

    fn nonnegative(&self, lo: &Q, hi: &Q) -> bool {
        if lo == hi {
            return !self.eval(lo).is_negative();
        }
        if self.is_zero() {
            return true;
        }
        // A real root changes the sign exactly when its multiplicity is odd.
        self.side_is_positive(lo, true) == Some(true)
            && self
                .odd_part()
                .is_some_and(|p| p.sturm().count(lo, hi) == 0)
    }

    fn inf_is_positive(&self, positive_inf: bool) -> Option<bool> {
        let leading = self.0.last()?;
        let odd = (self.0.len() - 1) % 2 == 1;
        Some(leading.is_positive() ^ (!positive_inf && odd))
    }

    fn has_sign(&self, range: &Range, strict: bool) -> bool {
        if self.is_zero() {
            return !strict;
        }
        if let (Some(lo), Some(hi)) = (&range.lo, &range.hi)
            && lo == hi
        {
            let at = self.eval(lo);
            return at.is_positive() || (!strict && at.is_zero());
        }
        let first_sign = range.lo.as_ref().map_or_else(
            || self.inf_is_positive(false),
            |lo| self.side_is_positive(lo, true),
        );
        if first_sign != Some(true) {
            return false;
        }
        let all_roots;
        let odd_roots;
        let sturm = if strict {
            if (range.lo_closed && range.lo.as_ref().is_some_and(|lo| self.eval(lo).is_zero()))
                || (range.hi_closed && range.hi.as_ref().is_some_and(|hi| self.eval(hi).is_zero()))
            {
                return false;
            }
            all_roots = self.sturm();
            &all_roots
        } else {
            let Some(odd) = self.odd_part() else {
                return false;
            };
            odd_roots = odd.sturm();
            &odd_roots
        };
        sturm.count_open(range.lo.as_ref(), range.hi.as_ref()) == 0
    }

    fn rational_roots(&self, lo: &Q, hi: &Q) -> Option<BTreeSet<Q>> {
        let mut roots = BTreeSet::new();
        match self.0.as_slice() {
            [] | [_] => {}
            [a, b] => {
                roots.insert(-a / b);
            }
            [a, b, c] => {
                if let Some(sqrt) = exact_sqrt(&(b * b - q_int(4) * a * c)) {
                    roots.insert((-b - &sqrt) / (q_int(2) * c));
                    roots.insert((-b + sqrt) / (q_int(2) * c));
                }
            }
            terms => {
                let mut denominator = num_bigint::BigInt::one();
                for term in terms {
                    let mut a = denominator.clone();
                    let mut b = term.denom().clone();
                    while !b.is_zero() {
                        let remainder = a % &b;
                        a = b;
                        b = remainder;
                    }
                    denominator = denominator / a * term.denom();
                }
                let leading = terms.last()? * denominator;
                let limit = q_one() / (q_int(2) * &leading * leading.abs()).abs();
                let sturm = self.sturm();
                let mut pending = vec![(lo.clone(), hi.clone(), sturm.count(lo, hi), 0)];
                while let Some((lo, hi, count, depth)) = pending.pop() {
                    if count == 0 {
                        continue;
                    }
                    let mid = (&lo + &hi) / q_int(2);
                    if count == 1 && &hi - &lo < limit {
                        if let Some(root) = self.root_convergent(&mid, &lo, &hi) {
                            roots.insert(root);
                        }
                        continue;
                    }
                    if depth >= 512 {
                        return None;
                    }
                    if self.eval(&mid).is_zero() {
                        roots.insert(mid.clone());
                    }
                    let left_count = sturm.count(&lo, &mid);
                    let right_count = sturm.count(&mid, &hi);
                    pending.push((mid.clone(), hi, right_count, depth + 1));
                    pending.push((lo, mid, left_count, depth + 1));
                }
            }
        }
        roots.retain(|root| lo < root && root < hi);
        Some(roots)
    }

    fn root_convergent(&self, midpoint: &Q, lo: &Q, hi: &Q) -> Option<Q> {
        use num_bigint::BigInt;
        // Below the rational-root denominator bound, any rational root is a convergent.
        let mut remaining = midpoint.clone();
        let (mut p_prev, mut p) = (BigInt::zero(), BigInt::one());
        let (mut q_prev, mut q) = (BigInt::one(), BigInt::zero());
        loop {
            let term = remaining.floor().to_integer();
            (p_prev, p) = (p.clone(), &term * p + p_prev);
            (q_prev, q) = (q.clone(), &term * q + q_prev);
            let root = Q::new(p.clone(), q.clone());
            if lo < &root && &root < hi && self.eval(&root).is_zero() {
                return Some(root);
            }
            let fraction = remaining - term;
            if fraction.is_zero() {
                return None;
            }
            remaining = fraction.recip();
        }
    }
}

struct Sturm(Vec<Polynomial>);

impl Sturm {
    fn variations(&self, x: Option<&Q>, from_right: bool) -> usize {
        let mut previous = None;
        let mut changes = 0;
        for sign in self.0.iter().filter_map(|p| match x {
            Some(point) => p.side_is_positive(point, from_right),
            None => p.inf_is_positive(!from_right),
        }) {
            if previous.is_some_and(|p| p != sign) {
                changes += 1;
            }
            previous = Some(sign);
        }
        changes
    }

    fn count_open(&self, lo: Option<&Q>, hi: Option<&Q>) -> usize {
        if lo.zip(hi).is_some_and(|(lo, hi)| lo >= hi) {
            return 0;
        }
        self.variations(lo, true) - self.variations(hi, false)
    }

    fn count(&self, lo: &Q, hi: &Q) -> usize {
        self.count_open(Some(lo), Some(hi))
    }
}

fn nonnegative_when_negative(poly: &Polynomial, filter: &Polynomial, lo: &Q, hi: &Q) -> bool {
    if poly.nonnegative(lo, hi) || filter.nonnegative(lo, hi) {
        return true;
    }
    let sturm = poly.mul(filter).sturm();
    let mut pending = vec![(lo.clone(), hi.clone(), 0)];
    while let Some((lo, hi, depth)) = pending.pop() {
        let negative_near = |x: &Q, right| {
            poly.side_is_positive(x, right) == Some(false)
                && filter.side_is_positive(x, right) == Some(false)
        };
        if negative_near(&lo, true)
            || negative_near(&hi, false)
            || (lo == hi && poly.eval(&lo).is_negative() && filter.eval(&lo).is_negative())
        {
            return false;
        }
        if sturm.count(&lo, &hi) <= 1 {
            continue;
        }
        if depth >= 512 {
            return false;
        }
        let mid = (&lo + &hi) / q_int(2);
        pending.push((mid.clone(), hi, depth + 1));
        pending.push((lo, mid, depth + 1));
    }
    true
}

fn sos_claim(problems: &[Problem], measures: &mut Measures) -> Option<Disposition> {
    let [problem] = problems else { return None };
    let (value, minimum_bound) = match problem.comparison.links.as_slice() {
        [(CmpOp::Ge, rhs)] => (&problem.comparison.first, rhs),
        [(CmpOp::Le, rhs)] => (rhs, &problem.comparison.first),
        _ => return None,
    };
    let bound = minimum_bound.exact()?;
    let [first, second] = problem.bounds.as_slice() else {
        return None;
    };
    let (finite, ray) = if first.range.hi.is_some() {
        (first, second)
    } else {
        (second, first)
    };
    if !ray.range.lo.as_ref().is_some_and(Zero::is_zero) || ray.range.hi.is_some() {
        return None;
    }
    let box_range = finite.range.interval()?;
    let (lo, hi) = (box_range.lo, box_range.hi);
    let ray_atom = Scalar::Variable(ray.symbol.clone());
    if !defined_on(value, &problem.bounds) {
        return None;
    }
    let mut coefficients = [Poly::default(), Poly::default(), Poly::default()];
    for (mut monomial, coefficient) in Ratio::of(value)?.into_poly()?.0 {
        let degree = monomial.remove(&ray_atom).unwrap_or(0);
        coefficients
            .get_mut(degree as usize)?
            .insert(monomial, coefficient);
    }
    let [c, b, a] = coefficients
        .each_ref()
        .map(|p| p.univariate(&finite.symbol));
    let (a, b, c) = (a?, b?, c?);
    let four_a = a.scale(&q_int(4));

    let mut candidates: BTreeSet<Q> = finite.range.probes().into_iter().collect();
    let mut critical = vec![b.clone(), a.clone(), c.derivative()];
    if !a.is_zero() {
        let bb = b.mul(&b);
        let gcd = four_a.gcd(&bb);
        let reduced_den = four_a.divide(&gcd)?;
        let reduced_num = c.mul(&reduced_den).sub(&bb.divide(&gcd)?);
        critical.push(
            reduced_num
                .derivative()
                .mul(&reduced_den)
                .sub(&reduced_num.mul(&reduced_den.derivative())),
        );
    }
    for poly in critical {
        candidates.extend(poly.rational_roots(&lo, &hi)?);
    }

    let mut best: Option<(Q, Q, Q)> = None;
    for x in candidates {
        let (a_x, b_x, c_x) = (a.eval(&x), b.eval(&x), c.eval(&x));
        if a_x.is_negative() || (a_x.is_zero() && b_x.is_negative()) {
            let mut y = q_one();
            for _ in 0..256 {
                let at = (&a_x * &y + &b_x) * &y + &c_x;
                if at < bound {
                    measure(measures, "value", &at);
                    return Some(conflict(
                        EXACT,
                        format!(
                            "{} at {} = {}, {} = {}",
                            q_canonical(&at),
                            finite.name,
                            q_canonical(&x),
                            ray.name,
                            q_canonical(&y)
                        ),
                    ));
                }
                y *= q_int(2);
            }
        }
        let y = if a_x.is_positive() && b_x.is_negative() {
            -&b_x / (q_int(2) * &a_x)
        } else {
            q_zero()
        };
        if !ray.range.contains(&y) {
            continue;
        }
        let at = (&a_x * &y + &b_x) * &y + c_x;
        if best.as_ref().is_none_or(|(value, _, _)| at < *value) {
            best = Some((at, x, y));
        }
    }
    let (minimum, x, y) = best?;
    let height = c.sub(&Polynomial::constant(minimum.clone()));
    let discriminant = four_a.mul(&height).sub(&b.mul(&b));
    let certified = a.nonnegative(&lo, &hi)
        && height.nonnegative(&lo, &hi)
        && nonnegative_when_negative(&discriminant, &b, &lo, &hi);
    if certified {
        measure(measures, "minimum", &minimum);
    }
    if minimum < bound {
        measure(measures, "value", &minimum);
        return Some(conflict(
            EXACT,
            format!(
                "{} at {} = {}, {} = {}",
                q_canonical(&minimum),
                finite.name,
                q_canonical(&x),
                ray.name,
                q_canonical(&y)
            ),
        ));
    }
    certified.then(|| conditional("the attained quadratic minimum meets the declared bound"))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::check::MemoryStore;
    use crate::evaluate::num::q_from_str;
    use crate::syntax::elab::elaborate;
    use crate::syntax::parser::parse;
    use crate::syntax::resolve::resolve_modules;
    use crate::syntax::span::SourceFile;
    use std::fmt::Write as _;

    const ANOMALY: &str = include_str!("../../examples/particle/anomaly_cancellation.plumb");
    const BELL: &str = include_str!("../../examples/quantum/bell_chsh.plumb");
    const LAMB: &str = include_str!("../../examples/quantum/lamb_shift.plumb");
    const THDM: &str = include_str!("../../examples/particle/two_higgs_doublet.plumb");
    const STATIC: &str = include_str!("../../examples/gravity/static_support.plumb");
    const LIV: &str = include_str!("../../examples/gravity/lorentz_violation.plumb");
    const ENTROPY: &str = include_str!("../../examples/gravity/black_hole_entropy.plumb");
    const BAO: &str = include_str!("../../examples/cosmology/desi_bao.plumb");

    fn findings(source: &str) -> BTreeMap<String, Finding> {
        let source = SourceFile::new("claim_test.plumb", source);
        let parsed = parse(&source);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let (resolved, diags) = resolve_modules(&[parsed.module]);
        assert!(diags.is_empty(), "{diags:?}");
        let (program, diags) = elaborate(resolved, &[source], &MemoryStore::default());
        assert!(
            diags
                .iter()
                .all(|d| d.severity != crate::syntax::diag::Severity::Error),
            "{diags:?}"
        );
        program
            .resolved
            .claims
            .iter()
            .filter(|(name, _)| program.resolved.entry_obligations.contains(*name))
            .map(|(name, claim)| (name.clone(), evaluate_claim(&program, claim)))
            .collect()
    }

    fn assert_class(finding: &Finding, expected: &str) {
        assert_eq!(finding.disposition.class_key(), expected, "{finding:?}");
        if expected == "blocked" {
            assert_eq!(finding.execution, ExecutionState::NotRun);
        } else {
            assert_eq!(finding.execution, ExecutionState::Completed);
        }
        for value in finding.measures.values() {
            assert_eq!(q_canonical(&q_from_str(value).unwrap()), *value);
        }
    }

    fn assert_conflict(finding: &Finding, expected: ConflictKind) {
        assert!(
            matches!(&finding.disposition, Disposition::Evaluated { outcome: Outcome::Conflict { kind, method: ANALYTIC, .. } } if *kind == expected),
            "{finding:?}"
        );
    }

    fn assert_unresolved(finding: &Finding, expected: UnresolvedReason) {
        assert!(
            matches!(&finding.disposition, Disposition::Evaluated { outcome: Outcome::Unresolved { reason, .. } } if *reason == expected),
            "{finding:?}"
        );
    }

    fn changed(source: &str, from: &str, to: &str) -> String {
        assert!(source.contains(from), "missing source text {from:?}");
        source.replacen(from, to, 1)
    }

    #[test]
    fn small_claim_measures_keep_relative_precision_and_enclose_both_signs() {
        let results = findings(
            "claim positive : pi * 1e-9 > 0\n  by interval_enclosure\nclaim negative : -pi * 1e-9 > 0\n  by interval_enclosure",
        );
        let positive = Interval::pi().mul(&Interval::point(q_from_str("1e-9").unwrap()));
        assert_class(&results["positive"], "conditional_result");
        assert_conflict(&results["negative"], ENCLOSURE);
        for (name, expected) in [("positive", positive.clone()), ("negative", positive.neg())] {
            let m = &results[name].measures;
            let lo = q_from_str(&m["value.lo"]).unwrap();
            let hi = q_from_str(&m["value.hi"]).unwrap();
            assert!(lo <= expected.lo && hi >= expected.hi);
            assert!(hi - lo < q_from_str("1e-20").unwrap());
        }
    }

    fn checked_math(source: &str) -> BTreeMap<String, Finding> {
        use crate::check::check;
        use crate::syntax::parser::format;
        let file = SourceFile::new("math.plumb", source);
        let canonical = format(&parse(&file).module, &file);
        let formatted = SourceFile::new("math.plumb", canonical);
        let store = MemoryStore::default();
        let report = check(&[file], &store);
        assert!(!report.ir_sha256.is_empty(), "{:?}", report.diagnostics);
        let hash = report.ir_sha256;
        assert_eq!(hash.len(), 64);
        assert_eq!(hash, check(&[formatted], &store).ir_sha256);
        findings(source)
    }

    fn rejects_math(source: &str) {
        let file = SourceFile::new("invalid.plumb", source);
        let report = crate::check::check(&[file], &MemoryStore::default());
        assert!(
            report
                .diagnostics
                .iter()
                .any(|d| d.severity == crate::syntax::diag::Severity::Error)
        );
    }

    #[test]
    fn principal_function_contract() {
        let result = checked_math(
            "claim lower : forall x in [-1,1], cosh(x) >= 1 by interval_enclosure
claim wrong : cosh(0) == 0 by interval_enclosure
claim principal : atan(1) == 45 deg by exact_rational
claim endpoints : acos(-1) - asin(1) == 90 deg by exact_rational
claim outside : asin(2) == 0 deg by interval_enclosure",
        );
        for key in ["lower", "principal", "endpoints"] {
            assert_class(&result[key], "conditional_result");
        }
        assert_class(&result["wrong"], "conflict");
        assert_class(&result["outside"], "unresolved");
        assert!(
            Elementary::Asin
                .jet(&Jet6::var(Interval::from_int(1)))
                .is_none()
        );
        rejects_math("def bad = cosh(1 rad)");
    }

    #[test]
    fn circular_contract() {
        let result = checked_math(
            "claim small : 0.0000048 < sin(1 arcsec) < 0.0000049 by interval_enclosure
claim wrong : sin(1 arcsec) > 0.5 by interval_enclosure
claim axis : sin(90 deg) + cos(0 rad) == 2 by interval_enclosure
claim pole : forall a in [89 deg,91 deg], tan(a) < 100000 by interval_enclosure",
        );
        for key in ["small", "axis"] {
            assert_class(&result[key], "conditional_result");
        }
        assert_class(&result["wrong"], "conflict");
        assert_class(&result["pole"], "unresolved");
        rejects_math("def bad = sin(1)");
    }

    #[test]
    fn scaling_preserves_transcendental_domains_before_cancellation() {
        let f = checked_math(
            "def ident(x : 1) = x
claim pole : forall s in [0,180], invariant ident under (x) -> (x + 0*tan(s*1 deg)) by exact_scaling
claim clear : forall s in [0,20], invariant ident under (x) -> (x + 0*tan(s*1 deg)) by exact_scaling
claim shift : forall s in [0,20], invariant ident under (x) -> (x + sin(s*1 deg)) by exact_scaling",
        );
        assert_class(&f["pole"], "unresolved");
        assert_class(&f["clear"], "conditional_result");
        assert_class(&f["shift"], "conflict");
    }

    #[test]
    fn guarded_rewrite_contract() {
        let result = checked_math(
            "claim inverse : forall x in (0,3], exp(ln(x)) == x by exact_symbolic
claim logexp : forall x in (-inf,inf), ln(exp(x)) == x by exact_symbolic
claim power : forall x in (0,3], ln(x^3) == 3 * ln(x) by exact_symbolic
claim squared : forall x in [0,3], sqrt(x)^2 == x by exact_symbolic
claim root : forall x in [-2,2], sqrt(x^2) == abs(x) by exact_symbolic
claim wrong : forall x in [1,3], exp(ln(x)) == x + 1 by exact_symbolic
claim crossing : forall x in [-2,2], ln(x^2) == 2*ln(x) by exact_symbolic
claim negative : forall x in [-2,2], sqrt(x)^2 == x by exact_symbolic
claim singular : forall x in [0,2], sqrt(x)^(-2) * x == 1 by exact_symbolic
claim malformed : exp(1,2) > 0 by exact_symbolic",
        );
        for key in ["inverse", "logexp", "power", "squared", "root"] {
            assert_class(&result[key], "conditional_result");
        }
        assert_class(&result["wrong"], "conflict");
        for key in ["crossing", "negative", "singular", "malformed"] {
            assert_class(&result[key], "unresolved");
        }
    }

    #[test]
    fn derivative_contract() {
        let result = checked_math(
            "def slope(u : 1) = deriv(u,u^2)
def mixed(x : 1, y : 1) = deriv(y, deriv(x,x^2 * y^3))
def alias(x : 1) = let y = x*x in deriv(x,y)
def kink(x : 1) = deriv(x,abs(x))
def corner(x : 1) = deriv(x,if x < 0 then -x else x)
def hole(x : 1) = deriv(x,x/x)
def moving(x : 1) = deriv(x,integral(z in range(0,x),exp(z)))
def area(x : 1) = deriv(x,integral(z in range(0,x),z^2))
claim correct : slope(3) == 6 by exact_rational
claim wrong : slope(3) == 9 by exact_rational
claim integrated : area(3) == 9 by exact_rational
claim partial : mixed(2,3) == 108 by exact_rational
claim aliased : alias(3) == 6 by exact_rational
claim angle : forall a in [0 deg,20 deg], deriv(a,sin(a)) * 1 rad == cos(a) by exact_symbolic
claim at_kink : kink(0) == 0 by interval_enclosure
claim at_corner : corner(0) == 1 by interval_enclosure
claim at_hole : hole(0) == 0 by exact_symbolic
claim unsupported : moving(1) == exp(1) by interval_enclosure",
        );
        for k in ["correct", "integrated", "partial", "aliased", "angle"] {
            assert_class(&result[k], "conditional_result");
        }
        assert_class(&result["wrong"], "conflict");
        for k in ["at_kink", "at_corner", "at_hole", "unsupported"] {
            assert_class(&result[k], "unresolved");
        }
        rejects_math("def bad(x : 1) = let y = x in deriv(y,y)");
        rejects_math("def bad = deriv(3,2)");
    }

    #[test]
    fn piecewise_contract() {
        let result = checked_math(
            "def root(x : 1) = if x >= 0 then sqrt(x) else sqrt(-x)
claim on_box : forall x in [-4,9], 0 <= root(x) <= 3 by interval_enclosure
claim boundary : (if 0 < 0 then 2 else 1) == 2 by exact_rational",
        );
        assert_class(&result["on_box"], "conditional_result");
        assert_class(&result["boundary"], "conflict");
        rejects_math("def bad = if 1 then 1 else 2");
        rejects_math("def bad = if 1 < 2 then 1 deg else 2 m");
    }

    #[test]
    fn lets_share_values_in_each_numeric_environment() {
        let mut body = String::from("let y0 = sin(x) in ");
        for n in 1..=26 {
            write!(body, "let y{n} = y{} + y{} in ", n - 1, n - 1).unwrap();
        }
        let source = format!(
            "claim doubled : forall x in [0 deg,90 deg], ({body}y26) <= 67108864 by interval_enclosure"
        );
        assert_class(&checked_math(&source)["doubled"], "conditional_result");
    }

    #[test]
    fn let_contract() {
        let result = checked_math("def outer = 3
claim shadow : (let outer = outer + 1 in let outer = outer * outer in outer + outer) == 32 by exact_rational
claim unused : (let y = 1 / 0 in 7) == 7 by exact_rational
claim wrong : (let y = 2 in y * y) == 8 by exact_rational");
        for key in ["shadow", "unused"] {
            assert_class(&result[key], "conditional_result");
        }
        assert_class(&result["wrong"], "conflict");
        rejects_math("def bad = let y = y in y");
        rejects_math("def bad = let y = 1 deg in y + 3 m");
    }

    #[test]
    fn degree_contract() {
        let result = checked_math(
            "claim degree : 1 deg == 3600 arcsec by exact_rational
claim wrong : 1 deg == 60 arcsec by exact_rational
claim halfturn : 180 deg == pi * 1 rad by exact_symbolic
claim angles : forall a in [0 deg, 90 deg], a >= 0 deg by exact_symbolic",
        );
        for key in ["degree", "halfturn", "angles"] {
            assert_class(&result[key], "conditional_result");
        }
        assert_class(&result["wrong"], "conflict");
        rejects_math("def bad = exp(1 deg)");
    }

    #[test]
    fn parsec_is_the_transcendental_iau_unit() {
        let results = findings(
            "def distance_from_mu(mu : mag) : Mpc = 10^((mu - 25 mag) / (5 mag)) * 1 Mpc
claim rounded : 1 pc == 30856775814913673 m
  by interval_enclosure
claim above : 30856775814913672 m < 1 pc
  by interval_enclosure
claim below : 1 pc < 30856775814913673 m
  by interval_enclosure
claim iau_strict : (648000 / pi * 149597870700 m) < 1 pc
  by interval_enclosure
claim iau_equal : 648000 / pi * 149597870700 m == 1 pc
  by exact_symbolic
claim mega : 1 Mpc == 1000000 pc
  by exact_rational
claim ladder : distance_from_mu(25 mag) == 1 Mpc
  by exact_rational
claim hubble : 70 km/s/Mpc * 1 Mpc == 70 km/s
  by exact_rational
claim ratio : 7.576 Mpc / 1 Mpc == 7.576
  by exact_rational
",
        );
        assert_conflict(&results["rounded"], ENCLOSURE);
        for name in [
            "above",
            "below",
            "iau_equal",
            "mega",
            "ladder",
            "hubble",
            "ratio",
        ] {
            assert_class(&results[name], "conditional_result");
        }
        assert_unresolved(&results["iau_strict"], UnresolvedReason::BoundTooLoose);
        assert_eq!(results["ratio"].measures["value"], "947/125");
    }

    #[test]
    fn exact_rational_folds_are_data_driven() {
        let baseline = findings(ANOMALY);
        assert_eq!(baseline["su2_global_parity"].measures["residual"], "0");
        for result in baseline.values() {
            assert_class(result, "conditional_result");
            assert!(result.assumptions.contains("math.left_handed_weyl_basis"));
        }
        let flipped = findings(&changed(
            ANOMALY,
            "| e_R_c => 1, 1, 0, 0, 0, 1",
            "| e_R_c => 1, 1, 0, 0, 0, -1",
        ));
        let charge = &flipped["grav_u1"];
        assert_conflict(charge, EXACT);
        assert_eq!(charge.measures["value"], "-2");
        assert_class(&flipped["su2_su2_u1"], "conditional_result");

        let renamed = ANOMALY
            .replace("sm_generation", "species")
            .replace("grav_u1", "charge_sum")
            .replace("f[", "field[")
            .replace("sum(f in", "sum(field in");
        assert_class(&findings(&renamed)["charge_sum"], "conditional_result");
    }

    #[test]
    fn bell_enumeration_radicals_and_strict_enclosures() {
        let baseline = findings(BELL);
        for result in baseline.values() {
            assert_class(result, "conditional_result");
        }
        assert_eq!(baseline["local_realism_bound"].measures["value"], "2");
        let plus = findings(&changed(BELL, "e10 - e11", "e10 + e11"));
        assert_conflict(&plus["local_realism_bound"], EXACT);
        assert_eq!(plus["local_realism_bound"].measures["value"], "4");
        let classical = findings(&changed(
            BELL,
            "def chsh_max = 2 * sqrt(2)",
            "def chsh_max = 2",
        ));
        assert_conflict(&classical["tsirelson_saturated"], EXACT);
        assert_conflict(&classical["tsirelson_exceeds_local"], ENCLOSURE);
    }

    #[test]
    fn exact_witness_and_attained_polynomial_minimum() {
        let baseline = findings(THDM);
        let witness = &baseline["curved_path_unbounded"];
        assert_conflict(witness, EXACT);
        assert_eq!(witness.measures["value"], "-11");
        for name in [
            "path_on_light_cone",
            "control_marginal_criterion",
            "control_bounded_below",
        ] {
            assert_class(&baseline[name], "conditional_result");
        }
        assert_eq!(
            baseline["control_bounded_below"].measures["minimum"],
            "-1/4"
        );

        let flipped = findings(&changed(THDM, "= -2 * t", "= 2 * t"));
        assert_unresolved(
            &flipped["curved_path_unbounded"],
            UnresolvedReason::OptimizerInconclusive,
        );
        assert_eq!(flipped["curved_path_unbounded"].measures["value"], "13");
        assert_class(&flipped["path_on_light_cone"], "conditional_result");
        let outside = findings(&changed(THDM, "witness t = 6", "witness t = -1"));
        assert!(matches!(
            &outside["curved_path_unbounded"].disposition,
            Disposition::Blocked {
                reason: RefusalReason::DomainViolation,
                ..
            }
        ));
        let tight = findings(&changed(THDM, ">= -1 / 4", ">= -1 / 5"));
        assert_conflict(&tight["control_bounded_below"], EXACT);
        assert_eq!(tight["control_bounded_below"].measures["minimum"], "-1/4");
        assert_eq!(tight["control_bounded_below"].measures["value"], "-1/4");
        let loose = findings(&changed(THDM, ">= -1 / 4", ">= -100"));
        assert_eq!(loose["control_bounded_below"].measures["minimum"], "-1/4");
    }

    #[test]
    fn quadratic_minimum_can_occur_at_a_non_probe_critical_point() {
        let source = "claim generic : forall x in [-1, 1], forall y in [0, inf), (y - 3/7)^2 + (x - 2/7)^4 - 1/9 >= -1/9\n  by sos_certificate";
        let result = &findings(source)["generic"];
        assert_class(result, "conditional_result");
        assert_eq!(result.measures["minimum"], "-1/9");

        let source = "claim generic : forall x in [-1, 1], forall y in [0, inf), y^2 + x * y + x^2 >= 0\n  by sos_certificate";
        let result = &findings(source)["generic"];
        assert_class(result, "conditional_result");
        assert_eq!(result.measures["minimum"], "0");
    }

    #[test]
    fn finite_bound_covers_the_removable_dirac_endpoint() {
        let baseline = findings(LAMB);
        assert_class(&baseline["dirac_recovers_bohr"], "conditional_result");
        assert_eq!(baseline["dirac_recovers_bohr"].measures["bound"], "1/3");
        assert_class(&baseline["dirac_2s_2p_degenerate"], "conditional_result");

        let narrowed = findings(&changed(LAMB, "<= alpha^2 / (1 - alpha^2)", "<= alpha^4"));
        assert_conflict(&narrowed["dirac_recovers_bohr"], ENCLOSURE);
        let split = findings(&changed(
            LAMB,
            "E_D(n, j + 1 / 2, alpha)",
            "E_D(n, j + 1 / 2 + l, alpha)",
        ));
        assert_conflict(&split["dirac_2s_2p_degenerate"], EXACT);
    }

    #[test]
    fn static_support_certifies_envelope_and_validates_yukawa_witness() {
        let baseline = findings(STATIC);
        let gr = &baseline["gr_static_support"];
        assert_class(gr, "conditional_result");
        assert!(gr.measures.contains_key("bound.lo"));
        assert_class(&baseline["lapse_static_support"], "conditional_result");
        let yukawa = &baseline["yukawa_finite_conflict"];
        assert_conflict(yukawa, ENCLOSURE);
        let lo = q_from_str(&yukawa.measures["value.lo"]).unwrap();
        let hi = q_from_str(&yukawa.measures["value.hi"]).unwrap();
        assert!(lo > q_rat(7, 100) && hi < q_rat(8, 100));
        let steeper = findings(&changed(STATIC, "= (1 - x)^(-1 / 2)", "= (1 - x)^(-1)"));
        assert_conflict(&steeper["gr_static_support"], ENCLOSURE);
        let weaker = findings(&changed(
            STATIC,
            "alpha = 1 / 10, lambda_rg",
            "alpha = 1 / 1000, lambda_rg",
        ));
        assert_unresolved(
            &weaker["yukawa_finite_conflict"],
            UnresolvedReason::BoundTooLoose,
        );
        assert!(
            weaker["yukawa_finite_conflict"]
                .measures
                .contains_key("value.hi")
        );
    }

    #[test]
    fn liv_residual_and_exact_quadrature_use_bound_si_parameters() {
        let baseline = findings(LIV);
        assert_class(&baseline["liv_ir_residual"], "conditional_result");
        assert_class(&baseline["liv_kernel_oracle"], "conditional_result");
        assert_eq!(
            baseline["liv_kernel_oracle"].measures["value"],
            "2000000000000000000/3"
        );
        let flip = findings(&changed(LIV, "sqrt(1 - s_n", "sqrt(1 + s_n"));
        assert_conflict(&flip["liv_ir_residual"], EXACT);
        let wrong_integral = findings(&changed(
            LIV,
            "== 3 / (2 * liv_dispersion.H0)",
            "== 1 / liv_dispersion.H0",
        ));
        assert_conflict(&wrong_integral["liv_kernel_oracle"], EXACT);
    }

    #[test]
    fn scaling_checks_each_arm_and_expands_siblings() {
        assert_class(&findings(BAO)["free_ruler_scaling"], "conditional_result");
        let mutated = findings(&changed(
            BAO,
            "c * I_flat(z, Omega_m) / (H0 * r_d)",
            "c * I_flat(z, Omega_m) / (H0 * r_d) * (r_d / (1 Mpc))",
        ));
        assert_conflict(&mutated["free_ruler_scaling"], EXACT);
        let mutated = findings(&changed(
            BAO,
            "(z * d_m_over_r_d(z)^2 * d_h_over_r_d(z))^(1 / 3)",
            "(z * d_m_over_r_d(z)^2 * d_h_over_r_d(z))^(1 / 3) * (r_d / (1 Mpc))",
        ));
        assert_conflict(&mutated["free_ruler_scaling"], EXACT);
    }

    const FLAT_DEFS: &str = "
def I_ruler(z : Dimensionless, Omega_m : Dimensionless, r_d : Mpc) = integral(u in range(0, z), r_d / (1 Mpc) / E_flat(u, Omega_m))
def I_rate(z : Dimensionless, Omega_m : Dimensionless, H0 : km/s/Mpc) = integral(u in range(0, z), H0 / (1 km/s/Mpc) / E_flat(u, Omega_m))
def I_product(z : Dimensionless, Omega_m : Dimensionless, H0 : km/s/Mpc, r_d : Mpc) = integral(u in range(0, z), H0 * r_d / (1 km/s) / E_flat(u, Omega_m))
";

    fn with_flat_defs(arm: &str) -> String {
        let source = format!("{BAO}{FLAT_DEFS}");
        changed(&source, "c * I_flat(z, Omega_m) / (H0 * r_d)", arm)
    }

    #[test]
    fn scaling_treats_integrals_free_of_scaled_symbols_as_invariant_atoms() {
        let source = format!("{BAO}{FLAT_DEFS}");
        let program = {
            let file = SourceFile::new("claim_test.plumb", source.as_str());
            let (resolved, _) = resolve_modules(&[parse(&file).module]);
            elaborate(resolved, &[file], &MemoryStore::default()).0
        };
        let expand = Expand {
            share_lets: false,
            program: &program.resolved,
            bindings: Symbols::new(),
            nodes: Cell::new(MAX_LOWERING_NODES),
            definitions: Cell::new(MAX_DEF_EXPANSIONS),
        };
        let target = parse_expr(&SourceFile::new(
            "target.plumb",
            "flat_flrw_free_ruler.bao_ratios",
        ))
        .0;
        let ExprKind::Name(target) = target.kind else {
            panic!("expected a name");
        };
        let outputs = scaling_outputs(&expand, &target, Symbols::new()).unwrap();
        assert!(outputs[0].1.contains_integral(), "{:?}", outputs[0]);

        assert_class(
            &findings(&source)["free_ruler_scaling"],
            "conditional_result",
        );
    }

    #[test]
    fn scaling_probes_integrals_that_read_a_scaled_symbol() {
        for arm in [
            "c * I_ruler(z, Omega_m, r_d) / (H0 * r_d)",
            "c * I_rate(z, Omega_m, H0) / (H0 * r_d)",
        ] {
            let result = findings(&with_flat_defs(arm));
            assert_conflict(&result["free_ruler_scaling"], EXACT);
        }
        let invariant_product = findings(&with_flat_defs(
            "c * I_product(z, Omega_m, H0, r_d) / (H0 * r_d)",
        ));
        assert_unresolved(
            &invariant_product["free_ruler_scaling"],
            UnresolvedReason::OptimizerInconclusive,
        );
    }

    #[test]
    fn asymptotic_ratio_requires_the_bounded_remainder_premise() {
        let baseline = findings(ENTROPY);
        let name = "area_law_recovered";
        assert_class(&baseline[name], "conditional_result");
        assert_eq!(baseline[name].measures["limit"], "1");
        let fifth = findings(&changed(ENTROPY, "x / 4 + c_log", "x / 5 + c_log"));
        assert_conflict(&fifth[name], EXACT);
        assert_eq!(fifth[name].measures["limit"], "4/5");
        let no_premise = changed(ENTROPY, "  assuming math.bounded_remainder\n", "");
        let blocked = findings(&no_premise);
        assert_class(&blocked[name], "blocked");
        assert!(matches!(
            &blocked[name].disposition,
            Disposition::Blocked {
                reason: RefusalReason::MissingAssumption,
                ..
            }
        ));
        let linear = findings(&changed(&no_premise, "+ R(x)", "+ x"));
        assert_conflict(&linear[name], EXACT);
        assert_eq!(linear[name].measures["limit"], "5");
    }

    #[test]
    fn symbolic_identity_handles_seeded_polynomials_and_radical_fields() {
        for seed in 1..=32 {
            let (a, b) = (seed - 17, (seed * 13 % 19) - 7);
            let source = format!(
                "def affine(u : Dimensionless) = ({a}) * u + ({b})\nclaim identity : forall x in [-1, 1], affine(x)^2 == ({a})^2 * x^2 + 2 * ({a}) * ({b}) * x + ({b})^2\n  by exact_symbolic"
            );
            assert_class(&findings(&source)["identity"], "conditional_result");
            let broken = changed(&source, &format!("+ ({b})^2"), &format!("+ ({b})^2 + 1"));
            assert_conflict(&findings(&broken)["identity"], EXACT);
        }
        let source = r#"claim radicals : 1 / sqrt(2) + sqrt(8) == 5 * sqrt(2) / 2
  by exact_symbolic

claim rational_function : forall x in [0, inf), (x * sqrt(x / (1 + x)))^2 == x^3 / (1 + x)
  by exact_symbolic

claim undefined_identity : forall x in [0, inf), x / x == 1
  by exact_symbolic
"#;
        let result = findings(source);
        assert_class(&result["radicals"], "conditional_result");
        assert_class(&result["rational_function"], "conditional_result");
        assert_class(&result["undefined_identity"], "unresolved");
    }

    #[test]
    fn exact_quadrature_integrates_each_monomial_with_oriented_limits() {
        let source = r#"def integrate(lo : Dimensionless, hi : Dimensionless) =
  integral(u in range(lo, hi), u^4 + 2 * u - 1)

claim reverse : integrate(2, -1) == -33/5
  by exact_quadrature

claim singular : integral(u in range(-1, 1), u / u) == 2
  by exact_quadrature
"#;
        let result = findings(source);
        assert_class(&result["reverse"], "conditional_result");
        assert_eq!(result["reverse"].measures["value"], "-33/5");
        assert_class(&result["singular"], "unresolved");
    }

    #[test]
    fn certified_quadrature_separates_nearby_values() {
        let source = r#"theory flat_flrw {
  Omega_m : Dimensionless
  def E(z : Dimensionless) = sqrt(Omega_m * (1 + z)^3 + 1 - Omega_m)
  def distance(z_s : Dimensionless) = integral(z in range(0, z_s), 1 / E(z))
}

claim eds : flat_flrw.distance(3) == 1
  at Omega_m = 1
  by certified_quadrature

claim empty : flat_flrw.distance(2) == 2
  at Omega_m = 0
  by certified_quadrature

claim close : abs(flat_flrw.distance(1) - 0.7714270664) <= 1e-9
  at Omega_m = 0.3
  by certified_quadrature
"#;
        let baseline = findings(source);
        for result in baseline.values() {
            assert_class(result, "conditional_result");
        }
        assert_eq!(baseline["empty"].measures["value.lo"], "2");
        assert_eq!(baseline["empty"].measures["value.hi"], "2");
        assert!(
            matches!(&baseline["eds"].disposition, Disposition::Evaluated { outcome: Outcome::ConditionalResult { detail, .. } } if detail.contains("enclosures overlap"))
        );
        let separation =
            q_from_str(&baseline["eds"].measures["equality.0.max_separation"]).unwrap();
        let tolerance = q_from_str(&baseline["eds"].measures["equality.0.tolerance"]).unwrap();
        assert!(separation > q_zero() && separation <= tolerance);
        let lo = q_from_str(&baseline["eds"].measures["value.lo"]).unwrap();
        let hi = q_from_str(&baseline["eds"].measures["value.hi"]).unwrap();
        assert!(lo <= q_one() && hi >= q_one() && hi - lo <= q_rat(1, 1_000_000_000));
        let bad = findings(&changed(source, "0.7714270664", "0.7714270684"));
        assert_conflict(&bad["close"], ENCLOSURE);
        let bad = findings(&changed(
            source,
            "distance(3) == 1",
            "distance(3) == 101/100",
        ));
        assert_conflict(&bad["eds"], ENCLOSURE);
    }

    #[test]
    fn quantifier_alternation_requires_more_than_a_point_witness() {
        let result = findings(
            r#"claim mixed_witness : exists x in [0, 1], forall y in [0, 1], y == x
  witness x = 0, y = 0
  by exact_witness

claim mixed_symbolic : forall x in [0, 1], exists y in [0, 1], y == x
  by exact_symbolic

claim existential : exists x in [0, 1], exists y in [0, 1], y == x
  witness x = 0, y = 0
  by exact_witness
"#,
        );
        for claim in ["mixed_witness", "mixed_symbolic"] {
            assert_unresolved(&result[claim], UnresolvedReason::OptimizerInconclusive);
        }
        assert_class(&result["existential"], "conditional_result");
    }

    #[test]
    fn bounded_remainder_requires_an_affirmative_constant_bound() {
        let baseline = r#""|R(x)| <= M_R for all x >= X_0.""#;
        let name = "area_law_recovered";
        for rejected in [
            r#""|R(x)| <= x""#,
            r#""|R(x)| <= x^2""#,
            r#""We do NOT assume |R(x)| <= M_R""#,
            r#""The remainder R is bounded by x beyond X_0.""#,
            r#""The remainder is bounded by M_R.""#,
            r#""|R(x)| <= M_R for all x <= X_0.""#,
            r#""Unrestricted R, despite |R(x)| <= M_R.""#,
            r#""""#,
            "",
        ] {
            let source = changed(ENTROPY, baseline, rejected);
            assert!(
                matches!(
                    findings(&source)[name].disposition,
                    Disposition::Blocked {
                        reason: RefusalReason::MissingAssumption,
                        ..
                    }
                ),
                "{rejected}"
            );
        }
        for accepted in [
            r#""The remainder R is bounded by M_R beyond X_0.""#,
            r#""|R(x)| ≤ 2 * M_R + 1 for all x >= X_0.""#,
        ] {
            assert_class(
                &findings(&changed(ENTROPY, baseline, accepted))[name],
                "conditional_result",
            );
        }
    }

    #[test]
    fn scaling_checks_closed_zero_and_uses_the_flat_expansion_rate() {
        let result = findings(
            r#"import std.cosmology
def identity(x : Dimensionless) = x
def quotient(x : Dimensionless) = x / x
def rate(x : Dimensionless) = E_flat(0, x)

claim closed_zero : forall s in [0, 3], invariant identity under (x) -> (x * s / s)
  by exact_scaling

claim open_zero : forall s in (0, 3], invariant identity under (x) -> (x * s / s)
  by exact_scaling

claim output_zero : forall s in [0, 3], invariant quotient under (x) -> (x * s)
  by exact_scaling

claim flat_rate : forall s in [0, 3], invariant rate under (x) -> (x * s)
  by exact_scaling
"#,
        );
        for claim in ["closed_zero", "output_zero"] {
            assert!(matches!(
                result[claim].disposition,
                Disposition::Blocked {
                    reason: RefusalReason::DomainViolation,
                    ..
                }
            ));
        }
        assert_class(&result["open_zero"], "conditional_result");
        assert_class(&result["flat_rate"], "conditional_result");
    }

    #[test]
    fn scaling_probes_share_values_for_equal_opaque_arguments() {
        let scaled = BTreeSet::new();
        let mut probe = ScalingProbe {
            values: BTreeMap::new(),
            functions: BTreeMap::new(),
            seed: 2,
            scaled: &scaled,
            atoms: BTreeMap::new(),
            bound: Vec::new(),
        };
        let function = Function::Parameter("theory".into(), "f".into());
        let sqrt = |n| Scalar::builtin("sqrt", vec![Scalar::int(n)]);
        let first = probe.opaque(&function, &[sqrt(8)]).unwrap();
        let equivalent = Scalar::binary(BinOp::Mul, Scalar::int(2), sqrt(2));
        assert_eq!(probe.opaque(&function, &[equivalent]), Some(first.clone()));
        assert_ne!(probe.opaque(&function, &[sqrt(3)]), Some(first));
    }

    #[test]
    fn certified_quadrature_resolves_si_scale_integrals() {
        // Comoving distance to z = 1 in metres: c / H0 ~ 1.3e26 m, times 0.7714270664.
        let source = r#"theory flat_flrw {
  Omega_m : Dimensionless
  H0 : Hz
  def E(z : Dimensionless) = sqrt(Omega_m * (1 + z)^3 + 1 - Omega_m)
  def distance(z_s : Dimensionless) = integral(z in range(0, z_s), c / H0 / E(z))
}

claim metres : abs(flat_flrw.distance(1) - 1.0194754e26 m) <= 1e19 m
  at Omega_m = 0.3, H0 = 2.2685e-18 Hz
  by certified_quadrature
"#;
        let baseline = findings(source);
        assert_class(&baseline["metres"], "conditional_result");
        let lo = q_from_str(&baseline["metres"].measures["value.lo"]).unwrap();
        let hi = q_from_str(&baseline["metres"].measures["value.hi"]).unwrap();
        assert!(lo > q_from_str("1.0194e26").unwrap());
        assert!(&hi - &lo <= &hi * q_from_str("1e-11").unwrap());

        let shifted = findings(&changed(source, "1.0194754e26 m", "1.0194854e26 m"));
        assert_conflict(&shifted["metres"], ENCLOSURE);
        // An integrand with a pole on the range is not enclosed at any scale.
        let singular = findings(&changed(source, "c / H0 / E(z)", "c / H0 / (z - 1/2)"));
        assert_class(&singular["metres"], "unresolved");
    }

    const UNITS: &str = r#"claim joule : 1 J == 1 N * 1 m
  by exact_rational
claim watt_second : 1 W * 1 s == 1 kg*m^2/s^2
  by exact_rational
claim pascal : 1 Pa * 1 m^3 == 1 J
  by exact_rational
claim coulomb : 1 C == 1 A * 1 s
  by exact_rational
claim volt : 1 V * 1 A == 1 W
  by exact_rational
claim ohm : 1 Ohm * 1 A == 1 V
  by exact_rational
claim tesla : 1 T * 1 A * 1 m == 1 N
  by exact_rational
claim electronvolt : 1 eV == 1.602176634e-19 C * 1 V
  by exact_rational
claim thermal_energy : k_B * 300 K == 4.141947e-21 J
  by exact_rational
claim molar_gas_constant : k_B * 6.02214076e23 / (1 mol) == 8.31446261815324 J/mol/K
  by exact_rational
claim small_lengths : 1 cm + 1 nm == 0.010000001 m
  by exact_rational
claim gram : 1000 g == 1 kg
  by exact_rational
claim gigayear : 1 Gyr == 1e9 yr
  by exact_rational
claim solar_mass_parameter : G * 1 Msun == 1.3271244e20 m^3/s^2
  by exact_rational
claim radian : 1 rad * 1 AU == 1 pc * 1 arcsec
  by exact_rational
claim parallax_distance : 1 AU / (1 mas / (1 rad)) == 1 kpc
  by exact_rational
claim full_turn : abs(2 * pi * 1 rad - 1296000 arcsec) <= 1e-12 arcsec
  by interval_enclosure
"#;

    #[test]
    fn broader_physical_units_convert_exactly() {
        let baseline = findings(UNITS);
        assert_eq!(baseline.len(), 17);
        for (name, result) in &baseline {
            assert_eq!(
                result.disposition.class_key(),
                "conditional_result",
                "{name}: {result:?}"
            );
        }
        for (from, to, claim) in [
            ("1 N * 1 m", "1 N * 1 cm", "joule"),
            ("== 1 A * 1 s", "== 1 A * 1 yr", "coulomb"),
            ("300 K", "301 K", "thermal_energy"),
            ("1000 g", "1001 g", "gram"),
            ("1e9 yr", "1e9 d", "gigayear"),
            ("1.3271244e20", "1.3271245e20", "solar_mass_parameter"),
            ("== 1 pc * 1 arcsec", "== 1 pc * 1 mas", "radian"),
            ("== 1 kpc", "== 1 pc", "parallax_distance"),
        ] {
            let wrong = findings(&changed(UNITS, from, to));
            assert_conflict(&wrong[claim], EXACT);
        }
        let wrong = findings(&changed(UNITS, "1296000 arcsec", "1296001 arcsec"));
        assert_conflict(&wrong["full_turn"], ENCLOSURE);
    }

    #[test]
    fn mismatched_physical_dimensions_are_refused() {
        for (from, to) in [
            ("1 J == 1 N * 1 m", "1 J == 1 N + 1 m"),
            ("1 C == 1 A * 1 s", "1 C + 1 A == 1 A * 1 s"),
            ("1 V * 1 A == 1 W", "1 V * 1 A - 1 Ohm == 1 W"),
            ("k_B * 300 K ==", "k_B * 300 K + 1 mol =="),
            ("1 rad * 1 AU ==", "1 rad * 1 AU + 1 AU =="),
            ("1 T * 1 A * 1 m == 1 N", "1 T * 1 A * 1 m + 1 Pa == 1 N"),
        ] {
            let report = crate::check::check(
                &[SourceFile::new("units.plumb", changed(UNITS, from, to))],
                &MemoryStore::default(),
            );
            let codes: Vec<_> = report.diagnostics.iter().map(|d| d.code).collect();
            assert_eq!(
                codes,
                [crate::syntax::diag::Code::DimensionMismatch],
                "{to}"
            );
            assert!(report.findings.is_empty());
        }
    }

    #[test]
    fn quadrature_without_an_integral_needs_an_exact_equality() {
        let result = findings(
            r#"claim approximation : sqrt(2) == 1.4142135623730950488016887
  by certified_quadrature

claim algebraic_identity : sqrt(8) == 2 * sqrt(2)
  by certified_quadrature
"#,
        );
        assert!(matches!(
            result["approximation"].disposition.class_key(),
            "conflict" | "unresolved"
        ));
        assert_class(&result["algebraic_identity"], "conditional_result");
    }

    #[test]
    fn every_accept_clause_must_hold() {
        let result = findings(
            r#"claim rejected : 1 == 1
  accept 2 <= 3
  accept 0 == 1
  accept 4 == 4
  by exact_rational

claim accepted : 1 == 1
  accept 2 <= 3
  accept 4 == 4
  by exact_rational
"#,
        );
        assert_conflict(&result["rejected"], EXACT);
        assert_class(&result["accepted"], "conditional_result");
    }

    #[test]
    fn oversized_expressions_decline_cleanly() {
        let mut source = String::from("def a0(x : Dimensionless) = x\n");
        for n in 1..=34 {
            let prev = n - 1;
            writeln!(
                source,
                "def a{n} (x : Dimensionless) = a{prev}(x) + a{prev}(x)"
            )
            .unwrap();
        }
        source.push_str("def p0(x : Dimensionless) = x\n");
        for n in 1..=8 {
            let prev = n - 1;
            writeln!(source, "def p{n} (x : Dimensionless) = p{prev}(x)^64").unwrap();
        }
        source.push_str(
            r#"claim expansion : forall x in [0, 1], a34(x) >= 0
  by exact_symbolic

claim polynomial : forall a in [0, 1], forall b in [0, 1], forall c in [0, 1], forall d in [0, 1], forall e in [0, 1], forall f in [0, 1], forall g in [0, 1], forall h in [0, 1], (a+b+c+d+e+f+g+h)^200 >= 0
  by exact_symbolic

claim exponent : exp(1e9) > 0
  by interval_enclosure

claim numeric_power : p8(2) > 0
  by exact_rational

claim exp_in_integral : integral(x in range(0, 1), exp(x + 1e9)) > 0
  by certified_quadrature
"#,
        );
        for result in findings(&source).values() {
            assert_class(result, "unresolved");
        }
        let atoms = ('a'..='h').map(|c| Scalar::Variable(c.to_string()));
        let sum = Scalar::balanced(BinOp::Add, atoms.collect()).unwrap();
        let poly = Ratio::of(&sum).unwrap().into_poly().unwrap();
        assert!(poly.pow(16).is_none());
    }

    #[test]
    fn large_symbolic_table_fold_is_stack_safe() {
        let mut source = String::from("table data_rows (v)\n");
        for i in 0..60_000 {
            writeln!(source, "  | r{i} => 1").unwrap();
        }
        source.push_str(
            r#"claim total : forall x in [0, 1], sum(row in data_rows, row["v"] * x) == 60000 * x
  by exact_symbolic
"#,
        );
        assert_class(&findings(&source)["total"], "conditional_result");
    }
}
