use crate::domain::{
    AssumptionKind, AssumptionLedger, ConflictKind, Disposition, EvidenceMethod, ExecutionState,
    Finding, Outcome, PremiseAdmissibility, RefusalReason, UnassessedReason, UnresolvedReason,
};
use crate::evaluate::ledger::collect_claim_ledger;
use crate::evaluate::num::{
    Elementary, Interval, Jet6, Q, QuadTolerance, UnitScale, pc_pi_metres, pc_si_interval,
    q_canonical, q_from_decimal, q_int, q_mod, q_one, q_pow_i32, q_rat, q_zero, quadrature,
    type_arg_scale, unit_scale,
};
use crate::syntax::ast::{
    Arg, BinOp, CmpOp, Domain, Expr, ExprKind, Goal, Judge, Param, Path, Prop, Type, UnOp, Verb,
};
use crate::syntax::ir::{
    ElaboratedProgram, ResolvedBridge, ResolvedClaim, ResolvedProgram, TypedTable,
};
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
    let mut assumptions = collect_claim_ledger(program, claim);
    let mut measures = BTreeMap::new();
    let checker = Checker {
        program: &program.resolved,
        typed_tables: &program.typed_tables,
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
        } => {
            super::ledger::record_conflict_bindings(&claim.name, &claim.judges, &mut assumptions);
            (
                ExecutionState::Completed,
                PremiseAdmissibility::Witnessed {
                    witness: witness.clone(),
                },
            )
        }
        Disposition::Evaluated { .. } => {
            (ExecutionState::Completed, PremiseAdmissibility::Unchecked)
        }
        _ => (ExecutionState::NotRun, PremiseAdmissibility::Unchecked),
    };
    Finding {
        obligation_id: claim.name.clone(),
        observed: Vec::new(),
        execution,
        premise_admissibility,
        disposition,
        assumptions,
        active_biases: Vec::new(),
        checker_id: Some(claim.method.name.text.clone()),
        bridge_id: None,
        measures,
        assumption_hitting_sets: None,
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
    rows: BTreeMap<String, BoundRow<'a>>,
    theories: BTreeMap<String, Theory<'a>>,
    theory: Option<Theory<'a>>,
    bridge: Option<&'a ResolvedBridge>,
}

type ScaledColumns<'a> = BTreeMap<&'a str, (&'a [Q], UnitScale)>;

#[derive(Clone)]
enum BoundRow<'a> {
    Inline(BTreeMap<String, Q>),
    Artifact {
        columns: Rc<ScaledColumns<'a>>,
        index: usize,
    },
}

impl BoundRow<'_> {
    fn cell(&self, name: &str) -> Option<Scalar> {
        match self {
            Self::Inline(row) => Some(Scalar::Number(row.get(name)?.clone())),
            Self::Artifact { columns, index } => {
                let (values, scale) = columns.get(name)?;
                Some(Scalar::quantity(values.get(*index)?.clone(), scale.clone()))
            }
        }
    }
}

#[derive(Clone)]
struct Theory<'a> {
    name: &'a str,
    params: Rc<Symbols>,
}

struct Expand<'a> {
    typed_tables: Option<&'a BTreeMap<String, TypedTable>>,
    share_lets: bool,
    candidate_only: bool,
    program: &'a ResolvedProgram,
    active_theory: Option<Theory<'a>>,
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
                scope.rows.get(&path.dotted())?.cell(&column.value)?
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
                let op = op.dotted();
                if matches!(op.as_str(), "integral" | "certified_root") {
                    let ExprKind::Call { callee, args } = &over.kind else {
                        return None;
                    };
                    let [lo, hi] = args.as_slice() else {
                        return None;
                    };
                    if callee.builtin_ref() != Some("range") {
                        return None;
                    }
                    let lo = self.expr(&lo.value, scope, depth)?;
                    let hi = self.expr(&hi.value, scope, depth)?;
                    let variable = format!("@{}:{}", var.span.file.0, var.span.start);
                    let mut inner = scope.clone();
                    inner
                        .locals
                        .insert(var.text.clone(), Scalar::Variable(variable.clone()));
                    let body = self.expr(body, &inner, depth)?;
                    if op == "certified_root" {
                        return Some(Scalar::Call(Function::Root(variable), vec![lo, hi, body]));
                    }
                    Scalar::Integral {
                        variable,
                        lo: Box::new(lo),
                        hi: Box::new(hi),
                        body: Box::new(body),
                    }
                } else {
                    let ExprKind::Name(table) = &over.kind else {
                        return None;
                    };
                    let (bin_op, identity) = match op.as_str() {
                        "sum" => (BinOp::Add, 0),
                        "prod" => (BinOp::Mul, 1),
                        _ => return None,
                    };
                    let mut inner = scope.clone();
                    let mut values = Vec::new();
                    let mut term = |row| {
                        inner.rows.insert(var.text.clone(), row);
                        values.push(self.expr(body, &inner, depth)?);
                        Some(())
                    };
                    if let Some(table) = self
                        .typed_tables
                        .and_then(|tables| tables.get(&table.dotted()))
                    {
                        self.artifact_rows(table, term)?;
                    } else {
                        for row in self.rows(table, depth)? {
                            term(BoundRow::Inline(row))?;
                        }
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

    fn artifact_rows(
        &self,
        table: &'a TypedTable,
        mut term: impl FnMut(BoundRow<'a>) -> Option<()>,
    ) -> Option<()> {
        // Charge rows before expansion, including repeated traversals in nested folds.
        self.nodes.set(self.nodes.get().checked_sub(table.nrows)?);
        let mut columns = ScaledColumns::new();
        for (name, (unit, values)) in &table.columns {
            Self::spend(&self.nodes)?;
            let scale = type_arg_scale(unit)?;
            columns.insert(name, (values, scale));
        }
        let columns = Rc::new(columns);
        for index in 0..table.nrows {
            term(BoundRow::Artifact {
                columns: Rc::clone(&columns),
                index,
            })?;
        }
        Some(())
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
            [name] => (
                (!path.declaration).then(|| caller.theory.clone()).flatten(),
                caller.bridge,
                name.text.as_str(),
            ),
            [prefix, name] => (
                Some(
                    (!path.declaration)
                        .then(|| caller.theories.get(&prefix.text).cloned())
                        .flatten()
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
            && !path.declaration
            && matches!(arguments, Arguments::Reference)
            && let Some(value) = caller.locals.get(name)
        {
            return self.clone_scalar(value);
        }
        if let Some(role) = role {
            if let Some(symbol) = caller.locals.get(&path.dotted()) {
                return if args.is_empty() {
                    self.clone_scalar(symbol)
                } else {
                    Some(Scalar::Call(
                        Function::Parameter(crate::syntax::ast::ROLE_REF.into(), role.into()),
                        self.call_args(args, caller, depth)?,
                    ))
                };
            }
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
                if matches!(arguments, Arguments::Reference)
                    || (args.is_empty() && self.program.variant_parameter(decl, name))
                {
                    if let Some(active) = &self.active_theory {
                        let model = self.program.theories.get(active.name)?;
                        if !self.program.theory_chain_contains(model, decl) {
                            return None;
                        }
                        return self.clone_scalar(active.params.get(name)?);
                    }
                    return match theory.params.get(name).or_else(|| self.bindings.get(name)) {
                        Some(value) => self.clone_scalar(value),
                        None => Some(Scalar::Variable(format!("{}.{name}", theory.name))),
                    };
                }
            }
            if let Some(def) = decl.defs.get(name) {
                if self.candidate_only
                    && !self.program.candidate_files.contains(&def.body.span.file)
                {
                    let args = self.call_args(args, caller, depth)?;
                    return Some(if args.is_empty() {
                        Scalar::Variable(format!("@lib:{}.{name}", theory.name))
                    } else {
                        Scalar::Call(Function::Parameter(theory.name.into(), name.into()), args)
                    });
                }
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
            if self.candidate_only
                && !self
                    .program
                    .candidate_files
                    .contains(&def.def.body.span.file)
            {
                let args = self.call_args(args, caller, depth)?;
                return Some(if args.is_empty() {
                    Scalar::Variable(format!("@lib:{name}"))
                } else {
                    Scalar::Call(Function::Parameter("@lib".into(), name.into()), args)
                });
            }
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
            if self.candidate_only && !self.program.candidate_files.contains(&convention.span.file)
            {
                return Some(Scalar::Variable(format!("@lib:{name}")));
            }
            Self::spend(&self.definitions)?;
            return self.expr(&convention.value, &Scope::default(), depth);
        }
        match arguments {
            Arguments::Reference if path.declaration => None,
            Arguments::Reference => {
                self.bindings
                    .get(name)
                    .cloned()
                    .or_else(|| match path.builtin_ref() {
                        Some("pi") => Some(Scalar::Call(Function::Pi, Vec::new())),
                        Some("ones") => Some(Scalar::int(1)),
                        _ => None,
                    })
            }
            Arguments::Call(_) => Some(Scalar::builtin(
                path.builtin_ref()?,
                self.call_args(args, caller, depth)?,
            )),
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
    Root(String),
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

mod derivative;
pub(in crate::evaluate) use derivative::{calculus, polynomial_integral};
pub(crate) use derivative::{collect_non_structural_terms, effective_parameters};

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
                    base.pow_interval(&power)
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
            Self::Call(Function::Root(variable), args) => {
                let [lo, hi, body] = args.as_slice() else {
                    return None;
                };
                crate::evaluate::num::certified_root(
                    &lo.interval_with(vars)?,
                    &hi.interval_with(vars)?,
                    |x| {
                        body.interval_with(&|n| {
                            if n == variable {
                                Some(x.clone())
                            } else {
                                vars(n)
                            }
                        })
                    },
                    |x| {
                        let x = Jet6::var(x);
                        let jet = body.jet_with(&|n| {
                            if n == variable {
                                Some(x.clone())
                            } else {
                                Some(Jet6::constant(vars(n)?))
                            }
                        })?;
                        Some(jet.c[1].clone())
                    },
                )
                .ok()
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
                let exponent = b.jet_with(vars)?;
                let base = a.jet_with(vars)?;
                let p = &exponent.c[0];
                if !exponent.c[1..].iter().all(Interval::is_zero) {
                    return jet_exp(&base.ln()?.mul(&exponent));
                }
                if p.is_point()
                    && let Some(d @ (1 | 2)) = p.lo.denom().to_i64()
                {
                    let n = p.lo.numer().to_i64()?;
                    let bits = base.c.iter().map(interval_bits).max()?;
                    power_fits(bits, n.unsigned_abs()).then(|| base.pow_rat(n, d))?
                } else {
                    base.pow_constant(p)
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
    matches!(&expr.kind, ExprKind::Name(path) if path.builtin_ref() == Some("inf"))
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
        let first_is_mod = matches!(&first.kind, ExprKind::Call { callee, .. } if callee.builtin_ref() == Some("mod"));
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
    typed_tables: &'a BTreeMap<String, TypedTable>,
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
            typed_tables: self
                .claim
                .supports_artifact_folds()
                .then_some(self.typed_tables),
            share_lets: matches!(
                self.claim.method.name.text.as_str(),
                "exact_rational" | "exact_witness" | "interval_enclosure" | "certified_quadrature"
            ),
            candidate_only: false,
            program: self.program,
            active_theory: None,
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
                    scope.rows.insert(var.text.clone(), BoundRow::Inline(row));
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

mod analytic;
mod symbolic;
use analytic::*;
use symbolic::*;

#[cfg(test)]
mod tests;
