// TODO(lean-expansion): widen Lean lowering beyond closed Rat comparisons (quantifiers, real
// numbers, elementary functions, symbolic parameters) and connect formal math proofs directly into
// empirical MathematicalPremise discharges with offline content-addressed Mathlib/Physlib caches.
use crate::domain::{
    Disposition, EvidenceMethod, ExecutionState, Finding, Outcome, PremiseAdmissibility,
    RefusalReason, UnresolvedReason,
};
use crate::evaluate::ledger::collect_claim_ledger;
use crate::evaluate::num::{Q, q_canonical, q_from_decimal, q_pow_i32, unit_scale};
use crate::syntax::ast::*;
use crate::syntax::ir::{DimRatVec, ElaboratedProgram, Frac, ResolvedClaim};
use num_traits::{Signed, ToPrimitive, Zero};
use serde::Serialize;
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};

pub(crate) struct VerifiedLeanProof {
    pub theorem: String,
    pub metadata: BTreeMap<String, String>,
}

#[derive(Debug)]
pub(crate) enum LeanFailure {
    Blocked(RefusalReason, String),
    Timeout(String),
}

pub(crate) type LeanEvidence = BTreeMap<String, Result<VerifiedLeanProof, LeanFailure>>;

pub(crate) fn evaluate_lean_claim(
    program: &ElaboratedProgram,
    claim: &ResolvedClaim,
    evidence: &LeanEvidence,
) -> Finding {
    let assumptions = collect_claim_ledger(&program.resolved, claim);
    let proof = match evidence.get(&claim.name) {
        Some(Ok(proof)) => proof,
        Some(Err(failure)) => return failure.finding(claim, assumptions),
        None => {
            return LeanFailure::Blocked(
                RefusalReason::BackendUnavailable,
                "Lean verification backend unavailable".into(),
            )
            .finding(claim, assumptions);
        }
    };

    Finding {
        obligation_id: claim.name.clone(),
        observed: Vec::new(),
        execution: ExecutionState::Completed,
        premise_admissibility: PremiseAdmissibility::Witnessed {
            witness: proof.theorem.clone(),
        },
        disposition: Disposition::Evaluated {
            outcome: Outcome::ConditionalResult {
                method: EvidenceMethod::MachineCheckedCertificate,
                detail: format!("Lean verified {}", proof.theorem),
            },
        },
        assumptions,
        active_biases: Vec::new(),
        checker_id: Some("lean".to_string()),
        bridge_id: None,
        measures: proof.metadata.clone(),
    }
}

impl LeanFailure {
    fn finding(
        &self,
        claim: &ResolvedClaim,
        assumptions: crate::domain::AssumptionLedger,
    ) -> Finding {
        let (execution, disposition) = match self {
            Self::Timeout(detail) => (
                ExecutionState::Completed,
                Disposition::Evaluated {
                    outcome: Outcome::Unresolved {
                        reason: UnresolvedReason::Timeout,
                        detail: detail.clone(),
                    },
                },
            ),
            Self::Blocked(reason, detail) => (
                ExecutionState::NotRun,
                Disposition::Blocked {
                    reason: *reason,
                    blocked_by: None,
                    detail: detail.clone(),
                },
            ),
        };
        Finding {
            obligation_id: claim.name.clone(),
            observed: Vec::new(),
            execution,
            premise_admissibility: PremiseAdmissibility::Unchecked,
            disposition,
            assumptions,
            active_biases: Vec::new(),
            checker_id: Some("lean".to_string()),
            bridge_id: None,
            measures: BTreeMap::new(),
        }
    }
}

#[derive(Serialize)]
pub struct LeanGoal {
    pub claim: String,
    pub proposition: String,
    pub statement_sha256: String,
    pub dependency_closure_sha256: String,
}

pub fn lower(program: &ElaboratedProgram, claim: &ResolvedClaim) -> Result<LeanGoal, String> {
    let Goal::Prop(Prop::Holds(Expr {
        kind: ExprKind::Chain { first, links },
        ..
    })) = &claim.goal
    else {
        return Err("Lean requires a closed comparison".into());
    };
    let mut emitter = Emitter {
        program,
        dependencies: BTreeSet::new(),
        budget: 64000,
    };
    for judge in &claim.judges {
        match &judge.node {
            Judge::Assuming(paths) => {
                for path in paths {
                    emitter
                        .dependencies
                        .insert(format!("assumption:{}", path.dotted()));
                }
            }
            Judge::Expect { .. } => (),
            _ => return Err("Lean cannot erase an at, witness or accept clause".into()),
        }
    }
    let env = Env::default();
    let mut left = emitter.term(first, &env, 96)?;
    let mut terms = Vec::new();
    for (cmp, right) in links {
        let right = emitter.term(right, &env, 96)?;
        if left.dim != right.dim {
            return Err("incompatible comparison dimensions".into());
        }
        let op = match cmp {
            CmpOp::Eq => "=",
            CmpOp::Ne => "≠",
            CmpOp::Lt => "<",
            CmpOp::Le => "≤",
            CmpOp::Gt => ">",
            CmpOp::Ge => "≥",
        };
        terms.push(format!("({} {op} {})", left.text, right.text));
        left = right;
    }
    let proposition = terms.join(" ∧ ");
    let mut digest = Sha256::new();
    for key in emitter.dependencies {
        let declaration = program
            .canonical_items
            .get(&key)
            .ok_or("missing canonical dependency")?;
        digest.update(format!("{key}\0{declaration}\0"));
    }
    let dependency_closure_sha256 = format!("{:x}", digest.finalize());
    let statement_sha256 = format!(
        "{:x}",
        Sha256::digest(format!(
            "plumb.lean/v1\0{proposition}\0{dependency_closure_sha256}"
        ))
    );
    Ok(LeanGoal {
        claim: claim.name.clone(),
        proposition,
        statement_sha256,
        dependency_closure_sha256,
    })
}

#[derive(Clone)]
struct Term {
    text: String,
    value: Q,
    dim: DimRatVec,
}

impl Term {
    fn declared(self, ty: &Type) -> Result<Self, String> {
        use crate::syntax::ir::{Dim, role_type_dim};
        if role_type_dim(ty) != Some(Dim::from_vec(self.dim)) {
            return Err("incompatible declared dimension in Lean expression".into());
        }
        Ok(self)
    }

    fn literal(value: Q, dim: DimRatVec) -> Self {
        Self {
            text: format!("({} : Rat)", q_canonical(&value)),
            value,
            dim,
        }
    }

    fn binary(op: BinOp, a: Self, b: Self) -> Result<Self, String> {
        let (symbol, value, dim, rhs) = match op {
            BinOp::Add | BinOp::Sub if a.dim == b.dim => {
                if op == BinOp::Add {
                    ("+", a.value + b.value, Some(a.dim), b.text)
                } else {
                    ("-", a.value - b.value, Some(a.dim), b.text)
                }
            }
            BinOp::Mul => ("*", a.value * b.value, a.dim.checked_add(b.dim), b.text),
            BinOp::Div if !b.value.is_zero() => {
                ("/", a.value / b.value, a.dim.checked_sub(b.dim), b.text)
            }
            BinOp::Pow if b.dim == DimRatVec::ZERO && b.value.is_integer() => {
                let n = b.value.to_i32().ok_or("integer exponent out of range")?;
                if a.value
                    .numer()
                    .bits()
                    .max(a.value.denom().bits())
                    .saturating_mul(n.unsigned_abs().into())
                    > 100_000
                {
                    return Err("power exceeds lowering budget".into());
                }
                (
                    "^",
                    q_pow_i32(&a.value, n).ok_or("undefined or oversized power")?,
                    a.dim.checked_scale(Frac::from_int(n)),
                    format!("({n} : Int)"),
                )
            }
            _ => return Err("undefined arithmetic or incompatible dimensions".into()),
        };
        if a.text.len() + rhs.len() > 1_000_000
            || value.numer().bits().max(value.denom().bits()) > 100_000
        {
            return Err("expression exceeds lowering budget".into());
        }
        Ok(Self {
            text: format!("({} {symbol} {rhs})", a.text),
            value,
            dim: dim.ok_or("dimension overflow")?,
        })
    }
}

#[derive(Clone, Default)]
struct Env {
    locals: BTreeMap<String, Term>,
    cells: BTreeMap<(String, String), Term>,
    theory: Option<String>,
}
struct Emitter<'a> {
    program: &'a ElaboratedProgram,
    dependencies: BTreeSet<String>,
    budget: usize,
}
impl Emitter<'_> {
    fn term(&mut self, expr: &Expr, env: &Env, depth: u32) -> Result<Term, String> {
        self.budget = self
            .budget
            .checked_sub(1)
            .ok_or("expression exceeds lowering budget")?;
        let depth = depth
            .checked_sub(1)
            .ok_or("expression exceeds lowering depth")?;
        let p = &self.program.resolved;
        match &expr.kind {
            ExprKind::Number(d) => Ok(Term::literal(
                q_from_decimal(d).ok_or("invalid decimal")?,
                DimRatVec::ZERO,
            )),
            ExprKind::Quantity { value, unit } => {
                let scale = unit_scale(unit)
                    .filter(|s| s.pc_pow == 0)
                    .ok_or("inexact unit scale")?;
                Ok(Term::literal(
                    q_from_decimal(value).ok_or("invalid literal")? * scale.exact,
                    DimRatVec::from_unit_expr(unit).ok_or("unknown unit")?,
                ))
            }
            ExprKind::Unary {
                op: UnOp::Neg,
                operand,
            } => {
                let a = self.term(operand, env, depth)?;
                Ok(Term {
                    text: format!("(-{})", a.text),
                    value: -a.value,
                    dim: a.dim,
                })
            }
            ExprKind::Binary { op, lhs, rhs } => Term::binary(
                *op,
                self.term(lhs, env, depth)?,
                self.term(rhs, env, depth)?,
            ),
            ExprKind::Name(path) => {
                if let Some(x) = env.locals.get(&path.dotted()) {
                    return Ok(x.clone());
                }
                self.reference(path, &[], env, depth)
            }
            ExprKind::Call { callee, args } => self.reference(callee, args, env, depth),
            ExprKind::Index { base, column } => {
                let ExprKind::Name(path) = &base.kind else {
                    return Err("expected a table row".into());
                };
                env.cells
                    .get(&(path.dotted(), column.value.clone()))
                    .cloned()
                    .ok_or("unknown table cell".into())
            }
            ExprKind::Fold {
                op,
                var,
                over,
                body,
            } => {
                let ExprKind::Name(path) = &over.kind else {
                    return Err("expected a finite table".into());
                };
                let table = p
                    .tables
                    .get(&path.dotted())
                    .ok_or("expected a finite table")?;
                self.dependencies.insert(format!("table:{}", table.name));
                let operation = match op.dotted().as_str() {
                    "sum" => BinOp::Add,
                    "prod" => BinOp::Mul,
                    _ => return Err("unsupported fold".into()),
                };
                let mut total = None;
                for row in &table.rows {
                    let mut local = env.clone();
                    for (column, cell) in table.columns.iter().zip(&row.cells) {
                        local.cells.insert(
                            (var.text.clone(), column.text.clone()),
                            self.term(cell, &Env::default(), depth)?,
                        );
                    }
                    let term = self.term(body, &local, depth)?;
                    total = Some(if let Some(previous) = total {
                        Term::binary(operation, previous, term)?
                    } else {
                        term
                    });
                }
                Ok(total.unwrap_or_else(|| {
                    Term::literal(
                        Q::from_integer(i32::from(operation == BinOp::Mul).into()),
                        DimRatVec::ZERO,
                    )
                }))
            }
            ExprKind::Let { var, value, body } => {
                let bound = self.term(value, env, depth)?;
                let mut local = env.clone();
                local.locals.insert(var.text.clone(), bound);
                self.term(body, &local, depth)
            }
            _ => Err("unsupported Lean scalar expression".into()),
        }
    }

    fn reference(
        &mut self,
        path: &Path,
        args: &[Arg],
        env: &Env,
        depth: u32,
    ) -> Result<Term, String> {
        let name = path.dotted();
        let p = &self.program.resolved;
        let (owner, member) = name
            .rsplit_once('.')
            .map_or((env.theory.as_deref(), name.as_str()), |(a, b)| {
                (Some(a), b)
            });
        let mut local = Env::default();
        if owner
            .and_then(|n| p.theories.get(n))
            .is_some_and(|t| t.params.iter().any(|param| param.name.text == member))
        {
            return Err(format!("unbound theory parameter {name}"));
        }
        let def = if let Some(theory) = owner.and_then(|n| p.theories.get(n))
            && let Some(def) = theory.defs.get(member)
        {
            self.dependencies.insert(format!("theory:{}", theory.name));
            local.theory = Some(theory.name.clone());
            def
        } else if let Some(def) = p.defs.get(&name) {
            self.dependencies.insert(format!("def:{name}"));
            &def.def
        } else if args.is_empty()
            && let Some(c) = p.conventions.get(&name)
        {
            self.dependencies.insert(format!("convention:{name}"));
            return self.term(&c.value, &Env::default(), depth)?.declared(&c.ty);
        } else {
            if args.iter().any(|arg| arg.name.is_some()) {
                return Err("unsupported named builtin argument".into());
            }
            let values = args
                .iter()
                .map(|arg| self.term(&arg.value, env, depth))
                .collect::<Result<Vec<_>, _>>()?;
            return match (name.as_str(), values.as_slice()) {
                ("abs", [a]) => Ok(Term {
                    text: format!("(let x := {}; max x (-x))", a.text),
                    value: a.value.abs(),
                    dim: a.dim,
                }),
                ("min" | "max", [a, b]) if a.dim == b.dim => Ok(Term {
                    text: format!("({name} {} {})", a.text, b.text),
                    value: if name == "min" {
                        a.value.clone().min(b.value.clone())
                    } else {
                        a.value.clone().max(b.value.clone())
                    },
                    dim: a.dim,
                }),
                _ => Err(format!("unsupported or unbound Lean reference {name}")),
            };
        };
        if args.len() != def.params.len() {
            return Err("definition argument count mismatch".into());
        }
        for arg in args {
            let param = if let Some(id) = &arg.name {
                def.params.iter().find(|p| p.name.text == id.text)
            } else {
                def.params
                    .iter()
                    .find(|p| !local.locals.contains_key(&p.name.text))
            }
            .ok_or("unknown argument")?;
            if local
                .locals
                .insert(
                    param.name.text.clone(),
                    self.term(&arg.value, env, depth)?.declared(&param.ty)?,
                )
                .is_some()
            {
                return Err("duplicate argument".into());
            }
        }
        let value = self.term(&def.body, &local, depth)?;
        if let Some(ty) = &def.ty {
            value.declared(ty)
        } else {
            Ok(value)
        }
    }
}
