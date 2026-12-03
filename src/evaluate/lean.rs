use crate::domain::{
    ConflictKind, Disposition, EvidenceMethod, ExecutionState, Finding, Outcome,
    PremiseAdmissibility, RefusalReason, UnresolvedReason,
};
use crate::evaluate::ledger::collect_claim_ledger;
use crate::evaluate::num::{
    Q, pc_pi_metres, q_canonical, q_from_decimal, q_int, q_pow_i32, unit_scale, unit_symbol_scale,
};
use crate::syntax::ast::*;
use crate::syntax::ir::{
    Dim, DimRatVec, ElaboratedProgram, Frac, ResolvedClaim, ResolvedTheory, role_type_dim,
};
use num_bigint::BigUint;
use num_traits::{One, Signed, ToPrimitive, Zero};
use serde::Serialize;
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

pub(crate) struct VerifiedLeanProof {
    pub theorem: String,
    pub refuted: bool,
    pub domain_witnessed: bool,
    pub metadata: BTreeMap<String, String>,
}

#[derive(Debug)]
pub(crate) enum LeanFailure {
    Blocked(RefusalReason, String),
    Unresolved(UnresolvedReason, String),
}

pub(crate) type LeanEvidence = BTreeMap<String, Result<VerifiedLeanProof, LeanFailure>>;

pub(crate) fn evaluate_lean_claim(
    program: &ElaboratedProgram,
    claim: &ResolvedClaim,
    evidence: &LeanEvidence,
) -> Finding {
    let assumptions = collect_claim_ledger(program, claim);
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

    let outcome = if proof.refuted {
        Outcome::Conflict {
            kind: ConflictKind::ExactWitness,
            method: EvidenceMethod::MachineCheckedCertificate,
            witness: format!("Lean refuted via {}", proof.theorem),
        }
    } else {
        Outcome::ConditionalResult {
            method: EvidenceMethod::MachineCheckedCertificate,
            detail: format!("Lean verified {}", proof.theorem),
        }
    };
    Finding {
        obligation_id: claim.name.clone(),
        observed: Vec::new(),
        execution: ExecutionState::Completed,
        premise_admissibility: if proof.domain_witnessed || proof.refuted {
            PremiseAdmissibility::Witnessed {
                witness: proof.theorem.clone(),
            }
        } else {
            PremiseAdmissibility::Unchecked
        },
        disposition: Disposition::Evaluated { outcome },
        assumptions,
        active_biases: Vec::new(),
        checker_id: Some("lean".to_string()),
        bridge_id: None,
        measures: proof.metadata.clone(),
        assumption_hitting_sets: None,
    }
}

impl LeanFailure {
    fn finding(
        &self,
        claim: &ResolvedClaim,
        assumptions: crate::domain::AssumptionLedger,
    ) -> Finding {
        let (execution, disposition) = match self {
            Self::Unresolved(reason, detail) => (
                ExecutionState::Completed,
                Disposition::Evaluated {
                    outcome: Outcome::Unresolved {
                        reason: *reason,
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
            assumption_hitting_sets: None,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub enum LeanCarrier {
    Rat,
    OrderedField,
    Real,
}

impl LeanCarrier {
    fn name(self) -> &'static str {
        match self {
            Self::Rat => "Rat",
            Self::OrderedField => "OrderedField",
            Self::Real => "Real",
        }
    }

    fn scalar_type(self) -> &'static str {
        match self {
            Self::OrderedField => "PlumbR",
            _ => self.name(),
        }
    }
}

#[derive(Debug, Serialize)]
pub struct LeanGoal {
    #[serde(skip)]
    pub(crate) domain_theories: Vec<String>,
    pub claim: String,
    pub proposition: String,
    pub carrier: LeanCarrier,
    pub imports: Vec<String>,
    pub statement_sha256: String,
    pub dependency_closure_sha256: String,
}

const LOWERING_DEPTH: u32 = 96;
const LOWERING_NODES: usize = 64_000;
const LOWERING_BYTES: usize = 16_000_000;
const RAT_BITS: u64 = 100_000;
const TRIG: &str = "Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic";
// Every operation and hypothesis specializes to the corresponding one on ℝ.
// Keep the telescope structural so a Lake theorem can state it with only Std.
const ORDERED_FIELD: &str = "∀ (PlumbR : Type)
  (PlumbZero PlumbOne : PlumbR)
  (PlumbAdd PlumbSub PlumbMul : PlumbR → PlumbR → PlumbR)
  (PlumbNeg PlumbInv : PlumbR → PlumbR)
  (PlumbLe PlumbLt : PlumbR → PlumbR → Prop)
  (_PlumbAddAssoc : ∀ a b c, PlumbAdd (PlumbAdd a b) c = PlumbAdd a (PlumbAdd b c))
  (_PlumbAddComm : ∀ a b, PlumbAdd a b = PlumbAdd b a)
  (_PlumbZeroAdd : ∀ a, PlumbAdd PlumbZero a = a)
  (_PlumbAddLeftNeg : ∀ a, PlumbAdd (PlumbNeg a) a = PlumbZero)
  (_PlumbSubEq : ∀ a b, PlumbSub a b = PlumbAdd a (PlumbNeg b))
  (_PlumbMulAssoc : ∀ a b c, PlumbMul (PlumbMul a b) c = PlumbMul a (PlumbMul b c))
  (_PlumbMulComm : ∀ a b, PlumbMul a b = PlumbMul b a)
  (_PlumbOneMul : ∀ a, PlumbMul PlumbOne a = a)
  (_PlumbLeftDistrib : ∀ a b c, PlumbMul a (PlumbAdd b c) = PlumbAdd (PlumbMul a b) (PlumbMul a c))
  (_PlumbZeroNeOne : PlumbZero ≠ PlumbOne)
  (_PlumbMulInvCancel : ∀ a, a ≠ PlumbZero → PlumbMul a (PlumbInv a) = PlumbOne)
  (_PlumbLeRefl : ∀ a, PlumbLe a a)
  (_PlumbLeTrans : ∀ a b c, PlumbLe a b → PlumbLe b c → PlumbLe a c)
  (_PlumbLeAntisymm : ∀ a b, PlumbLe a b → PlumbLe b a → a = b)
  (_PlumbLeTotal : ∀ a b, PlumbLe a b ∨ PlumbLe b a)
  (_PlumbLtIff : ∀ a b, PlumbLt a b ↔ PlumbLe a b ∧ ¬ PlumbLe b a)
  (_PlumbAddLe : ∀ a b c, PlumbLe a b → PlumbLe (PlumbAdd c a) (PlumbAdd c b))
  (_PlumbMulPos : ∀ a b, PlumbLt PlumbZero a → PlumbLt PlumbZero b → PlumbLt PlumbZero (PlumbMul a b))
  (_PlumbZeroLtOne : PlumbLt PlumbZero PlumbOne),";

fn ordered_field_body(body: &str) -> String {
    format!("{ORDERED_FIELD}\n  ({body})")
}

fn is_parenthesized(proposition: &str) -> bool {
    let Some(inner) = proposition
        .strip_prefix('(')
        .and_then(|s| s.strip_suffix(')'))
    else {
        return false;
    };
    let mut depth = 0;
    for ch in inner.chars() {
        match ch {
            '(' => depth += 1,
            ')' => {
                depth -= 1;
                if depth < 0 {
                    return false;
                }
            }
            _ => (),
        }
    }
    depth == 0
}

#[derive(Debug, thiserror::Error)]
pub(crate) enum LoweringError {
    #[error("{0}")]
    Unsupported(String),
    #[error("domain guard failed for `{0}`")]
    GuardViolated(String),
    #[error("domain guard could not be certified for `{0}`")]
    GuardUncertified(String),
    #[error("{0}")]
    UnsupportedWhere(String),
}

impl From<String> for LoweringError {
    fn from(detail: String) -> Self {
        Self::Unsupported(detail)
    }
}

impl From<&str> for LoweringError {
    fn from(detail: &str) -> Self {
        detail.to_owned().into()
    }
}

pub fn lower(program: &ElaboratedProgram, claim: &ResolvedClaim) -> Result<LeanGoal, String> {
    lower_checked(program, claim).map_err(|error| error.to_string())
}

pub(crate) fn lower_checked(
    program: &ElaboratedProgram,
    claim: &ResolvedClaim,
) -> Result<LeanGoal, LoweringError> {
    let Goal::Prop(prop) = &claim.goal else {
        return Err("Lean requires a proposition".into());
    };
    let refutation = claim
        .method
        .arg
        .as_ref()
        .is_some_and(MethodArg::is_refutation);
    let mut emitter = Emitter::new(program, LeanCarrier::Rat);
    let mut proposition = emitter.claim(prop, &claim.judges, refutation)?;
    if !emitter.imports.is_empty() {
        emitter = Emitter::new(program, LeanCarrier::Real);
        proposition = emitter.claim(prop, &claim.judges, refutation)?;
    } else if emitter.has_binders {
        emitter = Emitter::new(program, LeanCarrier::OrderedField);
        proposition = emitter.claim(prop, &claim.judges, refutation)?;
    }
    let carrier = emitter.carrier;
    if refutation {
        proposition = if is_parenthesized(&proposition) {
            format!("¬ {proposition}")
        } else {
            format!("¬ ({proposition})")
        };
    }
    if carrier == LeanCarrier::OrderedField {
        proposition = ordered_field_body(&proposition);
    }
    let imports = match carrier {
        LeanCarrier::Rat | LeanCarrier::OrderedField => vec!["Std".to_owned()],
        LeanCarrier::Real => emitter.imports.into_iter().map(str::to_owned).collect(),
    };
    let mut digest = Sha256::new();
    let domain_theories = emitter
        .domain_theories
        .into_iter()
        .map(str::to_owned)
        .collect();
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
            "plumb.lean/v1\0{}\0{}\0{proposition}\0{dependency_closure_sha256}",
            carrier.name(),
            imports.join("\n")
        ))
    );
    Ok(LeanGoal {
        domain_theories,
        claim: claim.name.clone(),
        proposition,
        carrier,
        imports,
        statement_sha256,
        dependency_closure_sha256,
    })
}

type Conditions = BTreeSet<String>;

fn with_conditions(text: String, conditions: Conditions) -> String {
    if conditions.is_empty() {
        text
    } else {
        let mut conjuncts: Vec<_> = conditions.into_iter().collect();
        conjuncts.push(text);
        format!("({})", conjuncts.join(" ∧ "))
    }
}

struct Predicate {
    text: String,
    exact: Option<bool>,
    conditions: Conditions,
}

#[derive(Clone)]
struct Term {
    text: Rc<str>,
    exact: Option<Q>,
    dim: Dim,
    algebra: Option<Rc<AlgebraNode>>,
    conditions: Conditions,
}

struct AlgebraNode {
    expr: Algebra,
    depth: u32,
}

enum Algebra {
    Constant,
    Variable,
    Neg(Box<Term>),
    Binary(BinOp, Box<(Term, Term)>),
    Power(Box<Term>, i32),
}

impl Algebra {
    fn tracked(self) -> Option<Rc<AlgebraNode>> {
        let depth = |term: &Term| term.algebra.as_ref().map_or(0, |a| a.depth);
        let depth = 1 + match &self {
            Self::Constant | Self::Variable => 0,
            Self::Neg(a) | Self::Power(a, _) => depth(a),
            Self::Binary(_, b) => depth(&b.0).max(depth(&b.1)),
        };
        (depth <= LOWERING_DEPTH).then(|| Rc::new(AlgebraNode { expr: self, depth }))
    }
}

impl Term {
    fn declared(self, ty: &Type) -> Result<Self, LoweringError> {
        let want = role_type_dim(ty).ok_or("expected a scalar dimension in Lean expression")?;
        self.declared_dim(&want)
    }

    fn declared_dim(mut self, dim: &Dim) -> Result<Self, LoweringError> {
        if !self.dim.compatible(dim) {
            return Err("incompatible declared dimension in Lean expression".into());
        }
        self.dim = dim.clone();
        Ok(self)
    }

    fn is_coordinate(&self) -> bool {
        matches!(
            self.algebra.as_deref().map(|a| &a.expr),
            Some(Algebra::Variable)
        )
    }

    fn is_zero(&self) -> bool {
        self.exact.as_ref().is_some_and(Zero::is_zero)
    }
}

#[derive(Clone, Default)]
struct Env {
    locals: BTreeMap<String, Rc<Term>>,
    formals: BTreeSet<String>,
    lets: BTreeMap<String, Rc<(Expr, Env)>>,
    coordinates: Vec<(Rc<Term>, Term)>,
    rows: BTreeMap<String, Rc<BTreeMap<String, Term>>>,
    theory: Option<String>,
    active_theories: Vec<String>,
}

struct IntervalDomain {
    lo: Option<Term>,
    hi: Option<Term>,
    lo_closed: bool,
    hi_closed: bool,
}

impl IntervalDomain {
    fn guards(
        self,
        emitter: &Emitter<'_>,
        var: &str,
        empty: &'static str,
    ) -> Result<(Vec<String>, Conditions), LoweringError> {
        let mut guards = Vec::new();
        let mut conditions = Conditions::new();
        let both_closed = self.lo_closed && self.hi_closed;
        if let Some((lo, hi)) = self.lo.as_ref().zip(self.hi.as_ref()) {
            if let Some((a, b)) = lo.exact.as_ref().zip(hi.exact.as_ref()) {
                if a > b || (a == b && !both_closed) {
                    return Err(empty.into());
                }
            } else {
                conditions.insert(emitter.compare(bound_op(both_closed), &lo.text, &hi.text));
            }
        }
        if let Some(lo) = self.lo {
            guards.push(emitter.compare(bound_op(self.lo_closed), &lo.text, var));
            conditions.extend(lo.conditions);
        }
        if let Some(hi) = self.hi {
            guards.push(emitter.compare(bound_op(self.hi_closed), var, &hi.text));
            conditions.extend(hi.conditions);
        }
        Ok((guards, conditions))
    }
}

fn bound_op(closed: bool) -> CmpOp {
    if closed { CmpOp::Le } else { CmpOp::Lt }
}

struct Parameter<'a> {
    theory: String,
    term: Term,
    bounds: Option<&'a (Expr, Expr)>,
}

struct ParameterDomain {
    key: String,
    dependencies: BTreeSet<String>,
    var: Rc<str>,
    guards: Vec<String>,
    conditions: Conditions,
}

struct Emitter<'a> {
    program: &'a ElaboratedProgram,
    carrier: LeanCarrier,
    imports: BTreeSet<&'static str>,
    dependencies: BTreeSet<String>,
    parameters: BTreeMap<String, Parameter<'a>>,
    where_definedness: usize,
    domain_scope: Option<&'a ResolvedTheory>,
    domain_theories: BTreeSet<&'a str>,
    pending_theories: BTreeSet<&'a str>,
    binders: BTreeSet<String>,
    nodes: usize,
    bytes: usize,
    parameter_reads: Option<BTreeSet<String>>,
    has_binders: bool,
}

impl<'a> Emitter<'a> {
    fn new(program: &'a ElaboratedProgram, carrier: LeanCarrier) -> Self {
        Self {
            program,
            carrier,
            imports: BTreeSet::new(),
            dependencies: BTreeSet::new(),
            parameters: BTreeMap::new(),
            where_definedness: 0,
            domain_scope: None,
            domain_theories: BTreeSet::new(),
            pending_theories: BTreeSet::new(),
            binders: BTreeSet::new(),
            nodes: LOWERING_NODES,
            bytes: LOWERING_BYTES,
            parameter_reads: None,
            has_binders: false,
        }
    }

    fn visit(&mut self, depth: u32) -> Result<u32, LoweringError> {
        self.nodes = self
            .nodes
            .checked_sub(1)
            .ok_or("expression exceeds lowering budget")?;
        depth
            .checked_sub(1)
            .ok_or_else(|| "expression exceeds lowering depth".into())
    }

    fn charge(&mut self, text: &str, conditions: &Conditions) -> Result<(), LoweringError> {
        self.bytes = self
            .bytes
            .checked_sub(text.len() + conditions.iter().map(String::len).sum::<usize>())
            .ok_or("expression exceeds lowering budget")?;
        Ok(())
    }

    fn claim(
        &mut self,
        prop: &Prop,
        judges: &[crate::syntax::span::Spanned<Judge>],
        refutation: bool,
    ) -> Result<String, LoweringError> {
        for judge in judges {
            match &judge.node {
                Judge::Assuming(paths) => {
                    for path in paths {
                        self.dependencies
                            .insert(format!("assumption:{}", path.dotted()));
                    }
                }
                Judge::Expect { .. } => (),
                _ => return Err("Lean cannot erase an at, witness or accept clause".into()),
            }
        }
        let env = Env::default();
        let prop = self.proposition(prop, &env, LOWERING_DEPTH)?;
        let body = with_conditions(prop.text, prop.conditions);
        let mut predicates = Vec::new();
        let mut domains = Vec::new();
        let mut seen = BTreeSet::new();
        let mut active = BTreeSet::new();
        loop {
            while let Some(name) = self.pending_theories.pop_first() {
                let theory = &self.program.resolved.theories[name];
                let env = Env {
                    theory: Some(name.to_owned()),
                    active_theories: vec![name.to_owned()],
                    ..Env::default()
                };
                for constraint in &theory.constraints {
                    self.domain_scope = Some(theory);
                    self.parameter_reads = Some(BTreeSet::new());
                    let predicate = self.predicate(&constraint.predicate, &env, LOWERING_DEPTH);
                    self.domain_scope = None;
                    let predicate = predicate.map_err(|err| match err {
                        LoweringError::Unsupported(err) => LoweringError::UnsupportedWhere(
                            format!("cannot lower `where` clause of theory `{name}`: {err}"),
                        ),
                        guard => guard,
                    })?;
                    predicates.push((
                        name,
                        self.parameter_reads.take().unwrap(),
                        with_conditions(predicate.text, predicate.conditions),
                    ));
                }
            }
            for key in self
                .parameters
                .keys()
                .filter(|key| !seen.contains(*key))
                .cloned()
                .collect::<Vec<_>>()
            {
                self.parameter_domain(&key, &mut seen, &mut active, &mut domains, LOWERING_DEPTH)?;
            }
            // A bound can bring another theory and its domain into scope.
            if self.pending_theories.is_empty() {
                break;
            }
        }
        // A bound is checked only after every premise chained to its dependencies, except premises
        // that read the bounded parameter or a parameter bounded through it.
        let bounds = domains
            .iter()
            .map(|domain| (domain.key.clone(), domain.dependencies.clone()))
            .collect::<BTreeMap<_, _>>();
        for domain in &mut domains {
            let owner = domain.key.rsplit_once('.').unwrap().0;
            let mut later = BTreeSet::from([domain.key.clone()]);
            while let Some(next) = bounds
                .iter()
                .find(|(key, reads)| !later.contains(*key) && !reads.is_disjoint(&later))
                .map(|(key, _)| key.clone())
            {
                later.insert(next);
            }
            loop {
                let before = domain.dependencies.len();
                let required = predicates
                    .iter()
                    .filter(|(dependency, reads, _)| {
                        reads.is_disjoint(&later)
                            && (!reads.is_disjoint(&domain.dependencies)
                                || (*dependency != owner
                                    && domain.dependencies.iter().any(|key| {
                                        key.rsplit_once('.')
                                            .is_some_and(|(name, _)| name == *dependency)
                                    })))
                    })
                    .flat_map(|(_, reads, _)| reads.iter().cloned())
                    .collect::<Vec<_>>();
                domain.dependencies.extend(required);
                if domain.dependencies.len() == before {
                    break;
                }
            }
        }

        let mut in_scope = BTreeSet::new();
        let mut ordered = Vec::new();
        let mut guards = Vec::new();
        loop {
            predicates.retain(|(_, reads, text)| {
                if reads.is_subset(&in_scope) {
                    guards.push(text.clone());
                    false
                } else {
                    true
                }
            });
            if domains.is_empty() {
                break;
            }
            let Some(next) = domains
                .iter()
                .position(|domain| domain.dependencies.is_subset(&in_scope))
            else {
                return Err(LoweringError::UnsupportedWhere(
                    "cyclic ordering between theory bounds and `where` premises".into(),
                ));
            };
            let domain = domains.remove(next);
            in_scope.insert(domain.key.clone());
            ordered.push((std::mem::take(&mut guards), domain));
        }

        if refutation {
            // A counterexample needs a complete, admissible assignment. Negating a bound's
            // well-formedness on a partial assignment would not witness a false claim.
            for (_, domain) in &mut ordered {
                guards.extend(std::mem::take(&mut domain.conditions));
            }
        }
        guards.push(body);
        let mut text = guards.join(" → ");
        for (mut premises, domain) in ordered.into_iter().rev() {
            text =
                self.quantified_text(true, &domain.var, domain.guards, text, &domain.conditions)?;
            premises.push(with_conditions(text, domain.conditions));
            text = premises.join(" → ");
        }
        Ok(text)
    }

    fn reference_theory(&mut self, theory: &'a ResolvedTheory) {
        self.dependencies.insert(format!("theory:{}", theory.name));
        if self.domain_scope.is_none()
            && !theory.constraints.is_empty()
            && self.domain_theories.insert(&theory.name)
        {
            self.pending_theories.insert(&theory.name);
        }
    }

    fn parameter_domain(
        &mut self,
        key: &str,
        seen: &mut BTreeSet<String>,
        active: &mut BTreeSet<String>,
        domains: &mut Vec<ParameterDomain>,
        depth: u32,
    ) -> Result<(), LoweringError> {
        if seen.contains(key) {
            return Ok(());
        }
        let depth = self.visit(depth)?;
        if !active.insert(key.to_owned()) {
            return Err("cyclic theory parameter bounds in Lean expression".into());
        }
        let parameter = &self.parameters[key];
        let var = Rc::clone(&parameter.term.text);
        let mut domain = ParameterDomain {
            key: key.to_owned(),
            dependencies: BTreeSet::new(),
            var,
            guards: Vec::new(),
            conditions: Conditions::new(),
        };
        if let Some((lo, hi)) = parameter.bounds {
            let dim = parameter.term.dim.clone();
            let env = Env {
                active_theories: vec![parameter.theory.clone()],
                ..Env::default()
            };
            self.parameter_reads = Some(BTreeSet::new());
            let lo = self.term(lo, &env, LOWERING_DEPTH)?.declared_dim(&dim)?;
            let hi = self.term(hi, &env, LOWERING_DEPTH)?.declared_dim(&dim)?;
            let interval = IntervalDomain {
                lo: Some(lo),
                hi: Some(hi),
                lo_closed: true,
                hi_closed: true,
            };
            (domain.guards, domain.conditions) =
                interval.guards(self, &domain.var, "theory parameter interval is empty")?;
            domain.dependencies = self.parameter_reads.take().unwrap();
            for dep in &domain.dependencies {
                self.parameter_domain(dep, seen, active, domains, depth)?;
            }
        }
        active.remove(key);
        seen.insert(key.to_owned());
        domains.push(domain);
        Ok(())
    }

    fn binder(&mut self, name: &str, dim: Dim) -> Term {
        // Reserve generated names and quote source identifiers that could be Lean syntax.
        let safe = name.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_')
            && name.as_bytes().first().is_some_and(u8::is_ascii_lowercase);
        let mut id = name.to_owned();
        if !safe
            || matches!(name, "min" | "max" | "deriv" | "nhds" | "ite")
            || !self.binders.insert(id.clone())
        {
            let mut index = self.binders.len();
            loop {
                id = format!("plumb_{index}");
                if self.binders.insert(id.clone()) {
                    break;
                }
                index += 1;
            }
        }
        let text = if id.len() == 1 {
            id
        } else {
            format!("«{id}»")
        };
        Term {
            text: text.into(),
            exact: None,
            dim,
            algebra: Algebra::Variable.tracked(),
            conditions: Conditions::new(),
        }
    }

    fn quantified_text(
        &mut self,
        forall: bool,
        var: &str,
        mut guards: Vec<String>,
        body: String,
        conditions: &Conditions,
    ) -> Result<String, LoweringError> {
        let (quantifier, connective) = if forall {
            ("∀", " → ")
        } else {
            ("∃", " ∧ ")
        };
        guards.push(body);
        let text = format!(
            "{quantifier} ({var} : {}), {}",
            self.carrier.scalar_type(),
            guards.join(connective)
        );
        self.charge(&text, conditions)?;
        Ok(text)
    }

    fn proposition(
        &mut self,
        prop: &Prop,
        env: &Env,
        depth: u32,
    ) -> Result<Predicate, LoweringError> {
        let depth = self.visit(depth)?;
        let (var, domain, body) = match prop {
            Prop::Holds(expr) => return self.predicate(expr, env, depth),
            Prop::Forall { var, domain, body } | Prop::Exists { var, domain, body } => {
                (var, domain, body)
            }
            Prop::Limit { .. } | Prop::Invariant { .. } => {
                return Err("Lean cannot lower limit or invariance goals".into());
            }
        };
        let Domain::Interval {
            lo,
            lo_closed,
            hi,
            hi_closed,
        } = domain
        else {
            let Domain::Family(path) = domain else {
                unreachable!()
            };
            return Err(format!(
                "Lean requires an interval domain; family `{}` is unsupported",
                path.dotted()
            )
            .into());
        };
        let lo = self.endpoint(lo, env, depth, true)?;
        let hi = self.endpoint(hi, env, depth, false)?;
        let dim = match (&lo, &hi) {
            (Some(lo), Some(hi)) => lo
                .dim
                .unify_additive(&hi.dim)
                .or_else(|| {
                    // A unitless zero may stand for the zero of the other endpoint's dimension.
                    if lo.dim.is_dimensionless() && lo.is_zero() {
                        Some(hi.dim.clone())
                    } else if hi.dim.is_dimensionless() && hi.is_zero() {
                        Some(lo.dim.clone())
                    } else {
                        None
                    }
                })
                .ok_or("incompatible interval endpoint dimensions")?,
            (Some(bound), _) | (_, Some(bound)) => bound.dim.clone(),
            (None, None) => Dim::dimensionless(),
        };
        let coordinate = self.binder(&var.text, dim);
        self.has_binders = true;
        let interval = IntervalDomain {
            lo,
            hi,
            lo_closed: *lo_closed,
            hi_closed: *hi_closed,
        };
        let (guards, conditions) =
            interval.guards(self, &coordinate.text, "quantifier interval is empty")?;
        let mut local = env.clone();
        local.rows.remove(&var.text);
        local.lets.remove(&var.text);
        local.formals.remove(&var.text);
        local
            .locals
            .insert(var.text.clone(), Rc::new(coordinate.clone()));
        let inner = self.proposition(body, &local, depth)?;
        // A nested binder needs parentheses when it is the right operand of ∧.
        let wrap = !matches!(body.as_ref(), Prop::Holds(_)) && inner.conditions.is_empty();
        let text = with_conditions(inner.text, inner.conditions);
        let text = if wrap { format!("({text})") } else { text };
        let text = self.quantified_text(
            matches!(prop, Prop::Forall { .. }),
            &coordinate.text,
            guards,
            text,
            &conditions,
        )?;
        Ok(Predicate {
            text,
            exact: None,
            conditions,
        })
    }

    fn endpoint(
        &mut self,
        expr: &Expr,
        env: &Env,
        depth: u32,
        lower: bool,
    ) -> Result<Option<Term>, LoweringError> {
        let infinity = |expr: &Expr| {
            matches!(&expr.kind, ExprKind::Name(path)
                if path.builtin_ref() == Some("inf"))
        };
        let sign = match &expr.kind {
            ExprKind::Unary {
                op: UnOp::Neg,
                operand,
            } if infinity(operand) => Some(true),
            _ if infinity(expr) => Some(false),
            _ => None,
        };
        match sign {
            Some(negative) if lower == negative => Ok(None),
            Some(_) => Err("invalid infinite interval endpoint".into()),
            None => self.term(expr, env, depth).map(Some),
        }
    }

    fn compare(&self, op: CmpOp, left: &str, right: &str) -> String {
        if self.carrier == LeanCarrier::OrderedField {
            match op {
                CmpOp::Lt => return format!("(PlumbLt {left} {right})"),
                CmpOp::Le => return format!("(PlumbLe {left} {right})"),
                CmpOp::Gt => return format!("(PlumbLt {right} {left})"),
                CmpOp::Ge => return format!("(PlumbLe {right} {left})"),
                _ => (),
            }
        }
        let symbol = match op {
            CmpOp::Eq => "=",
            CmpOp::Ne => "≠",
            CmpOp::Lt => "<",
            CmpOp::Le => "≤",
            CmpOp::Gt => ">",
            CmpOp::Ge => "≥",
        };
        format!("({left} {symbol} {right})")
    }

    fn predicate(
        &mut self,
        expr: &Expr,
        env: &Env,
        depth: u32,
    ) -> Result<Predicate, LoweringError> {
        let depth = self.visit(depth)?;
        let predicate = match &expr.kind {
            ExprKind::Chain { first, links } if !links.is_empty() => {
                let mut left = self.term(first, env, depth)?;
                let mut conditions = std::mem::take(&mut left.conditions);
                let mut tests = Vec::new();
                let mut exact = Some(true);
                for (op, right) in links {
                    let mut right = self.term(right, env, depth)?;
                    if !left.dim.compatible(&right.dim) {
                        return Err("incompatible comparison dimensions".into());
                    }
                    exact = exact
                        .zip(left.exact.as_ref().zip(right.exact.as_ref()))
                        .map(|(ok, (a, b))| {
                            ok && match op {
                                CmpOp::Eq => a == b,
                                CmpOp::Ne => a != b,
                                CmpOp::Lt => a < b,
                                CmpOp::Le => a <= b,
                                CmpOp::Gt => a > b,
                                CmpOp::Ge => a >= b,
                            }
                        });
                    let test = self.compare(*op, &left.text, &right.text);
                    if self.domain_scope.is_some() && !tests.is_empty() {
                        self.where_definedness += usize::from(!right.conditions.is_empty());
                        tests.push(with_conditions(test, std::mem::take(&mut right.conditions)));
                    } else {
                        tests.push(test);
                        conditions.append(&mut right.conditions);
                    }
                    left = right;
                }
                let text = if tests.len() == 1 {
                    tests.pop().unwrap()
                } else {
                    format!("({})", tests.join(" ∧ "))
                };
                Predicate {
                    text,
                    exact,
                    conditions,
                }
            }
            ExprKind::Unary {
                op: UnOp::Not,
                operand,
            } => {
                let before = self.where_definedness;
                let p = self.predicate(operand, env, depth)?;
                if self.domain_scope.is_some()
                    && (!p.conditions.is_empty() || before != self.where_definedness)
                {
                    return Err(
                        "cannot negate a `where` predicate that requires definedness conditions"
                            .into(),
                    );
                }
                Predicate {
                    text: format!("(¬{})", p.text),
                    exact: p.exact.map(|v| !v),
                    conditions: p.conditions,
                }
            }
            ExprKind::Binary {
                op: op @ (BinOp::And | BinOp::Or),
                lhs,
                rhs,
            } => {
                let mut left = self.predicate(lhs, env, depth)?;
                let right = self.predicate(rhs, env, depth)?;
                let and = *op == BinOp::And;
                let symbol = if and { "∧" } else { "∨" };
                let (left_text, right_text) = if self.domain_scope.is_some() {
                    self.where_definedness +=
                        usize::from(!left.conditions.is_empty() || !right.conditions.is_empty());
                    (
                        with_conditions(left.text, std::mem::take(&mut left.conditions)),
                        with_conditions(right.text, right.conditions),
                    )
                } else {
                    left.conditions.extend(right.conditions);
                    (left.text, right.text)
                };
                Predicate {
                    text: format!("({left_text} {symbol} {right_text})"),
                    exact: left
                        .exact
                        .zip(right.exact)
                        .map(|(a, b)| if and { a && b } else { a || b }),
                    conditions: left.conditions,
                }
            }
            _ => return Err("Lean requires a comparison or boolean predicate".into()),
        };
        self.charge(&predicate.text, &predicate.conditions)?;
        Ok(predicate)
    }

    fn scalar(
        &mut self,
        text: String,
        exact: Option<Q>,
        dim: Dim,
        algebra: Option<Algebra>,
        conditions: Conditions,
    ) -> Result<Term, LoweringError> {
        if matches!(dim, Dim::Any) {
            return Err("dimension overflow".into());
        }
        self.charge(&text, &conditions)?;
        if exact.as_ref().is_some_and(|q| rational_bits(q) > RAT_BITS) {
            return Err("rational exceeds lowering budget".into());
        }
        let algebra = algebra
            .or_else(|| (exact.is_some() && conditions.is_empty()).then_some(Algebra::Constant));
        Ok(Term {
            text: text.into(),
            exact,
            dim,
            algebra: algebra.and_then(Algebra::tracked),
            conditions,
        })
    }

    fn rational_text(&self, value: &Q) -> String {
        match self.carrier {
            LeanCarrier::Rat => format!("({} : Rat)", q_canonical(value)),
            LeanCarrier::Real => format!("(({} : Rat) : Real)", q_canonical(value)),
            LeanCarrier::OrderedField => {
                let numerator = field_natural(value.numer().magnitude());
                let signed = if value.is_negative() {
                    format!("(PlumbNeg {numerator})")
                } else {
                    numerator
                };
                if value.is_integer() {
                    signed
                } else {
                    let denominator = field_natural(value.denom().magnitude());
                    format!("(PlumbMul {signed} (PlumbInv {denominator}))")
                }
            }
        }
    }

    fn literal(&mut self, value: Q, dim: Dim) -> Result<Term, LoweringError> {
        self.scalar(
            self.rational_text(&value),
            Some(value),
            dim,
            Some(Algebra::Constant),
            Conditions::new(),
        )
    }

    fn pi(&mut self) -> &'static str {
        self.imports.insert(TRIG);
        "Real.pi"
    }

    fn quantity(&mut self, value: Q, unit: &UnitExpr) -> Result<Term, LoweringError> {
        let scale = unit_scale(unit).ok_or("invalid unit scale")?;
        let dim = Dim::from_vec(DimRatVec::from_unit_expr(unit).ok_or("unknown unit")?);
        let exact = value * scale.exact;
        if scale.pc_pow == 0 {
            self.literal(exact, dim)
        } else {
            let text = self.scaled_pc_text(&exact, scale.pc_pow);
            self.scalar(
                text,
                exact.is_zero().then_some(exact),
                dim,
                None,
                Conditions::new(),
            )
        }
    }

    fn scaled_pc_text(&mut self, coefficient: &Q, pc_pow: i32) -> String {
        let coefficient = self.rational_text(coefficient);
        if pc_pow == 0 {
            return coefficient;
        }
        let pi = self.pi();
        let metres = self.rational_text(&pc_pi_metres());
        let exponent = power_text(pc_pow);
        format!("({coefficient} * (({metres} / {pi}) ^ {exponent}))")
    }

    fn negated_term(&self, text: &str) -> String {
        if self.carrier == LeanCarrier::OrderedField {
            format!("(PlumbNeg {text})")
        } else {
            format!("(-{text})")
        }
    }

    fn negate(&mut self, mut a: Term) -> Result<Term, LoweringError> {
        let text = self.negated_term(&a.text);
        let exact = a.exact.as_ref().map(|v| -v);
        let dim = a.dim.clone();
        let conditions = std::mem::take(&mut a.conditions);
        let algebra = a.algebra.is_some().then(|| Algebra::Neg(Box::new(a)));
        self.scalar(text, exact, dim, algebra, conditions)
    }

    fn binary(&mut self, op: BinOp, mut a: Term, mut b: Term) -> Result<Term, LoweringError> {
        if op == BinOp::Pow {
            return self.power(a, b);
        }
        let mut conditions = std::mem::take(&mut a.conditions);
        conditions.append(&mut b.conditions);
        let (symbol, dim) = match op {
            BinOp::Add | BinOp::Sub => {
                let dim = a
                    .dim
                    .unify_additive(&b.dim)
                    .ok_or("incompatible arithmetic dimensions")?;
                (if op == BinOp::Add { "+" } else { "-" }, dim)
            }
            BinOp::Mul => ("*", a.dim.mul_dim(&b.dim)),
            BinOp::Div => {
                self.require_nonzero(&b, &mut conditions)?;
                ("/", a.dim.div_dim(&b.dim))
            }
            _ => return Err("unsupported Lean arithmetic operator".into()),
        };
        let exact = a
            .exact
            .as_ref()
            .zip(b.exact.as_ref())
            .map(|(a, b)| match op {
                BinOp::Add => a + b,
                BinOp::Sub => a - b,
                BinOp::Mul => a * b,
                BinOp::Div => a / b,
                _ => unreachable!(),
            });
        let text = if self.carrier == LeanCarrier::OrderedField {
            match op {
                BinOp::Add => format!("(PlumbAdd {} {})", a.text, b.text),
                BinOp::Sub => format!("(PlumbSub {} {})", a.text, b.text),
                BinOp::Mul => format!("(PlumbMul {} {})", a.text, b.text),
                BinOp::Div => format!("(PlumbMul {} (PlumbInv {}))", a.text, b.text),
                _ => unreachable!(),
            }
        } else {
            format!("({} {symbol} {})", a.text, b.text)
        };
        let algebra = (a.algebra.is_some() && b.algebra.is_some())
            .then(|| Algebra::Binary(op, Box::new((a, b))));
        self.scalar(text, exact, dim, algebra, conditions)
    }

    fn require_nonzero(
        &self,
        value: &Term,
        conditions: &mut Conditions,
    ) -> Result<(), LoweringError> {
        if value.is_zero() {
            return Err("zero divisor in Lean expression".into());
        }
        if value.exact.is_none() {
            conditions.insert(format!(
                "({} ≠ {})",
                value.text,
                self.rational_text(&q_int(0))
            ));
        }
        Ok(())
    }

    fn integer_power(&mut self, mut base: Term, power: i32) -> Result<Term, LoweringError> {
        if u64::from(power.unsigned_abs()) > RAT_BITS {
            return Err("power exceeds lowering budget".into());
        }
        let dim = base.dim.pow_const(Frac::from_int(power));
        let mut conditions = std::mem::take(&mut base.conditions);
        if power < 0 {
            self.require_nonzero(&base, &mut conditions)?;
        }
        let exact = if power == 0 {
            Some(q_int(1))
        } else if let Some(value) = &base.exact {
            if rational_bits(value).saturating_mul(u64::from(power.unsigned_abs())) > RAT_BITS {
                return Err("power exceeds lowering budget".into());
            }
            Some(q_pow_i32(value, power).ok_or("undefined or oversized power")?)
        } else {
            None
        };
        let text = match self.carrier {
            LeanCarrier::OrderedField => field_power(&base.text, power),
            _ => format!("({} ^ {})", base.text, power_text(power)),
        };
        let algebra = base
            .algebra
            .is_some()
            .then(|| Algebra::Power(Box::new(base), power));
        self.scalar(text, exact, dim, algebra, conditions)
    }

    fn power(&mut self, mut base: Term, exp: Term) -> Result<Term, LoweringError> {
        if !exp.dim.is_dimensionless() {
            return Err("Lean requires a dimensionless exponent".into());
        }
        if let Some(n) = exp.exact.as_ref().filter(|n| n.is_integer()) {
            let mut result =
                self.integer_power(base, n.to_i32().ok_or("integer exponent out of range")?)?;
            if exp.algebra.is_none() && !exp.conditions.is_empty() {
                result.algebra = None;
            }
            result.conditions.extend(exp.conditions);
            return Ok(result);
        }
        if !base.dim.is_dimensionless() {
            return Err(
                "Lean requires a dimensionless base for noninteger or symbolic powers".into(),
            );
        }
        self.imports
            .insert("Mathlib.Analysis.SpecialFunctions.Pow.Real");
        base.conditions.extend(exp.conditions);
        let zero = self.rational_text(&q_int(0));
        let guard = match exp.exact {
            Some(n) if n.is_positive() => format!("({zero} ≤ {})", base.text),
            Some(_) => format!("({zero} < {})", base.text),
            None => format!(
                "(({zero} < {}) ∨ (({} = {zero}) ∧ ({zero} < {})))",
                base.text, base.text, exp.text
            ),
        };
        base.conditions.insert(guard);
        self.scalar(
            format!("(Real.rpow {} {})", base.text, exp.text),
            None,
            Dim::dimensionless(),
            None,
            base.conditions,
        )
    }

    fn term(&mut self, expr: &Expr, env: &Env, depth: u32) -> Result<Term, LoweringError> {
        let depth = self.visit(depth)?;
        let term = match &expr.kind {
            ExprKind::Number(d) => self.literal(
                q_from_decimal(d).ok_or("invalid decimal")?,
                Dim::dimensionless(),
            ),
            ExprKind::Quantity { value, unit } => {
                self.quantity(q_from_decimal(value).ok_or("invalid literal")?, unit)
            }
            ExprKind::Unary {
                op: UnOp::Neg,
                operand,
            } => {
                let a = self.term(operand, env, depth)?;
                self.negate(a)
            }
            ExprKind::Binary { op, lhs, rhs } => {
                let a = self.term(lhs, env, depth)?;
                let b = self.term(rhs, env, depth)?;
                self.binary(*op, a, b)
            }
            ExprKind::Name(path) => self.name(path, env, depth),
            ExprKind::Call { callee, args } => self.reference(callee, Some(args), env, depth),
            ExprKind::Array(_) | ExprKind::Subscript { .. } => {
                Err("Lean lowering does not support vector or matrix expressions".into())
            }
            ExprKind::Lookup { .. } => Err("Lean does not lower keyed table lookup".into()),
            ExprKind::Index { base, column } => {
                if let ExprKind::RowIndex { table, index } = &base.kind {
                    let ExprKind::Name(path) = &table.kind else {
                        return Err("expected an inline table".into());
                    };
                    let table = self
                        .program
                        .resolved
                        .tables
                        .get(&path.dotted())
                        .ok_or("Lean row indexing requires an inline table")?;
                    let index = self.term(index, env, depth)?;
                    if !index.dim.is_dimensionless() {
                        return Err("row index must be dimensionless".into());
                    }
                    let row = crate::evaluate::table::row_index(
                        &table.name,
                        index.exact.as_ref(),
                        table.rows.len(),
                    )
                    .map_err(crate::evaluate::table::TableError::detail)?;
                    let col = table
                        .columns
                        .iter()
                        .position(|c| c.text == column.value)
                        .ok_or("unknown table column")?;
                    let cell = table.rows[row].cells.get(col).ok_or("missing table cell")?;
                    self.dependencies.insert(format!("table:{}", table.name));
                    let cell_env = Env {
                        active_theories: env.active_theories.clone(),
                        ..Env::default()
                    };
                    let mut cell = self.term(cell, &cell_env, depth)?;
                    if index.algebra.is_none() && !index.conditions.is_empty() {
                        cell.algebra = None;
                    }
                    cell.conditions.extend(index.conditions);
                    Ok(cell)
                } else {
                    let ExprKind::Name(path) = &base.kind else {
                        return Err("expected a Lean table row".into());
                    };
                    env.rows
                        .get(&path.dotted())
                        .and_then(|cells| cells.get(&column.value))
                        .cloned()
                        .ok_or_else(|| "unknown Lean table cell".into())
                }
            }
            ExprKind::Fold {
                op,
                var,
                over,
                body,
            } => self.fold(op, var, over, body, env, depth),
            ExprKind::Let { var, value, body } => {
                let mut local = env.clone();
                local.rows.remove(&var.text);
                local.formals.remove(&var.text);
                local.locals.remove(&var.text);
                local.lets.insert(
                    var.text.clone(),
                    Rc::new((value.as_ref().clone(), env.clone())),
                );
                self.term(body, &local, depth)
            }
            ExprKind::If { guard, yes, no } => self.choice(guard, yes, no, env, depth),
            ExprKind::Deriv { var, body } => self.derivative(var, body, env, depth),
            _ => Err("unsupported Lean scalar expression".into()),
        }?;
        self.charge(&term.text, &term.conditions)?;
        Ok(term)
    }

    fn fold(
        &mut self,
        op: &Path,
        var: &Ident,
        over: &Expr,
        body: &Expr,
        env: &Env,
        depth: u32,
    ) -> Result<Term, LoweringError> {
        if over.positional_range().is_some() {
            return Err("Lean does not lower integer-range folds".into());
        }
        let ExprKind::Name(path) = &over.kind else {
            return Err("Lean folds require an inline finite table".into());
        };
        let table = self
            .program
            .resolved
            .tables
            .get(&path.dotted())
            .ok_or("Lean folds require an inline finite table")?;
        self.dependencies.insert(format!("table:{}", table.name));
        let operation = match op.dotted().as_str() {
            "sum" => BinOp::Add,
            "prod" => BinOp::Mul,
            _ => return Err("unsupported Lean fold".into()),
        };
        let mut terms = Vec::new();
        let cell_env = Env {
            active_theories: env.active_theories.clone(),
            ..Env::default()
        };
        for row in &table.rows {
            let mut local = env.clone();
            local.locals.remove(&var.text);
            local.lets.remove(&var.text);
            local.formals.remove(&var.text);
            let mut cells = BTreeMap::new();
            for (column, cell) in table.columns.iter().zip(&row.cells) {
                cells.insert(column.text.clone(), self.term(cell, &cell_env, depth)?);
            }
            local.rows.insert(var.text.clone(), Rc::new(cells));
            terms.push(self.term(body, &local, depth)?);
        }
        if terms.is_empty() {
            return self.literal(
                q_int(i128::from(operation == BinOp::Mul)),
                Dim::dimensionless(),
            );
        }
        while terms.len() > 1 {
            let mut combined = Vec::with_capacity(terms.len().div_ceil(2));
            let mut pairs = terms.into_iter();
            while let Some(a) = pairs.next() {
                combined.push(if let Some(b) = pairs.next() {
                    self.binary(operation, a, b)?
                } else {
                    a
                });
            }
            terms = combined;
        }
        Ok(terms.pop().unwrap())
    }

    fn choice(
        &mut self,
        guard: &Expr,
        yes: &Expr,
        no: &Expr,
        env: &Env,
        depth: u32,
    ) -> Result<Term, LoweringError> {
        let before = self.where_definedness;
        let Predicate {
            text: guard,
            exact: test,
            mut conditions,
        } = self.predicate(guard, env, depth)?;
        if self.where_definedness != before {
            return Err("cannot lower a conditional with branch-dependent guard definedness in a `where` clause".into());
        }
        if let Some(test) = test.filter(|_| conditions.is_empty()) {
            return self.term(if test { yes } else { no }, env, depth);
        }
        let yes = self.term(yes, env, depth);
        let no = self.term(no, env, depth);
        let (yes, no) = match (yes, no) {
            (Err(LoweringError::GuardViolated(name)), _)
            | (_, Err(LoweringError::GuardViolated(name))) => {
                return Err(LoweringError::GuardUncertified(name));
            }
            (yes, no) => (yes?, no?),
        };
        let dim = yes
            .dim
            .unify_additive(&no.dim)
            .ok_or("incompatible conditional dimensions")?;
        let exact = match test {
            Some(true) => {
                conditions.extend(yes.conditions);
                yes.exact
            }
            Some(false) => {
                conditions.extend(no.conditions);
                no.exact
            }
            None => {
                if !yes.conditions.is_empty() {
                    conditions.insert(format!(
                        "({guard} → {})",
                        yes.conditions.into_iter().collect::<Vec<_>>().join(" ∧ ")
                    ));
                }
                if !no.conditions.is_empty() {
                    conditions.insert(format!(
                        "((¬{guard}) → {})",
                        no.conditions.into_iter().collect::<Vec<_>>().join(" ∧ ")
                    ));
                }
                (yes.exact == no.exact).then_some(yes.exact).flatten()
            }
        };
        let text = self.if_text(&guard, &yes.text, &no.text);
        self.scalar(text, exact, dim, None, conditions)
    }

    fn if_text(&self, guard: &str, yes: &str, no: &str) -> String {
        match self.carrier {
            LeanCarrier::Rat => format!("(if {guard} then {yes} else {no})"),
            _ => format!(
                "(@ite {} {guard} (Classical.propDecidable _) {yes} {no})",
                self.carrier.scalar_type(),
            ),
        }
    }

    fn name(&mut self, path: &Path, env: &Env, depth: u32) -> Result<Term, LoweringError> {
        let name = path.dotted();
        if !path.declaration
            && let Some(binding) = env.lets.get(&name)
        {
            let (value, captured) = binding.as_ref();
            let mut captured = captured.clone();
            captured.coordinates.clone_from(&env.coordinates);
            return self.term(value, &captured, depth);
        }
        if !path.declaration
            && let Some(term) = env.locals.get(&name)
        {
            let value = env
                .coordinates
                .iter()
                .rev()
                .find_map(|(formal, value)| Rc::ptr_eq(formal, term).then_some(value));
            return Ok(value.unwrap_or(term).clone());
        }
        self.reference(path, None, env, depth)
    }

    fn reference(
        &mut self,
        path: &Path,
        args: Option<&[Arg]>,
        env: &Env,
        depth: u32,
    ) -> Result<Term, LoweringError> {
        let name = path.dotted();
        let p = &self.program.resolved;
        let (owner, member) = name.rsplit_once('.').map_or(
            (
                env.theory.as_deref().filter(|_| !path.declaration),
                name.as_str(),
            ),
            |(a, b)| (Some(a), b),
        );
        let lexical = owner.and_then(|n| p.theories.get(n));
        // A member of an active instance's own chain stays on the most recently entered one, so
        // re-entering a descendant takes precedence over intervening sibling calls. One of the
        // active domain's chain reads that domain, and any other theory's member reads its own
        // instance.
        let instance = lexical.map(|named| {
            env.active_theories
                .iter()
                .rev()
                .filter_map(|name| p.theories.get(name))
                .chain(self.domain_scope)
                .find(|scope| p.theory_chain_contains(scope, named))
                .unwrap_or(named)
        });
        let mut theory = lexical;
        if let (Some(scope), Some(named)) = (instance, lexical)
            && let Some(param) = named.params.iter().find(|param| param.name.text == member)
            && p.reads_parameter(named, member, args.is_some())
        {
            // A domain predicate reads only its own theory's parameters, or the definitions that
            // replace them; another theory's member stays unbound even when it inherits the name.
            self.dependencies.insert(format!("theory:{}", named.name));
            let unbound = || {
                format!(
                    "cannot bind `{}` to a parameter of `{}`",
                    path.dotted(),
                    self.domain_scope.unwrap_or(scope).name
                )
            };
            if self
                .domain_scope
                .is_some_and(|domain| domain.name != scope.name)
            {
                return Err(unbound().into());
            }
            match scope.params.iter().find(|p| p.name.text == member) {
                Some(bound) if role_type_dim(&bound.ty) != role_type_dim(&param.ty) => {
                    return Err(unbound().into());
                }
                None if !scope.defs.contains_key(member) => return Err(unbound().into()),
                _ => theory = Some(scope),
            }
        }
        if let Some(theory) = theory
            && let Some(param) = theory.params.iter().find(|param| param.name.text == member)
            && p.reads_parameter(theory, member, args.is_some())
        {
            if args.is_some_and(|args| !args.is_empty()) {
                return Err("a Lean theory parameter takes no arguments".into());
            }
            self.reference_theory(theory);
            self.has_binders = true;
            let key = format!("{}.{member}", theory.name);
            if let Some(deps) = &mut self.parameter_reads {
                deps.insert(key.clone());
            }
            if let Some(parameter) = self.parameters.get(&key) {
                return Ok(parameter.term.clone());
            }
            let Some(dim) = role_type_dim(&param.ty) else {
                return Err("Lean theory parameter requires a scalar dimension".into());
            };
            if param.backend.is_some() {
                return Err(
                    "Lean cannot use an external theory parameter as a free coordinate".into(),
                );
            }
            let term = self.binder(&format!("p_{}", key.replace('.', "_")), dim);
            self.parameters.insert(
                key,
                Parameter {
                    theory: theory.name.clone(),
                    term: term.clone(),
                    bounds: param.bounds.as_ref(),
                },
            );
            return Ok(term);
        }
        let mut local = Env {
            active_theories: env.active_theories.clone(),
            ..Env::default()
        };
        let def = if let Some(theory) = theory
            && let Some(def) = theory.defs.get(member)
        {
            self.dependencies.insert(format!("theory:{}", theory.name));
            // An ancestor helper runs in its nearest active descendant.
            let active = instance.unwrap_or(theory);
            self.reference_theory(active);
            local.theory = Some(theory.name.clone());
            local.active_theories.push(active.name.clone());
            def
        } else if let Some(def) = p.defs.get(&name) {
            self.dependencies.insert(format!("def:{name}"));
            &def.def
        } else if args.is_none()
            && let Some(c) = p.conventions.get(&name)
        {
            self.dependencies.insert(format!("convention:{name}"));
            return self.term(&c.value, &local, depth)?.declared(&c.ty);
        } else if args.is_none() && path.builtin_ref() == Some("pi") {
            let text = self.pi().into();
            return self.scalar(text, None, Dim::dimensionless(), None, Conditions::new());
        } else if let (Some(args), Some(builtin)) = (args, path.builtin_ref()) {
            return self.builtin(builtin, args, env, depth);
        } else {
            return Err(format!(
                "unsupported or unbound Lean reference `{}`",
                path.display_name()
            )
            .into());
        };
        let args = args.unwrap_or_default();
        if args.len() != def.params.len() {
            return Err("definition argument count mismatch".into());
        }
        let mut conditions = Conditions::new();
        let mut needs_neighborhood = false;
        for arg in args {
            let param = if let Some(id) = &arg.name {
                def.params.iter().find(|p| p.name.text == id.text)
            } else {
                def.params
                    .iter()
                    .find(|p| !local.locals.contains_key(&p.name.text))
            }
            .ok_or("unknown argument")?;
            let mut value = self.term(&arg.value, env, depth)?.declared(&param.ty)?;
            needs_neighborhood |= value.algebra.is_none() && !value.conditions.is_empty();
            conditions.append(&mut value.conditions);
            local.formals.insert(param.name.text.clone());
            if local
                .locals
                .insert(param.name.text.clone(), Rc::new(value))
                .is_some()
            {
                return Err("duplicate argument".into());
            }
        }
        if let Some(guard) = &def.guard {
            let truth = match self.predicate(guard, &local, depth) {
                Ok(predicate) if predicate.conditions.is_empty() => predicate.exact,
                Ok(_) | Err(LoweringError::Unsupported(_)) => None,
                Err(error) => return Err(error),
            };
            match truth {
                Some(true) => (),
                Some(false) => return Err(LoweringError::GuardViolated(name)),
                None => return Err(LoweringError::GuardUncertified(name)),
            }
        }
        let mut value = self.term(&def.body, &local, depth)?;
        if needs_neighborhood {
            value.algebra = None;
        }
        value.conditions.extend(conditions);
        if let Some(ty) = &def.ty {
            value.declared(ty)
        } else {
            Ok(value)
        }
    }

    fn builtin(
        &mut self,
        name: &str,
        args: &[Arg],
        env: &Env,
        depth: u32,
    ) -> Result<Term, LoweringError> {
        let p = &self.program.resolved;
        if name == "len"
            && let [Arg { name: None, value }] = args
            && let ExprKind::Name(path) = &value.kind
            && (path.declaration
                || (!env.locals.contains_key(&path.dotted())
                    && !env.lets.contains_key(&path.dotted())))
            && p.is_table_name(
                path,
                env.theory.as_ref().and_then(|name| p.theories.get(name)),
            )
        {
            let table = p
                .tables
                .get(&path.dotted())
                .ok_or("Lean len requires an inline table")?;
            self.dependencies.insert(format!("table:{}", table.name));
            return self.literal(q_int(table.rows.len() as i128), Dim::dimensionless());
        }
        let arity = match name {
            "min" | "max" => 2,
            "abs" | "sqrt" | "exp" | "ln" | "log10" | "sin" | "cos" | "tan" | "sinh" | "cosh"
            | "tanh" | "asin" | "acos" | "atan" => 1,
            "dot" | "len" | "matvec" | "transpose" | "interp_linear" | "interp_monotone" => {
                return Err(format!("Lean lowering does not support `{name}`").into());
            }
            _ => return Err(format!("unsupported or unbound Lean reference {name}").into()),
        };
        if args.len() != arity || args.iter().any(|a| a.name.is_some()) {
            return Err(
                format!("Lean builtin {name} requires {arity} positional argument(s)").into(),
            );
        }
        let a = self.term(&args[0].value, env, depth)?;
        if arity == 2 {
            let b = self.term(&args[1].value, env, depth)?;
            let dim = a
                .dim
                .unify_additive(&b.dim)
                .ok_or_else(|| format!("incompatible {name} dimensions"))?;
            let mut conditions = a.conditions;
            conditions.extend(b.conditions);
            let exact = a
                .exact
                .zip(b.exact)
                .map(|(a, b)| if name == "min" { a.min(b) } else { a.max(b) });
            let text = if self.carrier == LeanCarrier::OrderedField {
                let guard = self.compare(CmpOp::Le, &a.text, &b.text);
                let (yes, no) = if name == "min" {
                    (&a.text, &b.text)
                } else {
                    (&b.text, &a.text)
                };
                self.if_text(&guard, yes, no)
            } else {
                format!("({name} {} {})", a.text, b.text)
            };
            return self.scalar(text, exact, dim, None, conditions);
        }
        if name == "abs" {
            let neg = self.negated_term(&a.text);
            let text = if self.carrier == LeanCarrier::OrderedField {
                let guard = self.compare(CmpOp::Le, "PlumbZero", &a.text);
                self.if_text(&guard, &a.text, &neg)
            } else {
                format!("(max {} {neg})", a.text)
            };
            return self.scalar(text, a.exact.map(|q| q.abs()), a.dim, None, a.conditions);
        }
        self.elementary(name, a)
    }

    fn elementary(&mut self, name: &str, a: Term) -> Result<Term, LoweringError> {
        let zero = self.rational_text(&q_int(0));
        let mut conditions = a.conditions;
        let circular = matches!(name, "sin" | "cos" | "tan");
        let inverse = matches!(name, "asin" | "acos" | "atan");
        let dim = if name == "sqrt" {
            a.dim.pow_const(Frac::new(1, 2))
        } else {
            let input = if circular {
                Dim::from_vec(DimRatVec::ANGLE)
            } else {
                Dim::dimensionless()
            };
            if !a.dim.compatible(&input) {
                return Err(format!("incompatible {name} argument dimension").into());
            }
            if inverse {
                Dim::from_vec(DimRatVec::ANGLE)
            } else if name == "log10" {
                Dim::log_scale()
            } else {
                Dim::dimensionless()
            }
        };
        let mut arg = a.text.to_string();
        let radians = if circular || inverse {
            // Plumb normalizes angles to arcseconds, while Mathlib uses radians.
            let scale = unit_symbol_scale("rad").expect("radian scale");
            self.scaled_pc_text(&scale.exact, scale.pc_pow)
        } else {
            String::new()
        };
        if circular {
            arg = format!("({arg} / {radians})");
        }
        let (function, import) = match name {
            "sqrt" => {
                conditions.insert(format!("({zero} ≤ {arg})"));
                ("sqrt", "Mathlib.Data.Real.Sqrt")
            }
            "exp" => ("exp", "Mathlib.Analysis.SpecialFunctions.Exp"),
            "ln" | "log10" => {
                conditions.insert(format!("({zero} < {arg})"));
                ("log", "Mathlib.Analysis.SpecialFunctions.Log.Basic")
            }
            "sin" => ("sin", TRIG),
            "cos" => ("cos", TRIG),
            "tan" => {
                conditions.insert(format!("(Real.cos {arg} ≠ {zero})"));
                ("tan", TRIG)
            }
            "sinh" | "cosh" | "tanh" => (name, "Mathlib.Analysis.Complex.Trigonometric"),
            "asin" | "acos" => {
                conditions.insert(format!("({} ≤ {arg})", self.rational_text(&q_int(-1))));
                conditions.insert(format!("({arg} ≤ {})", self.rational_text(&q_int(1))));
                (
                    if name == "asin" { "arcsin" } else { "arccos" },
                    "Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse",
                )
            }
            "atan" => (
                "arctan",
                "Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan",
            ),
            _ => unreachable!(),
        };
        self.imports.insert(import);
        let call = format!("(Real.{function} {arg})");
        let text = if inverse {
            format!("({call} * {radians})")
        } else if name == "log10" {
            format!("({call} / Real.log {})", self.rational_text(&q_int(10)))
        } else {
            call
        };
        self.scalar(text, None, dim, None, conditions)
    }

    fn derivative(
        &mut self,
        var: &Path,
        body: &Expr,
        env: &Env,
        depth: u32,
    ) -> Result<Term, LoweringError> {
        let actual = self.name(var, env, depth)?;
        let formal = env.formals.contains(&var.dotted());
        let (coordinate, mut body) = if formal {
            // Differentiate with respect to the formal argument before substituting the
            // caller's value, even when multiple arguments alias the same coordinate.
            let coordinate = self.binder("plumb_deriv", actual.dim.clone());
            let mut inner = env.clone();
            inner.formals.remove(&var.dotted());
            inner
                .coordinates
                .push((env.locals[&var.dotted()].clone(), coordinate.clone()));
            let body = self.term(body, &inner, depth)?;
            (coordinate, body)
        } else {
            if !actual.is_coordinate() {
                return Err("Lean derivative requires a scalar coordinate".into());
            }
            (actual.clone(), self.term(body, env, depth)?)
        };
        let dim = body.dim.div_dim(&coordinate.dim);
        let mut conditions = std::mem::take(&mut body.conditions);
        let point = &actual.text;
        let var = &coordinate.text;
        let at_point = |conditions: Conditions| {
            if formal {
                conditions
                    .into_iter()
                    .map(|condition| format!("(let {var} := {point}; {condition})"))
                    .collect()
            } else {
                conditions
            }
        };
        if body.algebra.is_some() {
            let mut derivative = self.differentiate(&body, &coordinate, depth)?;
            conditions.append(&mut derivative.conditions);
            if formal {
                derivative = self.substitute(&derivative, &coordinate, &actual, depth)?;
            }
            derivative.conditions.extend(at_point(conditions));
            derivative.conditions.extend(actual.conditions);
            return Ok(derivative);
        }
        self.imports.insert("Mathlib.Analysis.Calculus.Deriv.Basic");
        let function = format!("(fun {var} : Real => {})", body.text);
        let local_domain = if conditions.is_empty() {
            None
        } else {
            // The totalized Lean function must agree with Plumb near the point.
            let domain = conditions.iter().cloned().collect::<Vec<_>>().join(" ∧ ");
            Some(format!(
                "(Filter.Eventually (fun {var} : Real => {domain}) (nhds {point}))"
            ))
        };
        let mut conditions = at_point(conditions);
        conditions.extend(local_domain);
        conditions.insert(format!("(DifferentiableAt Real {function} {point})"));
        conditions.extend(actual.conditions);
        self.scalar(
            format!("(deriv {function} {point})"),
            None,
            dim,
            None,
            conditions,
        )
    }

    fn substitute(
        &mut self,
        term: &Term,
        var: &Term,
        replacement: &Term,
        depth: u32,
    ) -> Result<Term, LoweringError> {
        let depth = self.visit(depth)?;
        match &term.algebra.as_deref().expect("rational expression").expr {
            Algebra::Variable if term.text == var.text => Ok(replacement.clone()),
            Algebra::Constant | Algebra::Variable => Ok(term.clone()),
            Algebra::Neg(a) => {
                let a = self.substitute(a, var, replacement, depth)?;
                self.negate(a)
            }
            Algebra::Binary(op, operands) => {
                let (a, b) = operands.as_ref();
                let a = self.substitute(a, var, replacement, depth)?;
                let b = self.substitute(b, var, replacement, depth)?;
                self.binary(*op, a, b)
            }
            Algebra::Power(a, n) => {
                let a = self.substitute(a, var, replacement, depth)?;
                self.integer_power(a, *n)
            }
        }
    }

    fn differentiate(&mut self, a: &Term, var: &Term, depth: u32) -> Result<Term, LoweringError> {
        let depth = self.visit(depth)?;
        let dim = a.dim.div_dim(&var.dim);
        match &a.algebra.as_deref().expect("rational expression").expr {
            Algebra::Constant => self.literal(q_int(0), dim),
            Algebra::Variable => self.literal(q_int(i128::from(a.text == var.text)), dim),
            Algebra::Neg(a) => {
                let derivative = self.differentiate(a, var, depth)?;
                self.negate(derivative)
            }
            Algebra::Binary(op, operands) => {
                let (a, b) = operands.as_ref();
                let da = self.differentiate(a, var, depth)?;
                let db = self.differentiate(b, var, depth)?;
                match op {
                    BinOp::Add | BinOp::Sub => self.derivative_binary(*op, da, db),
                    BinOp::Mul => {
                        let left = self.derivative_binary(BinOp::Mul, da, b.clone())?;
                        let right = self.derivative_binary(BinOp::Mul, a.clone(), db)?;
                        self.derivative_binary(BinOp::Add, left, right)
                    }
                    BinOp::Div => {
                        let quotient = self.binary(BinOp::Div, a.clone(), b.clone())?;
                        let right = self.derivative_binary(BinOp::Mul, quotient, db)?;
                        let numerator = self.derivative_binary(BinOp::Sub, da, right)?;
                        self.derivative_binary(BinOp::Div, numerator, b.clone())
                    }
                    _ => unreachable!(),
                }
            }
            Algebra::Power(base, n) => {
                let derivative = self.differentiate(base, var, depth)?;
                if *n == 0 || derivative.is_zero() {
                    return self.literal(q_int(0), dim);
                }
                if *n == 1 {
                    return Ok(derivative);
                }
                let coefficient = self.literal(q_int(i128::from(*n)), Dim::dimensionless())?;
                let power = self.integer_power(
                    base.as_ref().clone(),
                    n.checked_sub(1).ok_or("derivative exponent overflow")?,
                )?;
                let factor = self.derivative_binary(BinOp::Mul, coefficient, power)?;
                self.derivative_binary(BinOp::Mul, factor, derivative)
            }
        }
    }

    fn derivative_binary(&mut self, op: BinOp, a: Term, b: Term) -> Result<Term, LoweringError> {
        let one = |x: &Term| x.dim.is_dimensionless() && x.exact.as_ref().is_some_and(One::is_one);
        let a_zero = a.is_zero();
        let b_zero = b.is_zero();
        let mut result = self.binary(op, a.clone(), b.clone())?;
        let simplified = match op {
            BinOp::Add | BinOp::Sub if b_zero => Some(a),
            BinOp::Add if a_zero => Some(b),
            BinOp::Mul | BinOp::Div if one(&b) => Some(a),
            BinOp::Mul if one(&a) => Some(b),
            BinOp::Mul if a_zero || b_zero => Some(self.literal(q_int(0), result.dim.clone())?),
            _ => None,
        };
        if let Some(mut simple) = simplified {
            simple.conditions.append(&mut result.conditions);
            Ok(simple)
        } else {
            Ok(result)
        }
    }
}

fn rational_bits(q: &Q) -> u64 {
    q.numer().bits().max(q.denom().bits())
}

fn field_natural(value: &BigUint) -> String {
    const TWO: &str = "(PlumbAdd PlumbOne PlumbOne)";
    let bits = value.bits();
    match bits {
        0 => "PlumbZero".into(),
        1 => "PlumbOne".into(),
        _ => {
            let mut text = String::new();
            for bit in 0..bits - 2 {
                if value.bit(bit) {
                    text.push_str("(PlumbAdd PlumbOne ");
                }
                text.push_str("(PlumbMul ");
                text.push_str(TWO);
                text.push(' ');
            }
            if value.bit(bits - 2) {
                text.push_str("(PlumbAdd PlumbOne ");
                text.push_str(TWO);
                text.push(')');
            } else {
                text.push_str(TWO);
            }
            for bit in (0..bits - 2).rev() {
                text.push(')');
                if value.bit(bit) {
                    text.push(')');
                }
            }
            text
        }
    }
}

fn field_power(base: &str, power: i32) -> String {
    use std::fmt::Write;

    let unsigned = power.unsigned_abs();
    let positive = match unsigned {
        0 => "PlumbOne".into(),
        1 => base.to_owned(),
        2 => format!("(PlumbMul {base} {base})"),
        _ => {
            let mut text = format!("(let PlumbPow0 := {base}; ");
            let mut factors = Vec::new();
            let mut bits = unsigned;
            let mut i = 0;
            loop {
                if bits & 1 != 0 {
                    factors.push(format!("PlumbPow{i}"));
                }
                bits >>= 1;
                if bits == 0 {
                    break;
                }
                write!(
                    text,
                    "let PlumbPow{} := PlumbMul PlumbPow{i} PlumbPow{i}; ",
                    i + 1
                )
                .expect("writing to String");
                i += 1;
            }
            let product = factors
                .into_iter()
                .reduce(|a, b| format!("(PlumbMul {a} {b})"));
            text.push_str(&product.expect("positive power has a factor"));
            text.push(')');
            text
        }
    };
    if power < 0 {
        format!("(PlumbInv {positive})")
    } else {
        positive
    }
}

fn power_text(power: i32) -> String {
    let ty = if power >= 0 { "Nat" } else { "Int" };
    format!("({power} : {ty})")
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::check::{MemoryStore, prepare};
    use crate::syntax::span::SourceFile;

    fn program(source: &str) -> ElaboratedProgram {
        prepare(
            &[SourceFile::new("lean.plumb", source)],
            &BTreeMap::new(),
            &MemoryStore::default(),
            None,
        )
        .unwrap_or_else(|errors| panic!("{source}\n{errors:?}"))
        .program
    }

    fn goal(declarations: &str, prop: &str) -> Result<LeanGoal, String> {
        let source = format!("{declarations}\nclaim demo : {prop} by lean \"proof.lean\"\n");
        let program = program(&source);
        lower(&program, &program.resolved.claims["demo"]).map_err(|err| err.to_string())
    }

    #[test]
    fn lowering_certifies_rational_guards_and_hashes_their_dependencies() {
        let declarations = "def cutoff = 1\ndef allowed(x) when x > cutoff = x";
        let inside = goal(declarations, "allowed(3) == 3").unwrap();
        let changed = goal(
            &declarations.replace("cutoff = 1", "cutoff = 2"),
            "allowed(3) == 3",
        )
        .unwrap();
        assert_eq!(inside.proposition, changed.proposition);
        assert_ne!(
            inside.dependency_closure_sha256,
            changed.dependency_closure_sha256
        );
        assert!(
            goal(declarations, "allowed(1) == 1")
                .unwrap_err()
                .contains("domain guard failed")
        );
        assert!(
            goal("def supported(x) when x < pi = x", "supported(1) == 1")
                .unwrap_err()
                .contains("domain guard could not be certified")
        );
        assert!(
            goal(
                declarations,
                "(if 1 > 0 then allowed(3) else allowed(1)) == 3"
            )
            .is_ok()
        );
        assert!(
            goal(
                declarations,
                "forall x in [0, 1], (if x > 0 then allowed(3) else allowed(1)) == 3"
            )
            .unwrap_err()
            .contains("domain guard could not be certified")
        );
    }

    #[test]
    fn ordered_field_refutation_negates_only_the_body() {
        let proposition = "exists x in [1, 2], x * x == 2";
        let proof = goal("", proposition).unwrap();
        let program = program(&format!(
            "claim proof : {proposition} by lean refute \"proof.lean\""
        ));
        let refutation = lower(&program, &program.resolved.claims["proof"]).unwrap();
        let body = proof
            .proposition
            .strip_prefix(ORDERED_FIELD)
            .unwrap()
            .trim();
        assert_eq!(
            refutation.proposition,
            ordered_field_body(&format!("¬ {body}"))
        );
        assert_ne!(proof.statement_sha256, refutation.statement_sha256);
    }

    #[test]
    fn ordered_field_quantifiers_keep_endpoint_order_and_units() {
        let hundred = field_natural(&BigUint::from(100u32));
        for (source, expected) in [
            (
                "forall x in [0, 1], x == x",
                "∀ (x : PlumbR), (PlumbLe PlumbZero x) → (PlumbLe x PlumbOne) → (x = x)".into(),
            ),
            (
                "exists x in (0, 1), x == x",
                "∃ (x : PlumbR), (PlumbLt PlumbZero x) ∧ (PlumbLt x PlumbOne) ∧ (x = x)".into(),
            ),
            (
                "forall x in (-inf, 1], x == x",
                "∀ (x : PlumbR), (PlumbLe x PlumbOne) → (x = x)".into(),
            ),
            (
                "exists x in [0, inf), x == x",
                "∃ (x : PlumbR), (PlumbLe PlumbZero x) ∧ (x = x)".into(),
            ),
            (
                "exists x in (-inf, inf), x == x",
                "∃ (x : PlumbR), (x = x)".into(),
            ),
            (
                "forall d in (0 m, 0.1 km], d <= 100 m",
                format!(
                    "∀ (d : PlumbR), (PlumbLt PlumbZero d) → (PlumbLe d {hundred}) → (PlumbLe d {hundred})"
                ),
            ),
            (
                "forall d in (0 m, inf), d > 0 m",
                "∀ (d : PlumbR), (PlumbLt PlumbZero d) → (PlumbLt PlumbZero d)".into(),
            ),
        ] {
            let lowered = goal("", source).unwrap();
            assert_eq!(lowered.carrier, LeanCarrier::OrderedField);
            assert_eq!(lowered.imports, ["Std"]);
            assert_eq!(lowered.proposition, ordered_field_body(&expected));
        }
    }

    #[test]
    fn quantifiers_cannot_specialize_to_rationals_or_capture_binders() {
        let non_square = goal("", "forall x in [1, 2], x * x != 2").unwrap();
        assert_eq!(non_square.carrier, LeanCarrier::OrderedField);
        assert!(non_square.proposition.starts_with("∀ (PlumbR : Type)"));
        assert!(
            non_square
                .proposition
                .contains("(PlumbMul x x) ≠ (PlumbAdd PlumbOne PlumbOne)")
        );
        assert!(!non_square.proposition.contains("Rat"));

        let shadowed = goal("", "forall x in [0, 1], exists x in [x, x], x == x").unwrap();
        assert!(shadowed.proposition.ends_with(
            "→ ((PlumbLe x x) ∧ ∃ («plumb_1» : PlumbR), (PlumbLe x «plumb_1») ∧ (PlumbLe «plumb_1» x) ∧ («plumb_1» = «plumb_1»)))"
        ));
        let collision = goal(
            "",
            "forall PlumbR in [0, 1], forall plumb_0 in [0, 1], PlumbR == plumb_0",
        )
        .unwrap();
        assert!(collision.proposition.contains("(«plumb_0» = «plumb_1»)"));
        let keyword = goal("", "forall match in [0, 1], match == match").unwrap();
        assert!(keyword.proposition.contains("(«match» : PlumbR)"));
    }

    #[test]
    fn interval_nonemptiness_is_checked_before_quantifying() {
        for prop in [
            "forall x in [1, 0], 1 == 2",
            "forall x in (1, 1), 1 == 2",
            "exists x in [1, 1), 1 == 1",
        ] {
            assert_eq!(goal("", prop).unwrap_err(), "quantifier interval is empty");
        }
        for (interval, relation) in [("[a, 0]", "PlumbLe"), ("[a, 0)", "PlumbLt")] {
            let prop = format!("forall a in [0, 2], forall x in {interval}, 1 == 2");
            let goal = goal("", &prop).unwrap();
            assert!(
                goal.proposition
                    .contains(&format!("→ (({relation} a PlumbZero) ∧ ∀ (x : PlumbR)")),
                "{}",
                goal.proposition
            );
        }
        let theory = "theory T {\n  p : 1 in [2, 1]\n}";
        assert_eq!(
            goal(theory, "T.p == T.p").unwrap_err(),
            "theory parameter interval is empty"
        );
        let theory = "theory T {\n  p : 1 in [pi, 2]\n}";
        let symbolic = goal(theory, "T.p == T.p").unwrap();
        assert_eq!(symbolic.carrier, LeanCarrier::Real);
        assert!(
            symbolic
                .proposition
                .starts_with("((Real.pi ≤ ((2 : Rat) : Real)) ∧ ∀ ")
        );
        let theory = "theory A {\n  p : 1 in [0, B.q]\n}\ntheory B {\n  q : 1 in [1, 2]\n}";
        let symbolic = goal(theory, "A.p == A.p").unwrap();
        assert!(
            symbolic
                .proposition
                .contains("→ ((PlumbLe PlumbZero «p_B_q») ∧ ∀ («p_A_p» : PlumbR)"),
            "{}",
            symbolic.proposition
        );
    }

    #[test]
    fn user_values_named_inf_remain_finite_endpoints() {
        for declarations in [
            "def inf = 1",
            r#"convention inf : 1 = 1 "finite test limit""#,
        ] {
            let bounded = goal(declarations, "forall x in [0, inf], x <= 1").unwrap();
            assert!(
                bounded
                    .proposition
                    .ends_with("→ (PlumbLe x PlumbOne) → (PlumbLe x PlumbOne))")
            );
        }
        let local = goal("", "forall inf in [0, 1], forall x in [0, inf], x <= inf").unwrap();
        assert!(
            local
                .proposition
                .ends_with("→ (PlumbLe x «inf») → (PlumbLe x «inf»)))")
        );
    }

    #[test]
    fn rational_folds_lower_inline_cells_and_scalar_builtins() {
        let table = "table samples (v)\n  | a => -2\n  | b => 3";
        let prop = r#"0 < sum(row in samples, abs(row["v"])) <= prod(row in samples, max(min(abs(row["v"]), 4), 1))"#;
        let lowered = goal(table, prop).unwrap();
        assert_eq!(lowered.imports, ["Std"]);
        assert!(lowered.proposition.contains("max (min"));
        assert!(lowered.proposition.contains(" ∧ "));
        assert_ne!(
            lowered.dependency_closure_sha256,
            goal(&table.replace("=> 3", "=> 4"), prop)
                .unwrap()
                .dependency_closure_sha256,
        );
    }

    #[test]
    fn theory_parameter_boxes_are_outer_and_digest_pinned() {
        let theory = "theory T {\n  z : 1\n  p : m in [2, 3]\n  def f(x : m) = p + x\n}";
        let prop = "forall x in [0 m, 1 m], T.f(x) >= T.p and T.z == T.z";
        let lowered = goal(theory, prop).unwrap();
        let changed = goal(&theory.replace("[2, 3]", "[1, 3]"), prop).unwrap();
        assert!(lowered.proposition.contains(
            "∀ («p_T_p» : PlumbR), (PlumbLe (PlumbAdd PlumbOne PlumbOne) «p_T_p») → (PlumbLe «p_T_p» (PlumbAdd PlumbOne (PlumbAdd PlumbOne PlumbOne))) → ∀ («p_T_z» : PlumbR), "
        ));
        assert_ne!(
            lowered.dependency_closure_sha256,
            changed.dependency_closure_sha256
        );
        assert_ne!(lowered.statement_sha256, changed.statement_sha256);
    }

    #[test]
    fn theory_predicates_restrict_lean_proofs_and_refutations() {
        let theory = "theory T {\n  p : 1 in [0, 1]\n  where p == 0\n}";
        let prop = "T.p == 0";
        let proof = goal(theory, prop).unwrap();
        let body = proof
            .proposition
            .strip_prefix(ORDERED_FIELD)
            .unwrap()
            .trim();
        assert!(
            body.ends_with("(«p_T_p» = PlumbZero) → («p_T_p» = PlumbZero))"),
            "{body}"
        );
        let program = program(&format!(
            "{theory}\nclaim demo : {prop} by lean refute \"counter.lean\""
        ));
        let refutation = lower(&program, &program.resolved.claims["demo"]).unwrap();
        assert_eq!(
            refutation.proposition,
            ordered_field_body(&format!("¬ {body}"))
        );
    }

    #[test]
    fn inherited_theory_predicates_can_introduce_parameters_and_must_lower() {
        let theory = r#"
theory Base {
  p in [0, 1]
  q in [0, 1]
  where p == q
}
theory T extends Base {
  where q == 0
}
"#;
        let proof = goal(theory, "T.p == 0").unwrap();
        let expected = "(«p_T_p» = «p_T_q») → («p_T_q» = PlumbZero) → («p_T_p» = PlumbZero))";
        assert!(
            proof.proposition.ends_with(expected),
            "{}",
            proof.proposition
        );
        let unsupported = theory.replace("p == q", "p == integral(x in range(0, 1), x) * q");
        let err = goal(&unsupported, "T.p == 0").unwrap_err();
        assert!(err.contains("cannot lower `where` clause"), "{err}");
    }

    #[test]
    fn qualified_definitions_in_where_use_the_active_theorys_coordinates() {
        let theory = r#"
theory Base {
  p in [0, 2]
  cap in [0, 1]
  def upper = cap
  where p <= Base.upper
}
theory T extends Base {
  cap in [0, 2]
}
"#;
        let proof = goal(theory, "T.p <= T.cap").unwrap();
        assert!(
            !proof.proposition.contains("p_Base_cap"),
            "{}",
            proof.proposition
        );
        let guard = "(PlumbLe «p_T_p» «p_T_cap»)";
        assert!(
            proof.proposition.ends_with(&format!("{guard} → {guard})")),
            "{}",
            proof.proposition
        );
    }

    #[test]
    fn rational_derivatives_expand_definitions_and_let_bindings() {
        let lowered = goal("", "forall x in [-1, 1], deriv(x, x^3 + 2*x) == 3*x^2 + 2").unwrap();
        assert_eq!(lowered.imports, ["Std"]);
        assert!(!lowered.proposition.contains("deriv"));
        assert!(lowered.proposition.contains("(PlumbMul x x)"));

        let declarations =
            "def cubic(y : m) = let z = y^3 in z\ndef slope(y : m) = deriv(y, cubic(y))";
        let lowered = goal(declarations, "slope(2 m) == 12 m^2").unwrap();
        assert_eq!(lowered.carrier, LeanCarrier::Rat);
        assert!(lowered.proposition.contains("((2 : Rat) ^ (2 : Nat))"));
        let alias = goal(
            "def partial(x : 1, y : 1) = deriv(x, x + y)",
            "forall x in [-1, 1], partial(x, x) == 1",
        )
        .unwrap();
        assert!(alias.proposition.ends_with("(PlumbOne = PlumbOne))"));

        let quotient = goal("", "forall x in [1, 2], deriv(x, 1 / x) == -1 / x^2").unwrap();
        assert!(quotient.proposition.contains("(x ≠ PlumbZero)"));
    }

    #[test]
    fn real_operations_pin_imports_and_use_exact_casts() {
        for (prop, function) in [
            ("sqrt(4 m^2) == 2 m", "Real.sqrt"),
            ("exp(0) == 1", "Real.exp"),
            ("ln(1) == 0", "Real.log"),
            ("log10(10) == 1 mag", "/ Real.log ((10 : Rat) : Real)"),
            ("sin(90 deg) == 1", "Real.sin (((324000 : Rat) : Real) / "),
            ("cos(0 rad) == 1", "Real.cos"),
            ("tan(0 deg) == 0", "Real.cos"),
            ("sinh(0) == 0", "Real.sinh"),
            ("cosh(0) == 1", "Real.cosh"),
            ("tanh(0) == 0", "Real.tanh"),
            ("asin(1) == 90 deg", "Real.arcsin"),
            ("acos(1) == 0 deg", "Real.arccos"),
            ("atan(1) == 45 deg", "Real.arctan"),
            ("pi > 3", "Real.pi"),
            (
                "1 Mpc == 1000000 pc",
                "((96939420213600000 : Rat) : Real) / Real.pi",
            ),
            ("4^(1/2) == 2", "Real.rpow"),
            ("forall x in [1, 2], 2^x > 0", "Real.rpow"),
            (
                "forall x in [0, 1], deriv(x, exp(x / 2)) == exp(x / 2) / 2",
                "deriv (fun x : Real =>",
            ),
        ] {
            let lowered = goal("", prop).unwrap();
            assert_eq!(lowered.carrier, LeanCarrier::Real, "{prop}");
            assert!(
                lowered.imports.iter().all(|m| m.starts_with("Mathlib.")),
                "{prop}"
            );
            assert!(lowered.imports.windows(2).all(|m| m[0] < m[1]), "{prop}");
            assert!(
                lowered.proposition.contains(function),
                "{}",
                lowered.proposition
            );
            assert!(lowered.proposition.contains(": Rat) : Real)"), "{prop}");
        }
        let rat = goal("", "1 == 1").unwrap();
        let real = goal("", "exp(0) == 1").unwrap();
        assert_eq!(
            rat.dependency_closure_sha256,
            real.dependency_closure_sha256
        );
        assert_ne!(rat.statement_sha256, real.statement_sha256);
    }

    #[test]
    fn real_guards_cover_partial_builtins() {
        for (source, guard) in [
            (
                "forall x in [0 deg, 100 deg], tan(x) == tan(x)",
                "(Real.cos (x / ",
            ),
            (
                "forall x in [-2, 2], asin(x) == asin(x)",
                "(((-1 : Rat) : Real) ≤ x) ∧ (x ≤ ((1 : Rat) : Real))",
            ),
            (
                "forall x in [-1, 1], sqrt(x) == sqrt(x)",
                "(((0 : Rat) : Real) ≤ x) ∧ (",
            ),
            (
                "forall x in [-1, 1], x^(1/2) == x^(1/2)",
                "(((0 : Rat) : Real) ≤ x) ∧ (",
            ),
            (
                "forall x in [-1, 1], x^(-1/2) == x^(-1/2)",
                "(((0 : Rat) : Real) < x) ∧ (",
            ),
            (
                "forall x in [-1, 1], forall y in [-1, 1], x^y == x^y",
                "((((0 : Rat) : Real) < x) ∨ ((x = ((0 : Rat) : Real)) ∧ (((0 : Rat) : Real) < y)))",
            ),
        ] {
            let lowered = goal("", source).unwrap();
            assert_eq!(lowered.carrier, LeanCarrier::Real);
            assert!(
                lowered.proposition.contains(guard),
                "{}",
                lowered.proposition
            );
            if source.contains("tan(") {
                assert!(lowered.proposition.contains("≠ ((0 : Rat) : Real)) ∧"));
            }
        }
    }

    #[test]
    fn guards_stay_inside_their_quantifier_and_branch() {
        let division = goal("", "forall x in [-1, 1], (1 / x) * 0 == 0").unwrap();
        assert!(
            division.proposition.contains("→ ((x ≠ PlumbZero) ∧"),
            "{}",
            division.proposition
        );
        let negation = goal("", "not (1 / 0 == 0)").unwrap_err();
        assert!(negation.contains("zero divisor"));
        let negative = goal("", "forall x in [-1, 1], x^-1 == x^-1").unwrap();
        assert!(negative.proposition.contains("(x ≠ PlumbZero)"));
        let choice = goal(
            "",
            "forall x in [-1, 1], (let y = x in (if y != 0 then 1 / y else 0)) * x == 1 or x == 0",
        )
        .unwrap();
        assert!(
            choice
                .proposition
                .contains("((x ≠ PlumbZero) → (x ≠ PlumbZero)) ∧")
        );
        assert!(choice.proposition.contains(" ∨ "));
        let endpoint = goal("", "forall x in [-1, 1], exists y in [1/x, 1/x], y == y").unwrap();
        assert!(
            endpoint.proposition.contains("→ ((PlumbLe (PlumbMul PlumbOne (PlumbInv x)) (PlumbMul PlumbOne (PlumbInv x))) ∧ (x ≠ PlumbZero) ∧ ∃"),
            "{}",
            endpoint.proposition
        );

        let derivative = goal("", "forall x in [0, 1], deriv(x, ln(x)) == 1/x").unwrap();
        assert!(derivative.proposition.contains("DifferentiableAt Real"));
        assert!(
            derivative
                .proposition
                .contains("Filter.Eventually (fun x : Real => (((0 : Rat) : Real) < x)) (nhds x)")
        );
        let by_argument = goal("def f(x : 1) = deriv(x, ln(x))", "f(2) == 1/2").unwrap();
        assert!(
            by_argument
                .proposition
                .contains("let «plumb_deriv» := ((2 : Rat) : Real);")
        );
    }

    #[test]
    fn unsupported_goals_and_lowering_limits_refuse() {
        for source in [
            "claim demo : as x -> 0, x -> 0 by asymptotic_ratio",
            "def identity(x : 1) = x\nclaim demo : invariant identity under (x) -> (x) by exact_scaling",
        ] {
            let program = program(source);
            let result = lower(&program, &program.resolved.claims["demo"]);
            assert!(result.is_err_and(|error| error.to_string().contains("limit or invariance")));
        }
        let family = goal(
            "table samples (v)\n  | a => 1",
            "forall row in samples, 1 == 1",
        )
        .unwrap_err();
        assert!(family.contains("family `samples`"));
        let dimensions = goal("", "forall x in [1, 2 m], x == x").unwrap_err();
        assert!(dimensions.contains("endpoint dimensions"));

        for judge in ["at x = 1", "witness x = 1", "accept 1 == 1"] {
            let prop = format!("forall x in [0, 1], x == x\n  {judge}\n ");
            assert!(goal("", &prop).unwrap_err().contains("cannot erase"));
        }

        let p = program("claim demo : forall x in [0, 1], x == x by lean \"proof.lean\"");
        let Goal::Prop(prop) = &p.resolved.claims["demo"].goal else {
            unreachable!()
        };
        let mut emitter = Emitter::new(&p, LeanCarrier::Rat);
        assert!(
            emitter
                .proposition(prop, &Env::default(), 1)
                .is_err_and(|error| error.to_string().contains("lowering depth"))
        );
        assert!(
            emitter
                .builtin("sqrt", &[], &Env::default(), LOWERING_DEPTH)
                .is_err_and(|error| error.to_string().contains("requires 1 positional"))
        );
        emitter.nodes = 1;
        assert!(
            emitter
                .claim(prop, &[], false)
                .unwrap_err()
                .to_string()
                .contains("lowering budget")
        );
    }

    #[test]
    fn algebra_tracking_caps_the_depth_of_shared_terms() {
        let p = program("claim demo : 1 == 1 by lean \"proof.lean\"");
        let mut emitter = Emitter::new(&p, LeanCarrier::OrderedField);
        let mut term = emitter.binder("x", Dim::dimensionless());
        for _ in 1..LOWERING_DEPTH {
            term = emitter.negate(term).unwrap();
        }
        assert_eq!(term.algebra.as_ref().unwrap().depth, LOWERING_DEPTH);
        let over = emitter.negate(term).unwrap();
        assert!(over.algebra.is_none());
        assert!(emitter.negate(over).unwrap().algebra.is_none());
    }
}
