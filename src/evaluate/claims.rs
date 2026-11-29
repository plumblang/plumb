use crate::domain::{Disposition, ExecutionState, Finding, PremiseAdmissibility, UnassessedReason};
use crate::evaluate::ledger::collect_claim_ledger;
use crate::syntax::ir::{ElaboratedProgram, ResolvedClaim};
use std::collections::BTreeMap;

pub fn evaluate_claim(program: &ElaboratedProgram, claim: &ResolvedClaim) -> Finding {
    Finding {
        obligation_id: claim.name.clone(),
        execution: ExecutionState::NotRun,
        premise_admissibility: PremiseAdmissibility::Unchecked,
        disposition: Disposition::Unassessed {
            reason: UnassessedReason::NoApplicableChecker,
        },
        assumptions: collect_claim_ledger(&program.resolved, claim),
        active_biases: Vec::new(),
        checker_id: Some(claim.method.name.text.clone()),
        bridge_id: None,
        measures: BTreeMap::new(),
    }
}
