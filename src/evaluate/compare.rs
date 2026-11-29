use crate::domain::{Disposition, ExecutionState, Finding, PremiseAdmissibility, UnassessedReason};
use crate::evaluate::ledger::collect_compare_ledger;
use crate::syntax::ir::{ElaboratedProgram, ResolvedCompare};
use std::collections::BTreeMap;

pub fn evaluate_compare(program: &ElaboratedProgram, compare: &ResolvedCompare) -> Finding {
    Finding {
        obligation_id: compare.name.clone(),
        execution: ExecutionState::NotRun,
        premise_admissibility: PremiseAdmissibility::Unchecked,
        disposition: Disposition::Unassessed {
            reason: UnassessedReason::NoApplicableChecker,
        },
        assumptions: collect_compare_ledger(&program.resolved, compare),
        active_biases: Vec::new(),
        checker_id: Some(compare.method.name.text.clone()),
        bridge_id: None,
        measures: BTreeMap::new(),
    }
}
