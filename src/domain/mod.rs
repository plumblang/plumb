pub mod assumption;
pub mod data;
pub mod factor;
pub(crate) mod names;
pub use factor::{Factor, FactorAxis, FactorDomainBound, IntervalBound};
pub mod json;
pub mod units;
pub mod verdict;

pub use assumption::{Assumption, AssumptionId, AssumptionKind, AssumptionLedger};
pub use json::{StrictJsonError, parse_json_strict};
pub use verdict::{
    Accommodation, AssumptionHittingSets, AttemptEnvelope, AuditBody, AuditStatus, AuditSummary,
    ComparisonRecord, ComparisonVerdict, Complexity, ConflictKind, CoverageMatrix, Disposition,
    EvidenceMethod, ExclusionReason, ExecutionState, Finding, NextAction, ObligationId, Outcome,
    PremiseAdmissibility, Receipt, RefusalReason, ScopeId, ScopeNote, UnassessedReason,
    UnresolvedReason,
};
