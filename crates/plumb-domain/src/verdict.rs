use crate::{
    AssumptionLedger, AxiomSummary, IntervalBound, Measure, Measures,
    measure::check_comparison_value,
};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

pub type ScopeId = String;
pub type ObligationId = String;

// Serde ignores the payload of internally tagged unit variants unless it is read explicitly.
fn empty_variant<'de, D: serde::Deserializer<'de>>(deserializer: D) -> Result<(), D::Error> {
    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Empty {}
    Empty::deserialize(deserializer).map(|_| ())
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "state", rename_all = "snake_case", deny_unknown_fields)]
pub enum ExecutionState {
    #[serde(deserialize_with = "empty_variant")]
    NotRun,
    #[serde(deserialize_with = "empty_variant")]
    Completed,
    Failed {
        error: String,
    },
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "status", rename_all = "snake_case", deny_unknown_fields)]
pub enum PremiseAdmissibility {
    Witnessed {
        witness: String,
    },
    #[serde(deserialize_with = "empty_variant")]
    Unchecked,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum EvidenceMethod {
    ReviewedAnalytic,
    MachineCheckedCertificate,
    StatisticalComparison,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum ConflictKind {
    ExactWitness,
    CertifiedEnclosure,
    DeclaredBudgetExceeded,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum ExclusionReason {
    OutOfClaimedScope,
    RegimeNotApplicable,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum UnassessedReason {
    OpenObligation,
    NoApplicableChecker,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum RefusalReason {
    MissingBridge,
    MissingAsset,
    MissingAssumption,
    BackendUnavailable,
    Unsupported,
    DomainViolation,
    IncompatibleConditioning,
    UnknownDatasetDependence,
    UnspecifiedUncertainty,
    AxisMismatch,
    NonPositiveDefiniteCovariance,
    UnconsumedBias,
    BlockedByUpstream,
    CircularCalibration,
    AmbiguousBridge,
}

impl RefusalReason {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::MissingBridge => "missing_bridge",
            Self::MissingAsset => "missing_asset",
            Self::MissingAssumption => "missing_assumption",
            Self::BackendUnavailable => "backend_unavailable",
            Self::Unsupported => "unsupported",
            Self::DomainViolation => "domain_violation",
            Self::IncompatibleConditioning => "incompatible_conditioning",
            Self::UnknownDatasetDependence => "unknown_dataset_dependence",
            Self::UnspecifiedUncertainty => "unspecified_uncertainty",
            Self::AxisMismatch => "axis_mismatch",
            Self::NonPositiveDefiniteCovariance => "non_positive_definite_covariance",
            Self::UnconsumedBias => "unconsumed_bias",
            Self::BlockedByUpstream => "blocked_by_upstream",
            Self::CircularCalibration => "circular_calibration",
            Self::AmbiguousBridge => "ambiguous_bridge",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum UnresolvedReason {
    BoundTooLoose,
    Timeout,
    WorkLimit,
    OptimizerInconclusive,
    InsufficientPower,
}

impl UnresolvedReason {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::BoundTooLoose => "bound_too_loose",
            Self::Timeout => "timeout",
            Self::WorkLimit => "work_limit",
            Self::OptimizerInconclusive => "optimizer_inconclusive",
            Self::InsufficientPower => "insufficient_power",
        }
    }
}

crate::json_object! {
    /// The empirical question, independent of the candidate prediction and the outcome.
    pub struct ComparisonInputs {
        pub units: Vec<String>,
        pub rows_sha256: String,
        pub data_sha256: String,
        pub uncertainty_sha256: String,
        pub conditions_sha256: String,
    }
}

crate::json_object! {
    pub struct ComparisonRecord {
        pub metric: String,
        pub conditioning: String,
        pub observation_sha256: String,
        pub prediction_sha256: String,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        pub covariance_sha256: Option<String>,
        pub axis_sha256: String,
        pub value: Measure,
        pub unit: String,
    } => check_record
}

fn check_record(record: &ComparisonRecord) -> Result<(), String> {
    check_comparison_value(&record.metric, &record.value)
}

/// Coordinates that vary along a certified fit null direction, or active unbounded shifts.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case", deny_unknown_fields)]
pub enum Degeneracy {
    DependentParameters(Vec<String>),
    UnboundedSystematics(Vec<String>),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum SystematicsEvidence {
    FeasibleWitness,
    CutoffCrossing,
}

impl SystematicsEvidence {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::FeasibleWitness => "feasible_witness",
            Self::CutoffCrossing => "cutoff_crossing",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SystematicsAssessment {
    pub evidence: SystematicsEvidence,
    pub limited_by: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "outcome", rename_all = "snake_case", deny_unknown_fields)]
pub enum Outcome {
    ConditionalResult {
        method: EvidenceMethod,
        detail: String,
    },
    Compared {
        record: ComparisonRecord,
    },
    Conflict {
        kind: ConflictKind,
        method: EvidenceMethod,
        witness: String,
    },
    NonIdentifiable {
        method: EvidenceMethod,
        direction: Degeneracy,
        degeneracy_witness: String,
    },
    SystematicsLimited {
        evidence: SystematicsEvidence,
        limited_by: Vec<String>,
        #[serde(
            default,
            deserialize_with = "crate::measure::optional_interval",
            skip_serializing_if = "Option::is_none"
        )]
        enclosure: Option<IntervalBound>,
        detail: String,
    },
    Unresolved {
        reason: UnresolvedReason,
        detail: String,
    },
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "disposition", rename_all = "snake_case", deny_unknown_fields)]
pub enum Disposition {
    OutOfScope {
        reason: ExclusionReason,
    },
    Unassessed {
        reason: UnassessedReason,
    },
    Blocked {
        reason: RefusalReason,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        blocked_by: Option<ObligationId>,
        detail: String,
    },
    Evaluated {
        outcome: Outcome,
    },
}

impl Disposition {
    pub fn class_key(&self) -> &'static str {
        match self {
            Disposition::OutOfScope { .. } => "out_of_scope",
            Disposition::Unassessed { .. } => "unassessed",
            Disposition::Blocked { .. } => "blocked",
            Disposition::Evaluated { outcome } => match outcome {
                Outcome::ConditionalResult { .. } => "conditional_result",
                Outcome::Compared { .. } => "compared",
                Outcome::Conflict { .. } => "conflict",
                Outcome::NonIdentifiable { .. } => "non_identifiable",
                Outcome::SystematicsLimited { .. } => "systematics_limited",
                Outcome::Unresolved { .. } => "unresolved",
            },
        }
    }
}

#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SelectionLineage {
    pub observable: String,
    pub predicate: String,
    pub inputs: BTreeSet<String>,
    pub tables: BTreeMap<String, Option<BTreeSet<String>>>,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ObservationLineage {
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub selections: Vec<SelectionLineage>,
    pub origins: BTreeSet<String>,
    pub tags: BTreeSet<String>,
    #[serde(default, skip_serializing_if = "BTreeSet::is_empty")]
    pub definitions: BTreeSet<String>,
    #[serde(default, skip_serializing_if = "BTreeSet::is_empty")]
    pub prediction_inputs: BTreeSet<String>,
    #[serde(default, skip_serializing_if = "BTreeSet::is_empty")]
    pub conventions: BTreeSet<String>,
    #[serde(default, skip_serializing_if = "BTreeSet::is_empty")]
    pub fits: BTreeSet<String>,
    /// An entire input is null. Otherwise only the named columns were read.
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub tables: BTreeMap<String, Option<BTreeSet<String>>>,
    /// A whole release is null. A selection lists stable row IDs.
    pub releases: BTreeMap<String, Option<BTreeSet<String>>>,
    /// A whole catalogue is null. A selection lists stable object IDs.
    pub objects: BTreeMap<String, Option<BTreeSet<String>>>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct AuditObservation {
    pub name: String,
    pub symbol: String,
    pub lineage: ObservationLineage,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct AssumptionHittingSets {
    pub sets: Vec<Vec<String>>,
    /// Whether enumeration finished for the detected cores.
    pub complete: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Finding {
    pub obligation_id: ObligationId,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub observed: Vec<AuditObservation>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub comparison_inputs: Option<ComparisonInputs>,
    pub execution: ExecutionState,
    pub premise_admissibility: PremiseAdmissibility,
    pub disposition: Disposition,
    pub assumptions: AssumptionLedger,
    #[serde(default)]
    pub active_biases: Vec<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub checker_id: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub bridge_id: Option<String>,
    #[serde(
        default,
        deserialize_with = "crate::measure::read_measures",
        skip_serializing_if = "BTreeMap::is_empty"
    )]
    pub measures: Measures,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub assumption_hitting_sets: Option<AssumptionHittingSets>,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CoverageMatrix {
    pub total_obligations: usize,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub incomplete: Option<usize>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub joint_excluded: Vec<ObligationId>,
    pub counts: BTreeMap<String, usize>,
    pub first_blocked: Option<ObligationId>,
}

impl CoverageMatrix {
    pub fn from_findings(findings: &[Finding]) -> Self {
        let mut counts = BTreeMap::new();
        let mut first_blocked = None;
        for f in findings {
            *counts
                .entry(f.disposition.class_key().to_string())
                .or_insert(0) += 1;
            if first_blocked.is_none() && matches!(f.disposition, Disposition::Blocked { .. }) {
                first_blocked = Some(f.obligation_id.clone());
            }
        }
        Self {
            total_obligations: findings.len(),
            incomplete: None,
            joint_excluded: Vec::new(),
            counts,
            first_blocked,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum AuditStatus {
    Contradicted,
    Incomplete,
    Consistent,
    Unresolved,
    Unaffected,
    SystematicsLimited,
    Accommodation,
}

impl AuditStatus {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Contradicted => "contradicted",
            Self::Incomplete => "incomplete",
            Self::Consistent => "consistent",
            Self::Unresolved => "unresolved",
            Self::Unaffected => "unaffected",
            Self::SystematicsLimited => "systematics_limited",
            Self::Accommodation => "accommodation",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum EmpiricalResult {
    Agreement,
    Conflict,
    Undetermined,
}

impl EmpiricalResult {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Agreement => "agreement",
            Self::Conflict => "conflict",
            Self::Undetermined => "undetermined",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum ScopeCoverage {
    Complete,
    Incomplete,
}

impl ScopeCoverage {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Complete => "complete",
            Self::Incomplete => "incomplete",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum DomainKind {
    DeclaredDomain,
    FixedSlice,
    FixedPoint,
}

impl DomainKind {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::DeclaredDomain => "declared_domain",
            Self::FixedSlice => "fixed_slice",
            Self::FixedPoint => "fixed_point",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum NextAction {
    ReviewPoint,
    ReviewSlice,
    ReviewConflict,
    ProvideBridge,
    CheckConditioning,
    SupplyData,
    ResolveOverlap,
    ResolveBlocker,
    ReviewBaseline,
    RefineBounds,
    SupplyWitness,
    ConstrainDegeneracy,
    ReduceFreedom,
    ReviewAssumptions,
    TightenOrJustify,
}

impl NextAction {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::ReviewPoint => "review_point",
            Self::ReviewSlice => "review_slice",
            Self::ReviewConflict => "review_conflict",
            Self::ProvideBridge => "provide_bridge",
            Self::CheckConditioning => "check_conditioning",
            Self::SupplyData => "supply_data",
            Self::ResolveOverlap => "resolve_overlap",
            Self::ResolveBlocker => "resolve_blocker",
            Self::ReviewBaseline => "review_baseline",
            Self::RefineBounds => "refine_bounds",
            Self::SupplyWitness => "supply_witness",
            Self::ConstrainDegeneracy => "constrain_degeneracy",
            Self::ReduceFreedom => "reduce_freedom",
            Self::ReviewAssumptions => "review_assumptions",
            Self::TightenOrJustify => "tighten_or_justify",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct ParameterBounds {
    /// Declared Plumb expressions, which may contain units or reference constants.
    pub lo: String,
    pub hi: String,
}

impl<'de> Deserialize<'de> for ParameterBounds {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let (lo, hi) = crate::measure::endpoint_pair(deserializer)?;
        Ok(Self { lo, hi })
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct TestedDomain {
    pub kind: DomainKind,
    pub theory: String,
    /// External restrictions, kept separate from singleton theory declarations.
    pub fixed: BTreeMap<String, String>,
    pub singletons: BTreeMap<String, String>,
    pub profiled: BTreeMap<String, ParameterBounds>,
    pub whole_box: BTreeMap<String, ParameterBounds>,
    pub unprobed: Vec<String>,
    pub constraints: Vec<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub proposed_witness: Option<BTreeMap<String, String>>,
    /// Source of the verified common assignment in the findings, when recorded.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub witness_obligation: Option<ObligationId>,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct AuditUncertainty {
    pub systematics_limited: BTreeMap<ObligationId, SystematicsAssessment>,
    pub unresolved: BTreeMap<ObligationId, UnresolvedReason>,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Complexity {
    pub free_parameters: usize,
    pub numeric_literals: usize,
    pub candidate_assumptions: usize,
    pub dropped_assumptions: usize,
    pub price: usize,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum LimitMetric {
    Price,
    FreeParameters,
}

impl LimitMetric {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Price => "price",
            Self::FreeParameters => "free_parameters",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct StudyLimit {
    pub scope: ScopeId,
    pub metric: LimitMetric,
    pub maximum: usize,
    pub actual: usize,
}

impl StudyLimit {
    pub fn exceeded(&self) -> bool {
        self.actual > self.maximum
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum AdmissionStatus {
    NotApplicable,
    WithinLimits,
    Rejected,
}

impl AdmissionStatus {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::NotApplicable => "not_applicable",
            Self::WithinLimits => "within_limits",
            Self::Rejected => "rejected",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct StudyAdmission {
    pub status: AdmissionStatus,
    pub limits: Vec<StudyLimit>,
}

impl StudyAdmission {
    pub fn assess(limits: Vec<StudyLimit>) -> Self {
        let status = if limits.is_empty() {
            AdmissionStatus::NotApplicable
        } else if limits.iter().any(StudyLimit::exceeded) {
            AdmissionStatus::Rejected
        } else {
            AdmissionStatus::WithinLimits
        };
        Self { status, limits }
    }
}

/// Ordered by reporting precedence across the active baselines.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum SurplusStatus {
    NotAssessed,
    NoBaseline,
    NoAddedParameters,
    NoActiveReaders,
    NoBaselineConflict,
    OutsideCore,
    Inconclusive,
    Accommodation,
}

impl SurplusStatus {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::NotAssessed => "not_assessed",
            Self::NoBaseline => "no_baseline",
            Self::NoAddedParameters => "no_added_parameters",
            Self::NoActiveReaders => "no_active_readers",
            Self::NoBaselineConflict => "no_baseline_conflict",
            Self::OutsideCore => "outside_core",
            Self::Inconclusive => "inconclusive",
            Self::Accommodation => "accommodation",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct BaselineAssessment {
    pub status: SurplusStatus,
    pub readers: BTreeMap<String, BTreeSet<String>>,
    pub unverified_observations: BTreeSet<String>,
    pub conflict_core: BTreeSet<String>,
    pub possible_core: BTreeSet<String>,
    pub accommodated_parameters: BTreeSet<String>,
    pub inconclusive_parameters: BTreeSet<String>,
    pub relabeled_assumptions: BTreeSet<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PredictiveSurplus {
    pub status: SurplusStatus,
    pub baselines: BTreeMap<String, BaselineAssessment>,
}

impl PredictiveSurplus {
    pub fn inconclusive(&self) -> bool {
        self.baselines
            .values()
            .any(|baseline| !baseline.inconclusive_parameters.is_empty())
    }
}

/// Candidate parameters that only the baseline's conflict-core observations constrain.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Accommodation {
    pub parameters: Vec<String>,
    pub conflict_core: Vec<String>,
    pub relabeled_assumptions: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ExperimentRecord {
    pub name: String,
    pub theory: String,
    pub free_parameters: BTreeSet<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub witness_sha256: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub published_fit: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct AuditSummary {
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub experiment: Option<ExperimentRecord>,
    pub empirical: EmpiricalResult,
    pub coverage: ScopeCoverage,
    pub tested_domain: TestedDomain,
    pub conflicts: Vec<ObligationId>,
    pub uncertainty: AuditUncertainty,
    pub non_identifiable: BTreeMap<ObligationId, Degeneracy>,
    pub unused_parameters: Vec<String>,
    pub predictive_surplus: PredictiveSurplus,
    pub status: AuditStatus,
    /// Further scientific statuses, in precedence order after `status`.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub secondary_statuses: Vec<AuditStatus>,
    pub next_action: NextAction,
    pub complexity: Complexity,
    pub study_admission: StudyAdmission,
    /// Conditioning requirements that block a scope block with no superseding observation.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub unsatisfied_conditioning: Vec<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub accommodation: Option<Accommodation>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct BackendQuantity {
    pub quantity: String,
    pub unit: String,
    pub value: String,
    pub declared_error: String,
    pub print_error: String,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum BackendTier {
    T3,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum BackendTrust {
    BackendEvaluated,
}

impl BackendTrust {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::BackendEvaluated => "backend_evaluated",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct BackendPoint {
    pub backend: String,
    pub adapter_source_revision: String,
    pub version: String,
    pub tier: BackendTier,
    pub trust: BackendTrust,
    pub theory: String,
    pub executable_sha256: String,
    pub data_sha256: BTreeMap<String, String>,
    pub request_sha256: String,
    pub configuration: String,
    pub quantities: BTreeMap<String, BackendQuantity>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ScopeNote {
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub name: Option<String>,
    pub text: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct AuditBody {
    #[serde(
        default,
        skip_serializing_if = "BTreeMap::is_empty",
        deserialize_with = "crate::provenance::deserialize_provenance"
    )]
    pub artifact_provenance: BTreeMap<String, crate::ArtifactProvenance>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub backend_point: Option<BackendPoint>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub audit_summary: Option<AuditSummary>,
    pub axiom_summary: AxiomSummary,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub open_goals: Vec<super::OpenGoal>,
    pub schema_version: String,
    pub ir_sha256: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub scope_id: Option<ScopeId>,
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub scope_notes: BTreeMap<ScopeId, Vec<ScopeNote>>,
    pub coverage: CoverageMatrix,
    pub findings: BTreeMap<ObligationId, Finding>,
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub expectations: BTreeMap<String, bool>,
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub emitted: BTreeMap<String, super::Factor>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct AuditInputs {
    pub theory: String,
    pub scope: String,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub entry_checks: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub witness_sha256: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub fix_sha256: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct AttemptEnvelope {
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub certificate_memo_hits: Vec<String>,
    pub attempt_id: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub predecessor_attempt_id: Option<String>,
    pub timestamp_utc: String,
    pub plumb_version: String,
    pub build_id: String,
    pub compiler_sha256: String,
    pub target: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub workspace_lock_sha256: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub audit: Option<AuditInputs>,
    pub std_lock_sha256: String,
    pub inputs_sha256: String,
    pub ir_sha256: String,
    pub body_sha256: String,
    pub execution: ExecutionState,
}

crate::json_object! {
    pub struct Receipt {
        pub schema_version: String,
        pub envelope: AttemptEnvelope,
        pub body: AuditBody,
    } => check_receipt
}

fn check_receipt(receipt: &Receipt) -> Result<(), String> {
    for (id, finding) in &receipt.body.findings {
        if id.trim().is_empty() || id != &finding.obligation_id {
            return Err(format!(
                "finding key `{id}` does not match obligation_id `{}`",
                finding.obligation_id
            ));
        }
        if matches!(finding.disposition, Disposition::Evaluated { .. }) {
            if receipt.envelope.execution != ExecutionState::Completed {
                return Err(format!(
                    "attempt did not complete but reports evaluated finding `{id}`"
                ));
            }
            if finding.execution != ExecutionState::Completed {
                return Err(format!("evaluated finding `{id}` did not complete"));
            }
        }
    }
    Ok(())
}

crate::json_object! {
    #[serde(tag = "status", rename_all = "snake_case")]
    pub enum ComparisonVerdict {
        Comparable {
            obligation_id: ObligationId,
            metric: String,
            left_value: Measure,
            right_value: Measure,
            same_body_digest: bool,
        },
        Refused {
            obligation_id: ObligationId,
            reason: RefusalReason,
            detail: String,
        },
    } => check_verdict
}

fn check_verdict(verdict: &ComparisonVerdict) -> Result<(), String> {
    if let ComparisonVerdict::Comparable {
        metric,
        left_value,
        right_value,
        ..
    } = verdict
    {
        check_comparison_value(metric, left_value)?;
        check_comparison_value(metric, right_value)?;
    }
    Ok(())
}
