use crate::domain::assumption::{Assumption, AssumptionId};
use crate::domain::observable::ExactScalar;
use crate::domain::scope::{ObligationId, ScopeId};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

pub type BridgeId = String;
pub type CheckerId = String;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum RedistributionClass {
    Bundled,
    ReferenceOnly,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum ArtifactRole {
    AxisManifest,
    Observation,
    Covariance,
    Prediction,
    Certificate,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ArtifactDescriptor {
    pub schema_version: String,
    pub id: String,
    pub role: ArtifactRole,
    pub sha256: String,
    pub byte_length: u64,
    pub license: String,
    pub redistribution: RedistributionClass,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub path: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub source_uri: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub release: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub axis_manifest_sha256: Option<String>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum NuisanceScope {
    Shared,
    Private,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ParameterBinding {
    pub scalar: ExactScalar,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub nuisance: Option<NuisanceScope>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum CandidateAssumptionState {
    Assumed,
    Rejected,
    Unspecified,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CandidateSpec {
    pub id: String,
    pub version: String,
    pub claimed_scope: Vec<String>,
    #[serde(default)]
    pub assumption_states: BTreeMap<AssumptionId, CandidateAssumptionState>,
    #[serde(default)]
    pub declared_assumptions: Vec<Assumption>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RunSpec {
    pub schema_version: String,
    pub spec_id: String,
    pub candidate: CandidateSpec,
    pub scope_id: ScopeId,
    pub scope_revision: u32,
    #[serde(default)]
    pub bridges: BTreeMap<ObligationId, BridgeId>,
    #[serde(default)]
    pub parameters: BTreeMap<String, ParameterBinding>,
    #[serde(default)]
    pub artifacts: BTreeMap<String, String>,
    #[serde(default)]
    pub requested_targets: BTreeMap<ObligationId, String>,
}
