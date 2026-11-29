use crate::domain::assumption::AssumptionId;
use serde::{Deserialize, Serialize};

pub type ObservableRole = String;

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ConditioningRef {
    pub model: String,
    pub release: String,
    pub required_assumptions: Vec<AssumptionId>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub notes: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum QuantityOrigin {
    Convention { authority: String },
    Measurement { measurand: String, release: String },
    ModelConditionedInference { conditioning: ConditioningRef },
    BenchmarkPrediction { source: String },
    SyntheticFixture { purpose: String },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum ArithmeticPolicy {
    ExactRational,
    DecimalString,
    Ieee754Binary64,
}

// Physical scalars are stored as exact text so JSON floats never silently round inputs.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ExactScalar {
    pub value: String,
    pub unit: String,
    pub policy: ArithmeticPolicy,
}

// Kept distinct from StatisticalUncertainty so deterministic bounds cannot be added in quadrature.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct DeterministicBound {
    pub max_abs: ExactScalar,
    pub source: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct StatisticalUncertainty {
    pub model: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub covariance_artifact: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub sigma: Option<ExactScalar>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct AxisItem {
    pub id: String,
    pub role: ObservableRole,
    pub unit: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub coordinate: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub mask: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct AxisManifest {
    pub schema_version: String,
    pub id: String,
    pub items: Vec<AxisItem>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum DependencePolicy {
    Independent,
    JointCovariance { covariance_artifact: String },
    Unknown,
}
