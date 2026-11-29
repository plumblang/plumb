use crate::domain::assumption::Assumption;
use crate::domain::bias::BiasSpec;
use crate::domain::observable::{DependencePolicy, ObservableRole, QuantityOrigin};
use serde::{Deserialize, Serialize};

pub type EntryId = String;

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct EntryRef {
    pub id: EntryId,
    pub revision: u32,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum ConstraintChannel {
    Observational,
    Experimental,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Quantifier {
    FixedPoint,
    StructuralIdentity,
    UniformOnDomain,
    ExistsInBox,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum EntryKind {
    CorrespondenceCondition {
        regime: String,
        quantifier: Quantifier,
        domain_expr: String,
        relation_expr: String,
    },
    ObservationalConstraint {
        channel: ConstraintChannel,
        axis_manifest: String,
        observation_artifact: String,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        covariance_artifact: Option<String>,
        #[serde(default)]
        derived_from: Vec<String>,
        dependence: DependencePolicy,
    },
    StructuralProperty {
        quantifier: Quantifier,
        statement: String,
        #[serde(default)]
        excludes_identifiable: Vec<String>,
    },
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ReferenceEntry {
    pub schema_version: String,
    pub id: EntryId,
    pub revision: u32,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub supersedes: Option<u32>,
    pub domain: String,
    pub summary: String,
    pub source_citation: String,
    pub observable_roles: Vec<ObservableRole>,
    pub origin: QuantityOrigin,
    pub assumptions: Vec<Assumption>,
    #[serde(default)]
    pub biases: Vec<BiasSpec>,
    pub checker_id: String,
    pub entry_kind: EntryKind,
}
