use crate::domain::entry::{EntryRef, Quantifier};
use serde::{Deserialize, Serialize};

pub type ScopeId = String;
pub type ObligationId = String;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum ObligationOrigin {
    ClaimedByCandidate,
    AuditorAdded,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum DependencyKind {
    Deduction,
    Approximation,
    SemanticMapping,
    EmpiricalEvidence,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct DependencyEdge {
    pub target: ObligationId,
    pub kind: DependencyKind,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum ObligationSubject {
    Single {
        entry: EntryRef,
    },
    Joint {
        group_id: String,
        entries: Vec<EntryRef>,
        shared_parameters: Vec<String>,
    },
    Uncatalogued {
        phenomenon: String,
    },
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Obligation {
    pub id: ObligationId,
    pub origin: ObligationOrigin,
    pub quantifier: Quantifier,
    pub subject: ObligationSubject,
    #[serde(default)]
    pub depends_on: Vec<DependencyEdge>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ScopeProfile {
    pub schema_version: String,
    pub id: ScopeId,
    pub revision: u32,
    pub description: String,
    pub obligations: Vec<Obligation>,
}
