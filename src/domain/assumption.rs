use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

pub type AssumptionId = String;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum AssumptionKind {
    PhysicalOntology,
    RegimeApproximation,
    NumericalApproximation,
    CalibrationAndInstrument,
    StatisticalModel,
    MathematicalPremise,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct DischargedBy {
    pub claim: String,
    pub checker: String,
    pub theorem: Option<String>,
    pub axioms: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Assumption {
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub discharged_by: Option<DischargedBy>,
    pub id: AssumptionId,
    pub kind: AssumptionKind,
    pub statement: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub introduced_by: Option<String>,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct AssumptionLedger {
    pub assumptions: BTreeMap<AssumptionId, Assumption>,
}

impl AssumptionLedger {
    pub fn insert(&mut self, assumption: Assumption) {
        self.assumptions
            .entry(assumption.id.clone())
            .or_insert(assumption);
    }

    pub fn extend_from(&mut self, other: &AssumptionLedger) {
        for assumption in other.assumptions.values() {
            self.insert(assumption.clone());
        }
    }

    pub fn contains(&self, id: &str) -> bool {
        self.assumptions.contains_key(id)
    }

    pub fn by_kind(&self, kind: AssumptionKind) -> Vec<&Assumption> {
        self.assumptions
            .values()
            .filter(|a| a.kind == kind)
            .collect()
    }
}
