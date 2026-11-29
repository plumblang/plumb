use crate::domain::assumption::AssumptionId;
use crate::domain::observable::{DeterministicBound, ExactScalar, ObservableRole};
use serde::{Deserialize, Serialize};

pub type BiasId = String;

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum BiasKind {
    Conditioning {
        requires: Vec<AssumptionId>,
    },
    AdditiveBounded {
        bound: DeterministicBound,
    },
    MultiplicativeCalibration {
        symbol: String,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        bound: Option<DeterministicBound>,
    },
    SharedNuisance {
        symbol: String,
        unit: String,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        prior_width: Option<ExactScalar>,
    },
    SelectionCut {
        predicate: String,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        forward_model_required: Option<String>,
    },
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct BiasSpec {
    pub id: BiasId,
    pub targets: Vec<ObservableRole>,
    pub shared: bool,
    pub detail: BiasKind,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub notes: Option<String>,
}
