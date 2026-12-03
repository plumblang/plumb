use super::AssumptionLedger;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct IntervalBound {
    pub lo: String,
    pub hi: String,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct FactorAxis {
    pub id: String,
    pub role: String,
    pub unit: String,
}

// TODO(language): add standalone validity_domain and gaussianity_defect_bound fields and enforce
// them in pin stacking gates once cross-module fit emissions are adopted in std/.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Factor {
    pub fit: String,
    pub view: String,
    pub axes: Vec<FactorAxis>,
    pub mean: Vec<IntervalBound>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub fisher: Option<Vec<Vec<IntervalBound>>>,
    pub cov_stat: Vec<Vec<IntervalBound>>,
    pub nuisance_loadings: BTreeMap<String, Vec<IntervalBound>>,
    pub bounded_responses: BTreeMap<String, Vec<IntervalBound>>,
    pub residual_constrained_systematics: BTreeSet<String>,
    pub included_nuisances: BTreeSet<String>,
    pub chi2_min: IntervalBound,
    pub dof: usize,
    pub affine: bool,
    pub inputs: BTreeMap<String, String>,
    pub identity: BTreeMap<String, String>,
    pub conditioning: BTreeSet<String>,
    pub assumptions: AssumptionLedger,
}
