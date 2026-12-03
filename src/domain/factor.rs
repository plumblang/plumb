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

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct FactorDomainBound {
    pub lo: String,
    pub hi: String,
    pub unit: String,
}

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
    pub validity_domain: BTreeMap<String, FactorDomainBound>,
    #[serde(default, skip_serializing_if = "BTreeSet::is_empty")]
    pub omitted_validity_coordinates: BTreeSet<String>,
    // Require the field on input even when its value is explicitly null.
    #[serde(deserialize_with = "Deserialize::deserialize")]
    pub gaussianity_defect_bound: Option<IntervalBound>,
    pub inputs: BTreeMap<String, String>,
    pub identity: BTreeMap<String, String>,
    pub conditioning: BTreeSet<String>,
    pub assumptions: AssumptionLedger,
}
