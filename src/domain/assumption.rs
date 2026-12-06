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

/// Where an assumption stands in the burn-down from premises to proved results.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum AxiomBucket {
    Discharged,
    Postulates,
    CalibrationFloor,
    BurnDownTargets,
}

impl AxiomBucket {
    pub fn of(assumption: &Assumption) -> Self {
        if assumption.discharged_by.is_some() {
            return Self::Discharged;
        }
        match assumption.kind {
            AssumptionKind::PhysicalOntology => Self::Postulates,
            AssumptionKind::CalibrationAndInstrument | AssumptionKind::StatisticalModel => {
                Self::CalibrationFloor
            }
            AssumptionKind::RegimeApproximation
            | AssumptionKind::NumericalApproximation
            | AssumptionKind::MathematicalPremise => Self::BurnDownTargets,
        }
    }
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct AxiomCounts {
    pub discharged: usize,
    pub postulates: usize,
    pub calibration_floor: usize,
    pub burn_down_targets: usize,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct AxiomReport {
    pub counts: AxiomCounts,
    pub discharged: Vec<Assumption>,
    pub postulates: Vec<Assumption>,
    pub calibration_floor: Vec<Assumption>,
    pub burn_down_targets: Vec<Assumption>,
}

impl AxiomReport {
    /// Partitions a ledger into the four buckets, each sorted by assumption id.
    pub fn from_ledger(ledger: &AssumptionLedger) -> Self {
        let mut report = Self::default();
        for assumption in ledger.assumptions.values() {
            let bucket = match AxiomBucket::of(assumption) {
                AxiomBucket::Discharged => &mut report.discharged,
                AxiomBucket::Postulates => &mut report.postulates,
                AxiomBucket::CalibrationFloor => &mut report.calibration_floor,
                AxiomBucket::BurnDownTargets => &mut report.burn_down_targets,
            };
            bucket.push(assumption.clone());
        }
        report.counts = AxiomCounts {
            discharged: report.discharged.len(),
            postulates: report.postulates.len(),
            calibration_floor: report.calibration_floor.len(),
            burn_down_targets: report.burn_down_targets.len(),
        };
        report
    }

    pub fn summary(&self) -> AxiomSummary {
        AxiomSummary {
            discharged: self.counts.discharged,
            postulates: self.counts.postulates,
            calibration_floor: self.counts.calibration_floor,
            burn_down_targets: self
                .burn_down_targets
                .iter()
                .map(|a| a.id.clone())
                .collect(),
        }
    }
}

#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct AxiomSummary {
    pub discharged: usize,
    pub postulates: usize,
    pub calibration_floor: usize,
    pub burn_down_targets: Vec<AssumptionId>,
}
