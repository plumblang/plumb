use crate::domain::{Assumption, AssumptionKind, ObservableRole};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct BridgeDescriptor {
    pub id: String,
    pub domain: String,
    pub summary: String,
    pub output_roles: Vec<ObservableRole>,
    pub assumptions: Vec<Assumption>,
}

#[derive(Debug, Clone)]
pub struct BridgeRegistry {
    bridges: BTreeMap<String, BridgeDescriptor>,
}

impl BridgeRegistry {
    pub fn builtin() -> Self {
        let mut bridges = BTreeMap::new();
        for desc in builtin_descriptors() {
            bridges.insert(desc.id.clone(), desc);
        }
        Self { bridges }
    }

    pub fn get(&self, id: &str) -> Option<&BridgeDescriptor> {
        self.bridges.get(id)
    }

    pub fn list(&self) -> Vec<&BridgeDescriptor> {
        self.bridges.values().collect()
    }

    pub fn ids(&self) -> Vec<&str> {
        self.bridges.keys().map(String::as_str).collect()
    }
}

fn builtin_descriptors() -> Vec<BridgeDescriptor> {
    vec![
        BridgeDescriptor {
            id: "cosmology.flat_flrw_free_ruler_bao/v0".to_string(),
            domain: "cosmology".to_string(),
            summary: "Flat FLRW distance ratios D_M/r_d, D_H/r_d, D_V/r_d with fixed positive E(z) and independently supplied positive drag ruler r_d.".to_string(),
            output_roles: vec![
                "bao.d_m_over_r_d".to_string(),
                "bao.d_h_over_r_d".to_string(),
                "bao.d_v_over_r_d".to_string(),
            ],
            assumptions: vec![
                Assumption {
                    id: "flat_flrw_background".to_string(),
                    kind: AssumptionKind::RegimeApproximation,
                    statement: "Spatially flat FLRW metric with positive dimensionless E(z) = H(z)/H0.".to_string(),
                    introduced_by: Some("cosmology.flat_flrw_free_ruler_bao/v0".to_string()),
                },
                Assumption {
                    id: "supplied_positive_drag_ruler".to_string(),
                    kind: AssumptionKind::CalibrationAndInstrument,
                    statement: "Comoving sound horizon at drag epoch r_d > 0 is supplied independently rather than derived from early-universe baryon-photon physics.".to_string(),
                    introduced_by: Some("cosmology.flat_flrw_free_ruler_bao/v0".to_string()),
                },
            ],
        },
        BridgeDescriptor {
            id: "gravity.schwarzschild_static_support/v0".to_string(),
            domain: "gravity".to_string(),
            summary: "Static observer support acceleration a_GR = (GM/r^2)/sqrt(1 - x) in exterior Schwarzschild geometry at areal radius r.".to_string(),
            output_roles: vec!["gravity.static_support_accel".to_string()],
            assumptions: vec![
                Assumption {
                    id: "spherical_isolated_mass".to_string(),
                    kind: AssumptionKind::RegimeApproximation,
                    statement: "Isolated, non-rotating, spherically symmetric vacuum exterior mass M > 0.".to_string(),
                    introduced_by: Some("gravity.schwarzschild_static_support/v0".to_string()),
                },
                Assumption {
                    id: "static_areal_observer".to_string(),
                    kind: AssumptionKind::CalibrationAndInstrument,
                    statement: "Static observer at areal radius r measuring proper support acceleration, not free-fall acceleration.".to_string(),
                    introduced_by: Some("gravity.schwarzschild_static_support/v0".to_string()),
                },
            ],
        },
        BridgeDescriptor {
            id: "gravity.yukawa_point_force/v0".to_string(),
            domain: "gravity".to_string(),
            summary: "Ideal point-source Yukawa potential Phi = -GM[1 + alpha*exp(-r/lambda)]/r inward acceleration.".to_string(),
            output_roles: vec!["gravity.static_support_accel".to_string()],
            assumptions: vec![Assumption {
                id: "ideal_point_source_force".to_string(),
                kind: AssumptionKind::RegimeApproximation,
                statement: "Idealised point-mass inward force with calibrated GM; does not model extended-mass torque or light propagation.".to_string(),
                introduced_by: Some("gravity.yukawa_point_force/v0".to_string()),
            }],
        },
        BridgeDescriptor {
            id: "synthetic.common_mean/v0".to_string(),
            domain: "synthetic".to_string(),
            summary: "Shared constant mean theta across declared independent Gaussian observations.".to_string(),
            output_roles: vec!["synthetic.scalar_mean".to_string()],
            assumptions: vec![Assumption {
                id: "shared_constant_mean".to_string(),
                kind: AssumptionKind::MathematicalPremise,
                statement: "Single shared parameter theta predicts all declared anchors simultaneously.".to_string(),
                introduced_by: Some("synthetic.common_mean/v0".to_string()),
            }],
        },
    ]
}
