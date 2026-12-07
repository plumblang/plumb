use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum GoalKind {
    MissingPrediction,
    BrokenPremise,
    MissingData,
    UnprovedAssumption,
}

impl GoalKind {
    pub const ALL: [Self; 4] = [
        Self::MissingPrediction,
        Self::BrokenPremise,
        Self::MissingData,
        Self::UnprovedAssumption,
    ];

    pub fn as_str(self) -> &'static str {
        match self {
            Self::MissingPrediction => "missing_prediction",
            Self::BrokenPremise => "broken_premise",
            Self::MissingData => "missing_data",
            Self::UnprovedAssumption => "unproved_assumption",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "action", rename_all = "snake_case", deny_unknown_fields)]
pub enum ResolutionPath {
    AddPredictionArm {
        theory: String,
        role: String,
        expected_unit: String,
        #[serde(default, skip_serializing_if = "Vec::is_empty")]
        coordinate_axes: Vec<String>,
    },
    PromoteViaSupersedes {
        from_observation: String,
        /// Every observation that replaces `from_observation` together.
        to_observations: Vec<String>,
        revoked_premises: Vec<String>,
    },
    SupplyTransferBridge {
        observation: String,
        revoked_premises: Vec<String>,
    },
    DischargeAssumption {
        assumption_id: String,
        suggested_checkers: Vec<String>,
    },
    SupplyEmpiricalInput {
        target: String,
        reason: String,
    },
}

impl ResolutionPath {
    pub fn action(&self) -> &'static str {
        match self {
            Self::AddPredictionArm { .. } => "add_prediction_arm",
            Self::PromoteViaSupersedes { .. } => "promote_via_supersedes",
            Self::SupplyTransferBridge { .. } => "supply_transfer_bridge",
            Self::DischargeAssumption { .. } => "discharge_assumption",
            Self::SupplyEmpiricalInput { .. } => "supply_empirical_input",
        }
    }

    /// One line naming what to supply.
    pub fn text(&self) -> String {
        match self {
            Self::AddPredictionArm {
                theory,
                role,
                expected_unit,
                coordinate_axes,
            } => {
                let axes = if coordinate_axes.is_empty() {
                    String::new()
                } else {
                    format!(" over ({})", coordinate_axes.join(", "))
                };
                format!(
                    "predict `{role}`{}{axes} from `{theory}`",
                    unit_suffix(expected_unit)
                )
            }
            Self::PromoteViaSupersedes {
                from_observation,
                to_observations,
                ..
            } => {
                let together = if to_observations.len() > 1 {
                    " together"
                } else {
                    ""
                };
                format!(
                    "face `{}`{together} in place of `{from_observation}`",
                    to_observations.join("` and `")
                )
            }
            Self::SupplyTransferBridge {
                observation,
                revoked_premises,
            } => format!(
                "supply a reviewed bridge granting `{}` for `{observation}`",
                revoked_premises.join("`, `")
            ),
            Self::DischargeAssumption {
                assumption_id,
                suggested_checkers,
            } => format!(
                "discharge `{assumption_id}` by {}",
                suggested_checkers.join(" or ")
            ),
            Self::SupplyEmpiricalInput { target, reason } => {
                format!("supply the empirical input for `{target}` ({reason})")
            }
        }
    }
}

/// ` : <unit>`, or nothing for a dimensionless quantity.
pub fn unit_suffix(unit: &str) -> String {
    match unit.trim() {
        "" | "1" | "Dimensionless" => String::new(),
        unit => format!(" : {unit}"),
    }
}

/// A typed, deterministic description of one gap between a module and a complete verdict.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct OpenGoal {
    /// `goal:<block>:<kind>:<target>`.
    pub id: String,
    pub kind: GoalKind,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub block: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub observation: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub role: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub expected_unit: Option<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub coordinate_axes: Vec<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub theory: Option<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub missing_or_revoked_premises: Vec<String>,
    /// The observations of the deepest tier the promotion reaches.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub promotion_targets: Vec<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub resolution_paths: Vec<ResolutionPath>,
    pub summary: String,
}

impl OpenGoal {
    pub fn new(kind: GoalKind, block: Option<&str>, target: &str, summary: String) -> Self {
        Self {
            id: format!(
                "goal:{}:{}:{target}",
                block.unwrap_or("module"),
                kind.as_str()
            ),
            kind,
            block: block.map(str::to_owned),
            observation: None,
            role: None,
            expected_unit: None,
            coordinate_axes: Vec::new(),
            theory: None,
            missing_or_revoked_premises: Vec::new(),
            promotion_targets: Vec::new(),
            resolution_paths: Vec::new(),
            summary,
        }
    }

    /// The role, observation, check or assumption the goal names, from its `id`.
    pub fn target(&self) -> &str {
        let prefix = format!(
            "goal:{}:{}:",
            self.block.as_deref().unwrap_or("module"),
            self.kind.as_str()
        );
        self.id.strip_prefix(&prefix).unwrap_or(&self.id)
    }

    /// The text of the first resolution path, or the summary when none applies.
    pub fn next_step(&self) -> String {
        self.resolution_paths
            .first()
            .map_or_else(|| self.summary.clone(), ResolutionPath::text)
    }
}

/// Orders goals by (kind, block, observation, id) and merges goals sharing an id.
pub fn sort_goals(goals: impl IntoIterator<Item = OpenGoal>) -> Vec<OpenGoal> {
    let mut by_id = BTreeMap::new();
    for goal in goals {
        by_id.entry(goal.id.clone()).or_insert(goal);
    }
    let mut goals: Vec<_> = by_id.into_values().collect();
    goals.sort_by(|a, b| {
        (a.kind, &a.block, &a.observation, &a.id).cmp(&(b.kind, &b.block, &b.observation, &b.id))
    });
    goals
}
