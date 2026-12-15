use crate::AssumptionKind;
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum ResponseKind {
    Physical,
    Measurement,
}

impl ResponseKind {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Physical => "physical",
            Self::Measurement => "measurement",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum GoalKind {
    MissingPrediction,
    BrokenPremise,
    MissingData,
    MissingResponse,
    UnprovedAssumption,
}

impl GoalKind {
    pub const ALL: [Self; 5] = [
        Self::MissingPrediction,
        Self::BrokenPremise,
        Self::MissingData,
        Self::MissingResponse,
        Self::UnprovedAssumption,
    ];

    pub fn as_str(self) -> &'static str {
        match self {
            Self::MissingPrediction => "missing_prediction",
            Self::BrokenPremise => "broken_premise",
            Self::MissingData => "missing_data",
            Self::MissingResponse => "missing_response",
            Self::UnprovedAssumption => "unproved_assumption",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "action", rename_all = "snake_case", deny_unknown_fields)]
pub enum ResolutionPath {
    AddPrediction {
        theory: String,
        role: String,
        expected_unit: String,
        #[serde(default, skip_serializing_if = "Vec::is_empty")]
        coordinate_axes: Vec<String>,
    },
    PromoteObservation {
        from_observation: String,
        /// Every observation that replaces `from_observation` together.
        to_observations: Vec<String>,
        missing_premises: Vec<String>,
    },
    GrantPremises {
        observation: String,
        missing_premises: Vec<String>,
    },
    DischargeAssumption {
        assumption_id: String,
        /// The premise states no proposition yet, so it needs `states <proposition>` first.
        needs_statement: bool,
        suggested_checkers: Vec<String>,
    },
    DefineResponse {
        response_kind: ResponseKind,
        inputs: Vec<String>,
        output: String,
        requires: Vec<String>,
    },
    SupplyEmpiricalInput {
        target: String,
        reason: String,
    },
}

impl ResolutionPath {
    pub fn action(&self) -> &'static str {
        match self {
            Self::AddPrediction { .. } => "add_prediction",
            Self::PromoteObservation { .. } => "promote_observation",
            Self::GrantPremises { .. } => "grant_premises",
            Self::DischargeAssumption { .. } => "discharge_assumption",
            Self::DefineResponse { .. } => "define_response",
            Self::SupplyEmpiricalInput { .. } => "supply_empirical_input",
        }
    }

    /// One line naming what to supply.
    pub fn text(&self) -> String {
        match self {
            Self::AddPrediction {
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
            Self::PromoteObservation {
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
                    "test against `{}`{together} instead of `{from_observation}` (via `supersedes`)",
                    to_observations.join("` and `")
                )
            }
            Self::GrantPremises {
                observation,
                missing_premises,
            } => format!(
                "grant `{}` through a reviewed prediction or rule for `{observation}`",
                missing_premises.join("`, `")
            ),
            Self::DischargeAssumption {
                assumption_id,
                needs_statement,
                suggested_checkers,
            } => {
                let checkers = or_list(suggested_checkers);
                if *needs_statement {
                    format!(
                        "state a proposition on `{assumption_id}` (`states ...`) and discharge it with {checkers}"
                    )
                } else {
                    format!("discharge `{assumption_id}` with {checkers}")
                }
            }
            Self::DefineResponse {
                response_kind,
                inputs,
                output,
                ..
            } => format!(
                "establish the {} response of `{output}` to `{}` and replace the open question with a reviewed check",
                response_kind.as_str(),
                inputs.join("`, `")
            ),
            Self::SupplyEmpiricalInput { target, reason } => {
                format!("supply the empirical input for `{target}` ({reason})")
            }
        }
    }
}

/// `a`, `a or b`, or `a, b, or c`.
fn or_list(items: &[String]) -> String {
    match items {
        [] => String::new(),
        [only] => only.clone(),
        [a, b] => format!("{a} or {b}"),
        [init @ .., last] => format!("{}, or {last}", init.join(", ")),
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
    pub missing_premises: Vec<String>,
    /// The kind of the premise an `unproved_assumption` goal names.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub assumption_kind: Option<AssumptionKind>,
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
            missing_premises: Vec::new(),
            assumption_kind: None,
            promotion_targets: Vec::new(),
            resolution_paths: Vec::new(),
            summary,
        }
    }

    /// The role, observation, check or assumption the goal names, from its `id`.
    pub fn target(&self) -> &str {
        self.id
            .strip_prefix("goal:")
            .and_then(|s| s.strip_prefix(self.block.as_deref().unwrap_or("module")))
            .and_then(|s| s.strip_prefix(':'))
            .and_then(|s| s.strip_prefix(self.kind.as_str()))
            .and_then(|s| s.strip_prefix(':'))
            .unwrap_or(&self.id)
    }

    /// The text of the first resolution path.
    pub fn next_step(&self) -> Option<String> {
        self.resolution_paths.first().map(ResolutionPath::text)
    }

    /// Whether the goal blocks a verdict or names a step that closes it.
    pub fn actionable(&self) -> bool {
        self.kind != GoalKind::UnprovedAssumption || !self.resolution_paths.is_empty()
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
