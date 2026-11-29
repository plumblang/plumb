use crate::domain::RefusalReason;
use crate::syntax::{PlumbItem, PlumbModule};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct BiasStep {
    pub kind: String,
    pub spec: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "status", rename_all = "snake_case")]
pub enum ElabDisposition {
    Ready {
        method: String,
    },
    Blocked {
        reason: RefusalReason,
        detail: String,
        expected: bool,
    },
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ElaboratedFinding {
    pub name: String,
    pub kind: String,
    pub disposition: ElabDisposition,
    pub assumptions: BTreeSet<String>,
    pub bias_stack: Vec<BiasStep>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ElaboratedModule {
    pub findings: Vec<ElaboratedFinding>,
}

pub fn elaborate_module(module: &PlumbModule) -> ElaboratedModule {
    let mut theory_grants: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut obs_requires: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut obs_biases: BTreeMap<String, Vec<BiasStep>> = BTreeMap::new();
    let mut bridge_target_theory: BTreeMap<String, String> = BTreeMap::new();

    for item in &module.items {
        match item.kind.as_str() {
            "theory" => {
                let mut grants = BTreeSet::new();
                for c in &item.clauses {
                    if c.keyword == "grants" {
                        for tok in split_id_list(&c.body) {
                            grants.insert(tok);
                        }
                    }
                }
                theory_grants.insert(item.name.clone(), grants);
            }
            "measurement" | "inference" => {
                let mut requires = BTreeSet::new();
                let mut biases = Vec::new();
                for c in &item.clauses {
                    match c.keyword.as_str() {
                        "requires" => {
                            for tok in split_id_list(&c.body) {
                                requires.insert(tok);
                            }
                        }
                        "conditioned_on" => {
                            biases.push(BiasStep {
                                kind: "conditioning".to_string(),
                                spec: c.body.clone(),
                            });
                            if let Some((_, reqs)) = c.body.split_once("requires ") {
                                for tok in split_id_list(reqs) {
                                    requires.insert(tok);
                                }
                            }
                        }
                        "transform" | "shared" | "bounded" | "noise" | "select" => {
                            biases.push(BiasStep {
                                kind: c.keyword.clone(),
                                spec: c.body.clone(),
                            });
                            if let Some((_, assum)) = c.body.split_once("assuming ") {
                                for tok in split_id_list(assum) {
                                    requires.insert(tok);
                                }
                            }
                        }
                        "calibrated_by" => {
                            for tok in split_id_list(&c.body) {
                                requires.insert(tok);
                            }
                        }
                        _ => {}
                    }
                }
                obs_requires.insert(item.name.clone(), requires);
                obs_biases.insert(item.name.clone(), biases);
            }
            "bridge" => {
                if let Some(ref sig) = item.signature
                    && let Some((lhs, _)) = sig.split_once("->")
                {
                    bridge_target_theory.insert(item.name.clone(), lhs.trim().to_string());
                }
            }
            _ => {}
        }
    }

    let mut findings = Vec::new();
    for item in &module.items {
        if item.kind != "compare" && item.kind != "claim" {
            continue;
        }
        findings.push(elaborate_obligation(
            item,
            &theory_grants,
            &obs_requires,
            &obs_biases,
            &bridge_target_theory,
        ));
    }

    ElaboratedModule { findings }
}

fn elaborate_obligation(
    item: &PlumbItem,
    theory_grants: &BTreeMap<String, BTreeSet<String>>,
    obs_requires: &BTreeMap<String, BTreeSet<String>>,
    obs_biases: &BTreeMap<String, Vec<BiasStep>>,
    bridge_target_theory: &BTreeMap<String, String>,
) -> ElaboratedFinding {
    let mut assumptions = BTreeSet::new();
    let mut bias_stack = Vec::new();

    if item.kind == "claim" {
        let method = item
            .by_checker
            .clone()
            .unwrap_or_else(|| "unspecified".to_string());
        if let Some(ref sig) = item.signature {
            for (theory_name, grants) in theory_grants {
                if sig.split_whitespace().any(|w| {
                    w.trim_matches(|c: char| !c.is_alphanumeric() && c != '_') == theory_name
                }) {
                    assumptions.extend(grants.iter().cloned());
                }
            }
        }
        return ElaboratedFinding {
            name: item.name.clone(),
            kind: item.kind.clone(),
            disposition: ElabDisposition::Ready { method },
            assumptions,
            bias_stack,
        };
    }

    // `compare name : observable ~ candidate`
    let (obs_name, rhs_name) = item
        .signature
        .as_deref()
        .and_then(|s| s.split_once('~'))
        .map(|(l, r)| {
            let rhs_clean = r.trim().split('(').next().unwrap_or("").trim();
            (l.trim().to_string(), rhs_clean.to_string())
        })
        .unwrap_or_default();

    let theory_name = bridge_target_theory
        .get(&rhs_name)
        .cloned()
        .unwrap_or(rhs_name);

    let granted = theory_grants.get(&theory_name).cloned().unwrap_or_default();
    let required = obs_requires.get(&obs_name).cloned().unwrap_or_default();
    if let Some(stack) = obs_biases.get(&obs_name) {
        bias_stack = stack.clone();
    }

    let expected_block = item
        .clauses
        .iter()
        .find(|c| c.keyword == "expect_blocked_by")
        .map(|c| c.body.clone());

    let mut explicitly_assumed = BTreeSet::new();
    for c in &item.clauses {
        if c.keyword == "assuming" {
            for tok in split_id_list(&c.body) {
                explicitly_assumed.insert(tok);
            }
        }
    }

    assumptions.extend(granted.iter().cloned());
    assumptions.extend(required.iter().cloned());
    assumptions.extend(explicitly_assumed.iter().cloned());

    for req in &required {
        if (req.starts_with("ontology.") || req.starts_with("regime."))
            && !granted.contains(req)
            && !explicitly_assumed.contains(req)
        {
            let expected = expected_block.as_deref() == Some(req.as_str());
            return ElaboratedFinding {
                name: item.name.clone(),
                kind: item.kind.clone(),
                disposition: ElabDisposition::Blocked {
                    reason: RefusalReason::IncompatibleConditioning,
                    detail: format!(
                        "`{obs_name}` requires `{req}`, which `{theory_name}` does not grant."
                    ),
                    expected,
                },
                assumptions,
                bias_stack,
            };
        }
    }

    let method = item
        .by_checker
        .clone()
        .unwrap_or_else(|| "unspecified".to_string());

    // Linear bias obligation check: `gaussian_ldlt` cannot silently ignore non-ignorable selection cuts.
    if method == "gaussian_ldlt" {
        for step in &bias_stack {
            if step.kind == "select" && step.spec.starts_with("truncate ") {
                return ElaboratedFinding {
                    name: item.name.clone(),
                    kind: item.kind.clone(),
                    disposition: ElabDisposition::Blocked {
                        reason: RefusalReason::UnconsumedBias,
                        detail: format!(
                            "method `gaussian_ldlt` cannot consume selection bias `{}`.",
                            step.spec
                        ),
                        expected: expected_block.is_some(),
                    },
                    assumptions,
                    bias_stack,
                };
            }
        }
    }

    ElaboratedFinding {
        name: item.name.clone(),
        kind: item.kind.clone(),
        disposition: ElabDisposition::Ready { method },
        assumptions,
        bias_stack,
    }
}

fn split_id_list(raw: &str) -> Vec<String> {
    raw.split(',')
        .map(|s| s.trim().trim_matches(|c| c == '[' || c == ']').trim())
        .filter(|s| !s.is_empty())
        .map(str::to_string)
        .collect()
}
