//! Descriptive receipt changes. Only the comparison gate can establish comparability.

use crate::compare_receipts;
use plumb_domain::{AssumptionKind, ComparisonVerdict, Disposition, Outcome, Receipt};
use serde::Serialize;
use serde_json::Value;
use std::collections::BTreeSet;

#[derive(Debug, Serialize)]
pub struct Change {
    pub area: &'static str,
    /// JSON Pointer into the receipts. Absence of one side differs from an explicit null.
    pub path: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub old: Option<Value>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub new: Option<Value>,
}

#[derive(Debug, Serialize)]
pub struct ReceiptDiff {
    pub old_attempt_id: String,
    pub new_attempt_id: String,
    pub same_body: bool,
    pub scientific: Vec<Change>,
    pub policy: Vec<Change>,
    pub provenance: Vec<Change>,
    pub packaging: Vec<Change>,
    pub comparison_refusals: Vec<ComparisonVerdict>,
}

pub fn diff_receipts(old: &Receipt, new: &Receipt) -> Result<ReceiptDiff, serde_json::Error> {
    let std_changed = old.envelope.std_lock_sha256 != new.envelope.std_lock_sha256;
    let comparison_refusals = compare_receipts(old, new)
        .into_iter()
        .filter(|verdict| match verdict {
            ComparisonVerdict::Refused { obligation_id, .. } => {
                let before = old.body.findings.get(obligation_id);
                std_changed
                    || before != new.body.findings.get(obligation_id)
                    || before.is_some_and(|finding| {
                        finding.comparison_inputs.is_none()
                            && matches!(
                                finding.disposition,
                                Disposition::Evaluated {
                                    outcome: Outcome::Compared { .. }
                                }
                            )
                    })
            }
            ComparisonVerdict::Comparable { .. } => false,
        })
        .collect();
    let mut diff = ReceiptDiff {
        old_attempt_id: old.envelope.attempt_id.clone(),
        new_attempt_id: new.envelope.attempt_id.clone(),
        same_body: old.body == new.body,
        scientific: Vec::new(),
        policy: Vec::new(),
        provenance: Vec::new(),
        packaging: Vec::new(),
        comparison_refusals,
    };
    let mut record = |path: &[&str], before: Option<&Value>, after: Option<&Value>| {
        let (group, area) = match path {
            // The attempt ids are above. The envelope repeats the body's IR identity.
            ["envelope", "attempt_id"] | ["body", "ir_sha256"] => return,
            [
                "envelope",
                "timestamp_utc" | "certificate_memo_hits" | "target" | "predecessor_attempt_id",
            ] => (&mut diff.packaging, "packaging"),
            ["envelope", "execution", ..] => (&mut diff.scientific, "status"),
            [
                "body",
                "audit_summary",
                "complexity" | "study_admission",
                ..,
            ] => (&mut diff.policy, "admission"),
            ["body", "artifact_provenance", ..] => (&mut diff.provenance, "artifact"),
            ["body", "audit_summary", "experiment", "witness_sha256"] | ["envelope", ..] => {
                (&mut diff.provenance, "provenance")
            }
            _ => (&mut diff.scientific, scientific_area(path, old, new)),
        };
        group.push(Change {
            area,
            path: path
                .iter()
                .map(|key| format!("/{}", key.replace('~', "~0").replace('/', "~1")))
                .collect(),
            old: before.cloned(),
            new: after.cloned(),
        });
    };
    walk(
        &[],
        Some(&serde_json::to_value(old)?),
        Some(&serde_json::to_value(new)?),
        &mut record,
    );
    Ok(diff)
}

// Areas are display hints only. New verdict fields and every measure participate
// in the same complete walk, without interpreting a number or parsing a witness.
fn scientific_area(path: &[&str], old: &Receipt, new: &Receipt) -> &'static str {
    let findings = |id: &str| {
        [old, new]
            .map(|r| r.body.findings.get(id))
            .into_iter()
            .flatten()
    };
    match path {
        ["body", "coverage", ..] => "coverage",
        ["body", "open_goals", ..] => "open_goals",
        ["body", "scope_id" | "scope_notes", ..] => "scope",
        ["body", "audit_summary", "tested_domain" | "experiment", ..] => "domain",
        [
            "body",
            "audit_summary",
            "predictive_surplus" | "accommodation",
            ..,
        ] => "predictive_surplus",
        ["body", "audit_summary", "uncertainty", ..] => "uncertainty",
        ["body", "audit_summary", "coverage", ..] => "coverage",
        ["body", "audit_summary", "unsatisfied_conditioning", ..] => "assumptions",
        ["body", "audit_summary", "conflicts", ..] => "conflict",
        ["body", "audit_summary", ..] => "status",
        ["body", "axiom_summary", ..] => "assumptions",
        [
            "body",
            "findings",
            id,
            "assumptions",
            "assumptions",
            key,
            ..,
        ] if findings(id).any(|f| {
            f.assumptions
                .assumptions
                .get(*key)
                .is_some_and(|a| a.kind == AssumptionKind::ParameterDomain)
        }) =>
        {
            "domain"
        }
        ["body", "findings", _, "assumptions", ..] => "assumptions",
        [
            "body",
            "findings",
            _,
            "comparison_inputs",
            "conditions_sha256",
        ] => "assumptions",
        [
            "body",
            "findings",
            _,
            "comparison_inputs",
            "uncertainty_sha256",
        ]
        | [
            "body",
            "findings",
            _,
            "disposition",
            "outcome",
            "record",
            "covariance_sha256",
        ] => "uncertainty",
        ["body", "findings", _, "comparison_inputs", ..]
        | [
            "body",
            "findings",
            _,
            "disposition",
            "outcome",
            "record",
            "observation_sha256" | "axis_sha256",
        ] => "observations",
        ["body", "findings", _, "observed" | "active_biases", ..] => "observations",
        ["body", "findings", _, "measures", ..] => "measures",
        ["body", "findings", _, "assumption_hitting_sets", ..] => "conflict",
        ["body", "findings", id, "disposition", ..] => {
            if findings(id).any(|f| matches!(f.disposition, Disposition::Blocked { .. })) {
                "refusal"
            } else if findings(id).any(|f| {
                matches!(
                    f.disposition,
                    Disposition::Evaluated {
                        outcome: Outcome::Conflict { .. }
                    }
                )
            }) {
                "conflict"
            } else {
                "disposition"
            }
        }
        ["body", "findings", ..] => "finding",
        _ => "evidence",
    }
}

fn walk(
    path: &[&str],
    old: Option<&Value>,
    new: Option<&Value>,
    emit: &mut impl FnMut(&[&str], Option<&Value>, Option<&Value>),
) {
    if old == new {
        return;
    }
    match (old, new) {
        (Some(Value::Object(a)), Some(Value::Object(b))) => {
            for key in a.keys().chain(b.keys()).collect::<BTreeSet<_>>() {
                walk(&[path, &[key]].concat(), a.get(key), b.get(key), emit);
            }
        }
        // Keep ordered vectors intact across insertions and removals. Descend
        // into aligned records so a lineage change identifies its exact field.
        (Some(Value::Array(a)), Some(Value::Array(b)))
            if a.len() == b.len() && a.iter().chain(b).all(Value::is_object) =>
        {
            for (i, (a, b)) in a.iter().zip(b).enumerate() {
                walk(&[path, &[&i.to_string()]].concat(), Some(a), Some(b), emit);
            }
        }
        _ => emit(path, old, new),
    }
}
