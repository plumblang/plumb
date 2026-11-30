use crate::domain::{AssumptionKind, AuditBody, Disposition, Finding, Outcome, Receipt};

pub fn render_terminal_summary(body: &AuditBody) -> String {
    let mut out = String::new();
    let short_ir = &body.ir_sha256[..12.min(body.ir_sha256.len())];
    match &body.scope_id {
        Some(scope) => out.push_str(&format!("plumb check  ir={short_ir}  scope={scope}\n")),
        None => out.push_str(&format!("plumb check  ir={short_ir}\n")),
    }
    out.push_str(&format!(
        "coverage     total={}",
        body.coverage.total_obligations
    ));
    for (k, v) in &body.coverage.counts {
        out.push_str(&format!("  {k}={v}"));
    }
    out.push('\n');
    if let Some(ref blocked) = body.coverage.first_blocked {
        out.push_str(&format!("first_block  {blocked}\n"));
    }
    out.push('\n');
    for finding in body.findings.values() {
        out.push_str(&format_finding_line(finding));
    }
    out
}

fn format_finding_line(f: &Finding) -> String {
    let status = match &f.disposition {
        Disposition::OutOfScope { reason } => format!("OUT_OF_SCOPE({reason:?})"),
        Disposition::Unassessed { reason } => format!("UNASSESSED({reason:?})"),
        Disposition::Blocked { reason, detail, .. } => format!("BLOCKED({reason:?}): {detail}"),
        Disposition::Evaluated { outcome } => match outcome {
            Outcome::ConditionalResult { method, detail } => {
                format!("CONDITIONAL({method:?}): {detail}")
            }
            Outcome::Compared { record } => {
                format!(
                    "COMPARED({}={})",
                    record.metric,
                    quantity_text(&record.value, &record.unit)
                )
            }
            Outcome::Conflict { kind, witness, .. } => format!("CONFLICT({kind:?}): {witness}"),
            Outcome::NonIdentifiable {
                degeneracy_witness, ..
            } => format!("NON_IDENTIFIABLE: {degeneracy_witness}"),
            Outcome::SystematicsLimited {
                limited_by,
                enclosure,
            } => format!("SYSTEMATICS_LIMITED({}): {enclosure}", limited_by.join(",")),
            Outcome::Unresolved { reason, detail } => format!("UNRESOLVED({reason:?}): {detail}"),
        },
    };
    let ontology_count = f
        .assumptions
        .by_kind(AssumptionKind::PhysicalOntology)
        .len();
    format!(
        "  - {:<32} {}  [assumptions={}, ontology={}]\n",
        f.obligation_id,
        status,
        f.assumptions.assumptions.len(),
        ontology_count
    )
}

/// A value with its unit, a space apart; the dimensionless unit `1` is not printed.
fn quantity_text(value: &str, unit: &str) -> String {
    match unit.trim() {
        "" | "1" => value.to_string(),
        unit => format!("{value} {unit}"),
    }
}

pub fn render_trace(receipt: &Receipt, obligation_filter: Option<&str>) -> String {
    let mut out = String::new();
    for (oid, finding) in &receipt.body.findings {
        if let Some(filter) = obligation_filter
            && oid != filter
        {
            continue;
        }
        out.push_str(&format!(
            "obligation {oid} [{}]\n",
            finding.disposition.class_key()
        ));
        if !finding.active_biases.is_empty() {
            out.push_str(&format!("  biases: {}\n", finding.active_biases.join(", ")));
        }
        if finding.assumptions.assumptions.is_empty() {
            out.push_str("  assumptions: (none)\n");
        } else {
            for a in finding.assumptions.assumptions.values() {
                let src = a.introduced_by.as_deref().unwrap_or("declared");
                out.push_str(&format!(
                    "  [{:?}] {}  ({}) — {}\n",
                    a.kind, a.id, src, a.statement
                ));
            }
        }
    }
    out
}

pub fn render_markdown(receipt: &Receipt) -> String {
    let mut out = String::new();
    out.push_str(&format!(
        "# Plumb Receipt: `{}`\n\n",
        receipt.envelope.target
    ));
    out.push_str(&format!(
        "- Attempt: `{}`\n- Target: `{}`\n- IR SHA-256: `{}`\n- Inputs SHA-256: `{}`\n- Body SHA-256: `{}`\n\n",
        receipt.envelope.attempt_id,
        receipt.envelope.target,
        receipt.envelope.ir_sha256,
        receipt.envelope.inputs_sha256,
        receipt.envelope.body_sha256
    ));
    out.push_str("## Coverage\n\n| Class | Count |\n| --- | ---: |\n");
    out.push_str(&format!(
        "| total_obligations | {} |\n",
        receipt.body.coverage.total_obligations
    ));
    for (k, v) in &receipt.body.coverage.counts {
        out.push_str(&format!("| `{k}` | {v} |\n"));
    }
    out.push_str("\n## Findings\n\n");
    for finding in receipt.body.findings.values() {
        out.push_str(&format_finding_line(finding));
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::domain::{
        AssumptionLedger, ComparisonRecord, CoverageMatrix, ExecutionState, PremiseAdmissibility,
    };
    use std::collections::BTreeMap;

    fn compared(obligation_id: &str, value: &str, unit: &str) -> Finding {
        Finding {
            obligation_id: obligation_id.to_string(),
            execution: ExecutionState::Completed,
            premise_admissibility: PremiseAdmissibility::Unchecked,
            disposition: Disposition::Evaluated {
                outcome: Outcome::Compared {
                    record: ComparisonRecord {
                        metric: "chi2".to_string(),
                        conditioning: String::new(),
                        observation_sha256: String::new(),
                        prediction_sha256: String::new(),
                        covariance_sha256: None,
                        axis_sha256: String::new(),
                        value: value.to_string(),
                        unit: unit.to_string(),
                    },
                },
            },
            assumptions: AssumptionLedger::default(),
            active_biases: Vec::new(),
            checker_id: None,
            bridge_id: None,
            measures: BTreeMap::new(),
        }
    }

    #[test]
    fn compared_values_never_fuse_with_their_units() {
        let findings = vec![
            compared("dimensionless", "25/41", "1"),
            compared("unitless", "25/41", ""),
            compared("rate", "70", "km/s/Mpc"),
        ];
        let body = AuditBody {
            schema_version: "plumb.audit_body/v1".to_string(),
            ir_sha256: "0123456789abcdef".to_string(),
            scope_id: None,
            coverage: CoverageMatrix::from_findings(&findings),
            findings: findings
                .into_iter()
                .map(|f| (f.obligation_id.clone(), f))
                .collect(),
            expectations: BTreeMap::new(),
            emitted_artifacts: BTreeMap::new(),
        };
        let summary = render_terminal_summary(&body);
        assert!(summary.contains("COMPARED(chi2=25/41) "), "{summary}");
        assert!(!summary.contains("25/411"), "{summary}");
        assert!(summary.contains("COMPARED(chi2=70 km/s/Mpc)"), "{summary}");
    }
}
