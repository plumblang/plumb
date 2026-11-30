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
                    "COMPARED({}={}{})",
                    record.metric, record.value, record.unit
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
