use crate::domain::{
    AssumptionKind, AuditBody, ComparisonVerdict, Disposition, Finding, Outcome, Receipt,
};

pub fn render_terminal_summary(body: &AuditBody) -> String {
    render_summary_with_header(
        if body.scope_id.is_some() {
            "plumb audit"
        } else {
            "plumb check"
        },
        body,
        None,
    )
}

pub fn render_receipt_summary(receipt: &Receipt) -> String {
    render_summary_with_header("plumb show", &receipt.body, Some(&receipt.envelope.target))
}

fn render_summary_with_header(header: &str, body: &AuditBody, target: Option<&str>) -> String {
    let mut out = String::new();
    let short_ir = &body.ir_sha256[..12.min(body.ir_sha256.len())];
    out.push_str(&format!("{header:<12} ir={short_ir}"));
    if let Some(scope) = &body.scope_id {
        out.push_str(&format!("  scope={scope}"));
    }
    if let Some(t) = target {
        out.push_str(&format!("  target={t}"));
    }
    out.push('\n');
    out.push_str(&format!(
        "coverage     total={}",
        body.coverage.total_obligations
    ));
    if let Some(count) = body.coverage.uncovered {
        out.push_str(&format!("  uncovered={count}"));
    }
    let joint_excluded = &body.coverage.joint_excluded;
    if !joint_excluded.is_empty() {
        out.push_str(&format!("  joint_excluded={}", joint_excluded.len()));
    }
    for (k, v) in &body.coverage.counts {
        out.push_str(&format!("  {k}={v}"));
    }
    out.push('\n');
    if let Some(point) = &body.backend_point {
        out.push_str(&format!(
            "backend      {} {}  {:?} {}  point={}\n",
            point.backend,
            point.version,
            point.tier,
            point.trust.as_str(),
            point.theory
        ));
    }
    if let Some(summary) = &body.audit_summary {
        out.push_str(&format!(
            "audit        {}  next={}  free_parameters={}  price={}\n",
            summary.status.as_str(),
            summary.next_action.as_str(),
            summary.complexity.free_parameters,
            summary.complexity.price
        ));
        if !summary.secondary_statuses.is_empty() {
            out.push_str(&format!(
                "also         {}\n",
                summary
                    .secondary_statuses
                    .iter()
                    .map(|s| s.as_str())
                    .collect::<Vec<_>>()
                    .join(", ")
            ));
        }
        if !summary.exceeded_limits.is_empty() {
            out.push_str(&format!(
                "limits exceeded: {}\n",
                summary.exceeded_limits.join(", ")
            ));
        }
        if !summary.unused_parameters.is_empty() {
            out.push_str(&format!(
                "unused parameters: {}\n",
                summary.unused_parameters.join(", ")
            ));
        }
        if !summary.unsatisfied_conditioning.is_empty() {
            out.push_str(&format!(
                "unsatisfied conditioning: {}\n",
                summary.unsatisfied_conditioning.join(", ")
            ));
        }
        if !summary.fixed_parameters.is_empty() {
            out.push_str(&format!(
                "fixed        {}\n",
                summary
                    .fixed_parameters
                    .iter()
                    .map(|(k, v)| format!("{k} = {v}"))
                    .collect::<Vec<_>>()
                    .join(", ")
            ));
        }
        if let Some(a) = &summary.accommodation {
            out.push_str(&format!(
                "accommodation: {} only fit conflict core [{}] relabeling [{}]\n",
                a.parameters.join(", "),
                a.conflict_core.join(", "),
                a.relabeled_assumptions.join(", ")
            ));
        }
    }
    if !body.expectations.is_empty() {
        let passed = body.expectations.values().filter(|&&ok| ok).count();
        let total = body.expectations.len();
        out.push_str(&format!("expectations passed={passed}/{total}"));
        if passed < total {
            let failed: Vec<&str> = body
                .expectations
                .iter()
                .filter_map(|(k, &ok)| (!ok).then_some(k.as_str()))
                .collect();
            out.push_str(&format!("  failed={}", failed.join(",")));
        }
        out.push('\n');
    }
    if let Some(ref blocked) = body.coverage.first_blocked {
        out.push_str(&format!("first_block  {blocked}\n"));
    }
    if !joint_excluded.is_empty() {
        out.push_str(&format!("joint_excl   {}\n", joint_excluded.join(", ")));
    }
    out.push('\n');
    for finding in body.findings.values() {
        out.push_str(&format_finding_line(finding));
        write_assumption_hitting_sets(&mut out, finding, false);
        if body.scope_id.is_some() {
            for (key, lo) in &finding.measures {
                if let Some(param) = key
                    .strip_prefix("param.")
                    .and_then(|s| s.strip_suffix(".lo"))
                    && let Some(hi) = finding.measures.get(&format!("param.{param}.hi"))
                {
                    let unit = finding
                        .measures
                        .get(&format!("param.{param}.unit"))
                        .map_or("", String::as_str);
                    let preview = match (parse_big_rat_approx(lo), parse_big_rat_approx(hi)) {
                        (Some((a, lo)), Some((b, hi))) if a || b => {
                            format!(" (~{} .. {})", fmt_approx_f64(lo), fmt_approx_f64(hi))
                        }
                        _ => String::new(),
                    };
                    let unit = match unit.trim() {
                        "" | "1" | "Dimensionless" => String::new(),
                        other => format!(" {other}"),
                    };
                    out.push_str(&format!("    param.{param}: {lo} .. {hi}{unit}{preview}\n"));
                }
            }
            if let Some(excluded) = finding.measures.get("joint.excluded") {
                out.push_str(&format!("    excluded from joint check: {excluded}\n"));
            }
        }
    }
    out
}

fn parse_big_rat_approx(text: &str) -> Option<(bool, f64)> {
    let trimmed = text.trim();
    let Some((num_s, den_s)) = trimmed.split_once('/') else {
        let val: f64 = trimmed.parse().ok()?;
        return val.is_finite().then_some((false, val));
    };
    let big = num_s.trim_start_matches('-').len() > 8 || den_s.len() > 8;
    let value: num_rational::BigRational = trimmed.parse().ok()?;
    let val = num_traits::ToPrimitive::to_f64(&value)?;
    val.is_finite().then_some((big, val))
}

fn fmt_approx_f64(val: f64) -> String {
    let abs = val.abs();
    if abs == 0.0 {
        return "0".to_string();
    }
    if !(1e-4..1e6).contains(&abs) {
        return format!("{val:.4e}");
    }
    let s = format!("{val:.6}");
    s.trim_end_matches('0').trim_end_matches('.').to_string()
}

fn approx_decimal_preview(value: &str) -> Option<String> {
    let trimmed = value.trim();
    if let Some(inner) = trimmed.strip_prefix('[').and_then(|s| s.strip_suffix(']'))
        && let Some((lo_s, hi_s)) = inner.split_once(',')
    {
        let (big_lo, lo) = parse_big_rat_approx(lo_s)?;
        let (big_hi, hi) = parse_big_rat_approx(hi_s)?;
        if big_lo || big_hi {
            return Some(format!("~[{}, {}]", fmt_approx_f64(lo), fmt_approx_f64(hi)));
        }
        return None;
    }
    let (big, val) = parse_big_rat_approx(trimmed)?;
    big.then(|| format!("~{}", fmt_approx_f64(val)))
}

fn format_finding_line(f: &Finding) -> String {
    let status = match &f.disposition {
        Disposition::OutOfScope { reason } => format!("OUT_OF_SCOPE({reason:?})"),
        Disposition::Unassessed { reason } => match f.measures.get("phenomenon") {
            Some(desc) if !desc.is_empty() => format!("UNASSESSED({reason:?}): {desc}"),
            _ => format!("UNASSESSED({reason:?})"),
        },
        Disposition::Blocked { reason, detail, .. } => format!("BLOCKED({reason:?}): {detail}"),
        Disposition::Evaluated { outcome } => match outcome {
            Outcome::ConditionalResult { method, detail } => {
                format!("CONDITIONAL({method:?}): {detail}")
            }
            Outcome::Compared { record } => {
                let preview = approx_decimal_preview(&record.value)
                    .map(|p| format!(" ({p})"))
                    .unwrap_or_default();
                format!(
                    "COMPARED({}={}{preview})",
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

fn write_assumption_hitting_sets(out: &mut String, finding: &Finding, markdown: bool) {
    let Some(hitting) = &finding.assumption_hitting_sets else {
        return;
    };
    let indent = if markdown { "\n" } else { "    " };
    let mut line = |text: &str| {
        out.push_str(indent);
        out.push_str(text);
        out.push('\n');
    };
    line(
        "Minimal assumption sets intersecting every detected conflict core. Relaxing a set still requires a new consistency check.",
    );
    if hitting.sets.is_empty() && hitting.complete {
        line("An empty assumption ledger leaves a conflict core untouched by any assumption set.");
    }
    for set in &hitting.sets {
        line(&format!("- {}", set.join(", ")));
    }
    if !hitting.complete {
        line("Assumption set enumeration reached its limit.");
    }
    if finding
        .measures
        .get("conflict_cores.complete")
        .is_some_and(|complete| complete == "false")
    {
        line("Conflict core enumeration is incomplete.");
    }
    if markdown {
        out.push('\n');
    }
}

/// A value with its unit, a space apart; the dimensionless unit `1` is not printed.
fn quantity_text(value: &str, unit: &str) -> String {
    match unit.trim() {
        "" | "1" | "Dimensionless" => value.to_string(),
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
                if let Some(d) = &a.discharged_by {
                    out.push_str(&format!(
                        "    discharged by {}{} (axioms: [{}])\n",
                        d.claim,
                        d.theorem
                            .as_ref()
                            .map(|n| format!(" via {n}"))
                            .unwrap_or_default(),
                        d.axioms.join(", ")
                    ));
                }
            }
        }
    }
    out
}

pub fn render_markdown(receipt: &Receipt) -> String {
    let mut out = String::new();
    let coverage = &receipt.body.coverage;
    let joint_excluded = &coverage.joint_excluded;
    let joint_excluded_line = (!joint_excluded.is_empty()).then(|| {
        format!(
            "- Joint Excluded ({}): `{}`\n",
            joint_excluded.len(),
            joint_excluded.join("`, `")
        )
    });
    out.push_str(&format!(
        "# Plumb Receipt: `{}`\n\n",
        receipt.envelope.target
    ));
    out.push_str(&format!("- Attempt: `{}`\n", receipt.envelope.attempt_id));
    if let Some(parent) = &receipt.envelope.predecessor_attempt_id {
        out.push_str(&format!("- Predecessor Attempt: `{parent}`\n"));
    }
    out.push_str(&format!(
        "- Target: `{}`\n- IR SHA-256: `{}`\n- Inputs SHA-256: `{}`\n- Body SHA-256: `{}`\n\n",
        receipt.envelope.target,
        receipt.envelope.ir_sha256,
        receipt.envelope.inputs_sha256,
        receipt.envelope.body_sha256
    ));
    if let Some(point) = &receipt.body.backend_point {
        out.push_str(&format!(
            "## External backend point\n\n{} {}, {:?} {}, theory `{}`.\n\n",
            point.backend,
            point.version,
            point.tier,
            point.trust.as_str(),
            point.theory
        ));
        for (name, q) in &point.quantities {
            out.push_str(&format!(
                "- `{name}` ({}): {} {} with declared discrepancy {} and print rounding {} {}.\n",
                q.quantity, q.value, q.unit, q.declared_error, q.print_error, q.unit
            ));
        }
        out.push('\n');
    }
    if let Some(summary) = &receipt.body.audit_summary {
        out.push_str(&format!(
            "## Audit Summary\n\n- Status: `{}`\n- Next Action: `{}`\n- Complexity: free_parameters={}, numeric_literals={}, dropped_assumptions={}, candidate_assumptions={}, price={}\n",
            summary.status.as_str(),
            summary.next_action.as_str(),
            summary.complexity.free_parameters,
            summary.complexity.numeric_literals,
            summary.complexity.dropped_assumptions,
            summary.complexity.candidate_assumptions,
            summary.complexity.price,
        ));
        if !summary.secondary_statuses.is_empty() {
            out.push_str(&format!(
                "- Also: {}\n",
                summary
                    .secondary_statuses
                    .iter()
                    .map(|s| format!("`{}`", s.as_str()))
                    .collect::<Vec<_>>()
                    .join(", ")
            ));
        }
        if !summary.exceeded_limits.is_empty() {
            out.push_str(&format!(
                "- Limits Exceeded: {}\n",
                summary.exceeded_limits.join(", ")
            ));
        }
        if !summary.unused_parameters.is_empty() {
            out.push_str(&format!(
                "- Unused Parameters: {}\n",
                summary.unused_parameters.join(", ")
            ));
        }
        if !summary.unsatisfied_conditioning.is_empty() {
            out.push_str(&format!(
                "- Unsatisfied Conditioning: {}\n",
                summary.unsatisfied_conditioning.join(", ")
            ));
        }
        if !summary.fixed_parameters.is_empty() {
            out.push_str(&format!(
                "- Fixed Parameters: {}\n",
                summary
                    .fixed_parameters
                    .iter()
                    .map(|(k, v)| format!("`{k} = {v}`"))
                    .collect::<Vec<_>>()
                    .join(", ")
            ));
        }
        if let Some(a) = &summary.accommodation {
            out.push_str(&format!(
                "- Accommodation: {} only fit conflict core [{}] relabeling [{}]\n",
                a.parameters.join(", "),
                a.conflict_core.join(", "),
                a.relabeled_assumptions.join(", ")
            ));
        }
        if let Some(line) = &joint_excluded_line {
            out.push_str(line);
        }
        out.push('\n');
    }
    out.push_str("## Coverage\n\n| Class | Count |\n| --- | ---: |\n");
    out.push_str(&format!(
        "| total_obligations | {} |\n",
        coverage.total_obligations
    ));
    for (k, v) in &coverage.counts {
        out.push_str(&format!("| `{k}` | {v} |\n"));
    }
    if receipt.body.audit_summary.is_none()
        && let Some(line) = &joint_excluded_line
    {
        out.push('\n');
        out.push_str(line);
    }
    if !receipt.body.scope_notes.is_empty() {
        out.push_str("\n## Scope Notes\n\n");
        for (scope, notes) in &receipt.body.scope_notes {
            for note in notes {
                let name = note
                    .name
                    .as_ref()
                    .map_or_else(|| scope.clone(), |name| format!("{scope}.{name}"));
                out.push_str(&format!(
                    "- `{name}` — {}\n",
                    note.text.replace('\n', "\n  ")
                ));
            }
        }
    }
    out.push_str("\n## Findings\n\n");
    for finding in receipt.body.findings.values() {
        out.push_str(&format_finding_line(finding));
        let get = |key| finding.measures.get(key);
        if let (Some(limit), Some(result)) = (get("q_dmap.threshold"), get("q_dmap.result")) {
            out.push_str(&format!("  - q_dmap ≤ {limit} — {result}\n"));
        }
        if let (Some(alpha), Some(dof), Some(lo), Some(hi)) = (
            get("chi2.alpha"),
            get("chi2.dof"),
            get("chi2.cutoff.lo"),
            get("chi2.cutoff.hi"),
        ) {
            let interval = format!("[{lo}, {hi}]");
            let display = approx_decimal_preview(&interval).unwrap_or(interval);
            out.push_str(&format!(
                "  - χ² cutoff {display} at alpha {alpha} with {dof} degrees of freedom\n"
            ));
        }
        write_assumption_hitting_sets(&mut out, finding, true);
    }
    if !receipt.body.emitted.is_empty() {
        out.push_str("\n## Emitted factors\n\n");
        for (name, factor) in &receipt.body.emitted {
            out.push_str(&format!("- `{name}`\n"));
            let defect = factor.gaussianity_defect_bound.as_ref().map_or_else(
                || "uncertified".into(),
                |bound| format!("[{}, {}]", bound.lo, bound.hi),
            );
            out.push_str(&format!("  - Gaussianity defect in χ² is {defect}\n"));
            if factor.validity_domain.is_empty() && factor.gaussianity_defect_bound.is_some() {
                out.push_str("  - All coordinates are unrestricted\n");
            }
            for (axis, bound) in &factor.validity_domain {
                out.push_str(&format!(
                    "  - Validity of `{axis}` is [{}, {}] {}\n",
                    bound.lo, bound.hi, bound.unit,
                ));
            }
        }
    }
    out
}

pub fn render_compare_verdicts(verdicts: &[ComparisonVerdict]) -> String {
    if verdicts.is_empty() {
        return "plumb compare: no obligations in either receipt\n".to_string();
    }
    let mut out = String::new();
    for verdict in verdicts {
        match verdict {
            ComparisonVerdict::Comparable {
                obligation_id,
                metric,
                left_value,
                right_value,
                same_body_digest,
            } => {
                let tag = if *same_body_digest {
                    "identical"
                } else {
                    "comparable"
                };
                out.push_str(&format!(
                    "  - {:<32} COMPARABLE({tag}): {metric} left={left_value} right={right_value}\n",
                    obligation_id
                ));
            }
            ComparisonVerdict::Refused {
                obligation_id,
                reason,
                detail,
            } => {
                out.push_str(&format!(
                    "  - {:<32} REFUSED({reason:?}): {detail}\n",
                    obligation_id
                ));
            }
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::domain::{
        AssumptionLedger, AttemptEnvelope, AuditStatus, AuditSummary, ComparisonRecord,
        CoverageMatrix, ExecutionState, NextAction, PremiseAdmissibility, RefusalReason,
    };
    use std::collections::BTreeMap;

    fn compared(obligation_id: &str, metric: &str, value: &str, unit: &str) -> Finding {
        Finding {
            obligation_id: obligation_id.to_string(),
            observed: Vec::new(),
            execution: ExecutionState::Completed,
            premise_admissibility: PremiseAdmissibility::Unchecked,
            disposition: Disposition::Evaluated {
                outcome: Outcome::Compared {
                    record: ComparisonRecord {
                        metric: metric.to_string(),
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
            assumption_hitting_sets: None,
        }
    }

    #[test]
    fn dimensionless_unit_is_not_concatenated_onto_value() {
        let line = format_finding_line(&compared("fit", "chi2", "1/2", "1"));
        assert!(line.contains("COMPARED(chi2=1/2)"), "{line}");
        assert!(!line.contains("1/21"), "{line}");

        let dim_line = format_finding_line(&compared("fit", "delta", "3", "mag"));
        assert!(dim_line.contains("COMPARED(delta=3 mag)"), "{dim_line}");
    }

    #[test]
    fn compare_verdicts_render_cleanly() {
        let out = render_compare_verdicts(&[
            ComparisonVerdict::Comparable {
                obligation_id: "c1".to_string(),
                metric: "chi2".to_string(),
                left_value: "1/40".to_string(),
                right_value: "13/180".to_string(),
                same_body_digest: false,
            },
            ComparisonVerdict::Refused {
                obligation_id: "c2".to_string(),
                reason: RefusalReason::AxisMismatch,
                detail: "Axis manifest digests differ between receipts.".to_string(),
            },
        ]);
        assert!(out.contains("COMPARABLE(comparable): chi2 left=1/40 right=13/180"));
        assert!(out.contains("REFUSED(AxisMismatch): Axis manifest digests differ"));
    }

    #[test]
    fn compared_values_never_fuse_with_their_units() {
        let findings = vec![
            compared("dimensionless", "chi2", "25/41", "1"),
            compared("unitless", "chi2", "25/41", ""),
            compared("rate", "chi2", "70", "km/s/Mpc"),
        ];
        let body = AuditBody {
            backend_point: None,
            audit_summary: None,
            schema_version: "plumb.audit_body/v1".to_string(),
            ir_sha256: "0123456789abcdef".to_string(),
            scope_id: None,
            scope_notes: BTreeMap::new(),
            coverage: CoverageMatrix::from_findings(&findings),
            findings: findings
                .into_iter()
                .map(|f| (f.obligation_id.clone(), f))
                .collect(),
            expectations: BTreeMap::new(),
            emitted: BTreeMap::new(),
        };
        let summary = render_terminal_summary(&body);
        assert!(summary.contains("COMPARED(chi2=25/41) "), "{summary}");
        assert!(!summary.contains("25/411"), "{summary}");
        assert!(summary.contains("COMPARED(chi2=70 km/s/Mpc)"), "{summary}");
    }

    #[test]
    fn markdown_places_joint_exclusions_outside_the_disposition_table() {
        let excluded = compared("frozen::overlap", "chi2", "0", "1");
        let mut coverage = CoverageMatrix::from_findings(std::slice::from_ref(&excluded));
        coverage.joint_excluded.push(excluded.obligation_id.clone());
        let mut receipt = Receipt {
            schema_version: "plumb.receipt/v1".into(),
            envelope: AttemptEnvelope {
                certificate_memo_hits: Vec::new(),
                attempt_id: String::new(),
                predecessor_attempt_id: None,
                timestamp_utc: String::new(),
                plumb_version: String::new(),
                target: "proposal.plumb".into(),
                std_lock_sha256: String::new(),
                inputs_sha256: String::new(),
                ir_sha256: String::new(),
                body_sha256: String::new(),
                execution: ExecutionState::Completed,
            },
            body: AuditBody {
                backend_point: None,
                audit_summary: Some(AuditSummary {
                    status: AuditStatus::Uncovered,
                    secondary_statuses: Vec::new(),
                    next_action: NextAction::EscalateTier,
                    complexity: Default::default(),
                    exceeded_limits: Vec::new(),
                    unused_parameters: Vec::new(),
                    unsatisfied_conditioning: Vec::new(),
                    fixed_parameters: BTreeMap::new(),
                    accommodation: None,
                }),
                schema_version: "plumb.audit_body/v1".into(),
                ir_sha256: String::new(),
                scope_id: Some("frozen".into()),
                scope_notes: BTreeMap::new(),
                coverage,
                findings: BTreeMap::from([(excluded.obligation_id.clone(), excluded)]),
                expectations: BTreeMap::new(),
                emitted: BTreeMap::new(),
            },
        };
        let table = "## Coverage\n\n| Class | Count |\n| --- | ---: |\n| total_obligations | 1 |\n| `compared` | 1 |\n";
        let note = "- Joint Excluded (1): `frozen::overlap`\n";

        let markdown = render_markdown(&receipt);
        let (_, summary) = markdown.split_once("## Audit Summary\n").unwrap();
        assert!(summary.contains(&format!("{note}\n{table}\n## Findings\n")));
        assert_eq!(markdown.matches(note).count(), 1);

        receipt.body.audit_summary = None;
        let markdown = render_markdown(&receipt);
        assert!(markdown.contains(&format!("{table}\n{note}\n## Findings\n")));
        assert_eq!(markdown.matches(note).count(), 1);
    }

    #[test]
    fn audit_parameter_bounds_keep_exact_values_and_preview_large_fractions() {
        let mut fit = compared("fit", "chi2", "1", "1");
        fit.measures.extend([
            ("param.x.lo".into(), "1/1000000000".into()),
            ("param.x.hi".into(), "2".into()),
            ("param.x.unit".into(), "m".into()),
            ("param.y.lo".into(), "-1/2".into()),
            ("param.y.hi".into(), "1/2".into()),
        ]);
        let body = AuditBody {
            backend_point: None,
            audit_summary: None,
            schema_version: "plumb.audit_body/v1".into(),
            ir_sha256: String::new(),
            scope_id: Some("frozen".into()),
            scope_notes: BTreeMap::new(),
            coverage: CoverageMatrix::from_findings(std::slice::from_ref(&fit)),
            findings: BTreeMap::from([("fit".into(), fit)]),
            expectations: BTreeMap::new(),
            emitted: BTreeMap::new(),
        };
        let summary = render_terminal_summary(&body);
        assert!(
            summary.contains("param.x: 1/1000000000 .. 2 m (~1.0000e-9 .. 2)\n"),
            "{summary}"
        );
        assert!(summary.contains("param.y: -1/2 .. 1/2\n"), "{summary}");
    }

    #[test]
    fn big_rational_intervals_and_open_phenomena_render_cleanly() {
        let big = compared(
            "quad",
            "chi2",
            "[264111053180329329/18446744073709551616, 66027763316214531/4611686018427387904]",
            "1",
        );
        let line = format_finding_line(&big);
        assert!(line.contains("(~[0.014317, 0.014317])"), "{line}");

        let mut open_measures = BTreeMap::new();
        open_measures.insert(
            "phenomenon".to_string(),
            "Cluster lensing remains open.".to_string(),
        );
        let open = Finding {
            obligation_id: "cluster_lensing".to_string(),
            observed: Vec::new(),
            execution: ExecutionState::NotRun,
            premise_admissibility: PremiseAdmissibility::Unchecked,
            disposition: Disposition::Unassessed {
                reason: crate::domain::UnassessedReason::OpenObligation,
            },
            assumptions: AssumptionLedger::default(),
            active_biases: Vec::new(),
            checker_id: None,
            bridge_id: None,
            measures: open_measures,
            assumption_hitting_sets: None,
        };
        let open_line = format_finding_line(&open);
        assert!(
            open_line.contains("UNASSESSED(OpenObligation): Cluster lensing remains open."),
            "{open_line}"
        );
    }
}
