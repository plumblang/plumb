use num_traits::Zero;
use plumb_domain::verdict::{BackendPoint, BackendQuantity};
use plumb_domain::{
    AssumptionKind, AuditBody, AuditSummary, AxiomReport, ComparisonVerdict, Degeneracy,
    DischargedBy, Disposition, DomainKind, Finding, GoalKind, Measure, OpenGoal, Outcome, Receipt,
};
use std::collections::{BTreeMap, BTreeSet};

const MAX_WITNESS_SCORES: usize = 8;
const MAX_SCORE_WIDTH: usize = 192;

fn witness_parameters(finding: &Finding) -> impl Iterator<Item = String> {
    finding.measures.iter().filter_map(|(key, value)| {
        let name = key.strip_prefix("witness.")?;
        if name.contains('.') {
            return None;
        }
        let unit = finding
            .measures
            .get(&format!("{key}.unit"))
            .and_then(Measure::as_str)
            .unwrap_or_default();
        Some(format!("{name} = {}", quantity_text(value, unit)))
    })
}

fn write_witness_scores(finding: &Finding, mut line: impl FnMut(&str, &str)) {
    // A shift such as witness.systematic.chi2.hi can have the same suffix.
    let observed: BTreeSet<_> = finding.observed.iter().map(|o| o.name.as_str()).collect();
    let mut shown = 0;
    let mut omitted = 0;
    for (key, value) in &finding.measures {
        let (Some(group), Some(score)) = (key.strip_suffix(".chi2.hi"), value.as_str()) else {
            continue;
        };
        if !group.split(',').all(|name| observed.contains(name)) {
            continue;
        }
        let score = score_text(score);
        if shown == MAX_WITNESS_SCORES || group.len() + score.len() > MAX_SCORE_WIDTH {
            omitted += 1;
            continue;
        }
        line(
            "at witness",
            &format!("[{group}]  chi2 upper bound = {score}"),
        );
        shown += 1;
    }
    if omitted != 0 {
        line(
            "at witness",
            &format!("See --json for omitted chi2 upper bounds ({omitted})"),
        );
    }
}

fn write_assessment(out: &mut String, body: &AuditBody, summary: &AuditSummary, markdown: bool) {
    let domain = &summary.tested_domain;
    let mut line = |key: &str, value: &str| {
        if markdown {
            out.push_str(&format!("- {key} `{value}`\n"));
        } else {
            out.push_str(&format!("{key:<12} {value}\n"));
        }
    };
    line("empirical", summary.empirical.as_str());
    line("scope", summary.coverage.as_str());
    line("surplus", summary.predictive_surplus.status.as_str());
    line(
        "domain",
        &format!("{}  {}", domain.theory, domain.kind.as_str()),
    );
    for (label, coordinates) in [("fixed", &domain.fixed), ("singletons", &domain.singletons)] {
        for (name, value) in coordinates {
            line(label, &format!("{name} = {value}"));
        }
    }
    for (label, coordinates) in [
        ("profiled", &domain.profiled),
        ("whole box", &domain.whole_box),
    ] {
        for (name, value) in coordinates {
            line(label, &format!("{name} in [{}, {}]", value.lo, value.hi));
        }
    }
    if !domain.unprobed.is_empty() {
        line("unprobed", &domain.unprobed.join(", "));
    }
    for constraint in &domain.constraints {
        line("constraint", constraint);
    }
    if let Some(seed) = &domain.proposed_witness {
        for (name, value) in seed {
            line("proposed", &format!("{name} = {value}"));
        }
    }
    if let Some(id) = &domain.witness_obligation {
        line("witness", &format!("verified assignment in {id}"));
        if let Some(finding) = body.findings.get(id) {
            for parameter in witness_parameters(finding) {
                line("verified", &parameter);
            }
            if !markdown {
                write_witness_scores(finding, &mut line);
            }
        }
    }
    if !summary.unused_parameters.is_empty() {
        line("unused", &summary.unused_parameters.join(", "));
    }
    if !summary.unsatisfied_conditioning.is_empty() {
        line(
            "missing premises",
            &summary.unsatisfied_conditioning.join(", "),
        );
    }
    if !summary.conflicts.is_empty() {
        line("conflicts", &summary.conflicts.join(", "));
    }
    for (id, sources) in &summary.uncertainty.systematics_limited {
        line(
            "systematics",
            &format!(
                "{id}  {}  {}",
                sources.evidence.as_str(),
                sources.limited_by.join(", ")
            ),
        );
    }
    for (id, reason) in &summary.uncertainty.unresolved {
        line("unresolved", &format!("{id}  {}", reason.as_str()));
    }
    for (id, direction) in &summary.non_identifiable {
        let (kind, names) = match direction {
            Degeneracy::DependentParameters(names) => ("dependent parameters", names),
            Degeneracy::UnboundedSystematics(names) => ("unbounded systematics", names),
        };
        line(
            "non_identifiable",
            &format!("{id}  {kind}  {}", names.join(", ")),
        );
    }
    line(
        "premises",
        &format!("open={}", body.axiom_summary.counts.open_premises),
    );
    if !markdown && !body.axiom_summary.open_premise_ids.is_empty() {
        line("open", &body.axiom_summary.open_premise_ids.join(", "));
    }
    for (name, baseline) in &summary.predictive_surplus.baselines {
        line("baseline", &format!("{name}  {}", baseline.status.as_str()));
        for (parameter, observations) in &baseline.readers {
            let readings = observations.iter().cloned().collect::<Vec<_>>().join(", ");
            line("readers", &format!("{parameter}  [{readings}]"));
        }
        for (label, items) in [
            ("core", &baseline.conflict_core),
            ("possible", &baseline.possible_core),
            ("unverified", &baseline.unverified_observations),
            ("accommodated", &baseline.accommodated_parameters),
            ("inconclusive", &baseline.inconclusive_parameters),
            ("relabeled", &baseline.relabeled_assumptions),
        ] {
            if !items.is_empty() {
                line(label, &items.iter().cloned().collect::<Vec<_>>().join(", "));
            }
        }
    }
    let restriction = match domain.kind {
        DomainKind::FixedPoint => "this point only",
        DomainKind::FixedSlice => "this fixed slice only",
        DomainKind::DeclaredDomain => "the declared domain",
    };
    let prefix = if markdown { "- " } else { "" };
    out.push_str(&format!(
        "{prefix}Results are conditional on the recorded premises and apply to {restriction}.\n"
    ));
    if summary.empirical == plumb_domain::EmpiricalResult::Agreement {
        out.push_str(&format!(
            "{prefix}Agreement alone does not establish independent predictive power.\n"
        ));
    }
}

fn write_admission(out: &mut String, summary: &AuditSummary, markdown: bool) {
    let admission = &summary.study_admission;
    let complexity = &summary.complexity;
    let label = if markdown {
        "- Complexity"
    } else {
        "complexity  "
    };
    out.push_str(&format!("{label} free_parameters={}, numeric_literals={}, dropped_assumptions={}, candidate_assumptions={}, price={}\n",
            complexity.free_parameters,
            complexity.numeric_literals,
            complexity.dropped_assumptions,
            complexity.candidate_assumptions,
            complexity.price,
    ));
    let status = admission.status.as_str();
    if markdown {
        out.push_str(&format!("- Study admission `{status}`\n"));
    } else {
        out.push_str(&format!("study        {status}\n"));
    }
    for limit in &admission.limits {
        let indent = if markdown { "  - " } else { "             " };
        let result = if limit.exceeded() { "exceeded" } else { "met" };
        out.push_str(&format!(
            "{indent}{}  {} <= {}  actual={}  {result}\n",
            limit.scope,
            limit.metric.as_str(),
            limit.maximum,
            limit.actual
        ));
    }
}

pub fn render_terminal_summary(body: &AuditBody) -> String {
    render_live_summary(body, &BTreeMap::new())
}

pub fn render_live_summary(body: &AuditBody, declared_limits: &BTreeMap<String, String>) -> String {
    render_summary_with_header(
        if body.scope_id.is_some() {
            "plumb audit"
        } else {
            "plumb check"
        },
        body,
        None,
        declared_limits,
    )
}

pub fn render_receipt_summary(receipt: &Receipt) -> String {
    render_summary_with_header(
        "plumb show",
        &receipt.body,
        Some(&receipt.envelope.target),
        &BTreeMap::new(),
    )
}

fn render_summary_with_header(
    header: &str,
    body: &AuditBody,
    target: Option<&str>,
    declared_limits: &BTreeMap<String, String>,
) -> String {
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
    if let Some(count) = body.coverage.incomplete {
        out.push_str(&format!("  incomplete={count}"));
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
        if let Some(case) = &summary.experiment {
            out.push_str(&format!(
                "experiment   {}  theory={}\n",
                case.name, case.theory
            ));
        }
        out.push_str(&format!(
            "audit        {}  next={} (suggested follow-up)\n",
            summary.status.as_str(),
            summary.next_action.as_str(),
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
        write_assessment(&mut out, body, summary, false);
        write_admission(&mut out, summary, false);
    }
    write_goal_summary(&mut out, &body.open_goals);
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
    let blocks: BTreeSet<_> = body
        .findings
        .values()
        .filter_map(multiple_blocks)
        .flat_map(|ids| ids.split(','))
        .chain(joint_excluded.iter().map(String::as_str))
        .collect();
    for finding in body.findings.values() {
        if let Some(summary) = &body.audit_summary {
            let local_joint = multiple_blocks(finding).is_some()
                && summary
                    .tested_domain
                    .witness_obligation
                    .as_ref()
                    .is_some_and(|id| id != &finding.obligation_id);
            write_audit_finding(
                &mut out,
                finding,
                local_joint || blocks.contains(finding.obligation_id.as_str()),
            );
            if let Some(route) = finding
                .measures
                .get("supersession")
                .and_then(Measure::as_str)
            {
                out.push_str(&format!("    Replacement history   {route}\n"));
            } else if let Some(cut) = declared_limits.get(&finding.obligation_id)
                && !finding.measures.contains_key("supersession.refused")
            {
                let label = match &finding.disposition {
                    Disposition::Blocked { .. } => "Declared limit (blocked)",
                    Disposition::OutOfScope { .. } | Disposition::Unassessed { .. } => {
                        "Declared limit (not assessed)"
                    }
                    Disposition::Evaluated { .. } => "Declared limit",
                };
                out.push_str(&format!("    {label}   {cut}\n"));
            }
        } else {
            out.push_str(&format_finding_line(finding));
        }
        write_assumption_hitting_sets(&mut out, finding, false);
        if body.scope_id.is_some() {
            for (key, value) in &finding.measures {
                if let Some(param) = key.strip_prefix("param.")
                    && let Measure::Interval(bound) = value
                {
                    let (lo, hi) = (&bound.lo, &bound.hi);
                    let unit = finding
                        .measures
                        .get(&format!("param.{param}.unit"))
                        .and_then(Measure::as_str)
                        .unwrap_or_default();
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

fn multiple_blocks(finding: &Finding) -> Option<&str> {
    finding
        .measures
        .get("joint.blocks")?
        .as_str()
        .filter(|ids| ids.contains(','))
}

fn write_audit_finding(out: &mut String, finding: &Finding, separate: bool) {
    let get = |key| finding.measures.get(key).and_then(Measure::as_str);
    let mut full_minimum = None;
    let mut status = if let Disposition::Evaluated {
        outcome: Outcome::Conflict { kind, .. },
    } = &finding.disposition
        && let (Some(core), Some(lower)) = (get("conflict_core"), get("core.chi2_min.lo"))
    {
        // Even when the core covers every observation, its lower bound alone
        // doesn't say whether the full minimum is known exactly.
        full_minimum = match finding
            .measures
            .get("chi2_min")
            .and_then(Measure::as_interval)
        {
            Some(iv) if iv.lo == iv.hi => {
                let (lo, outward) = terminal_bound(&iv.lo, false, false);
                if outward {
                    let (hi, _) = terminal_bound(&iv.hi, true, true);
                    Some(format!("in [{lo}, {hi}] (outward; --json for exact)"))
                } else {
                    Some(format!("= {lo}"))
                }
            }
            Some(iv) => {
                let force = iv.lo.len() + iv.hi.len() > MAX_SCORE_WIDTH;
                let (lo, lo_outward) = terminal_bound(&iv.lo, false, force);
                let (hi, hi_outward) = terminal_bound(&iv.hi, true, force);
                let note = if lo_outward || hi_outward {
                    " (outward; --json for exact)"
                } else {
                    ""
                };
                Some(format!("in [{lo}, {hi}]{note}"))
            }
            None => get("chi2_min.lo")
                .filter(|&lo| lo != lower || core.split(',').count() < finding.observed.len())
                .map(|lo| {
                    let (bound, outward) = terminal_bound(lo, false, false);
                    let note = if outward {
                        " (outward; --json for exact)"
                    } else {
                        ""
                    };
                    format!(">= {bound}{note}")
                }),
        };
        let (lower, outward) = terminal_bound(lower, false, false);
        let note = if outward {
            " (outward; --json for exact)"
        } else {
            ""
        };
        format!(
            "CONFLICT({kind:?}): no shared assignment satisfies the declared budgets for core [{core}]. Core chi2 >= {lower}{note}"
        )
    } else {
        terminal_audit_status(finding).unwrap_or_else(|| finding_status(finding))
    };
    if separate {
        status.insert_str(0, "[evaluated separately] ");
        let mut parameters = witness_parameters(finding);
        if matches!(
            finding.disposition,
            Disposition::Evaluated {
                outcome: Outcome::Compared { .. }
            }
        ) && let Some(parameter) = parameters.next()
            && parameter.len() <= 48
            && parameters.next().is_none()
        {
            status.push_str(&format!(" at {parameter}"));
        }
    }
    out.push_str(&line_with_status(finding, &status));
    if let Some(minimum) = full_minimum {
        if minimum.len() <= MAX_SCORE_WIDTH {
            out.push_str(&format!("    Full check   minimum chi2 {minimum}\n"));
        } else {
            out.push_str("    Full check   see --json for the minimum chi2 bounds\n");
        }
    }
    if multiple_blocks(finding).is_some()
        && ["chi2", "chi2.hi", "chi2_with_sys.hi", "core.chi2_min.lo"]
            .iter()
            .any(|key| finding.measures.contains_key(*key))
    {
        out.push_str("    Each block's limits must hold at the same point. Plumb does not pool them into a joint chi2 cutoff.\n");
    }
}

const TOP_GOALS: usize = 3;

fn goal_counts(goals: &[OpenGoal]) -> String {
    GoalKind::ALL
        .into_iter()
        .filter_map(|kind| {
            let n = goals.iter().filter(|g| g.kind == kind).count();
            (n > 0).then(|| format!("{}={n}", kind.as_str()))
        })
        .collect::<Vec<_>>()
        .join("  ")
}

fn goal_target(goal: &OpenGoal) -> String {
    let target = goal
        .role
        .as_deref()
        .or(goal.observation.as_deref())
        .unwrap_or_else(|| goal.target());
    match goal.block.as_deref() {
        Some(block) if target != block => format!("{block} / {target}"),
        Some(block) => block.to_owned(),
        None => target.to_owned(),
    }
}

fn write_goal_summary(out: &mut String, goals: &[OpenGoal]) {
    if goals.is_empty() {
        return;
    }
    out.push_str(&format!(
        "goals        open={}  {}\n",
        goals.len(),
        goal_counts(goals)
    ));
    let actionable: Vec<_> = goals.iter().filter(|g| g.actionable()).collect();
    for goal in actionable.iter().take(TOP_GOALS) {
        out.push_str(&format!(
            "  - {} {}: {}\n",
            goal.kind.as_str(),
            goal_target(goal),
            goal.next_step().unwrap_or_else(|| goal.summary.clone())
        ));
    }
    if actionable.len() > TOP_GOALS {
        out.push_str(&format!(
            "  ... {} more; run `plumb goals` for the full list\n",
            actionable.len() - TOP_GOALS
        ));
    }
}

fn goal_heading(kind: GoalKind) -> &'static str {
    match kind {
        GoalKind::MissingPrediction => "Missing Predictions",
        GoalKind::BrokenPremise => "Broken Premises",
        GoalKind::MissingData => "Missing Data",
        GoalKind::MissingResponse => "Missing Responses",
        GoalKind::UnprovedAssumption => "Unproved Assumptions",
    }
}

/// The goals grouped by kind, one aligned line per goal.
pub fn render_goals(goals: &[OpenGoal]) -> String {
    if goals.is_empty() {
        return "goals        open=0\n".to_owned();
    }
    let mut out = format!(
        "goals        open={}  {}\n",
        goals.len(),
        goal_counts(goals)
    );
    for kind in GoalKind::ALL {
        let group: Vec<_> = goals.iter().filter(|g| g.kind == kind).collect();
        if group.is_empty() {
            continue;
        }
        out.push_str(&format!("\n{} ({})\n", goal_heading(kind), group.len()));
        for goal in group {
            out.push_str(&format!("  - {}\n", goal_target(goal)));
            out.push_str(&format!("    {}\n", goal.summary));
            if !goal.missing_premises.is_empty() {
                out.push_str(&format!(
                    "    missing premises: {}\n",
                    goal.missing_premises.join(", ")
                ));
            }
            for path in &goal.resolution_paths {
                out.push_str(&format!("    next: {}\n", path.text()));
            }
        }
    }
    out
}

fn markdown_cell(text: &str) -> String {
    text.replace('|', "\\|").replace('\n', " ")
}

fn write_goal_table(out: &mut String, goals: &[OpenGoal]) {
    if goals.is_empty() {
        return;
    }
    out.push_str(&format!(
        "## Open Goals\n\n{} open: {}\n\n| Kind | Block / Target | Missing / Kind | Suggested Next Step |\n| --- | --- | --- | --- |\n",
        goals.len(),
        goal_counts(goals)
    ));
    for goal in goals {
        let missing = if goal.missing_premises.is_empty() {
            match (&goal.role, &goal.expected_unit, goal.assumption_kind) {
                (Some(role), Some(unit), _) => {
                    format!("`{role}`{}", plumb_domain::goals::unit_suffix(unit))
                }
                (_, _, Some(kind)) => format!("`{}`", kind.label()),
                _ => String::new(),
            }
        } else {
            format!("`{}`", goal.missing_premises.join("`, `"))
        };
        out.push_str(&format!(
            "| `{}` | `{}` | {} | {} |\n",
            goal.kind.as_str(),
            markdown_cell(&goal_target(goal)),
            markdown_cell(&missing),
            goal.next_step()
                .map_or_else(|| "—".to_owned(), |step| markdown_cell(&step)),
        ));
    }
    out.push('\n');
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

fn approx_decimal_preview(value: &Measure) -> Option<String> {
    match value {
        Measure::Interval(bound) => {
            let (big_lo, lo) = parse_big_rat_approx(&bound.lo)?;
            let (big_hi, hi) = parse_big_rat_approx(&bound.hi)?;
            (big_lo || big_hi).then(|| format!("~[{}, {}]", fmt_approx_f64(lo), fmt_approx_f64(hi)))
        }
        Measure::Text(s) => {
            let (big, val) = parse_big_rat_approx(s)?;
            big.then(|| format!("~{}", fmt_approx_f64(val)))
        }
    }
}

// Require an exact decimal with at most eight digits on either side of the point.
fn short_decimal(score: &str) -> Option<String> {
    const WIDTH: usize = 8;
    const SCALE: u128 = 10_u128.pow(WIDTH as u32);
    let (numerator, denominator) = score.split_once('/')?;
    let scaled = numerator.parse::<u128>().ok()?.checked_mul(SCALE)?;
    let denominator = denominator.parse::<u128>().ok()?;
    if scaled.checked_rem(denominator)? != 0 {
        return None;
    }
    let digits = scaled / denominator;
    let (whole, fraction) = (digits / SCALE, digits % SCALE);
    if whole >= SCALE || fraction == 0 {
        return None;
    }
    let decimal = format!("{whole}.{fraction:0WIDTH$}");
    Some(format!("{} ({score})", decimal.trim_end_matches('0')))
}

fn score_text(score: &str) -> std::borrow::Cow<'_, str> {
    short_decimal(score).map_or_else(|| score.into(), Into::into)
}

fn outward_decimal(score: &str, upper: bool) -> Option<String> {
    const SCALE: i64 = 100_000_000;
    let value: num_rational::BigRational = score.parse().ok()?;
    if value < num_rational::BigRational::from_integer(0.into()) {
        return None;
    }
    let scaled = value * num_rational::BigRational::from_integer(SCALE.into());
    let mut rounded = scaled.numer() / scaled.denom();
    if upper && !(scaled.numer() % scaled.denom()).is_zero() {
        rounded += 1;
    }
    let whole = &rounded / SCALE;
    let whole_digits = whole.to_string();
    if whole_digits.len() > 16 {
        let leading = whole_digits.as_bytes()[0] - b'0';
        return Some(format!(
            "{}e{}",
            leading + u8::from(upper),
            whole_digits.len() - 1
        ));
    }
    let fraction = (&rounded % SCALE).to_string();
    let decimal = format!("{whole}.{fraction:0>8}");
    Some(decimal.trim_end_matches('0').trim_end_matches('.').into())
}

fn terminal_bound(score: &str, upper: bool, force: bool) -> (String, bool) {
    if (force || score.len() > MAX_SCORE_WIDTH)
        && let Some(bound) = outward_decimal(score, upper)
    {
        (bound, true)
    } else {
        (score_text(score).into_owned(), false)
    }
}

fn terminal_audit_status(finding: &Finding) -> Option<String> {
    let Disposition::Evaluated { outcome } = &finding.disposition else {
        return None;
    };
    match outcome {
        Outcome::Compared { record } if matches!(record.metric.as_str(), "chi2" | "chi2.hi") => {
            let score = record.value.as_str()?;
            if score.len() <= MAX_SCORE_WIDTH {
                return None;
            }
            let value = if record.metric == "chi2.hi" {
                let bound = outward_decimal(score, true)?;
                format!("<= {bound}")
            } else {
                let lo = outward_decimal(score, false)?;
                let hi = outward_decimal(score, true)?;
                format!("in [{lo}, {hi}]")
            };
            Some(format!(
                "COMPARED({} {}; outward; --json for exact)",
                record.metric,
                quantity_text(&Measure::Text(value), &record.unit)
            ))
        }
        Outcome::Conflict { kind, witness, .. } => {
            let score = finding.measures.get("chi2")?.as_str()?;
            if score.len() <= MAX_SCORE_WIDTH {
                return None;
            }
            let rest = witness.strip_prefix(&format!("chi2 = {score} "))?;
            let lo = outward_decimal(score, false)?;
            let hi = outward_decimal(score, true)?;
            Some(format!(
                "CONFLICT({kind:?}): chi2 in [{lo}, {hi}] (outward; --json for exact) {rest}"
            ))
        }
        _ => None,
    }
}

#[doc(hidden)]
pub fn format_finding_line(f: &Finding) -> String {
    line_with_status(f, &finding_status(f))
}

fn finding_status(f: &Finding) -> String {
    // Only decorate a matching scalar. A witness can instead describe a bound or a conflict core.
    let chi2 = f.measures.get("chi2").and_then(Measure::as_str);
    match &f.disposition {
        Disposition::OutOfScope { reason } => format!("OUT_OF_SCOPE({reason:?})"),
        Disposition::Unassessed { reason } => {
            match f.measures.get("phenomenon").and_then(Measure::as_str) {
                Some(desc) if !desc.is_empty() => format!("UNASSESSED({reason:?}): {desc}"),
                _ => format!("UNASSESSED({reason:?})"),
            }
        }
        Disposition::Blocked { reason, detail, .. } => format!("BLOCKED({reason:?}): {detail}"),
        Disposition::Evaluated { outcome } => match outcome {
            Outcome::ConditionalResult { method, detail } => {
                format!("CONDITIONAL({method:?}): {detail}")
            }
            Outcome::Compared { record } => {
                let mut value = quantity_text(&record.value, &record.unit);
                if record.metric == "chi2"
                    && let Some(score) = chi2
                    && record.value.as_str() == Some(score)
                {
                    if let Some(decimal) = short_decimal(score) {
                        value = quantity_text(&Measure::Text(decimal), &record.unit);
                    }
                } else if let Some(preview) = approx_decimal_preview(&record.value) {
                    value.push_str(&format!(" ({preview})"));
                }
                format!("COMPARED({}={value})", record.metric)
            }
            Outcome::Conflict { kind, witness, .. } => {
                if let Some(score) = chi2
                    && let Some(decimal) = short_decimal(score)
                    && let Some(rest) = witness.strip_prefix(&format!("chi2 = {score} "))
                {
                    format!("CONFLICT({kind:?}): chi2 = {decimal} {rest}")
                } else {
                    format!("CONFLICT({kind:?}): {witness}")
                }
            }
            Outcome::NonIdentifiable {
                degeneracy_witness, ..
            } => format!("NON_IDENTIFIABLE: {degeneracy_witness}"),
            Outcome::SystematicsLimited {
                limited_by,
                enclosure,
                evidence,
                detail,
            } => {
                let value = enclosure
                    .as_ref()
                    .map_or_else(String::new, |iv| format!(" = {iv}"));
                format!(
                    "SYSTEMATICS_LIMITED({})  {}  {detail}{value}",
                    limited_by.join(","),
                    evidence.as_str()
                )
            }
            Outcome::Unresolved { reason, detail } => format!("UNRESOLVED({reason:?}): {detail}"),
        },
    }
}

fn line_with_status(f: &Finding, status: &str) -> String {
    let ontology_count = f
        .assumptions
        .by_kind(AssumptionKind::PhysicalOntology)
        .len();
    let checker = f
        .checker_id
        .as_deref()
        .map_or_else(String::new, |id| format!("  by {id}"));
    format!(
        "  - {:<32} {}{checker}  [assumptions={}, ontology={}]\n",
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
fn quantity_text(value: &Measure, unit: &str) -> String {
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
        if let Some(checker) = &finding.checker_id {
            out.push_str(&format!("  by {checker}\n"));
        }
        if !finding.active_biases.is_empty() {
            out.push_str(&format!("  biases: {}\n", finding.active_biases.join(", ")));
        }
        if finding.assumptions.assumptions.is_empty() {
            out.push_str("  assumptions: (none)\n");
        } else {
            for a in finding.assumptions.assumptions.values() {
                let src = a.introduced_by.as_deref().unwrap_or("declared");
                out.push_str(&format!("  [{}] {}  ({src})", a.kind.label(), a.id));
                if !a.statement.is_empty() {
                    out.push_str(&format!(" — {}", a.statement));
                }
                out.push('\n');
                if let Some(d) = &a.discharged_by {
                    out.push_str(&format!("    discharged by {}", discharge_text(d)));
                }
            }
        }
    }
    out
}

/// `<claim> (<checker>) [via <theorem>] [(axioms: [...])]`, the axioms only for a Lean proof.
fn discharge_text(d: &DischargedBy) -> String {
    let mut out = format!("{} ({})", d.claim, d.checker);
    if let Some(theorem) = &d.theorem {
        out.push_str(&format!(" via {theorem}"));
    }
    if d.checker == "lean" {
        out.push_str(&format!(" (axioms: [{}])", d.axioms.join(", ")));
    }
    out.push('\n');
    out
}

pub fn render_axioms(report: &AxiomReport) -> String {
    let c = &report.counts;
    let mut out = format!(
        "assumptions  discharged={}  postulates={}  empirical_floor={}  open_premises={}  tested_domain={}\n",
        c.discharged, c.postulates, c.empirical_floor, c.open_premises, c.tested_domain
    );
    // Postulates and the tested domain each hold a single kind, so their rows omit the tag.
    for (title, bucket, tagged) in [
        ("Discharged", &report.discharged, true),
        ("Postulates", &report.postulates, false),
        ("Empirical Floor", &report.empirical_floor, true),
        ("Open Premises", &report.open_premises, true),
        ("Tested Domain", &report.tested_domain, false),
    ] {
        if bucket.is_empty() {
            continue;
        }
        out.push_str(&format!("\n{title} ({})\n", bucket.len()));
        for a in bucket {
            let src = a.introduced_by.as_deref().unwrap_or("declared");
            out.push_str("  ");
            if tagged {
                out.push_str(&format!("[{}] ", a.kind.label()));
            }
            out.push_str(&format!("{}  ({src})", a.id));
            if !a.statement.is_empty() {
                out.push_str(&format!(" — {}", a.statement));
            }
            out.push('\n');
            if let Some(d) = &a.discharged_by {
                out.push_str(&format!("    by {}", discharge_text(d)));
            }
        }
    }
    out
}

fn backend_quantities(out: &mut String, point: &BackendPoint) {
    fn single(out: &mut String, name: &str, q: &BackendQuantity) {
        out.push_str(&format!(
            "- `{name}` ({}): {} {} with declared discrepancy {} and print rounding {} {}.\n",
            q.quantity, q.value, q.unit, q.declared_error, q.print_error, q.unit
        ));
    }

    fn indexed(name: &str) -> Option<(&str, u32)> {
        let (prefix, digits) = name.strip_suffix(']')?.rsplit_once('[')?;
        let index = digits.parse::<u32>().ok()?;
        (digits == index.to_string()).then_some((prefix, index))
    }

    let mut groups = std::collections::BTreeMap::new();
    for (name, q) in &point.quantities {
        if let Some((binding, i)) = indexed(name)
            && let Some((source, j)) = indexed(&q.quantity)
            && i == j
            && let Ok(rounding) = q.print_error.parse::<num_rational::BigRational>()
        {
            groups
                .entry((binding, source, &q.unit, &q.declared_error))
                .or_insert_with(Vec::new)
                .push((i, name, q, rounding));
        } else {
            single(out, name, q);
        }
    }
    let mut grouped = false;
    for ((binding, source, unit, error), mut rows) in groups {
        rows.sort_unstable_by_key(|row| row.0);
        for run in rows.chunk_by(|a, b| a.0.checked_add(1) == Some(b.0)) {
            if let [(_, name, q, _)] = run {
                single(out, name, q);
                continue;
            }
            let first = run[0].0;
            let last = run[run.len() - 1].0;
            let rounding = run.iter().map(|row| &row.3).max().unwrap();
            out.push_str(&format!(
                "- `{binding}[{first}…{last}]` (`{source}`, {} multipoles) with declared discrepancy {error} and maximum print rounding {rounding} {unit}.\n",
                run.len()
            ));
            grouped = true;
        }
    }
    if grouped {
        out.push_str(
            "\n`receipt.json` records each multipole's value and both error allowances.\n",
        );
    }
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
        backend_quantities(&mut out, point);
        out.push('\n');
    }
    if let Some(summary) = &receipt.body.audit_summary {
        if let Some(case) = &summary.experiment {
            out.push_str(&format!(
                "## Experiment `{}`\n\nTheory `{}`.\n",
                case.name, case.theory
            ));
            if let Some(fit) = &case.published_fit {
                out.push_str(&format!("Published fit `{fit}`.\n"));
            }
            if !case.free_parameters.is_empty() {
                out.push_str(&format!(
                    "Unfixed coordinates `{}`.\n",
                    case.free_parameters
                        .iter()
                        .cloned()
                        .collect::<Vec<_>>()
                        .join("`, `")
                ));
            }
            if let Some(sha) = &case.witness_sha256 {
                out.push_str(&format!("Witness SHA-256 `{sha}`.\n"));
            }
            out.push('\n');
        }
        out.push_str(&format!(
            "## Audit Summary\n\n- Status: `{}`\n- Next Action: `{}`\n",
            summary.status.as_str(),
            summary.next_action.as_str(),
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
        write_assessment(&mut out, &receipt.body, summary, true);
        write_admission(&mut out, summary, true);
        if let Some(line) = &joint_excluded_line {
            out.push_str(line);
        }
        out.push('\n');
    }
    write_goal_table(&mut out, &receipt.body.open_goals);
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
    let axioms = &receipt.body.axiom_summary;
    let c = &axioms.counts;
    out.push_str("\n## Assumptions\n\n| Group | Count |\n| --- | ---: |\n");
    for (group, count) in [
        ("discharged", c.discharged),
        ("postulates", c.postulates),
        ("empirical_floor", c.empirical_floor),
        ("open_premises", c.open_premises),
        ("tested_domain", c.tested_domain),
    ] {
        out.push_str(&format!("| `{group}` | {count} |\n"));
    }
    if !axioms.open_premise_ids.is_empty() {
        out.push_str(&format!(
            "\nOpen premises: `{}`\n",
            axioms.open_premise_ids.join("`, `")
        ));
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
        if let (Some(alpha), Some(dof), Some(interval)) =
            (get("chi2.alpha"), get("chi2.dof"), get("chi2.cutoff"))
        {
            let display = approx_decimal_preview(interval).unwrap_or_else(|| interval.to_string());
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
            let defect = factor
                .gaussianity_defect_bound
                .as_ref()
                .map_or_else(|| "uncertified".into(), ToString::to_string);
            out.push_str(&format!("  - Gaussianity defect in χ² is {defect}\n"));
            if factor.validity_domain.is_empty() && factor.gaussianity_defect_bound.is_some() {
                out.push_str("  - All coordinates are unrestricted\n");
            }
            for (axis, bound) in &factor.validity_domain {
                out.push_str(&format!(
                    "  - Validity of `{axis}` is {} {}\n",
                    bound.interval, bound.unit,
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
