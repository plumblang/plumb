use crate::support::edit::{item_range, replace_in, set_cell};
use crate::support::fixtures::sha256_hex;
use crate::support::{Case, Checked};
use plumb::domain::{Disposition, EvidenceMethod, Outcome, RefusalReason};

const PLACEHOLDER: &str = "0000000000000000000000000000000000000000000000000000000000000000";
const OLEAN: &[u8] = b"Plumb.Particle.grav_u1 olean";

const SOURCE: &str = r#"assumption math.left_handed_weyl_basis : MathematicalPremise

table sm_generation (d3, d2, Y)
  | Q_L   => 3, 2,  1/6
  | u_R_c => 3, 1, -2/3
  | d_R_c => 3, 1,  1/3
  | L_L   => 1, 2, -1/2
  | e_R_c => 1, 1,  1

artifact grav_u1_certificate : LeanCertificate
  sha256 "0000000000000000000000000000000000000000000000000000000000000000"

claim grav_u1 : sum(f in sm_generation, f["d3"] * f["d2"] * f["Y"]) == 0
  assuming math.left_handed_weyl_basis
  := by lean grav_u1_certificate
"#;

/// `plumb.lean_certificate/v0`: an exported theorem bound to the digest of its goal, which covers the
/// claim and every definition and table cell it depends on, plus the compiled `.olean` by hash.
fn certificate(goal_sha256: &str, olean_sha256: &str) -> Vec<u8> {
    format!(
        "{{\n  \"schema_version\": \"plumb.lean_certificate/v0\",\n  \"theorem\": \"Plumb.Particle.grav_u1\",\n  \"goal_sha256\": \"{goal_sha256}\",\n  \"toolchain\": \"leanprover/lean4:v4.21.0\",\n  \"olean_sha256\": \"{olean_sha256}\"\n}}\n"
    )
    .into_bytes()
}

/// A certificate for `goal` whose `.olean` bytes are served by the store.
fn certified(case: Case, goal: &str) -> Case {
    case.with_blob(OLEAN.to_vec())
        .with_artifact("grav_u1_certificate", certificate(goal, &sha256_hex(OLEAN)))
}

fn is_digest(s: &str) -> bool {
    s.len() == 64
        && s.bytes()
            .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
}

/// Measures stay exact rationals: digests and other identifiers never travel as measures.
fn assert_rational_measures(checked: &Checked, name: &str) {
    let f = checked.finding(name);
    for key in f.measures.keys() {
        checked.measure(name, key);
    }
}

/// The goal digest plumb requires, read from the refusal of a certificate bound to the placeholder.
fn required_goal(case: &Case) -> String {
    let checked = certified(case.clone(), PLACEHOLDER).check();
    let f = checked.assert_class("grav_u1", "blocked");
    assert_rational_measures(&checked, "grav_u1");
    let detail = match &f.disposition {
        Disposition::Blocked { detail, .. } => detail.as_str(),
        _ => "",
    };
    let named: Vec<&str> = detail
        .split(|c: char| !c.is_ascii_hexdigit())
        .filter(|w| is_digest(w) && *w != PLACEHOLDER)
        .collect();
    match named.as_slice() {
        [goal] => goal.to_string(),
        _ => panic!(
            "SPEC-RED: a goal mismatch must name exactly the required 64-hex goal digest, got `{detail}`"
        ),
    }
}

fn assert_never_rechecked(checked: &Checked) {
    assert!(
        !checked.json().contains("rechecked"),
        "SPEC-RED: plumb must not claim to re-run Lean"
    );
}

#[test]
#[ignore = "spec: Phase 4 — lean: a certificate for another goal is refused, never rechecked"]
fn certificate_for_another_goal_is_refused() {
    let checked = certified(Case::inline("lean.plumb", SOURCE), PLACEHOLDER).check();
    checked.assert_class("grav_u1", "blocked");
    assert_rational_measures(&checked, "grav_u1");
    assert_never_rechecked(&checked);
}

#[test]
#[ignore = "spec: Phase 4 — lean: a certificate whose olean bytes are absent is a missing asset, never a machine-checked result"]
fn certificate_without_olean_bytes_is_a_missing_asset() {
    let case = Case::inline("lean.plumb", SOURCE);
    let goal = required_goal(&case);
    let forged = case.with_artifact(
        "grav_u1_certificate",
        certificate(&goal, &sha256_hex(b"an olean nobody can produce")),
    );
    let checked = forged.check();
    checked.assert_blocked("grav_u1", RefusalReason::MissingAsset);
    assert_never_rechecked(&checked);
}

#[test]
#[ignore = "spec: Phase 4 — lean: a matching certificate with its olean bytes is a machine-checked conditional result"]
fn matching_certificate_is_machine_checked() {
    let case = Case::inline("lean.plumb", SOURCE);
    let goal = required_goal(&case);
    let checked = certified(case, &goal).check();
    let f = checked.assert_class("grav_u1", "conditional_result");
    assert!(
        matches!(
            &f.disposition,
            Disposition::Evaluated {
                outcome: Outcome::ConditionalResult {
                    method: EvidenceMethod::MachineCheckedCertificate,
                    ..
                }
            }
        ),
        "SPEC-RED: a Lean certificate must yield a machine-checked result, got {:?}",
        f.disposition
    );
    checked.assert_assumptions("grav_u1", &["math.left_handed_weyl_basis"]);
    assert_rational_measures(&checked, "grav_u1");
    assert!(
        !f.measures.contains_key("goal_sha256"),
        "SPEC-RED: the goal digest is not a measure"
    );
    assert_never_rechecked(&checked);
}

#[test]
#[ignore = "spec: Phase 4 — lean: editing the claim after export breaks the binding"]
fn editing_the_claim_after_export_breaks_the_binding() {
    let case = Case::inline("lean.plumb", SOURCE);
    let goal = required_goal(&case);
    let tampered = case
        .clone()
        .edit(replace_in("grav_u1", "f[\"Y\"]) == 0", "f[\"Y\"]^3) == 0"));
    assert!(
        required_goal(&tampered) != goal,
        "SPEC-RED: the goal digest ignores the goal"
    );
    let checked = certified(tampered, &goal).check();
    checked.assert_class("grav_u1", "blocked");
    assert_never_rechecked(&checked);
}

#[test]
#[ignore = "spec: Phase 4 — lean: editing a table cell the claim depends on breaks the binding"]
fn editing_a_dependency_after_export_breaks_the_binding() {
    let case = Case::inline("lean.plumb", SOURCE);
    let goal = required_goal(&case);
    let tampered = case
        .clone()
        .edit(set_cell("sm_generation", "e_R_c", "Y", "-1"));
    let claim = |c: &Case| c.source()[item_range(c.source(), "grav_u1")].to_string();
    assert!(
        claim(&tampered) == claim(&case),
        "HARNESS: the dependency edit touched the claim itself"
    );
    assert!(
        required_goal(&tampered) != goal,
        "SPEC-RED: the goal digest ignores the table the claim depends on"
    );
    let checked = certified(tampered, &goal).check();
    checked.assert_class("grav_u1", "blocked");
    assert_rational_measures(&checked, "grav_u1");
    assert_never_rechecked(&checked);
}
