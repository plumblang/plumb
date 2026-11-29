use crate::support::Case;
use crate::support::edit::replace_in;
use crate::support::fixtures::sha256_hex;
use plumb::domain::{Disposition, EvidenceMethod, Outcome};

const PLACEHOLDER: &str = "0000000000000000000000000000000000000000000000000000000000000000";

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

/// `plumb.lean_certificate/v0`: an exported theorem bound to the digest of the goal it proves.
fn certificate(goal_sha256: &str) -> Vec<u8> {
    let olean = sha256_hex(b"Plumb.Particle.grav_u1 olean");
    format!(
        "{{\n  \"schema_version\": \"plumb.lean_certificate/v0\",\n  \"theorem\": \"Plumb.Particle.grav_u1\",\n  \"goal_sha256\": \"{goal_sha256}\",\n  \"toolchain\": \"leanprover/lean4:v4.21.0\",\n  \"olean_sha256\": \"{olean}\"\n}}\n"
    )
    .into_bytes()
}

fn goal_digest(case: &Case) -> String {
    let checked = case.check();
    let f = checked.finding("grav_u1");
    let goal = f.measures.get("goal_sha256").unwrap_or_else(|| {
        panic!("SPEC-RED: `by lean` findings must report the goal digest they bind")
    });
    assert!(
        goal.len() == 64 && goal.bytes().all(|b| b.is_ascii_hexdigit()),
        "SPEC-RED: goal digest `{goal}` is not 64 hex digits"
    );
    goal.clone()
}

#[test]
#[ignore = "spec: Phase 4 — lean: a certificate for another goal is refused, never rechecked"]
fn certificate_for_another_goal_is_refused() {
    let case = Case::inline("lean.plumb", SOURCE)
        .with_artifact("grav_u1_certificate", certificate(PLACEHOLDER));
    let checked = case.check();
    checked.assert_class("grav_u1", "blocked");
    assert!(
        !checked.json().contains("rechecked"),
        "SPEC-RED: plumb must not claim to re-run Lean"
    );
}

#[test]
#[ignore = "spec: Phase 4 — lean: a matching certificate is a machine-checked conditional result"]
fn matching_certificate_is_machine_checked() {
    let probe = Case::inline("lean.plumb", SOURCE)
        .with_artifact("grav_u1_certificate", certificate(PLACEHOLDER));
    let goal = goal_digest(&probe);
    let bound =
        Case::inline("lean.plumb", SOURCE).with_artifact("grav_u1_certificate", certificate(&goal));
    let checked = bound.check();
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
}

#[test]
#[ignore = "spec: Phase 4 — lean: editing the claim after export breaks the binding"]
fn editing_the_claim_after_export_breaks_the_binding() {
    let probe = Case::inline("lean.plumb", SOURCE)
        .with_artifact("grav_u1_certificate", certificate(PLACEHOLDER));
    let goal = goal_digest(&probe);
    let tampered = Case::inline("lean.plumb", SOURCE)
        .with_artifact("grav_u1_certificate", certificate(&goal))
        .edit(replace_in("grav_u1", "f[\"Y\"]) == 0", "f[\"Y\"]^3) == 0"));
    assert!(
        goal_digest(&tampered) != goal,
        "SPEC-RED: the goal digest ignores the goal"
    );
    let checked = tampered.check();
    checked.assert_class("grav_u1", "blocked");
    assert!(
        !checked.json().contains("rechecked"),
        "SPEC-RED: plumb must not claim to re-run Lean"
    );
}
