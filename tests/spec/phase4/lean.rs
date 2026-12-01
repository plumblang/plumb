use crate::support::Case;
use plumb::domain::RefusalReason;

#[test]
fn pure_checker_requires_verified_evidence() {
    let source = r#"claim proof : 1 == 1
  expect blocked backend_unavailable
  := by lean "proof.lean"
claim exact : 1 == 1
  := by exact_rational
"#;
    let checked = Case::inline("lean.plumb", source)
        .with_blob(b"plain text pretending to be an olean".to_vec())
        .check();
    checked.assert_blocked("proof", RefusalReason::BackendUnavailable);
    checked.assert_class("exact", "conditional_result");
}
