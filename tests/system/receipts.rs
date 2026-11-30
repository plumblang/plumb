use crate::support::fixtures::repo_root;
use plumb::runner::{load_receipt, run_check};
use tempfile::tempdir;

#[test]
fn receipt_is_written_atomically_and_refuses_overwrite() {
    let root = repo_root();
    let dir = tempdir().unwrap();
    let attempt = dir.path().join("attempt-1");
    let target = root.join("examples/cosmology/desi_bao.plumb");

    let run = run_check(&target, Some(&attempt)).unwrap();
    assert!(attempt.join("receipt.json").exists());
    assert!(attempt.join("report.md").exists());

    // Free-ruler scaling must not secretly carry cold dark matter; the conditioned BAO check does.
    assert!(
        !run.receipt.body.findings["free_ruler_scaling"]
            .assumptions
            .contains("ontology.cold_dark_matter")
    );
    assert!(
        run.receipt.body.findings["desi_with_cdm"]
            .assumptions
            .contains("ontology.cold_dark_matter")
    );

    let reloaded = load_receipt(&attempt.join("receipt.json")).unwrap();
    assert_eq!(reloaded.schema_version, "plumb.receipt/v1");
    assert_eq!(reloaded.body.schema_version, "plumb.audit_body/v1");
    assert_eq!(
        reloaded.envelope.body_sha256,
        run.receipt.envelope.body_sha256
    );

    let err =
        run_check(&target, Some(&attempt)).expect_err("reusing an attempt directory must fail");
    assert_eq!(err.exit_code(), 2);
}

#[test]
fn receipt_body_is_deterministic_across_attempts() {
    let root = repo_root();
    let target = root.join("examples/cosmology/desi_bao.plumb");
    let a = run_check(&target, None).unwrap().receipt;
    let b = run_check(&target, None).unwrap().receipt;
    assert_eq!(
        serde_json::to_string(&a.body).unwrap(),
        serde_json::to_string(&b.body).unwrap()
    );
    assert_eq!(a.envelope.body_sha256, b.envelope.body_sha256);
}
