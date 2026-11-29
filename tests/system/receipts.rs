use crate::support::fixtures::repo_root;
use plumb::runner::run_audit;
use tempfile::tempdir;

#[test]
fn receipt_is_written_atomically_and_refuses_overwrite() {
    let root = repo_root();
    let dir = tempdir().unwrap();
    let attempt = dir.path().join("attempt-1");
    let spec = root.join("tests/fixtures/desi-scaling-pass.run.json");

    let receipt = run_audit(&root.join("catalogue"), &spec, Some(&attempt)).unwrap();
    assert!(attempt.join("receipt.json").exists());
    assert!(attempt.join("report.md").exists());

    // Free-ruler scaling must not secretly carry cold dark matter; the conditioned BAO check does.
    assert!(
        !receipt.body.findings["desi.free_ruler_scaling"]
            .assumptions
            .contains("cold_dark_matter")
    );
    assert!(
        receipt.body.findings["desi.dr2_compressed_comparison"]
            .assumptions
            .contains("cold_dark_matter")
    );

    let err = run_audit(&root.join("catalogue"), &spec, Some(&attempt))
        .expect_err("reusing an attempt directory must fail");
    assert_eq!(err.exit_code(), 2);
}

#[test]
fn receipt_body_is_deterministic_across_attempts() {
    let root = repo_root();
    let spec = root.join("tests/fixtures/desi-scaling-pass.run.json");
    let a = run_audit(&root.join("catalogue"), &spec, None).unwrap();
    let b = run_audit(&root.join("catalogue"), &spec, None).unwrap();
    assert_eq!(
        serde_json::to_string(&a.body).unwrap(),
        serde_json::to_string(&b.body).unwrap()
    );
    assert_eq!(a.envelope.body_sha256, b.envelope.body_sha256);
}
