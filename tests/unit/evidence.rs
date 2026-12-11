mod tests {
    use plumb::domain::AuditBody;
    use plumb::domain::CoverageMatrix;
    use plumb::domain::ExecutionState;
    use plumb::domain::Receipt;
    use plumb::evidence::*;
    use std::collections::BTreeMap;
    use tempfile::tempdir;

    fn sample_receipt() -> Receipt {
        let body = AuditBody {
            artifact_provenance: Default::default(),
            backend_point: None,
            axiom_summary: Default::default(),
            audit_summary: None,
            open_goals: Vec::new(),
            schema_version: "plumb.audit_body/v1".to_string(),
            ir_sha256: "0".repeat(64),
            scope_id: None,
            scope_notes: BTreeMap::new(),
            coverage: CoverageMatrix::default(),
            findings: BTreeMap::new(),
            expectations: BTreeMap::new(),
            emitted: BTreeMap::new(),
        };
        build_receipt(
            ReceiptMetadata {
                workspace_lock_sha256: None,
                audit: None,
                predecessor_attempt_id: None,
                target: "demo.plumb".to_string(),
                std_lock_sha256: "1".repeat(64),
                inputs_sha256: "2".repeat(64),
                execution: ExecutionState::Completed,
            },
            body,
        )
        .unwrap()
    }

    #[test]
    fn write_receipt_atomic_creates_nested_attempt_and_refuses_existing() {
        let dir = tempdir().unwrap();
        let attempt = dir.path().join("nested/attempt-1");
        let receipt = sample_receipt();

        write_receipt_atomic(&attempt, &receipt, "# report\n").unwrap();
        assert!(attempt.join("receipt.json").is_file());
        assert!(attempt.join("report.md").is_file());

        let err = write_receipt_atomic(&attempt, &receipt, "# report\n").unwrap_err();
        assert!(matches!(err, EvidenceError::AttemptExists(_)), "{err:?}");
    }
}
