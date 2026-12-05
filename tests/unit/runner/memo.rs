mod tests {
    #[test]
    fn cached_backend_output_is_bound_to_the_request_and_resists_corruption() {
        let tmp = tempfile::tempdir().unwrap();
        let cache = plumb::runner::memo::DiskMemo {
            dir: tmp.path().to_owned(),
            key: [17; 32],
            packs: tmp.path().to_owned(),
        };
        let (a, b) = ("a".repeat(64), "b".repeat(64));
        cache.save_backend(
            &a,
            &plumb::runner::memo::BackendOutput {
                stdout: "solver output".to_owned(),
                camb: None,
            },
        );
        assert_eq!(cache.backend_output(&a).unwrap().stdout, "solver output");
        let file = tmp.path().join(format!("backend-{a}"));
        std::fs::copy(&file, tmp.path().join(format!("backend-{b}"))).unwrap();
        assert!(cache.backend_output(&b).is_none());
        let mut bytes = std::fs::read(&file).unwrap();
        *bytes.last_mut().unwrap() ^= 1;
        std::fs::write(&file, bytes).unwrap();
        assert!(cache.backend_output(&a).is_none());
    }

    #[test]
    fn rfc4231_case_one() {
        let mut key = [0; 32];
        key[..20].fill(0x0b);
        let hex: String = plumb::runner::memo::mac(&key, "", b"Hi There")
            .iter()
            .map(|v| format!("{v:02x}"))
            .collect();
        assert_eq!(
            hex,
            "b0344c61d8db38535ca8afceaf0bf12b881dc200c9833da726e9376c2e32cff7"
        );
    }
}
