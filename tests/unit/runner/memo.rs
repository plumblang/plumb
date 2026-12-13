mod tests {
    use plumb::check::{MemoryStore, check};
    use plumb::runner::memo::{AuditCacheInput, BUILD_ID, BackendOutput, DiskMemo, mac};
    use std::collections::BTreeSet;
    use std::fs;
    use std::path::{Path, PathBuf};

    fn test_memo(root: &Path) -> DiskMemo {
        let dir = root.join("certificates");
        let packs = root.join("scope-packs");
        let audits = root.join("audits");
        let modules = root.join("modules");
        for bucket in [&dir, &packs, &audits, &modules] {
            fs::create_dir_all(bucket).unwrap();
        }
        DiskMemo {
            dir,
            key: [17; 32],
            packs,
            audits,
            modules,
        }
    }

    fn cache_entry(dir: &Path) -> PathBuf {
        let mut entries = fs::read_dir(dir).unwrap();
        let entry = entries.next().unwrap().unwrap().path();
        assert!(entries.next().is_none());
        entry
    }

    fn sample_input() -> AuditCacheInput<'static> {
        AuditCacheInput {
            std_lock_sha256: "1111111111111111111111111111111111111111111111111111111111111111",
            inputs_sha256: "2222222222222222222222222222222222222222222222222222222222222222",
            workspace_lock_sha256: Some(
                "3333333333333333333333333333333333333333333333333333333333333333",
            ),
            theory: "demo_theory",
            scope: "std.demo.scope",
            witness_sha256: None,
            fix_sha256: None,
            locked: true,
            backend_tag: "native",
        }
    }

    #[test]
    fn build_id_has_version_and_sha256_hex() {
        let (ver, digest) = BUILD_ID.split_once(':').expect("version:sha256 format");
        assert_eq!(ver, env!("CARGO_PKG_VERSION"));
        assert!(
            digest.len() == 64
                && digest
                    .bytes()
                    .all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f')),
            "unexpected build id digest: {digest}"
        );
    }

    #[test]
    fn cached_backend_output_is_bound_to_the_request_and_resists_corruption() {
        let tmp = tempfile::tempdir().unwrap();
        let cache = test_memo(tmp.path());
        let (a, b) = ("a".repeat(64), "b".repeat(64));
        cache.save_backend(
            &a,
            &BackendOutput {
                stdout: "solver output".to_owned(),
                camb: None,
            },
        );
        assert_eq!(cache.backend_output(&a).unwrap().stdout, "solver output");
        let file = cache.dir.join(format!("backend-{a}"));
        fs::copy(&file, cache.dir.join(format!("backend-{b}"))).unwrap();
        assert!(cache.backend_output(&b).is_none());
        let mut bytes = fs::read(&file).unwrap();
        *bytes.last_mut().unwrap() ^= 1;
        fs::write(&file, bytes).unwrap();
        assert!(cache.backend_output(&a).is_none());
    }

    #[test]
    fn scope_pack_and_audit_cache_authenticate_and_reject_tampering() {
        let tmp = tempfile::tempdir().unwrap();
        let cache = test_memo(tmp.path());
        let input = sample_input();
        let ir = "4".repeat(64);
        let cert_key = "5".repeat(64);
        let keys = BTreeSet::from([cert_key.clone()]);

        cache
            .save_scope_pack(&input, &ir, false, &keys)
            .expect("save scope pack");
        let pack = cache.scope_pack(&input).expect("read scope pack");
        assert_eq!(pack.ir_sha256, ir);
        assert!(!pack.has_lean_claims);
        assert_eq!(pack.certificate_keys, keys);

        let mut other = input;
        other.locked = false;
        assert!(cache.scope_pack(&other).is_none());

        let pack_file = cache_entry(&cache.packs);
        let mut tampered = fs::read(&pack_file).unwrap();
        *tampered.last_mut().unwrap() ^= 1;
        fs::write(&pack_file, tampered).unwrap();
        assert!(cache.scope_pack(&input).is_none());

        let mut report = check(&[], &MemoryStore::default());
        report.ir_sha256 = ir.clone();
        report.scope_id = Some("std.demo.scope".into());
        let limits =
            std::collections::BTreeMap::from([("std.demo.scope::x".into(), "chi2 <= 9".into())]);
        cache
            .save_audit_report(&input, &report, &limits)
            .expect("save audit report");
        let restored = cache.audit_report(&input, &ir).expect("read audit report");
        assert_eq!(restored, (report, limits));
        assert!(cache.audit_report(&input, &"6".repeat(64)).is_none());

        let audit_file = cache_entry(&cache.audits);
        let mut tampered = fs::read(&audit_file).unwrap();
        tampered[40] ^= 1;
        fs::write(&audit_file, tampered).unwrap();
        assert!(cache.audit_report(&input, &ir).is_none());
    }

    #[test]
    fn rfc4231_case_one() {
        let mut key = [0; 32];
        key[..20].fill(0x0b);
        let hex: String = mac(&key, "", b"Hi There")
            .iter()
            .map(|v| format!("{v:02x}"))
            .collect();
        assert_eq!(
            hex,
            "b0344c61d8db38535ca8afceaf0bf12b881dc200c9833da726e9376c2e32cff7"
        );
    }
}
