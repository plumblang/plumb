mod class;
mod doc;
mod lean;
mod memo;

mod tests {
    use plumb::check::ArtifactStore;
    use plumb::domain::{Disposition, RefusalReason};
    use plumb::evaluate::compare_receipts;
    use plumb::evidence::sha256_hex;
    use plumb::loader::LoaderError;
    use plumb::loader::LockedArtifact;
    use plumb::loader::load_and_verify_lockfile;
    use plumb::loader::load_program_with_lock_mode;
    use plumb::runner::*;
    use plumb::stdlib::EMBEDDED_STD;
    use plumb::stdlib::EMBEDDED_STD_ARTIFACTS;
    use plumb::stdlib::EMBEDDED_STD_LOCK;
    use std::fs;
    use std::path::Path;
    use std::path::PathBuf;
    use tempfile::tempdir;

    const DESI_TABLE: &str = "data/desi_dr2_bao.table.json";

    fn write_embedded_std(root: &Path) {
        let files = EMBEDDED_STD
            .iter()
            .map(|(_, path, text)| (path.strip_prefix("std/").unwrap(), *text))
            .chain(EMBEDDED_STD_ARTIFACTS.iter().copied());
        for (path, text) in files {
            let path = root.join(path);
            fs::create_dir_all(path.parent().unwrap()).unwrap();
            fs::write(path, text).unwrap();
        }
        fs::write(root.join("lock.json"), EMBEDDED_STD_LOCK).unwrap();
    }

    fn write_ladder_entry(root: &Path) -> PathBuf {
        let path = root.join("ladder.plumb");
        fs::write(
            &path,
            include_str!("../../../examples/cosmology/hubble_tension.plumb"),
        )
        .unwrap();
        path
    }

    #[test]
    fn standalone_check_loads_embedded_std_modules_and_artifacts() {
        let dir = tempdir().unwrap();
        let entry = write_ladder_entry(dir.path());
        let run = run_check_with_std(&entry, None, None).unwrap();
        assert!(run.report.diagnostics.is_empty());
        for (name, class) in [
            ("planck_vs_shoes_h0", "conflict"),
            ("desi_shoes_rd_honest", "compared"),
        ] {
            assert_eq!(run.report.findings[name].disposition.class_key(), class);
            assert_eq!(run.report.expectations.get(name), Some(&true));
        }
    }

    #[test]
    fn embedded_and_explicit_std_share_a_receipt_identity_until_relocked() {
        use plumb::domain::ComparisonVerdict;
        let dir = tempdir().unwrap();
        let disk = dir.path().join("std");
        write_embedded_std(&disk);
        let entry = dir.path().join("case.plumb");
        let source = "role test.a: Dimensionless\nmeasurement obs: test.a = 0 +- 1\ntheory model { predict test.a = 0 }\ncompare trial: obs ~ model\n  accept chi2 <= 4\n  by gaussian_ldlt\n";
        fs::write(&entry, source).unwrap();
        let check = |std| run_check_with_std(&entry, std, None).unwrap().receipt;
        let embedded = check(None);
        let explicit = check(Some(&disk));
        assert_eq!(
            embedded.envelope.std_lock_sha256,
            sha256_hex(&fs::read(disk.join("lock.json")).unwrap())
        );
        assert!(matches!(
            compare_receipts(&embedded, &explicit).as_slice(),
            [ComparisonVerdict::Comparable {
                same_body_digest: true,
                ..
            }]
        ));
        fs::write(
            &entry,
            source.replace("predict test.a = 0", "predict test.a = 1"),
        )
        .unwrap();
        assert!(
            matches!(compare_receipts(&embedded, &check(Some(&disk))).as_slice(), [ComparisonVerdict::Comparable { same_body_digest: false, left_value, right_value, .. }] if left_value != right_value)
        );
        let core = disk.join("core.plumb");
        fs::write(&core, format!("{}\n", fs::read_to_string(&core).unwrap())).unwrap();
        lock_dir(&disk).unwrap();
        assert!(matches!(
            compare_receipts(&embedded, &check(Some(&disk))).as_slice(),
            [ComparisonVerdict::Refused {
                reason: RefusalReason::IncompatibleConditioning,
                ..
            }]
        ));
    }

    fn assert_shared_lineage_refused(source: &str, origin: &str) {
        let dir = tempdir().unwrap();
        let entry = dir.path().join("joint.plumb");
        fs::write(&entry, source).unwrap();
        let run = run_check_with_std(&entry, None, None).unwrap();
        assert!(
            run.report.diagnostics.is_empty(),
            "{:?}",
            run.report.diagnostics
        );
        let finding = &run.report.findings["joint_marginals"];
        assert!(
            matches!(
                &finding.disposition,
                Disposition::Blocked {
                    reason: RefusalReason::UnknownDatasetDependence,
                    detail,
                    ..
                } if detail.contains(origin)
            ),
            "{finding:?}"
        );
    }

    #[test]
    fn planck_h0_and_rd_cannot_be_combined_as_independent_marginals() {
        assert_shared_lineage_refused(
            r#"
import std.cosmology.cmb.planck_2018
theory planck_pair {
  assume ontology.cold_dark_matter, regime.flat_lcdm_background, ontology.standard_neutrinos_neff3046, ontology.standard_bbn_recombination, ontology.planck_base_gravity
  predict cosmo.hubble_constant = 67.36 km/s/Mpc
  predict cosmo.drag_horizon = 147.09 Mpc
}

compare joint_marginals : planck_2018_h0, planck_2018_rd ~ planck_pair
  accept chi2 <= 9
  by consistency_graph
"#,
            "planck_2018_base_lcdm_posterior",
        );
    }

    #[test]
    fn planck_free_neff_and_fixed_neff_ruler_share_cmb_data_across_fits() {
        assert_shared_lineage_refused(
            r#"
import std.cosmology.cmb.planck_2018

theory standard_radiation {
  assume ontology.cold_dark_matter, ontology.standard_neutrinos_neff3046,
         ontology.standard_bbn_recombination, regime.flat_lcdm_background, regime.planck_free_neff,
         ontology.planck_base_gravity
  predict particle.delta_neff = 0
  predict cosmo.drag_horizon = 145 Mpc
}
compare joint_marginals : planck_2018_delta_neff, planck_2018_rd ~ standard_radiation
  accept chi2 <= 9
  by consistency_graph
"#,
            "planck_2018_cmb_likelihood",
        );
    }

    #[test]
    fn shoes_mb0_and_ab_cannot_be_combined_as_independent_marginals() {
        assert_shared_lineage_refused(
            r#"
import std.astronomy.supernovae.shoes_2022

theory shoes_marginal_model {
  M_B : mag
  a_B : Dimensionless
  assume calibration.shoes_2022_baseline, calibration.sn_standardization, regime.low_z_cosmography
  predict astro.sn_ia_fiducial_mB = M_B
  predict astro.hubble_intercept = a_B
}

compare joint_marginals : shoes_2022_mb0, shoes_hubble_flow_aB ~ shoes_marginal_model
  at M_B = -19.253 mag, a_B = 0.714158
  accept chi2 <= 9
  by consistency_graph
"#,
            "lmc_deb",
        );
    }

    #[test]
    fn workspace_artifact_pin_cannot_shadow_the_std_desi_table() {
        let workspace = tempdir().unwrap();
        let root = workspace.path();
        let entry = write_ladder_entry(root);
        let disk_std = Path::new(env!("CARGO_MANIFEST_DIR")).join("std");
        let baseline = run_check_with_std(&entry, Some(&disk_std), None).unwrap();
        assert_eq!(
            baseline.report.findings["desi_shoes_rd_honest"]
                .disposition
                .class_key(),
            "compared"
        );
        let bytes = b"{\"rows\":[]}";
        fs::create_dir(root.join("data")).unwrap();
        fs::write(root.join(DESI_TABLE), bytes).unwrap();
        let (lock_path, mut lock) = lock_dir(root).unwrap();
        let workspace_hash = sha256_hex(bytes);
        lock.artifacts.insert(
            DESI_TABLE.to_string(),
            LockedArtifact {
                path: DESI_TABLE.to_string(),
                sha256: workspace_hash.clone(),
                byte_length: bytes.len() as u64,
            },
        );
        fs::write(lock_path, serde_json::to_vec(&lock).unwrap()).unwrap();

        let loaded = load_program_with_lock_mode(&entry, None, Some(&disk_std), true).unwrap();
        assert_eq!(
            loaded.store.sha256_for_path(DESI_TABLE),
            Some(workspace_hash.as_str())
        );
        for std_root in [Some(disk_std.as_path()), None] {
            let run = locked_check(&entry, std_root).unwrap();
            assert_eq!(run.report, baseline.report);
        }
        validate_dir(root).unwrap();
    }

    #[test]
    fn validate_refuses_relocked_std_artifact_that_differs_from_embedded_bytes() {
        let dir = tempdir().unwrap();
        let root = dir.path().join("std");
        write_embedded_std(&root);
        verify_embedded_std_parity(&load_and_verify_lockfile(&root, "lock.json").unwrap()).unwrap();

        fs::write(root.join("lock.json"), format!("{EMBEDDED_STD_LOCK} ")).unwrap();
        assert!(
            matches!(validate_dir(&root), Err(RunnerError::Validation(s)) if s.contains("on-disk std lock differs"))
        );
        let path = root.join(DESI_TABLE);
        let mut bytes = fs::read(&path).unwrap();
        bytes.push(b' ');
        fs::write(&path, bytes).unwrap();
        lock_dir(&root).unwrap();
        check_lock_dir(&root).unwrap();
        assert!(matches!(
            validate_dir(&root),
            Err(RunnerError::Validation(detail))
                if detail.contains(DESI_TABLE) && detail.contains("differs from embedded")
        ));
    }

    #[test]
    fn workspace_cannot_supply_std_core() {
        let dir = tempdir().unwrap();
        let root = dir.path();
        let path = root.join("core.plumb");
        fs::write(&path, "convention c : m/s = 1 m/s\n").unwrap();
        let (lock_path, mut lock) = lock_dir(root).unwrap();
        fs::create_dir(root.join("std")).unwrap();
        let fake_core = root.join("std/core.plumb");
        fs::rename(path, &fake_core).unwrap();
        fs::remove_file(&lock_path).unwrap();
        assert!(matches!(
            run_check_with_std(&fake_core, None, None),
            Err(RunnerError::Loader(LoaderError::ReservedStdModule(_)))
        ));

        let mut pin = lock.modules.remove("core").unwrap();
        pin.path = "std/core.plumb".to_string();
        for name in ["std.core", "core"] {
            lock.modules.insert(name.to_string(), pin.clone());
            fs::write(&lock_path, serde_json::to_vec(&lock).unwrap()).unwrap();
            assert!(matches!(
                validate_dir(root),
                Err(RunnerError::Loader(LoaderError::ReservedStdModule(_)))
            ));
            lock.modules.remove(name);
        }
    }

    #[test]
    fn workspace_under_a_std_parent_keeps_its_own_artifact_namespace() {
        let dir = tempdir().unwrap();
        let root = dir.path().join("std/project");
        fs::create_dir_all(&root).unwrap();
        let entry = root.join("main.plumb");
        fs::write(&entry, "artifact a : Axes from \"axes.dat\" rows 0\n").unwrap();
        fs::write(
            root.join("axes.dat"),
            br#"{"schema_version":"plumb.axis_manifest/v1","id":"test","items":[]}"#,
        )
        .unwrap();

        lock_dir(&root).unwrap();
        validate_dir(&root).unwrap();
        let run = run_check_with_std(&entry, None, None).unwrap();
        assert!(
            run.report.diagnostics.is_empty(),
            "{:?}",
            run.report.diagnostics
        );
    }

    #[test]
    fn validate_rejects_duplicate_json_keys_even_when_artifact_hash_matches() {
        let dir = tempdir().unwrap();
        let root = dir.path();
        fs::write(
            root.join("main.plumb"),
            "artifact a : Axes from \"axes.json\"\n",
        )
        .unwrap();
        let path = root.join("axes.json");
        fs::write(
            &path,
            br#"{"schema_version":"plumb.axis_manifest/v1","id":"test","items":[]}"#,
        )
        .unwrap();
        let (lock_path, mut lock) = lock_dir(root).unwrap();
        let bytes = b"{\"items\":[{\"id\":1,\"id\":2}]}";
        fs::write(&path, bytes).unwrap();
        let pin = lock.artifacts.get_mut("axes.json").unwrap();
        pin.sha256 = sha256_hex(bytes);
        pin.byte_length = bytes.len() as u64;
        fs::write(lock_path, serde_json::to_vec(&lock).unwrap()).unwrap();
        let artifact_path = path.canonicalize().unwrap();
        assert!(matches!(
            validate_dir(root),
            Err(RunnerError::Loader(LoaderError::InvalidDataArtifact { path: artifact, detail }))
                if artifact == artifact_path && detail.contains("duplicate JSON key `id`")
        ));
    }

    fn locked_check(target: &Path, std_root: Option<&Path>) -> Result<CheckRun, RunnerError> {
        run_check_with_policy(
            target,
            std_root,
            None,
            RunOptions {
                parent: None,
                cache: true,
                boltzmann: None,
                fix: None,
            },
            RunPolicy {
                locked: true,
                force: false,
            },
        )
    }

    #[test]
    fn locked_check_refuses_stale_and_unpinned_workspace_modules() {
        let dir = tempdir().unwrap();
        let root = dir.path();
        let claim = |value: u8| format!("claim two : 1 + 1 == {value}\n  by exact_rational\n");
        let entry = root.join("main.plumb");
        let bystander = root.join("notes/bystander.plumb");
        fs::create_dir(root.join("notes")).unwrap();
        fs::write(&entry, claim(2)).unwrap();
        fs::write(&bystander, claim(2)).unwrap();
        lock_dir(root).unwrap();
        check_lock_dir(root).unwrap();
        let run = locked_check(&entry, None).unwrap();
        assert_eq!(
            run.report.findings["two"].disposition.class_key(),
            "conditional_result"
        );

        // Locked runs verify even modules the entry never imports.
        fs::write(&bystander, claim(3)).unwrap();
        let stale = |result: Result<(), RunnerError>| {
            let error = result.unwrap_err();
            assert_eq!(error.exit_code(), 2, "{error}");
            assert!(
                matches!(
                    &error,
                    RunnerError::Loader(LoaderError::ModuleHashMismatch { path, .. })
                        if path.ends_with("notes/bystander.plumb")
                ),
                "{error}"
            );
        };
        stale(check_lock_dir(root).map(drop));
        stale(locked_check(&entry, None).map(drop));
        stale(locked_check(&bystander, None).map(drop));
        run_check_with_std(&entry, None, None).unwrap();
        run_check_with_std(&bystander, None, None).unwrap();

        fs::write(&bystander, claim(2)).unwrap();
        let scratch = root.join("scratch.plumb");
        fs::write(&scratch, claim(2)).unwrap();
        run_check_with_std(&scratch, None, None).unwrap();
        let error = locked_check(&scratch, None).unwrap_err();
        assert_eq!(error.exit_code(), 2);
        assert!(matches!(
            error,
            RunnerError::Loader(LoaderError::UnpinnedModule(path)) if path.ends_with("scratch.plumb")
        ));
        lock_dir(root).unwrap();
        locked_check(&scratch, None).unwrap();
    }

    #[test]
    fn si_scale_certified_quadrature_meets_the_latency_target() {
        // Comoving distance to z = 1 in metres, ~1e26: an absolute stopping width bisected every panel
        // to the depth cap here.
        let dir = tempdir().unwrap();
        let entry = dir.path().join("distance.plumb");
        fs::write(
            &entry,
            "theory flat_flrw {
  Omega_m : Dimensionless
  H0 : Hz
  def E(z : Dimensionless) = sqrt(Omega_m * (1 + z)^3 + 1 - Omega_m)
  def distance(z_s : Dimensionless) = integral(z in range(0, z_s), c / H0 / E(z))
}

claim metres : abs(flat_flrw.distance(1) - 1.0194754e26 m) <= 1e19 m
  at Omega_m = 0.3, H0 = 2.2685e-18 Hz
  by certified_quadrature
",
        )
        .unwrap();
        let started = std::time::Instant::now();
        let run = run_check_with_std(&entry, None, None).unwrap();
        let elapsed = started.elapsed();
        assert_eq!(
            run.report.findings["metres"].disposition.class_key(),
            "conditional_result"
        );
        // One second optimized. Unoptimized exact rational arithmetic is an order of magnitude slower, and
        // the old stopping rule was a further three orders slower than that.
        let budget = if cfg!(debug_assertions) { 60 } else { 1 };
        assert!(
            elapsed < std::time::Duration::from_secs(budget),
            "{elapsed:?}"
        );
    }

    #[test]
    fn checked_in_std_and_examples_lockfiles_pass_lock_check() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR"));
        check_lock_dir(&root.join("std")).expect("std/lock.json must be up to date");
        check_lock_dir(&root.join("examples")).expect("examples/plumb.lock must be up to date");
        check_lock_dir(&root.join("examples/cosmology/desi_bao.plumb"))
            .expect("locking by module file path must resolve ancestor plumb.lock");
    }

    #[test]
    fn lock_dir_and_check_lock_dir_handle_nested_file_targets_and_revisions() {
        let dir = tempdir().unwrap();
        let nested = dir.path().join("sub/deep");
        let data = dir.path().join("data");
        fs::create_dir_all(&nested).unwrap();
        fs::create_dir_all(&data).unwrap();
        let table = br#"{"schema_version":"plumb.table/v1","id":"vals","axis_manifest_sha256":"","columns":[],"rows":[]}"#;
        fs::write(data.join("vals.json"), table).unwrap();
        let mod_path = nested.join("demo.plumb");
        fs::write(&mod_path, "artifact v : Table from \"data/vals.json\"\n").unwrap();

        let (lock_path, lock1) = lock_dir(dir.path()).unwrap();
        assert_eq!(lock_path, dir.path().join("plumb.lock"));
        assert_eq!(lock1.modules["sub.deep.demo"].revision, 1);
        assert_eq!(lock1.modules["sub.deep.demo"].supersedes, None);

        // Checking by nested module path resolves the ancestor plumb.lock.
        check_lock_dir(&mod_path).unwrap();

        // Editing the module makes lock --check fail with exit code 2, and re-locking bumps revision.
        fs::write(
            &mod_path,
            "-- updated\nartifact v : Table from \"data/vals.json\"\n",
        )
        .unwrap();
        let err = check_lock_dir(&mod_path).expect_err("stale lockfile must fail");
        assert_eq!(err.exit_code(), 2);

        let (_, lock2) = lock_dir(&mod_path).unwrap();
        assert_eq!(lock2.modules["sub.deep.demo"].revision, 2);
        assert_eq!(lock2.modules["sub.deep.demo"].supersedes, Some(1));
        check_lock_dir(&mod_path).unwrap();

        // Tampering an artifact makes lock --check fail with exit code 2.
        fs::write(data.join("vals.json"), [table.as_slice(), b"\n"].concat()).unwrap();
        let art_err = check_lock_dir(dir.path()).expect_err("tampered artifact must fail");
        assert_eq!(art_err.exit_code(), 2);
    }

    #[test]
    fn parity_exports_exact_fixed_point_chi2_and_refuses_bad_inputs() {
        let dir = tempdir().unwrap();
        let referee = r#"assumptions StatisticalModel {
  stat.demo "Independent Gaussian noise."
}
assumptions CalibrationAndInstrument {
  cal.zp "Shared calibration zero-point."
}
assumptions PhysicalOntology {
  ontology.extra "Requires explicit grant."
}
roles demo {
  a : Dimensionless
  b : Dimensionless
  c : Dimensionless
}
nuisance zp : Dimensionless ~ gaussian(sigma = 1)
  assuming cal.zp, stat.demo
measurement obs_a : demo.a {
  value 10
  shared zp along 1
  noise gaussian(sigma = 1) assuming stat.demo
}
measurement obs_b : demo.b {
  value 12
  shared zp along 1
  noise gaussian(sigma = 1) assuming stat.demo
}
inference obs_c : demo.c {
  value 10
  noise gaussian(sigma = 1) assuming stat.demo
  conditioned on extra_model requires ontology.extra
}
def trial_mu = 20
scope demo_scope {
  check block_a: obs_a accept chi2 <= 4
  check block_b: obs_b accept chi2 <= 4
  check block_c: obs_c accept chi2 <= 4
}
"#;
        let candidate = r#"import referee
theory linear {
  mu : Dimensionless in [0, 30]
  nu : Dimensionless in [-1, 1]
  predict demo.a = mu
  predict demo.b = mu + nu
  predict demo.c = mu
}
"#;
        fs::write(dir.path().join("referee.plumb"), referee).unwrap();
        let cand_path = dir.path().join("candidate.plumb");
        fs::write(&cand_path, candidate).unwrap();
        lock_dir(dir.path()).unwrap();
        let points_path = dir.path().join("points.json");
        fs::write(
            &points_path,
            r#"[
  {"mu": "10", "nu": "0"},
  {"mu": "referee.trial_mu", "nu": "0"}
]"#,
        )
        .unwrap();

        let report = run_parity(&cand_path, None, "linear", "demo_scope", &points_path).unwrap();
        assert_eq!(report.schema_version, "plumb.parity/v1");
        assert_eq!(report.points.len(), 2);

        // Point 0 (mu = 10): obs_a residual 0 (var 2), obs_b residual 2 (var 2 -> chi2 = 2).
        // Joint cov = [[2, 1], [1, 2]], r = [0, 2], r^T C^-1 r = 8/3, logL = -4/3.
        let p0 = &report.points[0];
        let a0 = &p0.blocks["demo_scope::block_a"];
        assert_eq!(a0.disposition, "compared");
        assert_eq!(a0.chi2.as_deref(), Some("0"));
        assert_eq!(a0.log_likelihood.as_deref(), Some("0"));
        let b0 = &p0.blocks["demo_scope::block_b"];
        assert_eq!(b0.disposition, "compared");
        assert_eq!(b0.chi2.as_deref(), Some("2"));
        assert_eq!(b0.log_likelihood.as_deref(), Some("-1"));
        let c0 = &p0.blocks["demo_scope::block_c"];
        assert_eq!(c0.disposition, "blocked");
        let j0 = &p0.blocks["demo_scope::global_joint"];
        assert_eq!(j0.disposition, "compared");
        assert_eq!(j0.chi2.as_deref(), Some("8/3"));
        assert_eq!(j0.log_likelihood.as_deref(), Some("-4/3"));
        assert_eq!(
            j0.joint_blocks.as_deref(),
            Some("demo_scope::block_a,demo_scope::block_b")
        );

        // Point 1 (mu = 20): far off-optimum; must evaluate strictly at mu = 20 without searching.
        // obs_a residual -10 (var 2 -> chi2 = 50), obs_b residual -8 (var 2 -> chi2 = 32).
        // Joint cov = [[2, 1], [1, 2]], inv = [[2/3, -1/3], [-1/3, 2/3]], r = [-10, -8]
        // chi2 = (2*100 - 2*80 + 2*64)/3 = 168/3 = 56, logL = -28.
        let p1 = &report.points[1];
        let a1 = &p1.blocks["demo_scope::block_a"];
        assert_eq!(a1.disposition, "conflict");
        assert_eq!(a1.chi2.as_deref(), Some("50"));
        assert_eq!(a1.log_likelihood.as_deref(), Some("-25"));
        let b1 = &p1.blocks["demo_scope::block_b"];
        assert_eq!(b1.disposition, "conflict");
        assert_eq!(b1.chi2.as_deref(), Some("32"));
        assert_eq!(b1.log_likelihood.as_deref(), Some("-16"));
        let j1 = &p1.blocks["demo_scope::global_joint"];
        assert_eq!(j1.chi2.as_deref(), Some("56"));
        assert_eq!(j1.log_likelihood.as_deref(), Some("-28"));

        let single = dir.path().join("single.json");
        fs::write(&single, serde_json::to_vec(&p1.parameters).unwrap()).unwrap();
        let fresh = run_parity(&cand_path, None, "linear", "demo_scope", &single).unwrap();
        assert_eq!(p1.ir_sha256, fresh.points[0].ir_sha256);
        assert_eq!(p1.blocks, fresh.points[0].blocks);

        // A later point must report the same diagnostics (including repeated block errors)
        // as full elaboration of that point in isolation.
        for bad in [
            r#"{"mu":"20 m","nu":"0"}"#,
            r#"{"mu":"missing.value","nu":"0"}"#,
            r#"{"mu":"obs_a","nu":"0"}"#,
            r#"{"mu":"stat.demo","nu":"0"}"#,
            r#"{"mu":"linear","nu":"0"}"#,
            r#"{"mu":"zp","nu":"0"}"#,
            r#"{"mu":"1 +","nu":"0"}"#,
            r#"{"mu":"31","nu":"0"}"#,
            r#"{"mu":"20"}"#,
            r#"{"unexpected":"1"}"#,
        ] {
            let error = |body: &str| {
                fs::write(&single, body).unwrap();
                let err =
                    run_parity(&cand_path, None, "linear", "demo_scope", &single).unwrap_err();
                (err.exit_code(), err.to_string())
            };
            assert_eq!(
                error(&format!(r#"[{{"mu":"10","nu":"0"}},{bad}]"#)),
                error(bad)
            );
        }

        // Refusals: empty array, duplicate JSON key, unknown parameter, missing parameter(s),
        // out-of-box parameter, and unquoted numeric values (without leaking internal type names).
        for (name, body, expected_fragment) in [
            ("empty.json", "[]", "at least one parameter point"),
            (
                "dup.json",
                r#"{"mu": "10", "mu": "20", "nu": "0"}"#,
                "duplicate",
            ),
            (
                "unknown.json",
                r#"{"nope": "10"}"#,
                "unknown witness parameter",
            ),
            (
                "missing_one.json",
                r#"{"mu": "10"}"#,
                "missing parameter(s): nu",
            ),
            ("missing_all.json", "{}", "missing parameter(s): mu, nu"),
            (
                "out_of_box.json",
                r#"{"mu": "100", "nu": "0"}"#,
                "declared box",
            ),
            (
                "numeric.json",
                r#"{"mu": 10, "nu": "0"}"#,
                "expected a string",
            ),
            ("scalar_top.json", "42", "JSON object"),
        ] {
            let bad_path = dir.path().join(name);
            fs::write(&bad_path, body).unwrap();
            let err = run_parity(&cand_path, None, "linear", "demo_scope", &bad_path).unwrap_err();
            assert_eq!(err.exit_code(), 2, "{name}: {err}");
            let msg = err.to_string();
            assert!(
                msg.contains(expected_fragment),
                "{name}: expected `{expected_fragment}` in `{msg}`"
            );
            assert!(
                !msg.contains("ParityPointsInput"),
                "{name}: leaked Rust type name in `{msg}`"
            );
        }

        // Unit-bearing parsec-scaled parameter box (`km/s/Mpc`) enforces containment cleanly.
        let unit_referee = r#"assumptions StatisticalModel {
  stat.demo "Independent Gaussian noise."
}
roles cosmo {
  h0 : km/s/Mpc
}
measurement local_h0 : cosmo.h0 as km/s/Mpc {
  value 73 km/s/Mpc
  noise gaussian(sigma = 1 km/s/Mpc) assuming stat.demo
}
scope h0_scope {
  check h0_fit: local_h0 accept chi2 <= 4
}
"#;
        let unit_candidate = r#"import unit_referee
theory h0_model {
  H0 in [60, 80] km/s/Mpc
  predict cosmo.h0 = H0
}
"#;
        fs::write(dir.path().join("unit_referee.plumb"), unit_referee).unwrap();
        let unit_cand_path = dir.path().join("unit_candidate.plumb");
        fs::write(&unit_cand_path, unit_candidate).unwrap();
        lock_dir(dir.path()).unwrap();

        let inside_path = dir.path().join("h0_inside.json");
        fs::write(&inside_path, r#"{"H0": "72 km/s/Mpc"}"#).unwrap();
        let unit_report =
            run_parity(&unit_cand_path, None, "h0_model", "h0_scope", &inside_path).unwrap();
        assert_eq!(
            unit_report.points[0].blocks["h0_scope::h0_fit"]
                .chi2
                .as_deref(),
            Some("1")
        );

        let outside_path = dir.path().join("h0_outside.json");
        fs::write(&outside_path, r#"{"H0": "95 km/s/Mpc"}"#).unwrap();
        let outside_err =
            run_parity(&unit_cand_path, None, "h0_model", "h0_scope", &outside_path).unwrap_err();
        assert_eq!(outside_err.exit_code(), 2);
        assert!(outside_err.to_string().contains("declared box"));
    }
}

mod correlated_tests {
    use plumb::runner::*;
    use std::fs;

    #[test]
    fn planck_pair_accepts_a_declared_dimensioned_covariance() {
        let dir = tempfile::tempdir().unwrap();
        let entry = dir.path().join("pair.plumb");
        let source = r#"
import std.cosmology.cmb.planck_2018
theory planck_pair {
  assume ontology.cold_dark_matter, regime.flat_lcdm_background, ontology.standard_neutrinos_neff3046, ontology.standard_bbn_recombination, ontology.planck_base_gravity
  predict cosmo.hubble_constant = 67.36 km/s/Mpc
  predict cosmo.drag_horizon = 147.09 Mpc
}
assumption stat.joint_pair: StatisticalModel
correlated pair: planck_2018_h0, planck_2018_rd cov 0.0367 km/s assuming stat.joint_pair
compare joint_marginals: planck_2018_h0, planck_2018_rd ~ planck_pair
  accept chi2 <= 9 by consistency_graph
"#;
        fs::write(&entry, source).unwrap();
        let check = run_check_with_std(&entry, None, None).unwrap();
        let finding = &check.report.findings["joint_marginals"];
        assert!(
            matches!(
                finding.disposition,
                plumb::domain::Disposition::Evaluated {
                    outcome: plumb::domain::Outcome::Compared { .. }
                }
            ),
            "{finding:?}"
        );
        assert!(
            finding
                .assumptions
                .assumptions
                .contains_key("stat.joint_pair")
        );
        fs::write(&entry, source.replace("0.0367 km/s", "0.0367 s")).unwrap();
        assert!(
            run_check_with_std(&entry, None, None)
                .unwrap_err()
                .to_string()
                .contains("P0301")
        );
    }
}
