use super::assert_cli_refused;
use plumb::runner::lock_dir;
use std::{fs, path::Path, process::Command};
use tempfile::TempDir;

#[path = "../../crates/plumb-io/src/runner/class/version.rs"]
mod version;

#[test]
fn duplicate_empty_class_version_header_is_refused() {
    let log = "Running CLASS version v3.4.4\nRunning CLASS version\n";
    assert_eq!(
        version::header(log),
        Err("CLASS reported its version more than once")
    );
}

const LIBRARY: &str = r#"
assumption regime.template : RegimeApproximation
role probe.summary : Dimensionless
role probe.ruler : Mpc
role probe.angle : Dimensionless
inference compressed : probe.summary = 1 +- 0.001 {
  conditioned on template requires regime.template
}
measurement deeper : probe.ruler = TARGET +- 0.1 Mpc {
  supersedes compressed when not regime.template
}
measurement angle : probe.angle = ANGLE +- 0.000001 {}
scope frozen {
  backend SOLVER
  check ruler: compressed accept chi2 <= 4
  check acoustic: angle accept chi2 <= 4
}
"#;
const CANDIDATE: &str = r#"
theory proposal {
  param h in [HUBBLE,HUBBLE]
  param ruler : Mpc from SOLVER.drag_horizon(POINT, ERROR Mpc)
  param angle_value : Dimensionless from SOLVER.ANGLEFN(POINT, 0.0000001)
  predict probe.ruler = ruler
  predict probe.angle = angle_value
  predict probe.summary = 1
}
"#;

struct Example {
    solver: &'static str,
    point: &'static str,
    h: &'static str,
    angle_fn: &'static str,
    angle: &'static str,
    ruler: &'static str,
    exe_env: &'static str,
}
const PUBLIC: Example = Example {
    solver: "class",
    point: "h, 0.02269756303, 0.1199036898, 2.0308, 1.007901667",
    h: "0.6949951035",
    angle_fn: "theta_star",
    angle: "0.01041013",
    ruler: "146.058847",
    exe_env: "PLUMB_TEST_CLASS",
};
const EDE: Example = Example {
    solver: "class_ede",
    point: "h, 0.022606, 0.12736, 0.09, 3.54, 2.76",
    h: "0.7087",
    angle_fn: "theta_s",
    angle: "0.01041193",
    ruler: "142.498755",
    exe_env: "PLUMB_TEST_CLASS_EDE",
};

impl Example {
    fn write(&self, dir: &Path, target: &str, error: &str) {
        fs::write(
            dir.join("referee.plumb"),
            LIBRARY
                .replace("TARGET", target)
                .replace("ANGLE", self.angle)
                .replace("SOLVER", self.solver),
        )
        .unwrap();
        fs::write(
            dir.join("proposal.plumb"),
            CANDIDATE
                .replace("HUBBLE", self.h)
                .replace("SOLVER", self.solver)
                .replace("ANGLEFN", self.angle_fn)
                .replace("POINT", self.point)
                .replace("ERROR", error),
        )
        .unwrap();
        lock_dir(dir).unwrap();
    }
}
fn cli(dir: &Path, cache: &Path, scope: &str) -> Command {
    let mut c = Command::new(env!("CARGO_BIN_EXE_plumb"));
    c.current_dir(dir).env("PLUMB_CACHE_DIR", cache).args([
        "--json",
        "audit",
        "proposal.plumb",
        "--theory",
        "proposal",
        "--scope",
        scope,
    ]);
    c
}

#[test]
fn a_backend_binding_cannot_be_fitted_as_a_free_parameter() {
    let dir = TempDir::new().unwrap();
    PUBLIC.write(dir.path(), PUBLIC.ruler, "0.01");
    assert_cli_refused(
        cli(dir.path(), dir.path(), "frozen").output().unwrap(),
        "requires pinned backend evidence",
    );
}

#[test]
#[ignore = "requires reviewed CLASS and CLASS-EDE installations in PLUMB_TEST_CLASS and PLUMB_TEST_CLASS_EDE"]
fn pinned_class_and_ede_numeric_routing() {
    for e in [PUBLIC, EDE] {
        let exe = std::env::var(e.exe_env).expect(e.exe_env);
        let sha = plumb::evidence::sha256_file(Path::new(&exe)).unwrap().0;
        let dir = TempDir::new().unwrap();
        let cache = TempDir::new().unwrap();
        let cachedir = cache.path().join("private");
        let execute = |pin: &str| {
            cli(dir.path(), &cachedir, "frozen")
                .args(["--class", &exe, "--class-sha256", pin])
                .output()
                .unwrap()
        };
        for (target, err, outcome) in [
            (e.ruler, "0.01", "compared"),
            ("155", "0.01", "conflict"),
            ("155", "15", "unresolved"),
        ] {
            e.write(dir.path(), target, err);
            let out = execute(&sha);
            assert!(
                out.status.success(),
                "{}",
                String::from_utf8_lossy(&out.stderr)
            );
            let report: plumb::check::Report = serde_json::from_slice(&out.stdout).unwrap();
            assert!(report.audit_summary.is_none());
            assert!(!report.findings.contains_key("frozen::global_joint"));
            assert_eq!(
                report.findings["frozen::ruler"].disposition.class_key(),
                outcome,
                "{:?}",
                report.findings
            );
            assert!(
                report.findings["frozen::ruler"].measures["supersession"]
                    .as_str()
                    .unwrap()
                    .contains("compressed -> deeper")
            );
            assert_eq!(
                report.findings["frozen::acoustic"].disposition.class_key(),
                "compared"
            );
            assert_eq!(
                report.findings["frozen::ruler"].measures["backend.bindings"],
                "ruler"
            );
            let point = report.backend_point.unwrap();
            assert_eq!(point.trust.as_str(), "backend_evaluated");
            assert_eq!(point.tier, plumb::domain::verdict::BackendTier::T3);
            assert_eq!(point.executable_sha256, sha);
            assert_eq!(point.data_sha256.len(), 7);
            // The arm64 GCC 16.1 build of CLASS_EDE 5a131c91 prints the
            // adjacent last digit. Keep the fixture target and error unchanged.
            let printed_ruler = match (e.solver, sha.as_str()) {
                (
                    "class_ede",
                    "1871d39f871a25efac720a27e55ae49eb6ca21d169ffddadd87d98369180e71b",
                ) => "142.498754",
                _ => e.ruler,
            };
            for (name, value, rounding) in [
                ("ruler", printed_ruler, "0.0000005"),
                ("angle_value", e.angle, "0.000000005"),
            ] {
                let quantity = &point.quantities[name];
                for (actual, expected) in
                    [(&quantity.value, value), (&quantity.print_error, rounding)]
                {
                    assert_eq!(
                        plumb::evaluate::num::q_from_str(actual),
                        plumb::evaluate::num::q_from_str(expected),
                        "{name}: {actual} vs {expected} for {sha}",
                    );
                }
            }
            assert!(
                cachedir
                    .join("certificates")
                    .join(format!("backend-{}", point.request_sha256))
                    .exists()
            );
            assert_eq!(execute(&sha).stdout, out.stdout);
        }
        let referee = dir.path().join("referee.plumb");
        let original = fs::read_to_string(&referee).unwrap();
        fs::write(
            &referee,
            original.replace("  supersedes compressed when not regime.template\n", ""),
        )
        .unwrap();
        lock_dir(dir.path()).unwrap();
        let attempt = dir.path().join("refusal");
        let refusal = cli(dir.path(), &cachedir, "frozen")
            .args(["--class", &exe, "--class-sha256", &sha, "--out"])
            .arg(&attempt)
            .output()
            .unwrap();
        assert!(
            refusal.status.success(),
            "{}",
            String::from_utf8_lossy(&refusal.stderr)
        );
        let receipt = plumb::runner::load_receipt(&attempt.join("receipt.json")).unwrap();
        assert!(matches!(
            receipt.body.findings["frozen::ruler"].disposition,
            plumb::domain::Disposition::Blocked {
                reason: plumb::domain::RefusalReason::IncompatibleConditioning,
                ..
            }
        ));
        assert!(receipt.body.backend_point.is_some());
        assert!(receipt.body.audit_summary.is_none());
        fs::write(referee, original).unwrap();
        lock_dir(dir.path()).unwrap();
        assert_cli_refused(execute(&"0".repeat(64)), "SHA-256 mismatch");
        let file = dir.path().join("referee.plumb");
        fs::write(
            &file,
            fs::read_to_string(&file)
                .unwrap()
                .replace(&format!("backend {}", e.solver), ""),
        )
        .unwrap();
        lock_dir(dir.path()).unwrap();
        assert_cli_refused(execute(&sha), "must authorize");
        e.write(dir.path(), e.ruler, "0.01");
        let file = dir.path().join("proposal.plumb");
        fs::write(
            &file,
            fs::read_to_string(&file)
                .unwrap()
                .replace(&format!("[{},{}]", e.h, e.h), "[0.6,0.8]"),
        )
        .unwrap();
        lock_dir(dir.path()).unwrap();
        assert_cli_refused(execute(&sha), "singleton bounds");
    }
}

#[cfg(unix)]
mod mock_class {
    use super::{assert_cli_refused, cli};
    use plumb::domain::{Disposition, Receipt, RefusalReason};
    use plumb::evidence::{sha256_file, sha256_hex};
    use plumb::runner::load_receipt;
    use std::{fs, os::unix::fs::PermissionsExt, path::Path, process::Command};

    const SCOPE: &str = "std.cosmology.cmb.drag_ruler";
    const BLOCK: &str = "std.cosmology.cmb.drag_ruler::ruler";
    const COMPRESSION: &str = ", regime.early_cmb_compression";
    const PIVOT: &str = "0.672512, 0.02223208, 0.11984693, 2.0328, 1";
    const MOCK: &str = r#"#!/bin/sh
set -eu
[ "$1" = point.ini ]
/usr/bin/grep -Fxq 'reio_parametrization = reio_none' "$1"
printf '%s\n' 'Running CLASS version v3.4.4' 'Computing thermodynamics using HyRec 2020'
printf '%s\n' '    giving an angle 100*theta_* = ANGLE'
"#;

    fn install_mock(dir: &Path, script: &str) {
        let executable = dir.join("class");
        fs::write(&executable, script).unwrap();
        fs::set_permissions(&executable, fs::Permissions::from_mode(0o700)).unwrap();
        for table in [
            "external/bbn/sBBN_2025.dat",
            "external/HyRec2020/Alpha_inf.dat",
            "external/HyRec2020/R_inf.dat",
            "external/HyRec2020/fit_swift.dat",
            "external/HyRec2020/two_photon_tables.dat",
            "external/HyRec2020/two_photon_tables_hires.dat",
            "external/heating/Galli_et_al_2013.dat",
        ] {
            let path = dir.join(table);
            fs::create_dir_all(path.parent().unwrap()).unwrap();
            fs::write(path, table).unwrap();
        }
    }

    fn write_pivot(dir: &Path, compression: &str, angle: &str) {
        fs::write(
            dir.join("proposal.plumb"),
            format!(
                "import std.cosmology.cmb.early_lcdm
theory proposal {{
  assume ontology.cold_dark_matter, ontology.standard_neutrinos_neff3046, ontology.standard_bbn_recombination, ontology.planck_base_gravity{compression}
  param theta : Dimensionless from {angle}
  predict early.theta_star = theta
  predict cosmo.omega_b = 0.02223208
  predict early.omega_bc = 0.14207901
}}
"
            ),
        )
        .unwrap();
    }

    fn audit(dir: &Path, cache: &Path) -> Command {
        let mut command = cli(dir, cache, SCOPE);
        command.arg("--class").arg(dir.join("class"));
        command
    }

    fn private_cache() -> tempfile::TempDir {
        tempfile::Builder::new()
            .permissions(fs::Permissions::from_mode(0o700))
            .tempdir()
            .unwrap()
    }

    fn receipt(dir: &Path, cache: &Path) -> Receipt {
        let attempt = tempfile::tempdir_in(dir).unwrap();
        let evidence = attempt.path().join("evidence");
        let output = audit(dir, cache)
            .arg("--out")
            .arg(&evidence)
            .output()
            .unwrap();
        assert!(output.status.success(), "{output:?}");
        load_receipt(&evidence.join("receipt.json")).unwrap()
    }

    #[test]
    fn class_theta_star_routes_to_the_pr4_compression() {
        let dir = tempfile::tempdir().unwrap();
        let cache = private_cache();
        for (angle, error, expected) in [
            ("1.041002", "0.0000001", "compared"),
            ("1.044043", "0.0000001", "conflict"),
            ("1.041640", "0.000001", "unresolved"),
        ] {
            let script = MOCK.replace("ANGLE", angle);
            install_mock(dir.path(), &script);
            write_pivot(
                dir.path(),
                COMPRESSION,
                &format!("class.theta_star({PIVOT}, {error})"),
            );
            let result = receipt(dir.path(), cache.path());
            let finding = &result.body.findings[BLOCK];
            assert_eq!(finding.disposition.class_key(), expected, "{finding:?}");
            assert_eq!(finding.observed[0].name, "planck_pr4_camspec_compressed");
            assert_eq!(
                finding.measures["supersession"],
                "planck_2018_rd -> planck_pr4_camspec_compressed when not regime.flat_lcdm_background; when planck_pr4_camspec_compressed accept chi2 <= 7.815"
            );
            assert_eq!(finding.measures["backend.bindings"], "theta");

            let point = result.body.backend_point.as_ref().unwrap();
            assert_eq!(point.version, "v3.4.4");
            assert_eq!(point.executable_sha256, sha256_hex(script.as_bytes()));
            assert_eq!(point.data_sha256.len(), 7);
            assert_eq!(
                point.data_sha256["external/bbn/sBBN_2025.dat"],
                sha256_file(&dir.path().join("external/bbn/sBBN_2025.dat"))
                    .unwrap()
                    .0
            );
            assert!(
                point
                    .configuration
                    .lines()
                    .any(|line| line == "reio_parametrization = reio_none")
            );
            assert!(
                cache
                    .path()
                    .join("certificates")
                    .join(format!("backend-{}", point.request_sha256))
                    .is_file()
            );
            assert_eq!(receipt(dir.path(), cache.path()).body, result.body);
        }
    }

    #[test]
    fn class_drag_ruler_refuses_missing_conditioning_and_unauthorized_ede() {
        let dir = tempfile::tempdir().unwrap();
        let cache = private_cache();
        install_mock(dir.path(), &MOCK.replace("ANGLE", "1.041002"));
        write_pivot(
            dir.path(),
            "",
            &format!("class.theta_star({PIVOT}, 0.0000001)"),
        );
        assert!(matches!(
            &receipt(dir.path(), cache.path()).body.findings[BLOCK].disposition,
            Disposition::Blocked {
                reason: RefusalReason::IncompatibleConditioning,
                blocked_by: Some(premise),
                ..
            } if premise == "regime.early_cmb_compression"
        ));

        write_pivot(
            dir.path(),
            COMPRESSION,
            "class_ede.theta_s(0.672512, 0.02223208, 0.11984693, 0.09, 3.54, 2.76, 0.0000001)",
        );
        assert_cli_refused(
            audit(dir.path(), cache.path()).output().unwrap(),
            "must authorize `backend class_ede`",
        );
    }

    #[test]
    fn class_refuses_an_unused_reionization_setting() {
        let dir = tempfile::tempdir().unwrap();
        let cache = private_cache();
        let script = MOCK.replace("ANGLE", "1.041002")
            + "echo 'WARNING: input line not used: reio_parametrization = reio_none'\n";
        install_mock(dir.path(), &script);
        write_pivot(
            dir.path(),
            COMPRESSION,
            &format!("class.theta_star({PIVOT}, 0.0000001)"),
        );
        assert_cli_refused(
            audit(dir.path(), cache.path()).output().unwrap(),
            "CLASS did not consume the full configuration with HyRec 2020",
        );
    }

    #[test]
    fn class_refuses_non_standard_me_or_n_ur_under_standard_early_premises() {
        let dir = tempfile::tempdir().unwrap();
        let cache = private_cache();
        install_mock(dir.path(), &MOCK.replace("ANGLE", "1.041002"));

        // Non-standard me != 1 with theory-level standard recombination / compression premises.
        write_pivot(
            dir.path(),
            COMPRESSION,
            "class.theta_star(0.672512, 0.02223208, 0.11984693, 2.0328, 1.08, 0.0000001)",
        );
        assert_cli_refused(
            audit(dir.path(), cache.path()).output().unwrap(),
            "varying_me != 1 contradicts standard recombination or early-LCDM compression premises",
        );

        // Non-standard me != 1 with prediction-level premises instead of theory-level assume.
        fs::write(
            dir.path().join("proposal.plumb"),
            "import std.cosmology.cmb.early_lcdm
import std.cosmology.recombination
theory proposal {
  param theta : Dimensionless from class.theta_star(0.672512, 0.02223208, 0.11984693, 2.0328, 1.08, 0.0000001)
  predict early.theta_star = theta assuming ontology.standard_bbn_recombination, regime.early_cmb_compression
  predict cosmo.omega_b = 0.02223208
  predict early.omega_bc = 0.14207901
}
",
        )
        .unwrap();
        assert_cli_refused(
            audit(dir.path(), cache.path()).output().unwrap(),
            "varying_me != 1 contradicts standard recombination or early-LCDM compression premises",
        );

        // Non-standard N_ur = 2.6 under PR4 early-LCDM premises (even without neff3046).
        fs::write(
            dir.path().join("proposal.plumb"),
            "import std.cosmology.cmb.early_lcdm
import std.cosmology.recombination
theory proposal {
  assume ontology.standard_bbn_recombination, regime.early_cmb_compression
  param theta : Dimensionless from class.theta_star(0.672512, 0.02223208, 0.11984693, 2.6, 1, 0.0000001)
  predict early.theta_star = theta
  predict cosmo.omega_b = 0.02223208
  predict early.omega_bc = 0.14207901
}
",
        )
        .unwrap();
        assert_cli_refused(
            audit(dir.path(), cache.path()).output().unwrap(),
            "non-standard N_ur contradicts standard BBN/recombination or early-LCDM compression premises",
        );

        // N_eff = 3.044 (N_ur = 2.0308) contradicts ontology.standard_neutrinos_neff3046...
        write_pivot(
            dir.path(),
            COMPRESSION,
            "class.theta_star(0.672512, 0.02223208, 0.11984693, 2.0308, 1, 0.0000001)",
        );
        assert_cli_refused(
            audit(dir.path(), cache.path()).output().unwrap(),
            "N_ur != 2.0328 contradicts ontology.standard_neutrinos_neff3046",
        );

        // ...but N_eff = 3.044 (N_ur = 2.0308) with me = 1 passes a direct PR4 scope when neff3046 is omitted.
        let pr4_dir = tempfile::tempdir().unwrap();
        install_mock(pr4_dir.path(), &MOCK.replace("ANGLE", "1.041002"));
        fs::write(
            pr4_dir.path().join("referee.plumb"),
            "import std.cosmology.cmb.early_lcdm
import std.cosmology.recombination
scope pr4_only {
  backend class
  allow ontology.standard_bbn_recombination, regime.early_cmb_compression
  check early: planck_pr4_camspec_compressed accept chi2 <= 7.815
}
",
        )
        .unwrap();
        fs::write(
            pr4_dir.path().join("proposal.plumb"),
            "import referee
import std.cosmology.cmb.early_lcdm
import std.cosmology.recombination
theory proposal {
  assume ontology.standard_bbn_recombination, regime.early_cmb_compression
  param theta : Dimensionless from class.theta_star(0.672512, 0.02223208, 0.11984693, 2.0308, 1, 0.0000001)
  predict early.theta_star = theta
  predict cosmo.omega_b = 0.02223208
  predict early.omega_bc = 0.14207901
}
",
        )
        .unwrap();
        plumb::runner::lock_dir(pr4_dir.path()).unwrap();
        let attempt = tempfile::tempdir_in(pr4_dir.path()).unwrap();
        let evidence = attempt.path().join("evidence");
        let output = cli(pr4_dir.path(), cache.path(), "pr4_only")
            .arg("--class")
            .arg(pr4_dir.path().join("class"))
            .arg("--out")
            .arg(&evidence)
            .output()
            .unwrap();
        assert!(output.status.success(), "{output:?}");
        let direct = load_receipt(&evidence.join("receipt.json")).unwrap();
        assert_eq!(
            direct.body.findings["pr4_only::early"]
                .disposition
                .class_key(),
            "compared"
        );

        // Honest varying-me candidate omitting standard recombination premises is blocked by conditioning, not evaluated.
        fs::write(
            dir.path().join("proposal.plumb"),
            "import std.cosmology.cmb.early_lcdm
theory proposal {
  param theta : Dimensionless from class.theta_star(0.672512, 0.02223208, 0.11984693, 2.0308, 1.08, 0.0000001)
  predict early.theta_star = theta
  predict cosmo.omega_b = 0.02223208
  predict early.omega_bc = 0.14207901
}
",
        )
        .unwrap();
        assert!(matches!(
            &receipt(dir.path(), cache.path()).body.findings[BLOCK].disposition,
            Disposition::Blocked {
                reason: RefusalReason::IncompatibleConditioning,
                ..
            }
        ));
    }
}
