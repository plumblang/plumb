use plumb::runner::lock_dir;
use std::{fs, path::Path, process::Command};
use tempfile::TempDir;

const LIBRARY: &str = r#"
assumption regime.template : RegimeApproximation
role probe.summary : Dimensionless
role probe.ruler : Mpc
role probe.angle : Dimensionless
inference compressed : probe.summary = 1 +- 0.001 {
  conditioned on template requires regime.template
}
measurement deeper : probe.ruler = TARGET +- 0.1 Mpc {
  supersedes_for compressed when not regime.template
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
  h in [HUBBLE,HUBBLE]
  ruler : Mpc from SOLVER.drag_horizon(POINT, ERROR Mpc)
  angle_value : Dimensionless from SOLVER.ANGLEFN(POINT, 0.0000001)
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
    angle: "0.01044100",
    ruler: "146.061766",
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
fn cli(dir: &Path, cache: &Path) -> Command {
    let mut c = Command::new(env!("CARGO_BIN_EXE_plumb"));
    c.current_dir(dir).env("PLUMB_CACHE_DIR", cache).args([
        "--json",
        "audit",
        "proposal.plumb",
        "--theory",
        "proposal",
        "--scope",
        "frozen",
    ]);
    c
}

#[test]
fn a_backend_binding_cannot_be_fitted_as_a_free_parameter() {
    let dir = TempDir::new().unwrap();
    PUBLIC.write(dir.path(), PUBLIC.ruler, "0.01");
    let out = cli(dir.path(), dir.path()).output().unwrap();
    assert_eq!(out.status.code(), Some(2));
    let body: serde_json::Value = serde_json::from_slice(&out.stdout).expect("json error report");
    assert_eq!(body["status"], "error");
    assert!(
        body["message"]
            .as_str()
            .is_some_and(|m| m.contains("requires pinned backend evidence")),
        "{body}"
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
            cli(dir.path(), &cachedir)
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
            assert_eq!(
                plumb::evaluate::num::q_from_str(&point.quantities["ruler"].value),
                plumb::evaluate::num::q_from_str(e.ruler)
            );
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
            original.replace("  supersedes_for compressed when not regime.template\n", ""),
        )
        .unwrap();
        lock_dir(dir.path()).unwrap();
        let attempt = dir.path().join("refusal");
        let refusal = cli(dir.path(), &cachedir)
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
        let bad = execute(&"0".repeat(64));
        assert_eq!(bad.status.code(), Some(2));
        assert!(String::from_utf8_lossy(&bad.stderr).contains("SHA-256 mismatch"));
        let file = dir.path().join("referee.plumb");
        fs::write(
            &file,
            fs::read_to_string(&file)
                .unwrap()
                .replace(&format!("backend {}", e.solver), ""),
        )
        .unwrap();
        lock_dir(dir.path()).unwrap();
        let bad = execute(&sha);
        assert_eq!(bad.status.code(), Some(2));
        assert!(String::from_utf8_lossy(&bad.stderr).contains("must authorize"));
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
        let bad = execute(&sha);
        assert_eq!(bad.status.code(), Some(2));
        assert!(String::from_utf8_lossy(&bad.stderr).contains("singleton bounds"));
    }
}
