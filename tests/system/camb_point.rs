#![cfg(unix)]

use super::{assert_cli_refused, receipts::receipt_matches_schema};
use num_traits::ToPrimitive;
use plumb::domain::{Disposition, Receipt, RefusalReason};
use plumb::evaluate::num::q_from_str;
use plumb::evidence::{sha256_file, sha256_hex};
use plumb::runner::{load_receipt, lock_dir};
use std::{fs, os::unix::fs::PermissionsExt, path::Path, process::Command};

const TEMPLATE: &str = "HighLExtrapTemplate_lenspotentialCls.dat";
const INPUTS: &str =
    "h, 0.0224, 0.12, 3.044, 1.0146666666666666, 0.000644866570625114, 0.245, 2.1e-9, 0.965, 0.054";
const MOCK: &str = r#"#!/bin/sh
set -eu
export PATH=/usr/bin:/bin
[ "$1" = point.ini ]
[ -f HighLExtrapTemplate_lenspotentialCls.dat ]
/bin/cat "$1" > point_params.ini
printf 'version_check = 1.6.6.dev0\n' >> point_params.ini
printf 'r_s(zdrag)/Mpc = 147.10\n100*theta = 1.041123\n'
/bin/cat > point_lensed.dat <<'DATA'
#    L               TT             EE             BB             TE
     2   0.100000E-09   0.100000E-11   0.100000E-14  -0.100000E-11
     3   0.200000E-09   0.150000E-11   0.200000E-14   0.120000E-11
DATA
"#;

fn write_point(dir: &Path, h: &str, hi: &str, target: &str) {
    fs::write(
        dir.join("referee.plumb"),
        format!(
            r#"role observed.ruler : Mpc
role observed.temperature : Dimensionless
role observed.angle : rad
measurement ruler : observed.ruler = {target} +- 0.1 Mpc {{}}
measurement temperature : observed.temperature = 1e-10 +- 1e-11 {{}}
measurement angle : observed.angle = 0.01041123 +- 0.000001 rad {{}}
scope frozen {{
  backend camb
  check bao: ruler accept chi2 <= 4
  check cmb: temperature accept chi2 <= 4
  check acoustic: angle accept chi2 <= 4
}}
"#
        ),
    )
    .unwrap();
    fs::write(
        dir.join("proposal.plumb"),
        format!(
            r#"theory proposal {{
  param h in [{h}, {hi}]
  param rd : Mpc from camb.drag_horizon({INPUTS}, 0.005 Mpc)
  param theta : rad from camb.theta_s({INPUTS}, 0.0000001 rad)
  param tt : Dimensionless from camb.lensed_tt({INPUTS}, 2, 1e-13)
  param ee : Dimensionless from camb.lensed_ee({INPUTS}, 2, 1e-14)
  param te : Dimensionless from camb.lensed_te({INPUTS}, 2, 1e-14)
  predict observed.ruler = rd
  predict observed.temperature = tt
  predict observed.angle = theta
}}
"#
        ),
    )
    .unwrap();
    lock_dir(dir).unwrap();
}

fn install_mock(dir: &Path, content: &str) -> (String, String) {
    let executable = dir.join("camb");
    fs::write(&executable, content).unwrap();
    fs::set_permissions(&executable, fs::Permissions::from_mode(0o700)).unwrap();
    let template = b"reviewed test lensing template";
    fs::write(dir.join(TEMPLATE), template).unwrap();
    (sha256_hex(content.as_bytes()), sha256_hex(template))
}

fn audit(dir: &Path, scope: &str) -> Command {
    let mut command = Command::new(env!("CARGO_BIN_EXE_plumb"));
    command.current_dir(dir).args([
        "--json",
        "audit",
        "proposal.plumb",
        "--theory",
        "proposal",
        "--scope",
        scope,
    ]);
    command
}

fn camb(dir: &Path, scope: &str, executable: &Path, pins: &(String, String)) -> Command {
    let mut command = audit(dir, scope);
    command.arg("--camb").arg(executable).args([
        "--camb-sha256",
        &pins.0,
        "--camb-template-sha256",
        &pins.1,
    ]);
    command
}

fn success_receipt(dir: &Path, command: &mut Command) -> Receipt {
    let attempt = tempfile::tempdir_in(dir).unwrap();
    let evidence = attempt.path().join("evidence");
    let output = command.arg("--out").arg(&evidence).output().unwrap();
    assert!(
        output.status.success(),
        "{}\n{}",
        String::from_utf8_lossy(&output.stderr),
        String::from_utf8_lossy(&output.stdout)
    );
    load_receipt(&evidence.join("receipt.json")).unwrap()
}

fn uncached_receipt(dir: &Path, pins: &(String, String)) -> Receipt {
    success_receipt(
        dir,
        camb(dir, "frozen", Path::new("camb"), pins).arg("--no-cache"),
    )
}

fn camb_refused(dir: &Path, executable: &str, pins: &(String, String), message: &str) {
    assert_cli_refused(
        camb(dir, "frozen", Path::new(executable), pins)
            .arg("--no-cache")
            .output()
            .unwrap(),
        message,
    );
}

fn rewrite_proposal(dir: &Path, rewrite: impl FnOnce(String) -> String) {
    let file = dir.join("proposal.plumb");
    fs::write(&file, rewrite(fs::read_to_string(&file).unwrap())).unwrap();
    lock_dir(dir).unwrap();
}

#[test]
fn replay_refuses_an_external_point_without_invoking_a_replacement_solver() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    write_point(root, "0.674", "0.674", "147.1");
    let pins = install_mock(root, MOCK);
    let attempt = camb(root, "frozen", Path::new("camb"), &pins)
        .args(["--locked", "--out", "original"])
        .output()
        .unwrap();
    assert!(attempt.status.success(), "{attempt:?}");
    let sentinel = root.join("unexpected-replay");
    install_mock(root, "#!/bin/sh\n: > \"$REPLAY_SENTINEL\"\nexit 17\n");
    let replay = Command::new(env!("CARGO_BIN_EXE_plumb"))
        .current_dir(root)
        .env("REPLAY_SENTINEL", &sentinel)
        .args(["replay", "original", "--json"])
        .output()
        .unwrap();
    assert_cli_refused(
        replay,
        "does not run external numerical backends (recorded camb",
    );
    assert!(!sentinel.exists());
}

#[test]
fn camb_receipts_pin_the_solver_request_and_template() {
    let dir = tempfile::tempdir().unwrap();
    write_point(dir.path(), "0.674", "0.674", "147.1");
    let pins = install_mock(dir.path(), MOCK);
    let receipt = uncached_receipt(dir.path(), &pins);
    let point = receipt.body.backend_point.as_ref().unwrap();
    assert_eq!(point.backend, "camb");
    assert_eq!(point.version, "1.6.6.dev0");
    assert_eq!(point.tier, plumb::domain::verdict::BackendTier::T3);
    assert_eq!(point.trust.as_str(), "backend_evaluated");
    assert_eq!(point.executable_sha256, pins.0);
    assert_eq!(point.data_sha256[TEMPLATE], pins.1);
    assert_eq!(point.quantities["rd"].value, "1471/10");
    assert_eq!(point.quantities["rd"].print_error, "1/200");
    assert_eq!(point.quantities["rd"].unit, "Mpc");
    assert_eq!(point.quantities["theta"].quantity, "camb.theta_s");
    assert_eq!(point.quantities["theta"].unit, "rad");
    assert_eq!(point.quantities["theta"].value, "1041123/100000000");
    assert_eq!(point.quantities["theta"].print_error, "1/200000000");
    assert_eq!(point.quantities["tt"].quantity, "camb.lensed_tt[2]");
    assert_eq!(point.quantities["tt"].unit, "Dimensionless");
    assert_eq!(point.quantities["ee"].quantity, "camb.lensed_ee[2]");
    assert_eq!(point.quantities["te"].value, "-1/1000000000000");
    assert_eq!(
        receipt.body.findings["frozen::bao"].disposition.class_key(),
        "compared"
    );
    assert_eq!(
        receipt.body.findings["frozen::cmb"].disposition.class_key(),
        "compared"
    );
    assert_eq!(
        receipt.body.findings["frozen::acoustic"]
            .disposition
            .class_key(),
        "compared"
    );
    assert!(point.configuration.contains("accurate_reionization = T"));
    assert!(point.configuration.contains("do_nonlinear = 2"));
    assert!(point.configuration.contains("k_eta_max_scalar = 144000"));
    assert!(point.configuration.contains("do_lensing = T"));
    assert!(
        point
            .configuration
            .contains("optical depth excluding reionization")
    );
    assert!(receipt.body.audit_summary.is_none());
    assert_eq!(receipt.body, uncached_receipt(dir.path(), &pins).body);

    let mut value = serde_json::to_value(&receipt).unwrap();
    assert!(receipt_matches_schema(&value), "{value}");
    let mut without_version = value.clone();
    without_version["body"]["backend_point"]["version"] = "".into();
    assert!(!receipt_matches_schema(&without_version));
    value["body"]["backend_point"]["request_sha256"] = 1.into();
    assert!(!receipt_matches_schema(&value));

    write_point(dir.path(), "0.674", "0.674", "155");
    let conflict = uncached_receipt(dir.path(), &pins);
    assert_eq!(
        conflict.body.findings["frozen::bao"]
            .disposition
            .class_key(),
        "conflict"
    );
    assert_eq!(conflict.body.backend_point.as_ref(), Some(point));
}

#[test]
fn camb_splits_the_supplied_neutrino_density_without_redistributing_radiation() {
    let dir = tempfile::tempdir().unwrap();
    let pins = install_mock(dir.path(), MOCK);
    let mut requests = std::collections::BTreeSet::new();
    for (total, degeneracy, density, massless) in [
        (
            "2.833508707",
            "1.0146666666666666",
            "0.0006111246359988895",
            "1.8188420403333334",
        ),
        ("3.044", "1", "0.000645", "2.044"),
        ("1.25", "1.250", "0.000645", "0"),
    ] {
        write_point(dir.path(), "0.674", "0.674", "147.1");
        rewrite_proposal(dir.path(), |p| {
            p.replace(
                "3.044, 1.0146666666666666, 0.000644866570625114",
                &format!("{total}, {degeneracy}, {density}"),
            )
        });
        let receipt = uncached_receipt(dir.path(), &pins);
        let point = receipt.body.backend_point.unwrap();
        assert!(requests.insert(point.request_sha256));
        let config = &point.configuration;
        assert!(config.contains("share_delta_neff = F"));
        for (key, expected) in [
            ("massless_neutrinos", massless),
            ("nu_mass_degeneracies", degeneracy),
            ("omnuh2", density),
        ] {
            let value = config
                .lines()
                .find_map(|line| line.strip_prefix(&format!("{key} = ")))
                .unwrap();
            assert_eq!(
                q_from_str(value).unwrap(),
                q_from_str(expected).unwrap(),
                "{key}"
            );
        }
    }
}

#[test]
fn camb_compares_a_linked_companions_backend_point() {
    let dir = tempfile::tempdir().unwrap();
    write_point(dir.path(), "0.674", "0.674", "147.1");
    let referee = dir.path().join("referee.plumb");
    let library = fs::read_to_string(&referee).unwrap().replace(
        "  check cmb:",
        "  share witness with companion\n}\nscope companion {\n  backend camb\n  check cmb:",
    );
    fs::write(referee, library).unwrap();
    lock_dir(dir.path()).unwrap();

    let pins = install_mock(dir.path(), MOCK);
    let run = |scope| {
        success_receipt(
            dir.path(),
            camb(dir.path(), scope, Path::new("camb"), &pins).arg("--no-cache"),
        )
    };
    let direct = run("companion");
    let linked = run("frozen");
    for id in ["companion::cmb", "companion::acoustic"] {
        assert_eq!(direct.body.findings[id].disposition.class_key(), "compared");
        assert_eq!(linked.body.findings[id], direct.body.findings[id]);
    }
    assert_eq!(
        linked.body.findings["frozen::bao"].disposition.class_key(),
        "compared"
    );
}

#[test]
fn camb_requires_backend_authorization_in_linked_scopes() {
    let dir = tempfile::tempdir().unwrap();
    write_point(dir.path(), "0.674", "0.674", "147.1");
    let referee = dir.path().join("referee.plumb");
    let library = fs::read_to_string(&referee).unwrap().replace(
        "  check cmb:",
        "  share witness with companion\n}\nscope companion {\n  backend class\n  check cmb:",
    );
    fs::write(&referee, &library).unwrap();
    lock_dir(dir.path()).unwrap();
    let pins = install_mock(dir.path(), MOCK);
    for scope in ["frozen", "companion"] {
        assert_cli_refused(
            camb(dir.path(), scope, Path::new("camb"), &pins)
                .arg("--no-cache")
                .output()
                .unwrap(),
            "frozen scope `companion` must authorize `backend camb`",
        );
    }
    fs::write(referee, library.replace("backend camb", "backend class")).unwrap();
    lock_dir(dir.path()).unwrap();
    assert_cli_refused(
        camb(dir.path(), "frozen", Path::new("camb"), &pins)
            .arg("--no-cache")
            .output()
            .unwrap(),
        "frozen scope `frozen` must authorize `backend camb`",
    );
}

#[test]
fn camb_audit_rejects_missing_failing_and_malformed_backends() {
    let dir = tempfile::tempdir().unwrap();
    write_point(dir.path(), "0.674", "0.674", "147.1");
    let pins = install_mock(dir.path(), MOCK);
    camb_refused(dir.path(), "missing", &pins, "executable unavailable");
    let bad_pin = ("0".repeat(64), pins.1.clone());
    camb_refused(dir.path(), "camb", &bad_pin, "SHA-256 mismatch");
    let bad_template = (pins.0.clone(), "0".repeat(64));
    camb_refused(dir.path(), "camb", &bad_template, "SHA-256 mismatch");
    for (script, message) in [
        (
            "#!/bin/sh\nexit 8\n".into(),
            "rejected this cosmological point",
        ),
        (
            MOCK.replace("version_check", "unknown_version"),
            "missing or malformed CAMB version",
        ),
        (
            MOCK.replace("1.6.6.dev0", ""),
            "missing or malformed CAMB version",
        ),
        (
            MOCK.replace("1.6.6.dev0", "unknown"),
            "missing or malformed CAMB version",
        ),
        (
            MOCK.replace("1.6.6.dev0", "1.6.6.dev0\nversion_check = 1.6.7"),
            "duplicate backend point configuration key",
        ),
        (
            MOCK.replace(
                r#"/bin/cat "$1" > point_params.ini"#,
                r#"sed 's/^hubble = .*/hubble = 55/' "$1" > point_params.ini"#,
            ),
            "did not consume requested setting hubble",
        ),
        (MOCK.replace("147.10", "NaN"), "valid r_s(zdrag)/Mpc"),
        (MOCK.replace("100*theta", "other"), "valid 100*theta"),
        (
            MOCK.replace("0.100000E-09", "bad"),
            "malformed CAMB lensed spectrum",
        ),
        (MOCK.replace("     2", "     3"), "missing multipole 2"),
    ] {
        let pins = install_mock(dir.path(), &script);
        camb_refused(dir.path(), "camb", &pins, message);
    }
    write_point(dir.path(), "0.674", "0.7", "147.1");
    let pins = install_mock(dir.path(), MOCK);
    camb_refused(dir.path(), "camb", &pins, "must have singleton bounds");
}

#[test]
fn mismatched_backend_flags_are_refused() {
    let dir = tempfile::tempdir().unwrap();
    write_point(dir.path(), "0.674", "0.674", "147.1");
    let pins = install_mock(dir.path(), MOCK);
    assert_cli_refused(
        audit(dir.path(), "frozen")
            .args(["--class", "missing", "--class-sha256", &pins.0])
            .output()
            .unwrap(),
        "theory backend `camb` requires its matching executable option",
    );

    fs::write(
        dir.path().join("referee.plumb"),
        fs::read_to_string(dir.path().join("referee.plumb"))
            .unwrap()
            .replace("backend camb", "backend class"),
    )
    .unwrap();
    rewrite_proposal(dir.path(), |_| {
        "theory proposal {\n param rd : Mpc from class.drag_horizon(0.674, 0.0224, 0.12, 2.03, 1, 0.005 Mpc)\n predict observed.ruler = rd\n}\n".into()
    });
    camb_refused(
        dir.path(),
        "missing",
        &pins,
        "theory backend `class` requires its matching executable option",
    );
}

#[test]
fn camb_refuses_coordinates_outside_its_domain() {
    let dir = tempfile::tempdir().unwrap();
    let pins = install_mock(dir.path(), MOCK);
    for (input, invalid, message) in [
        ("0.245", "1", "physical input domain"),
        ("3.044", "0.9", "physical input domain"),
        ("1.0146666666666666", "0", "physical input domain"),
        ("0.000644866570625114", "0", "physical input domain"),
        (
            "1.0146666666666666, 0.000644866570625114, ",
            "",
            "massive neutrino degeneracy",
        ),
        ("0.12", "0", "physical input domain"),
        ("0.054", "0", "physical input domain"),
        ("0.054", "1", "physical input domain"),
        (
            ", 2, ",
            ", 1, ",
            "multipole must be an integer in [2, 9000]",
        ),
        (
            ", 2, ",
            ", 9001, ",
            "multipole must be an integer in [2, 9000]",
        ),
    ] {
        write_point(dir.path(), "0.674", "0.674", "147.1");
        rewrite_proposal(dir.path(), |p| p.replace(input, invalid));
        camb_refused(dir.path(), "missing", &pins, message);
    }
    write_point(dir.path(), "0.674", "0.674", "147.1");
    rewrite_proposal(dir.path(), |p| {
        p.replace("tt : Dimensionless", "tt(l in range(3, 3)) : Dimensionless")
            .replace(", 2, 1e-13)", ", l, 1e-13)")
    });
    camb_refused(
        dir.path(),
        "missing",
        &pins,
        "`range(3, 3)` contains no multipole",
    );
}

#[test]
fn camb_replays_authenticated_params_and_spectra_from_disk() {
    let dir = tempfile::tempdir().unwrap();
    let cache = tempfile::tempdir().unwrap();
    let cache = cache.path().join("private");
    let executable = dir.path().join("camb");
    write_point(dir.path(), "0.674", "0.674", "147.1");
    let pins = install_mock(dir.path(), MOCK);
    let command = || {
        let mut command = camb(dir.path(), "frozen", &executable, &pins);
        command.env("PLUMB_CACHE_DIR", &cache);
        command
    };
    let cold = success_receipt(dir.path(), &mut command());
    let point = cold.body.backend_point.as_ref().unwrap();
    let cached = cache
        .join("certificates")
        .join(format!("backend-{}", point.request_sha256));
    let mut bytes = fs::read(&cached).unwrap();
    fs::set_permissions(&executable, fs::Permissions::from_mode(0o600)).unwrap();
    assert_eq!(success_receipt(dir.path(), &mut command()).body, cold.body);
    assert_cli_refused(
        command().arg("--no-cache").output().unwrap(),
        "cannot start camb executable",
    );
    *bytes.last_mut().unwrap() ^= 1;
    fs::write(cached, bytes).unwrap();
    assert_cli_refused(command().output().unwrap(), "cannot start camb executable");
}

#[test]
#[ignore = "requires a compatible native CAMB binary in PLUMB_TEST_CAMB with the pinned template beside it"]
fn pinned_native_camb_checks_consumed_drag_and_spectrum_settings() {
    let binary = std::env::var_os("PLUMB_TEST_CAMB").expect("set PLUMB_TEST_CAMB to the binary");
    let binary = Path::new(&binary).canonicalize().unwrap();
    let dir = tempfile::tempdir().unwrap();
    let binary_sha256 = sha256_file(&binary).unwrap().0;
    for spectra in [false, true] {
        write_point(dir.path(), "0.674", "0.674", "147.07");
        rewrite_proposal(dir.path(), |proposal| {
            if spectra {
                proposal.replace(", 2, ", ", 2000, ").replace(
                    "  predict observed.temperature = tt",
                    &format!("  param pp : Dimensionless from camb.lens_potential_pp({INPUTS}, 2000, 1e-15)\n  predict observed.temperature = tt"),
                )
            } else {
                proposal
                    .lines()
                    .filter(|line| {
                        !line.contains("camb.lensed_")
                            && !line.contains("camb.theta_s")
                            && !line.contains("predict observed.temperature")
                            && !line.contains("predict observed.angle")
                    })
                    .collect::<Vec<_>>()
                    .join("\n")
            }
        });
        let receipt = success_receipt(
            dir.path(),
            audit(dir.path(), "frozen")
                .arg("--camb")
                .arg(&binary)
                .args(["--camb-sha256", &binary_sha256, "--no-cache"]),
        );
        let point = receipt.body.backend_point.unwrap();
        // These settings were checked against CAMB's own point_params.ini before the receipt was emitted.
        let (lensing, nonlinear) = if spectra { ("T", 2) } else { ("F", 0) };
        assert!(
            point
                .configuration
                .contains(&format!("do_lensing = {lensing}"))
        );
        assert!(
            point
                .configuration
                .contains(&format!("do_nonlinear = {nonlinear}"))
        );
        assert!(point.configuration.contains("accurate_reionization = T"));
        let quantity = |name: &str| {
            q_from_str(&point.quantities[name].value)
                .unwrap()
                .to_f64()
                .unwrap()
        };
        assert!((147.05..147.09).contains(&quantity("rd")));
        eprintln!(
            "CAMB {} do_lensing = {lensing}, do_nonlinear = {nonlinear}, accurate_reionization = T, r_drag = {:.2} Mpc",
            point.version,
            quantity("rd"),
        );
        if spectra {
            assert!((0.010412..0.010413).contains(&quantity("theta")));
            assert_eq!(point.quantities["tt"].quantity, "camb.lensed_tt[2000]");
            assert_eq!(
                point.quantities["pp"].quantity,
                "camb.lens_potential_pp[2000]"
            );
            assert!(quantity("pp") > 0.0);
            assert!(quantity("tt") > 0.0);
            assert!(quantity("ee") > 0.0);
            eprintln!(
                "theta_s = {:.8} rad; ell=2000 D_ell: TT={:.6e}, EE={:.6e}, TE={:.6e}",
                quantity("theta"),
                quantity("tt"),
                quantity("ee"),
                quantity("te")
            );
        } else {
            assert_eq!(point.quantities.len(), 1);
        }
    }
}

const ACT_INPUTS: &str = "0.6767354479, 0.02249754018, 0.1191918509, 3.044, 1.0146666666666666, 0.000644866570625114, 0.2459100771, 2.123076565e-9, 0.9711681806, 0.06013004225";

/// Band edges from the std data and the named column of the example's pinned CAMB bandpowers.
fn act_bands(column: &str) -> Vec<(usize, usize, f64)> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let edges = fs::read_to_string(root.join("std/data/act_dr6_cmbonly_bandpowers.csv")).unwrap();
    let reference =
        fs::read_to_string(root.join("examples/data/act_dr6_camb_reference.csv")).unwrap();
    let mut reference = reference.lines();
    let column = reference
        .next()
        .unwrap()
        .split(',')
        .position(|name| name == column)
        .unwrap();
    let bands: Vec<_> = edges
        .lines()
        .skip(1)
        .zip(reference)
        .map(|(row, power)| {
            let f: Vec<_> = row.split(',').collect();
            let power: Vec<_> = power.split(',').collect();
            assert_eq!(f[0], power[0]);
            (
                f[1].parse().unwrap(),
                f[2].parse().unwrap(),
                power[column].parse().unwrap(),
            )
        })
        .collect();
    assert_eq!(bands.len(), 135);
    bands
}

fn write_act_point(dir: &Path, column: &str, premises: &str, first: usize) {
    let mut spectra = vec![[1e-10, 1e-12, 0.0]; 7326];
    for (index, (lo, hi, power)) in act_bands(column).iter().enumerate() {
        let spectrum = [0, 2, 1][index / 45];
        for row in &mut spectra[*lo..=*hi] {
            row[spectrum] = power * 1e-12 / (2.7255f64 * 2.7255);
        }
    }
    fs::write(
        dir.join("proposal.plumb"),
        format!(
            "import std.cosmology.cmb.act_dr6_spectra\nimport std.cosmology.cmb.early_lcdm\ntheory proposal {{
  param A_act in [1, 1]
  param P_act in [1, 1]
  assume {premises}
  param tt(l in range({first}, 6326)) : Dimensionless from camb.lensed_tt(
    {ACT_INPUTS}, l, 1e-18)
  param te(l in range({first}, 6326)) : Dimensionless from camb.lensed_te({ACT_INPUTS}, l, 1e-18)
  param ee(l in range({first}, 6326)) : Dimensionless from camb.lensed_ee({ACT_INPUTS}, l, 1e-18)
  predict cmb.act_dr6_tt_bandpower(band) =
    act_dr6_tt_response(act_dr6_camb_power(act_dr6_band_mean(tt, band)), A_act)
  predict cmb.act_dr6_te_bandpower(band) =
    act_dr6_te_response(act_dr6_camb_power(act_dr6_band_mean(te, band)), A_act, P_act)
  predict cmb.act_dr6_ee_bandpower(band) =
    act_dr6_ee_response(act_dr6_camb_power(act_dr6_band_mean(ee, band)), A_act, P_act)
  predict cmb.act_dr6_calibration = A_act
}}
"
        ),
    )
    .unwrap();
    let mut table =
        String::from("#    L               TT             EE             BB             TE\n");
    for (l, [tt, ee, te]) in spectra.iter().enumerate().skip(2) {
        table.push_str(&format!(
            "{l:6}   {tt:.6E}   {ee:.6E}   1.000000E-15   {te:.6E}\n"
        ));
    }
    fs::write(dir.join("lensed.txt"), table).unwrap();
    lock_dir(dir).unwrap();
}

#[test]
fn camb_spectra_reach_the_act_dr6_floor_through_the_routed_block() {
    let dir = tempfile::tempdir().unwrap();
    let mock = MOCK
        .split("/bin/cat > point_lensed.dat")
        .next()
        .unwrap()
        .to_owned()
        + &format!(
            "/bin/cp {} point_lensed.dat\n",
            dir.path().join("lensed.txt").display()
        );
    let block = "std.cosmology.cmb.act_dr6_floor::early";
    let calibrated = "ontology.standard_bbn_recombination, regime.lensed_primary_cmb_spectra, regime.act_dr6_foreground_model, calibration.act_dr6_lite_response";
    let run = |column, premises: &str, first| {
        write_act_point(dir.path(), column, premises, first);
        let pins = install_mock(dir.path(), &mock);
        success_receipt(
            dir.path(),
            camb(
                dir.path(),
                "std.cosmology.cmb.act_dr6_floor",
                Path::new("camb"),
                &pins,
            )
            .arg("--no-cache"),
        )
    };
    let shifted = run("h73_uk2", calibrated, 576);
    let point = shifted.body.backend_point.as_ref().unwrap();
    let report = plumb::report::render_markdown(&shifted);
    for spectrum in ["tt", "te", "ee"] {
        assert!(report.contains(&format!(
            "`{spectrum}[576…6325]` (`camb.lensed_{spectrum}`, 5750 multipoles)"
        )));
    }
    assert_eq!(report.matches("maximum print rounding").count(), 3);
    assert!(!report.contains("`tt[1000]`"));
    assert_eq!(point.quantities.len(), 3 * 5750);
    assert_eq!(point.quantities["tt[576]"].quantity, "camb.lensed_tt[576]");
    assert_eq!(
        point.quantities["ee[6325]"].quantity,
        "camb.lensed_ee[6325]"
    );
    assert!(point.configuration.contains("l_max_scalar = 11050"));
    let finding = &shifted.body.findings[block];
    assert_eq!(finding.measures["backend.bindings"], "tt,te,ee");
    assert!(
        finding.measures["supersession"]
            .as_str()
            .unwrap()
            .starts_with("planck_pr4_camspec_compressed -> ")
    );
    assert_eq!(finding.disposition.class_key(), "conflict", "{finding:?}");

    // The six printed digits of each multipole leave the LCDM point's chi2 within
    // a few thousandths of 159.516, below the cut of 164.216.
    let lcdm = run("lcdm_uk2", calibrated, 576);
    let finding = &lcdm.body.findings[block];
    assert_eq!(finding.disposition.class_key(), "compared", "{finding:?}");
    let chi2 = crate::support::bounds(finding, "chi2");
    assert!(
        159.51 < chi2.lo.to_f64().unwrap() && chi2.hi.to_f64().unwrap() < 159.53,
        "{finding:?}"
    );

    let uncalibrated = run(
        "lcdm_uk2",
        &calibrated.replace(", calibration.act_dr6_lite_response", ""),
        576,
    );
    assert!(matches!(
        &uncalibrated.body.findings[block].disposition,
        Disposition::Blocked {
            reason: RefusalReason::IncompatibleConditioning,
            blocked_by: Some(premise),
            ..
        } if premise == "calibration.act_dr6_lite_response"
    ));

    let body = serde_json::to_string(&lcdm.body).unwrap();
    assert!(!body.contains("tt[]") && !body.contains("tt_576"));

    let short = run("lcdm_uk2", calibrated, 577);
    let finding = &short.body.findings[block];
    assert!(
        matches!(
            &finding.disposition,
            Disposition::Blocked {
                reason: RefusalReason::DomainViolation,
                ..
            }
        ),
        "{finding:?}"
    );
    let body = serde_json::to_string(&short.body).unwrap();
    assert!(!body.contains("tt[]") && !body.contains("tt_576"), "{body}");
}

/// Lensed D_ell in microkelvin^2 for ell = 30..2508 from three named columns of an example's pinned table.
fn plik_spectra(file: &str, columns: [&str; 3]) -> Vec<[f64; 3]> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let table = fs::read_to_string(root.join("examples/data").join(file)).unwrap();
    let mut lines = table.lines();
    let header: Vec<_> = lines.next().unwrap().split(',').collect();
    let col = |wanted: &str| {
        header
            .iter()
            .position(|name| *name == wanted)
            .unwrap_or_else(|| panic!("missing column `{wanted}` in {file}"))
    };
    let ell = col("ell");
    let columns = columns.map(col);
    let rows: Vec<_> = lines
        .enumerate()
        .map(|(index, row)| {
            let f: Vec<_> = row.split(',').collect();
            assert_eq!(f[ell], (index + 30).to_string());
            columns.map(|column| f[column].trim().parse().unwrap())
        })
        .collect();
    assert_eq!(rows.len(), 2479);
    rows
}

fn write_plik_point(dir: &Path, spectra: &[[f64; 3]], premises: &str) {
    fs::write(
        dir.join("proposal.plumb"),
        format!(
            "import std.cosmology.cmb.plik_lite\nimport std.cosmology.cmb.early_lcdm\ntheory proposal {{
  param A_planck in [1, 1]
  assume {premises}
  param tt(l in range(30, 2509)) : Dimensionless from camb.lensed_tt({ACT_INPUTS}, l, 1e-18)
  param te(l in range(30, 1997)) : Dimensionless from camb.lensed_te({ACT_INPUTS}, l, 1e-18)
  param ee(l in range(30, 1997)) : Dimensionless from camb.lensed_ee({ACT_INPUTS}, l, 1e-18)
  predict cmb.plik_lite_tt_bandpower(band) =
    plik_lite_response(plik_lite_camb_power(plik_lite_band_sum(tt, band)), A_planck)
  predict cmb.plik_lite_te_bandpower(band) =
    plik_lite_response(plik_lite_camb_power(plik_lite_band_sum(te, band)), A_planck)
  predict cmb.plik_lite_ee_bandpower(band) =
    plik_lite_response(plik_lite_camb_power(plik_lite_band_sum(ee, band)), A_planck)
  predict cmb.plik_lite_calibration = A_planck
}}
"
        ),
    )
    .unwrap();
    let scale = 2.7255e6f64 * 2.7255e6;
    let mut table =
        String::from("#    L               TT             EE             BB             TE\n");
    for l in 2..2600usize {
        let [tt, te, ee] = l
            .checked_sub(30)
            .and_then(|index| spectra.get(index))
            .map_or([1e-10, 0.0, 1e-12], |row| row.map(|d| d / scale));
        table.push_str(&format!(
            "{l:6}   {tt:.6E}   {ee:.6E}   1.000000E-15   {te:.6E}\n"
        ));
    }
    fs::write(dir.join("lensed.txt"), table).unwrap();
    lock_dir(dir).unwrap();
}

#[test]
fn camb_spectra_reach_the_plik_lite_floor_through_the_routed_block() {
    let dir = tempfile::tempdir().unwrap();
    let mock = MOCK
        .split("/bin/cat > point_lensed.dat")
        .next()
        .unwrap()
        .to_owned()
        + &format!(
            "/bin/cp {} point_lensed.dat\n",
            dir.path().join("lensed.txt").display()
        );
    let block = "std.cosmology.cmb.plik_lite_floor::early";
    let calibrated = "ontology.standard_bbn_recombination, regime.plik_lite_lensed_spectra, regime.plik_lite_foreground_model, calibration.plik_lite_response";
    let run = |spectra: &[[f64; 3]], premises: &str| {
        write_plik_point(dir.path(), spectra, premises);
        let pins = install_mock(dir.path(), &mock);
        success_receipt(
            dir.path(),
            camb(
                dir.path(),
                "std.cosmology.cmb.plik_lite_floor",
                Path::new("camb"),
                &pins,
            )
            .arg("--no-cache"),
        )
    };
    let h73 = run(
        &plik_spectra(
            "plik_lite_camb_reference.csv",
            ["h73_tt_uk2", "h73_te_uk2", "h73_ee_uk2"],
        ),
        calibrated,
    );
    let point = h73.body.backend_point.as_ref().unwrap();
    assert_eq!(point.quantities.len(), 2479 + 2 * 1967);
    assert_eq!(point.quantities["tt[30]"].quantity, "camb.lensed_tt[30]");
    assert_eq!(
        point.quantities["ee[1996]"].quantity,
        "camb.lensed_ee[1996]"
    );
    let finding = &h73.body.findings[block];
    assert_eq!(finding.measures["backend.bindings"], "tt,te,ee");
    assert!(
        finding.measures["supersession"]
            .as_str()
            .unwrap()
            .starts_with("planck_pr4_camspec_compressed -> ")
    );
    assert_eq!(finding.disposition.class_key(), "conflict", "{finding:?}");

    // Re-printing the Planck 2018 best fit's six digits as dimensionless D_ell
    // leaves chi2 near the 585.475 of the tabulated spectra, below 672.755.
    let bestfit = plik_spectra(
        "plik_lite_planck_minimum_theory.csv",
        ["tt_uk2", "te_uk2", "ee_uk2"],
    );
    let compared = run(&bestfit, calibrated);
    let finding = &compared.body.findings[block];
    assert_eq!(finding.disposition.class_key(), "compared", "{finding:?}");
    let chi2 = crate::support::bounds(finding, "chi2");
    assert!(
        585.4 < chi2.lo.to_f64().unwrap() && chi2.hi.to_f64().unwrap() < 585.6,
        "{finding:?}"
    );

    let unmodelled = run(
        &bestfit,
        &calibrated.replace(", regime.plik_lite_foreground_model", ""),
    );
    assert!(matches!(
        &unmodelled.body.findings[block].disposition,
        Disposition::Blocked {
            reason: RefusalReason::IncompatibleConditioning,
            blocked_by: Some(premise),
            ..
        } if premise == "regime.plik_lite_foreground_model"
    ));
}

const LENS_POTENTIAL_HEADER: &str = "#    L             TT             EE             BB             TE             PP             TP             EP\n";

/// CAMB's lens-potential file: dense rows through L = 10000, then every hundredth
/// multipole with L printed as a real, with PP from `pp` (or 1e-9 past its end).
fn lens_potential_table(pp: &[f64]) -> String {
    let row = |l: f64, pp: f64| {
        format!(
            "{:>15.6E}{:>15.6E}{:>15.6E}{:>15.6E}{pp:>15.6E}{:>15.6E}{:>15.6E}\n",
            1e-10,
            1e-12,
            0.0,
            -1e-12 * l.recip(),
            2e-9,
            -1e-11
        )
    };
    let mut table = String::from(LENS_POTENTIAL_HEADER);
    for l in 2..=10000usize {
        let pp = pp.get(l - 2).copied().unwrap_or(1e-9);
        table.push_str(&format!("{l:6}{}", row(l as f64, pp)));
    }
    for l in (10100..=11000).step_by(100) {
        table.push_str(&format!("{:>15.5E}{}", l as f64, row(l as f64, 1e-12)));
    }
    table
}

/// The release's fiducial PP for L = 2..3073 from the reconstructed-lensing example.
fn aps_fiducial_pp() -> Vec<f64> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let table = fs::read_to_string(root.join("examples/data/aps_lensing_fiducial_pp.csv")).unwrap();
    let pp: Vec<f64> = table
        .lines()
        .skip(1)
        .enumerate()
        .map(|(index, row)| {
            let f: Vec<_> = row.split(',').collect();
            assert_eq!(f[1], (index + 2).to_string());
            f[2].parse().unwrap()
        })
        .collect();
    assert_eq!(pp.len(), 3072);
    pp
}

fn write_aps_point(dir: &Path, pp: &[f64], range: (usize, usize), assume: &str) {
    fs::write(
        dir.join("referee.plumb"),
        "import std.cosmology.cmb.aps_lensing\nscope lensing {
  backend camb
  allow calibration.aps_lensing_window_response
  check lensing: aps_reconstructed_cmb_lensing accept chi2 <= 53.384
}
",
    )
    .unwrap();
    let (first, end) = range;
    fs::write(
        dir.join("proposal.plumb"),
        format!(
            "import std.cosmology.cmb.aps_lensing\ntheory proposal {{
  {assume}
  param pp(L in range({first}, {end})) : Dimensionless from camb.lens_potential_pp({ACT_INPUTS}, L, 1e-15)
  predict cmb.aps_convergence_bandpower(band) =
    cmb_convergence_cl_from_pp(aps_lensing_band_sum(pp, band))
}}
"
        ),
    )
    .unwrap();
    fs::write(dir.join("lenspotential.txt"), lens_potential_table(pp)).unwrap();
    lock_dir(dir).unwrap();
}

#[test]
fn camb_lens_potential_reaches_the_aps_lensing_windows() {
    let dir = tempfile::tempdir().unwrap();
    let mock = format!(
        "{MOCK}/bin/cp {} point_lenspotential.dat\n",
        dir.path().join("lenspotential.txt").display()
    );
    let block = "lensing::lensing";
    let calibrated = "assume calibration.aps_lensing_window_response";
    let fiducial = aps_fiducial_pp();
    let run = |pp: &[f64], range, assume: &str| {
        write_aps_point(dir.path(), pp, range, assume);
        let pins = install_mock(dir.path(), &mock);
        success_receipt(
            dir.path(),
            camb(dir.path(), "lensing", Path::new("camb"), &pins).arg("--no-cache"),
        )
    };

    // Re-printing the release's five-digit PP leaves the bandpowers unchanged:
    // chi2 41.27 as in the extended lens-only upstream test, below 53.384.
    let compared = run(&fiducial, (8, 3074), calibrated);
    let point = compared.body.backend_point.as_ref().unwrap();
    assert_eq!(point.quantities.len(), 3066);
    let first = &point.quantities["pp[8]"];
    assert_eq!(first.quantity, "camb.lens_potential_pp[8]");
    assert_eq!(first.unit, "Dimensionless");
    assert_eq!(first.print_error, "1/20000000000000");
    assert_eq!(first.declared_error, "1/1000000000000000");
    assert_eq!(
        point.quantities["pp[3073]"].quantity,
        "camb.lens_potential_pp[3073]"
    );
    assert!(
        point
            .configuration
            .contains("lens_potential_output_file = lenspotential.dat")
    );
    assert!(point.configuration.contains("do_lensing = T"));
    let finding = &compared.body.findings[block];
    assert_eq!(finding.disposition.class_key(), "compared", "{finding:?}");
    let chi2 = crate::support::bounds(finding, "chi2");
    assert!(
        41.26 < chi2.lo.to_f64().unwrap() && chi2.hi.to_f64().unwrap() < 41.28,
        "{finding:?}"
    );

    // A 10% higher lensing amplitude gives chi2 near 89.
    let amplified: Vec<_> = fiducial.iter().map(|pp| 1.1 * pp).collect();
    let finding = &run(&amplified, (8, 3074), calibrated).body.findings[block];
    assert_eq!(finding.disposition.class_key(), "conflict", "{finding:?}");

    // The windows read L = 8..3073; a binding one multipole short either way is refused.
    for range in [(9, 3074), (8, 3073)] {
        let finding = &run(&fiducial, range, calibrated).body.findings[block];
        assert!(
            matches!(
                &finding.disposition,
                Disposition::Blocked {
                    reason: RefusalReason::DomainViolation,
                    ..
                }
            ),
            "{range:?}: {finding:?}"
        );
    }

    let uncalibrated = run(&fiducial, (8, 3074), "");
    assert!(matches!(
        &uncalibrated.body.findings[block].disposition,
        Disposition::Blocked {
            reason: RefusalReason::IncompatibleConditioning,
            blocked_by: Some(premise),
            ..
        } if premise == "calibration.aps_lensing_window_response"
    ));
}

#[test]
fn camb_refuses_malformed_short_and_unqualified_lens_potential_output() {
    let dir = tempfile::tempdir().unwrap();
    let table = format!(
        "{LENS_POTENTIAL_HEADER}     2   1.000000E-10   1.000000E-12   0.000000E+00  -1.000000E-12   1.000000E-10   2.000000E-09  -1.000000E-11\n     3   1.000000E-10   1.000000E-12   0.000000E+00   1.000000E-12   1.200000E-10   2.000000E-09  -1.000000E-11\n"
    );
    let mock =
        |table: &str| format!("{MOCK}/bin/cat > point_lenspotential.dat <<'DATA'\n{table}DATA\n");
    let pp_point = |dir: &Path, ell: &str, discrepancy: &str| {
        write_point(dir, "0.674", "0.674", "147.1");
        rewrite_proposal(dir, |p| {
            p.replace(
                "  predict observed.temperature = tt",
                &format!(
                    "  param pp : Dimensionless from camb.lens_potential_pp({INPUTS}, {ell}, {discrepancy})\n  predict observed.temperature = pp"
                ),
            )
        });
    };

    pp_point(dir.path(), "2", "1e-15");
    let pins = install_mock(dir.path(), &mock(&table));
    let receipt = uncached_receipt(dir.path(), &pins);
    let point = receipt.body.backend_point.as_ref().unwrap();
    assert_eq!(point.quantities["pp"].quantity, "camb.lens_potential_pp[2]");
    assert_eq!(point.quantities["pp"].value, "1/10000000000");
    assert_eq!(point.quantities["pp"].print_error, "1/20000000000000000");
    assert_eq!(point.quantities["pp"].declared_error, "1/1000000000000000");
    assert_eq!(
        receipt.body.findings["frozen::cmb"].disposition.class_key(),
        "compared"
    );

    // CAMB 1.6.5 can print a negative *unlensed* EE tail alongside valid PP.
    let tail = table.replace(
        "1.000000E-12   0.000000E+00",
        "-2.669720E-18   0.000000E+00",
    );
    assert_ne!(tail, table);
    let pins = install_mock(dir.path(), &mock(&tail));
    let with_tail = uncached_receipt(dir.path(), &pins);
    assert_eq!(
        with_tail.body.backend_point.unwrap().quantities,
        point.quantities
    );

    // Only a lens-potential binding asks CAMB for the file.
    write_point(dir.path(), "0.674", "0.674", "147.1");
    let pins = install_mock(dir.path(), MOCK);
    let lensed = uncached_receipt(dir.path(), &pins);
    let lensed = lensed.body.backend_point.unwrap();
    assert!(!lensed.configuration.contains("lens_potential"));

    pp_point(dir.path(), "2", "1e-15");
    for (script, message) in [
        (
            MOCK.to_owned(),
            "CAMB did not write point_lenspotential.dat",
        ),
        (
            mock(&table.replace("TP             EP", "PT             PE")),
            "unexpected CAMB lens potential spectrum columns",
        ),
        (
            mock(&table.replace("     2   ", "     4   ")),
            "CAMB lens potential spectrum is missing multipole 2",
        ),
        (
            mock(&table.replace("1.000000E-10   2.0", "bad   2.0")),
            "malformed CAMB lens potential spectrum value",
        ),
        (
            mock(&table.replace("   2.000000E-09  -1.000000E-11\n     3", "\n     3")),
            "malformed CAMB lens potential spectrum row",
        ),
        (
            mock(&table.replace("1.000000E-10   2.0", "-1.000000E-10   2.0")),
            "negative auto-spectrum power",
        ),
        (
            mock(&table.replace("1.200000E-10", "-1.200000E-10")),
            "negative auto-spectrum power",
        ),
        (
            mock(&tail.replace("-2.669720E-18", "bad")),
            "malformed CAMB lens potential spectrum value",
        ),
        (
            mock(&tail).replace("0.150000E-11", "-0.150000E-11"),
            "negative auto-spectrum power",
        ),
        (
            format!("{MOCK}/usr/bin/head -c 2097153 /dev/zero > point_lenspotential.dat\n"),
            "exceeded the point_lenspotential.dat output limit",
        ),
    ] {
        let pins = install_mock(dir.path(), &script);
        camb_refused(dir.path(), "camb", &pins, message);
    }

    pp_point(dir.path(), "4", "1e-15");
    let pins = install_mock(dir.path(), &mock(&table));
    camb_refused(
        dir.path(),
        "camb",
        &pins,
        "CAMB did not report lens potential spectrum at ell=4",
    );

    pp_point(dir.path(), "2", "0");
    camb_refused(
        dir.path(),
        "missing",
        &pins,
        "declare a positive absolute backend discrepancy",
    );

    write_point(dir.path(), "0.674", "0.674", "147.1");
    rewrite_proposal(dir.path(), |p| {
        p.replace(
            "  predict observed.temperature = tt",
            &format!(
                "  param pp(L in range(1, 3)) : Dimensionless from camb.lens_potential_pp({INPUTS}, L, 1e-15)\n  predict observed.temperature = pp(2)"
            ),
        )
    });
    camb_refused(
        dir.path(),
        "missing",
        &pins,
        "`range(1, 3)` reaches outside the multipoles 2 to 9000 that `camb.lens_potential_pp` reports",
    );
}
