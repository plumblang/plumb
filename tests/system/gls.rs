use crate::support::Case;
use plumb::syntax::{
    diag::Code,
    parser::{format, parse},
    span::SourceFile,
};

const SOURCE: &str = r#"
role phot.magnitude: mag
artifact rows_axis: Axes from "rows.json"
artifact parameters: Axes from "params.json"
artifact design: CSV layout matrix from "design.csv" axes parameters, rows_axis
measurement magnitudes: Vector[rows_axis, mag] { value 1 mag noise gaussian(sigma = 1 mag) }
fit ladder: magnitudes ~ linear(design) as q
  emit (M_B: phot.magnitude = q["M_B"], flow: phot.magnitude = q["M_B"] - q["scale"])
  view summary(M_B, flow)
  accept chi2 <= 2
  by validated_gls
"#;

fn axis(ids: &[&str]) -> Vec<u8> {
    serde_json::to_vec(&serde_json::json!({"schema_version":"plumb.axis_manifest/v1","id":"manifest","items":ids.iter().map(|id|serde_json::json!({"id":id,"role":"phot.magnitude","unit":"mag","coordinate":""})).collect::<Vec<_>>() })).unwrap()
}
fn case(src: &str) -> Case {
    Case::inline("ladder.plumb", src)
        .with_artifact("rows_axis", axis(&["a", "b", "c"]))
        .with_artifact("parameters", axis(&["M_B", "scale"]))
        .with_artifact("design", b"1,1,1\n0,1,2\n".to_vec())
}
#[test]
fn fit_refuses_a_design_matrix_with_an_element_unit() {
    let typed = SOURCE.replace(
        "design: CSV layout",
        "design: CSV[1e-1 Dimensionless] layout",
    );
    let report = case(&typed).check();
    let fit = &report.report.findings["ladder"];
    assert!(
        matches!(&fit.disposition, plumb::domain::Disposition::Blocked { reason, .. }
            if *reason == plumb::domain::RefusalReason::Unsupported),
        "{fit:?}"
    );
}

#[test]
fn fit_language_and_affine_emissions() {
    let report = case(SOURCE).check();
    report.assert_clean();
    let file = SourceFile::new("ladder.plumb", SOURCE);
    let formatted = format(&parse(&file).module, &file);
    let second = case(&formatted).check();
    second.assert_clean();
    assert_eq!(report.report.ir_sha256, second.report.ir_sha256);
    let mut wrong: serde_json::Value = serde_json::from_slice(&axis(&["M_B", "scale"])).unwrap();
    wrong["items"][0]["unit"] = "km".into();
    case(SOURCE)
        .with_artifact("parameters", serde_json::to_vec(&wrong).unwrap())
        .check_expecting_diagnostics()
        .assert_code(Code::DimensionMismatch);
    for (from, to, code) in [
        (
            "q[\"M_B\"] - q[\"scale\"]",
            "q[\"M_B\"] * (q[\"scale\"] / (1 mag))",
            Code::NonAffineEmission,
        ),
        ("q[\"scale\"]", "q[\"unknown\"]", Code::UnresolvedName),
        (
            "view summary",
            "free scale\n view summary",
            Code::MethodGoalMismatch,
        ),
        (
            "axes parameters, rows_axis",
            "axes rows_axis, parameters",
            Code::ArtifactShapeMismatch,
        ),
        ("view summary", "view flow", Code::DuplicateDefinition),
    ] {
        case(&SOURCE.replace(from, to))
            .check_expecting_diagnostics()
            .assert_code(code);
    }
}

#[test]
fn linear_fit_accepts_design_rows_matching_fit_emissions() {
    let source = r#"
role phot.magnitude: mag
artifact rows_axis: Axes from "rows.json"
artifact parameters: Axes from "params.json"
artifact design: CSV layout matrix from "design.csv" axes parameters, rows_axis
artifact emitted_axis: Axes from "emitted.json"
artifact downstream_design: CSV layout matrix from "downstream.csv" axes parameters, emitted_axis
measurement magnitudes: Vector[rows_axis, mag] { value 1 mag noise gaussian(sigma = 1 mag) }
fit cal: magnitudes ~ linear(design)
  emit(t: phot.magnitude = q["p"])
  by validated_gls
fit downstream: cal ~ linear(downstream_design)
  valid p in [-5 mag, pi ^ 0 * abs(-5 mag)]
  accept chi2 <= 0
  by validated_gls
"#;
    let downstream = case(source)
        .with_artifact("parameters", axis(&["p"]))
        .with_artifact("design", b"1,1,1\n".to_vec())
        .with_artifact("downstream_design", b"1\n".to_vec());
    let checked = downstream
        .clone()
        .with_artifact("emitted_axis", axis(&["t"]))
        .check();
    checked
        .assert_clean()
        .assert_class("downstream", "compared");
    let zero = crate::support::rat(0, 1);
    assert_eq!(
        checked.interval("downstream", "chi2_min"),
        crate::support::Interval::new(zero, zero)
    );
    assert_eq!(
        checked.report.findings["downstream"]
            .assumptions
            .assumptions["downstream::valid.p"]
            .statement,
        "fit `downstream` is valid for `p` in [-5 mag, pi^0 * abs(-5 mag)]"
    );
    downstream
        .with_artifact("emitted_axis", axis(&["wrong"]))
        .check_expecting_diagnostics()
        .assert_code(Code::ArtifactShapeMismatch);
}

use plumb::domain::{ConflictKind, RefusalReason};
use std::time::Instant;

fn image(shape: &[usize], values: impl IntoIterator<Item = f32>) -> Vec<u8> {
    image_with_unit(shape, values, None)
}

fn image_with_unit(
    shape: &[usize],
    values: impl IntoIterator<Item = f32>,
    unit: Option<&str>,
) -> Vec<u8> {
    let mut cards = vec![
        "SIMPLE  = T".into(),
        "BITPIX  = -32".into(),
        format!("NAXIS   = {}", shape.len()),
    ];
    cards.extend(
        shape
            .iter()
            .rev()
            .enumerate()
            .map(|(i, n)| format!("NAXIS{:<3}= {n}", i + 1)),
    );
    if let Some(unit) = unit {
        cards.push(format!("BUNIT   = '{unit}'"));
    }
    cards.push("END".into());
    let mut bytes = Vec::with_capacity(5760 + 4 * shape.iter().product::<usize>());
    for card in cards {
        bytes.extend(format!("{card:<80}").bytes());
    }
    bytes.resize(2880, b' ');
    bytes.extend(values.into_iter().flat_map(f32::to_be_bytes));
    bytes.resize(bytes.len().div_ceil(2880) * 2880, 0);
    bytes
}

const FITS: &str = r#"role phot.magnitude: mag
artifact rows_axis: Axes from "rows.json"
artifact parameters: Axes from "params.json"
artifact design: FITS from "L.fits" axes parameters, rows_axis
artifact numbers: FITS from "y.fits" axes rows_axis
artifact covariance: FITS from "C.fits" axes rows_axis, rows_axis
measurement magnitudes: Vector[rows_axis, mag] { value numbers noise gaussian(cov = covariance) }
fit ladder: magnitudes ~ linear(design) as q
  emit (h: phot.magnitude = q["five_log10_H0"])
  accept chi2 <= 3700
  by validated_gls
"#;

fn fits_case(src: &str, n: usize, p: usize, y: Vec<u8>, x: Vec<u8>, c: Vec<u8>) -> Case {
    let rows: Vec<_> = (0..n).map(|i| format!("row{i}")).collect();
    let mut params: Vec<_> = (0..p).map(|i| format!("p{i}")).collect();
    params[p - 1] = "five_log10_H0".into();
    Case::inline("fit.plumb", src)
        .with_artifact(
            "rows_axis",
            axis(&rows.iter().map(String::as_str).collect::<Vec<_>>()),
        )
        .with_artifact(
            "parameters",
            axis(&params.iter().map(String::as_str).collect::<Vec<_>>()),
        )
        .with_artifact("numbers", y)
        .with_artifact("design", x)
        .with_artifact("covariance", c)
}
#[test]
fn gls_fit_verdicts_and_rank() {
    case(SOURCE).check().assert_class("ladder", "compared");
    case(&SOURCE.replace(" noise gaussian(sigma = 1 mag)", ""))
        .check()
        .assert_blocked("ladder", RefusalReason::UnspecifiedUncertainty);
    case(&SOURCE.replace(
        "sigma = 1 mag) }",
        "sigma = 1 mag) select truncate observed x < 2 mag }",
    ))
    .check()
    .assert_blocked("ladder", RefusalReason::UnconsumedBias);
    let masked = FITS.replace(
        "noise gaussian(cov = covariance)",
        "noise gaussian(cov = covariance) select mask covariate numbers > 0 mag",
    );
    fits_case(
        &masked,
        2,
        1,
        image(&[2], [1., -1.]),
        image(&[1, 2], [1., 1.]),
        image(&[2, 2], [1., 0., 0., 1.]),
    )
    .check()
    .assert_blocked("ladder", RefusalReason::UnconsumedBias);
    for accept in ["chi2 < 0", r#"q["M_B"] < 0 mag"#] {
        case(&SOURCE.replace("chi2 <= 2", accept))
            .check()
            .assert_conflict("ladder", ConflictKind::CertifiedEnclosure);
    }
    let singular = case(SOURCE)
        .with_artifact("design", b"1,1,1\n2,2,2\n".to_vec())
        .check();
    let fit = singular.assert_class("ladder", "non_identifiable");
    assert!(
        matches!(&fit.disposition, plumb::domain::Disposition::Evaluated {
        outcome: plumb::domain::Outcome::NonIdentifiable {
            direction: plumb::domain::Degeneracy::DependentParameters(ids), ..
        }
    } if ids == &["M_B", "scale"])
    );
}

#[test]
fn degeneracy_includes_every_dependent_coordinate_and_excludes_identified_axes() {
    for (third, expected) in [
        ("0,0,0", vec!["M_B", "scale", "offset"]),
        ("0,1,2", vec!["M_B", "scale"]),
    ] {
        let rank_deficient = case(SOURCE)
            .with_artifact("parameters", axis(&["M_B", "scale", "offset"]))
            .with_artifact("design", format!("1,1,1\n2,2,2\n{third}\n").into_bytes())
            .check();
        let fit = rank_deficient.assert_class("ladder", "non_identifiable");
        assert!(
            matches!(&fit.disposition, plumb::domain::Disposition::Evaluated {
            outcome: plumb::domain::Outcome::NonIdentifiable {
                direction: plumb::domain::Degeneracy::DependentParameters(ids), ..
            }
        } if ids == &expected),
            "{fit:?}"
        );
    }
}

#[test]
fn covariance_symmetry_compares_numeric_zero_in_small_and_dense_fits() {
    for n in [2, plumb::evaluate::linalg::EXACT_LDLT_MAX_N + 1] {
        // y = (2, -2, 0, ...), a common mean, and identity covariance give chi2_min = 8.
        let run = |budget: u8, off_diagonal: f32| {
            let mut cov = vec![0.; n * n];
            for i in 0..n {
                cov[i * n + i] = 1.;
            }
            cov[1] = -0.;
            cov[n] = off_diagonal;
            let mut y = vec![0.; n];
            y[..2].copy_from_slice(&[2., -2.]);
            fits_case(
                &FITS.replace("3700", &budget.to_string()),
                n,
                1,
                image(&[n], y),
                image(&[1, n], vec![1.; n]),
                image(&[n, n], cov),
            )
            .check()
        };
        run(9, 0.).assert_class("ladder", "compared");
        run(7, 0.).assert_conflict("ladder", ConflictKind::CertifiedEnclosure);
        run(9, 0.25).assert_blocked("ladder", RefusalReason::NonPositiveDefiniteCovariance);
    }
}

#[test]
fn rounded_range_fit_keeps_null_constraints_and_pin_provenance() {
    let src = FITS
        .replace(r#"FITS from "C.fits""#, r#"CSV from "C.csv" layout matrix"#)
        .replace(
            "measurement magnitudes",
            r#"artifact retained: Axes from "range.json"
artifact basis: FITS from "basis.fits" axes rows_axis, retained
measurement magnitudes"#,
        )
        .replace("  emit", "  projected by basis rounding <= 1e-8\n  emit");
    let duplicate = r#"
fit duplicate: magnitudes ~ linear(design)
  projected by basis rounding <= 1e-8
  pin five_log10_H0 from ladder.h
  by validated_gls
"#;
    let run = |src: &str, y: [f32; 3], c: &str| {
        fits_case(
            src,
            3,
            1,
            image(&[3], y),
            image(&[1, 3], [1.; 3]),
            c.as_bytes().to_vec(),
        )
        .with_artifact("retained", axis(&["one", "two"]))
        .with_artifact("basis", image(&[3, 2], [1., 0., 1., 0., 0., 1.]))
        .check()
    };
    let rounded = "1,1,0\n1,1.000000001,0\n0,0,1\n";
    let pass = run(&format!("{src}{duplicate}"), [1., 1., 2.], rounded);
    let finding = pass.assert_class("ladder", "compared");
    assert_eq!(finding.measures["projection.null_contrast_count"], "0");
    assert_eq!(finding.measures["projection.null_dim"], "1");
    assert_eq!(finding.measures["dof"], "1");
    pass.assert_blocked("duplicate", RefusalReason::UnknownDatasetDependence);

    run(
        &src.replace("chi2 <= 3700", "chi2 <= 0.1"),
        [1., 1., 2.],
        rounded,
    )
    .assert_conflict("ladder", ConflictKind::CertifiedEnclosure);
    let inconsistent = run(&src, [1., 1.125, 2.], rounded);
    let finding =
        inconsistent.assert_blocked("ladder", RefusalReason::NonPositiveDefiniteCovariance);
    assert_eq!(finding.measures["projection.null_contrast_count"], "1");
    assert!(inconsistent.report.emitted.is_empty());

    let indefinite = "1,1,0\n1,0.9,0\n0,0,1\n";
    let marginal = src.replace("basis rounding", "basis discard contrasts rounding");
    run(&marginal, [1., 1., 2.], indefinite)
        .assert_blocked("ladder", RefusalReason::NonPositiveDefiniteCovariance);
}

#[test]
fn h0dn_psd_null_contrast_and_explicit_projection() {
    let src = FITS.replace(
        "measurement magnitudes",
        r#"artifact rank_axis: Axes from "rank.json"
artifact basis: FITS from "basis.fits" axes rows_axis, rank_axis
measurement magnitudes"#,
    );
    let run = |src: &str, c: [f32; 4], b: [f32; 2]| {
        fits_case(
            src,
            2,
            1,
            image(&[2], [1., 1.15]),
            image(&[1, 2], [1., 1.]),
            image(&[2, 2], c),
        )
        .with_artifact("rank_axis", axis(&["mean"]))
        .with_artifact("basis", image(&[2, 1], b))
        .check()
    };
    let rank1 = [1., 1., 1., 1.];
    let refused = run(&src, rank1, [1., 1.]);
    let f = refused.assert_blocked("ladder", RefusalReason::NonPositiveDefiniteCovariance);
    assert!(f.measures.contains_key("nullspace.contrast"));
    let projected = src.replace("  emit", "  projected by basis discard contrasts\n  emit");
    let pass = run(&projected, rank1, [1., 1.]);
    let f = pass.assert_class("ladder", "compared");
    assert_eq!(f.measures["projection.rank"], "1");
    assert_eq!(f.measures["projection.null_dim"], "1");
    assert_eq!(f.measures["projection.null_contrast_count"], "1");
    assert_ne!(f.measures["projection.null_contrast_max"], "0");
    assert_eq!(f.measures["projection.null_design_sensitive"], "false");
    assert!(
        f.assumptions.contains("ladder::projected_by.basis"),
        "projected fit must record projection in assumption ledger: {:?}",
        f.assumptions
    );
    let emitted = pass
        .report
        .emitted
        .get("ladder.h")
        .expect("projected fit emits factor");
    assert_eq!(
        f.measures["projection.sha256"],
        emitted.inputs["projection.sha256"]
    );
    assert_ne!(
        emitted.inputs["projection.sha256"],
        emitted.inputs["emission.sha256"]
    );
    assert!(
        emitted.assumptions.contains("ladder::projected_by.basis"),
        "emitted factor must carry projection assumption"
    );
    let mut factor_json = serde_json::to_value(emitted).expect("serialize factor");
    factor_json
        .as_object_mut()
        .unwrap()
        .remove("residual_constrained_systematics");
    assert!(
        serde_json::from_value::<plumb::domain::Factor>(factor_json).is_err(),
        "Factor deserialization must fail closed when residual_constrained_systematics is omitted"
    );
    run(&projected, rank1, [1., 0.])
        .assert_blocked("ladder", RefusalReason::NonPositiveDefiniteCovariance);
    for c in [[1., 2., 2., 1.], [1., 1., 0., 1.]] {
        run(&src, c, [1., 1.])
            .assert_blocked("ladder", RefusalReason::NonPositiveDefiniteCovariance);
    }
}

#[test]
fn synthetic_r22_gls() {
    let (n, p) = (128, 12);
    let y: Vec<_> = (0..n)
        .map(|i| 9.25 + 0.125 * ((i / p) % 2) as f32)
        .collect();
    let reference: Vec<_> = y
        .iter()
        .skip(p - 1)
        .step_by(p)
        .map(|&v| f64::from(v))
        .collect();
    let reference = 10f64.powf(reference.iter().sum::<f64>() / reference.len() as f64 / 5.);
    let case = fits_case(
        FITS,
        n,
        p,
        image(&[n], y),
        image(&[p, n], (0..p * n).map(|i| f32::from(i / n == (i % n) % p))),
        image(&[n, n], (0..n * n).map(|i| f32::from(i / n == i % n))),
    );
    let checked = case.check();
    checked.assert_class("ladder", "compared");
    let q = checked.interval("ladder", "qhat.five_log10_H0");
    let h = |q: crate::support::Rat| 10f64.powf(q.num() as f64 / q.den() as f64 / 5.);
    let (lo, hi) = (h(q.lo), h(q.hi));
    assert!(lo <= reference && reference <= hi && hi - lo < 1e-3);
}
#[test]
#[ignore = "requires the public R22 FITS release under PLUMB_R22_DIR"]
fn published_r22_gls() {
    let dir =
        std::path::PathBuf::from(std::env::var_os("PLUMB_R22_DIR").expect("set PLUMB_R22_DIR"));
    let read = |k| {
        std::fs::read(dir.join(format!("all{k}_shoes_ceph_topantheonwt6.0_112221.fits"))).unwrap()
    };
    let case = fits_case(FITS, 3492, 47, read('y'), read('l'), read('c'));
    use plumb::check::check_with_modules_and_memo;
    use plumb::evaluate::linalg::{CertificateMemo, SpdCertificate, SpdKey};
    use std::{collections::BTreeMap, sync::Arc};
    #[derive(Default)]
    struct Memo(BTreeMap<String, Arc<SpdCertificate>>);
    impl CertificateMemo for Memo {
        fn spd(&self, key: &SpdKey<'_>) -> Option<Arc<SpdCertificate>> {
            self.0.get(&key.digest("r22-test")).cloned()
        }
    }
    let mut cached = Memo::default();
    let (sources, store) = (case.sources(), case.store());
    let mut cold_body = None;
    for phase in ["cold", "warm"] {
        let start = Instant::now();
        let (report, new) =
            check_with_modules_and_memo(&sources, &BTreeMap::new(), &store, &cached, "r22-test");
        let elapsed = start.elapsed();
        let f = &report.findings["ladder"];
        assert_eq!(f.disposition.class_key(), "compared", "{:?}", f.disposition);
        assert_eq!(f.measures["dof"], "3445");
        eprintln!(
            "published R22 {phase}={elapsed:?} q46=[{},{}]",
            f.measures["qhat.five_log10_H0"].as_interval().unwrap().lo,
            f.measures["qhat.five_log10_H0"].as_interval().unwrap().hi
        );
        assert!(
            elapsed.as_secs_f64() <= if phase == "cold" { 10.0 } else { 2.0 },
            "{phase} GLS took {elapsed:?}"
        );
        if let Some(body) = &cold_body {
            assert!(new.is_empty());
            assert_eq!(body, &report.to_audit_body(None));
        } else {
            assert!(!new.is_empty());
            cold_body = Some(report.to_audit_body(None));
        }
        for certificate in new {
            cached.0.insert(
                certificate.memo_key().unwrap().to_owned(),
                Arc::new(certificate),
            );
        }
    }
}

#[test]
fn emitted_factors_keep_covariance_and_full_identity() {
    let src = format!(
        r#"{SOURCE}
theory flat {{predict phot.magnitude = 1 mag}}
theory shifted {{predict phot.magnitude = 10 mag}}
compare mb: ladder.M_B ~ flat accept chi2 < 1 by gaussian_ldlt
compare flow: ladder.flow ~ flat accept chi2 < 1 by bounded_gaussian
compare both: ladder ~ flat accept chi2 < 1 by gaussian_ldlt
compare offset: ladder.summary ~ shifted accept chi2 < 1 by gaussian_ldlt
compare duplicate: ladder.M_B, ladder.flow ~ flat accept chi2 < 2 by gaussian_ldlt
"#
    );
    let r = case(&src).check();
    r.assert_clean();
    for id in ["mb", "flow", "both"] {
        let f = r.assert_class(id, "compared");
        assert!(f.measures.contains_key("upstream.ladder.chi2_min"));
    }
    r.assert_conflict("offset", ConflictKind::CertifiedEnclosure);
    let d = r.assert_blocked("duplicate", RefusalReason::UnknownDatasetDependence);
    assert_eq!(d.measures["overlap.class"], "Duplicate");
    let body = r.report.to_audit_body(None);
    let a = &body.emitted["ladder"];
    assert_eq!(a.mean[0].lo, "1");
    assert_eq!(a.axes.len(), 2);
    assert_eq!(a.identity, body.emitted["ladder.flow"].identity);
    assert_eq!(a.cov_stat[0][1], a.cov_stat[1][0]);
    assert_eq!(
        body,
        serde_json::from_value(serde_json::to_value(&body).unwrap()).unwrap()
    );
}

#[test]
fn fit_projection_inherits_release_and_object_identities() {
    let src = format!(
        "catalogue sky: \"Supernovae\"\nrelease survey: \"first\" objects sky\nrelease other: \"second\" objects sky\n{}",
        SOURCE.replace("from \"rows.json\"", "from \"rows.json\" release survey")
    ) + r#"
artifact extra: Axes from "extra.json" release other
measurement newer: Vector[extra, mag] {value 3 mag noise gaussian(sigma=1 mag)}
inference published: phot.magnitude as mag {value 1 mag noise gaussian(sigma=1 mag) derived from survey}
theory flat {predict phot.magnitude = 1 mag}
compare alias: ladder.M_B, published ~ flat by gaussian_ldlt
compare same_objects: ladder.M_B, newer ~ flat by gaussian_ldlt
"#;
    let objects = |ids: &[&str]| {
        let mut a: serde_json::Value = serde_json::from_slice(&axis(ids)).unwrap();
        for (i, row) in a["items"].as_array_mut().unwrap().iter_mut().enumerate() {
            row["object"] = format!("sn{i}").into();
        }
        serde_json::to_vec(&a).unwrap()
    };
    let r = case(&src)
        .with_artifact("rows_axis", objects(&["a", "b", "c"]))
        .with_artifact("extra", objects(&["x"]))
        .check();
    for (id, class) in [("alias", "Duplicate"), ("same_objects", "SharedObjects")] {
        let f = r.assert_blocked(id, RefusalReason::UnknownDatasetDependence);
        assert_eq!(f.measures["overlap.class"], class);
    }
}

fn systematic_source() -> String {
    FITS.replace(
        "measurement magnitudes",
        r#"
assumption calib.zero: CalibrationAndInstrument
nuisance zp: mag ~ gaussian(sigma=1 mag) assuming calib.zero
bounded drift: abs(delta) <= 0.1 mag assuming calib.zero
artifact response: FITS from "response.fits" axes rows_axis
measurement magnitudes"#,
    )
    .replace(
        "value numbers noise",
        "value numbers shared zp along response noise",
    )
}
fn systematic_case(src: &str, a: [f32; 2]) -> Case {
    // The photometry and dimensionless response can both be [1, 1].
    // Keep the measurements identifiable even in this degenerate control.
    fits_case(
        src,
        2,
        1,
        image_with_unit(&[2], [1., 1.], Some("mag")),
        image(&[1, 2], [1., 1.]),
        image(&[2, 2], [1., 0., 0., 1.]),
    )
    .with_artifact("response", image(&[2], a))
}

#[test]
fn copying_the_photometry_as_its_own_systematic_response_blocks_the_fit() {
    let result = systematic_case(&systematic_source(), [1., 1.])
        .with_artifact("response", image_with_unit(&[2], [1., 1.], Some("mag")))
        .check();
    result.assert_blocked("ladder", RefusalReason::CircularCalibration);
    assert!(!result.report.emitted.contains_key("ladder.h"));
}
#[test]
fn gls_minimizer_uses_the_same_covariance_as_chi_square() {
    use crate::support::rat;

    // All descriptions give V = [[2,-2],[-2,5]]. Its BLUE weights are [7,4]/11.
    let accept =
        r#"abs(q["five_log10_H0"] - 12 mag / 11) < 1e-8 mag and abs(chi2 - 9 / 11) < 1e-8"#;
    let src = systematic_source().replace("chi2 <= 3700", accept);
    let run = |src: &str, cov: [f32; 4], loading| {
        systematic_case(src, loading)
            .with_artifact("numbers", image(&[2], [0., 3.]))
            .with_artifact("covariance", image(&[2, 2], cov))
            .check()
    };
    let diagonal = [1., 0., 0., 1.];
    let loading = [1., -2.];
    let shared = run(&src, diagonal, loading);
    let alternate = run(&src, [1., -1., -1., 4.], [1., -1.]);
    let full = run(
        &src.replace("shared zp along response ", ""),
        [2., -2., -2., 5.],
        [0., 0.],
    );
    for r in [&shared, &alternate, &full] {
        r.assert_class("ladder", "compared");
        let lo = r.interval("ladder", "qhat.five_log10_H0").lo;
        let hi = r.interval("ladder", "qhat.five_log10_H0").hi;
        assert!(lo <= rat(12, 11) && rat(12, 11) <= hi);
        assert!(hi - lo < rat(1, 100_000_000));
    }
    let factor = &shared.report.emitted["ladder.h"];
    assert_eq!(factor.mean[0].lo, "3/2");
    assert_eq!(factor.cov_stat[0][0].lo, "1/2");
    assert_eq!(
        factor.nuisance_loadings.values().next().unwrap()[0].lo,
        "-1/2"
    );
    assert_eq!(factor.residual_constrained_systematics.len(), 1);
    run(&src.replace("12 mag / 11", "1.5 mag"), diagonal, loading)
        .assert_conflict("ladder", ConflictKind::CertifiedEnclosure);

    let boxed = src.replace(
        "noise gaussian(cov",
        "shared drift along ones noise gaussian(cov",
    );
    let boxed = run(&boxed, diagonal, loading);
    boxed.assert_class("ladder", "unresolved");
    let lo = boxed.interval("ladder", "qhat.five_log10_H0").lo;
    let hi = boxed.interval("ladder", "qhat.five_log10_H0").hi;
    assert!(lo <= rat(12, 11) - rat(1, 10) && rat(12, 11) + rat(1, 10) <= hi);
    assert!(hi - lo < rat(200_001, 1_000_000));
}
#[test]
fn shared_fit_summary_requires_zero_residual_response() {
    let src = systematic_source()
        + r#"
measurement later: phot.magnitude as mag {value 1 mag shared zp along ones noise gaussian(sigma=1 mag)}
theory flat {predict phot.magnitude = 1 mag}
compare common: ladder.h, later ~ flat accept chi2 <= 1 by gaussian_ldlt
"#;
    let r = systematic_case(&src, [1., -1.]).check();
    r.assert_clean();
    let f = r.assert_blocked("common", RefusalReason::UnknownDatasetDependence);
    assert!(format!("{:?}", f.disposition).contains("fit the original observations jointly"));
    let factor = &r.report.emitted["ladder.h"];
    assert_eq!(factor.residual_constrained_systematics.len(), 1);
    let pass = systematic_case(&src, [1., 1.]).check();
    pass.assert_class("common", "compared");
    let f = &pass.report.emitted["ladder.h"];
    assert!(f.residual_constrained_systematics.is_empty());
    assert_eq!(f.nuisance_loadings.values().next().unwrap()[0].lo, "1");
    let included = src
        .replace(
            " axes rows_axis, rows_axis",
            " axes rows_axis, rows_axis includes zp",
        )
        .replace("shared zp along response ", "");
    systematic_case(&included, [1., 1.])
        .check_expecting_diagnostics()
        .assert_code(Code::NuisanceDoubleCounted);
}
#[test]
fn propagated_factor_systematics_cancel_and_boxes_remain_bounded() {
    let src = systematic_source()
        + r#"
measurement other: Vector[rows_axis,mag] {value 2 mag shared zp along ones noise gaussian(sigma=1 mag)}
fit second: other ~ linear(design) as q emit(h: phot.magnitude = q["five_log10_H0"]) by validated_gls
compare cancel: ladder.h ~ second.h accept chi2 >= 1 by gaussian_ldlt
"#;
    let r = systematic_case(&src, [1., 1.]).check();
    r.assert_clean();
    r.assert_class("cancel", "compared");
    let boxed = systematic_source()
        .replace("shared zp along response", "shared drift along response")
        .replace("chi2 <= 3700", "chi2 <= 0.1");
    let bounded = systematic_case(&boxed, [1., -1.])
        .with_artifact("numbers", image(&[2], [0., 2.]))
        .check();
    bounded.assert_conflict("ladder", ConflictKind::CertifiedEnclosure);
    let invalid = boxed.replace(
        "noise gaussian(cov = covariance)",
        "noise gaussian(sigma = drift)",
    );
    systematic_case(&invalid, [1., 1.])
        .check_expecting_diagnostics()
        .assert_code(Code::BoundedInCovariance);
}

const STAGES: &str = r#"
artifact later_rows: Axes from "later.json"
artifact all_rows: Axes from "all.json"
artifact later_design: FITS from "later.fits" axes parameters, later_rows
artifact full_design: FITS from "full.fits" axes parameters, all_rows
measurement later: Vector[later_rows,mag] {value 4 mag shared zp along ones noise gaussian(sigma=1 mag)}
fit cal: later ~ linear(later_design)
    pin five_log10_H0 from ladder.h
    emit (h:phot.magnitude=q["five_log10_H0"])
    accept chi2 <= 7
    by validated_gls
fit joint_fit: magnitudes, later ~ linear(full_design)
    emit (h:phot.magnitude=q["five_log10_H0"])
    accept chi2 <= 7
    by validated_gls
"#;
fn stack_case(src: &str, weights: [f32; 2]) -> Case {
    systematic_case(src, weights)
        .with_artifact("later_rows", axis(&["row2"]))
        .with_artifact("all_rows", axis(&["row0", "row1", "row2"]))
        .with_artifact("later_design", image(&[1, 1], [1.]))
        .with_artifact("full_design", image(&[1, 3], [1., 1., 1.]))
}
#[test]
fn pin_matches_joint_and_refuses_insufficient_summaries() {
    let src = systematic_source() + STAGES;
    let r = stack_case(&src, [1., 1.]).check();
    r.assert_clean();
    for id in ["cal", "joint_fit"] {
        r.assert_class(id, "compared");
    }
    use crate::support::rat;
    let diff = r.interval("cal", "qhat.five_log10_H0").hi
        - r.interval("joint_fit", "qhat.five_log10_H0").lo;
    assert!(diff.abs() < rat(1, 1_000_000_000));
    assert_eq!(
        r.report.emitted["cal.h"].mean,
        r.report.emitted["joint_fit.h"].mean
    );
    assert_eq!(
        r.report.emitted["cal.h"].cov_stat,
        r.report.emitted["joint_fit.h"].cov_stat
    );
    assert_eq!(
        r.report.emitted["cal.h"].nuisance_loadings,
        r.report.emitted["joint_fit.h"].nuisance_loadings
    );
    let constrained = stack_case(&src, [1., -1.]).check();
    let f = constrained.assert_blocked("cal", RefusalReason::UnknownDatasetDependence);
    assert!(format!("{:?}", f.disposition).contains("upstream fit residuals constrain systematic"));
    let reverse = src.clone()
        + r#"
artifact projected_row: Axes from "h.json"
artifact projected_design: FITS from "H.fits" axes parameters, projected_row
fit downstream: later ~ linear(later_design)
    emit (h:phot.magnitude=q["five_log10_H0"]) by validated_gls
fit reverse: ladder.h ~ linear(projected_design) pin five_log10_H0 from downstream.h by validated_gls
"#;
    let reverse_case = stack_case(&reverse, [1., -1.])
        .with_artifact("projected_row", axis(&["h"]))
        .with_artifact("projected_design", image(&[1, 1], [1.]))
        .check();
    reverse_case.assert_blocked("reverse", RefusalReason::UnknownDatasetDependence);
    stack_case(&src.replace("chi2 <= 7", "chi2 <= 5"), [1., 1.])
        .check()
        .assert_conflict("cal", ConflictKind::CertifiedEnclosure);
}

#[test]
fn pin_stacking_gates() {
    let src = systematic_source() + STAGES;
    let split = src.replace(
        "pin five_log10_H0 from ladder.h",
        "pin five_log10_H0 from ladder.h\n pin five_log10_H0 from ladder",
    );
    stack_case(&split, [1., 1.])
        .check_expecting_diagnostics()
        .assert_code(Code::SplitFactorPin);
    let wrong = src
        .replace(
            "role phot.magnitude: mag",
            "role phot.magnitude: mag\nrole phot.other: mag",
        )
        .replace("h: phot.magnitude =", "h: phot.other =");
    stack_case(&wrong, [1., 1.])
        .check_expecting_diagnostics()
        .assert_code(Code::RoleMismatch);
    let overlap = src.replace(
        "value 4 mag shared",
        "derived from magnitudes value 4 mag shared",
    );
    stack_case(&overlap, [1., 1.])
        .check()
        .assert_blocked("cal", RefusalReason::UnknownDatasetDependence);
    let included = src
        .replace(
            " axes rows_axis, rows_axis",
            " axes rows_axis, rows_axis includes zp",
        )
        .replace("shared zp along response ", "");
    stack_case(&included, [1., 1.])
        .check_expecting_diagnostics()
        .assert_code(Code::NuisanceDoubleCounted);
    let conditioned = src
        .replace(
            "measurement magnitudes",
            "assumption regime.base: RegimeApproximation\ninference magnitudes",
        )
        .replace(
            "cov = covariance) }",
            "cov = covariance) conditioned on calibration requires regime.base valid when 0 < 1 }",
        )
        .replace(
            "accept chi2 <= 3700",
            "assuming regime.base\n accept chi2 <= 3700",
        );
    let c = stack_case(&conditioned, [1., 1.]).check();
    c.assert_class("ladder", "compared");
    c.assert_blocked("cal", RefusalReason::IncompatibleConditioning);
}

#[test]
#[ignore = "requires a public H0DN design/covariance replay under PLUMB_H0DN_DETAILS"]
fn published_h0dn_null_contrast() {
    let path = std::env::var_os("PLUMB_H0DN_DETAILS").expect("set PLUMB_H0DN_DETAILS");
    let raw: serde_json::Value = serde_json::from_slice(&std::fs::read(path).unwrap()).unwrap();
    let m = |key: &str| serde_json::from_value::<Vec<Vec<f64>>>(raw[key].clone()).unwrap();
    let c = m("covar");
    let x = m("coeffs");
    let y = serde_json::from_value::<Vec<f64>>(raw["yval"].clone()).unwrap();
    let (n, p) = (y.len(), x[0].len());
    assert_eq!((n, p), (255, 64));
    let doubles = |shape: &[usize], values: Vec<f64>| {
        let mut bytes = image(shape, std::iter::empty()).to_vec();
        bytes[90..93].copy_from_slice(b"-64");
        bytes.extend(values.into_iter().flat_map(f64::to_be_bytes));
        bytes.resize(bytes.len().div_ceil(2880) * 2880, 0);
        bytes
    };
    let design = (0..p)
        .flat_map(|j| x.iter().map(move |row| row[j]))
        .collect();
    let r = fits_case(
        FITS,
        n,
        p,
        doubles(&[n], y),
        doubles(&[p, n], design),
        doubles(&[n, n], c.into_iter().flatten().collect()),
    )
    .check();
    let f = r.assert_blocked("ladder", RefusalReason::NonPositiveDefiniteCovariance);
    assert!(f.measures.contains_key("nullspace.contrast"), "{f:?}");
    eprintln!(
        "H0DN contrast={} C residual={} design residual={}",
        f.measures["nullspace.contrast"],
        f.measures["nullspace.c_residual"],
        f.measures["nullspace.design_residual"]
    );
}

#[test]
fn imported_fit_projection_preserves_the_defining_module() {
    use plumb::syntax::span::FileId;
    let inputs = case(SOURCE);
    let lib = std::collections::BTreeMap::from([(
        "models".into(),
        SourceFile::with_id(FileId(1), "models.plumb", SOURCE),
    )]);
    let entry = SourceFile::new(
        "entry.plumb",
        r#"import models (ladder as published, phot.magnitude)
theory flat {predict phot.magnitude = 1 mag}
compare check_mb: published.M_B ~ flat accept chi2 < 1 by gaussian_ldlt
"#,
    );
    let r = plumb::check::check_with_modules(&[entry], &lib, &inputs.store());
    assert!(r.diagnostics.is_empty(), "{:?}", r.diagnostics);
    assert_eq!(
        r.findings["check_mb"].disposition.class_key(),
        "compared",
        "{:?}",
        r.findings
    );
    assert!(
        r.emitted
            .values()
            .any(|f| f.identity.contains_key("fit:models::ladder"))
    );
}

#[test]
fn h0dn_shape_rank183_projection() {
    let (n, r) = (255, 183);
    let reduced = |i: usize| if i < r { i } else { i - r };
    let src = FITS
        .replace(
            "measurement magnitudes",
            r#"artifact retained: Axes from "range.json"
artifact basis: FITS from "basis.fits" axes rows_axis, retained
measurement magnitudes"#,
        )
        .replace("  emit", "  projected by basis discard contrasts\n  emit");
    let ids = (0..r).map(|i| format!("r{i}")).collect::<Vec<_>>();
    let case = fits_case(
        &src,
        n,
        1,
        image(&[n], (0..n).map(|i| if i == r { 1.15 } else { 1. })),
        image(&[1, n], vec![1.; n]),
        image(
            &[n, n],
            (0..n * n).map(|k| f32::from(reduced(k / n) == reduced(k % n))),
        ),
    );
    let r = case
        .with_artifact(
            "retained",
            axis(&ids.iter().map(String::as_str).collect::<Vec<_>>()),
        )
        .with_artifact(
            "basis",
            image(
                &[n, r],
                (0..n * r).map(|k| f32::from(reduced(k / r) == k % r)),
            ),
        )
        .check();
    let f = r.assert_class("ladder", "compared");
    assert_eq!(f.measures["projection.rank"], "183");
    assert_eq!(f.measures["projection.null_dim"], "72");
    assert_eq!(f.measures["projection.null_contrast_count"], "1");
    assert_ne!(f.measures["projection.null_contrast_max"], "0");
    assert_eq!(f.measures["projection.null_design_sensitive"], "false");
    assert!(f.assumptions.contains("ladder::projected_by.basis"));
    assert_eq!(f.measures["dof"], "182");
}

/// A fit view whose rows keep their own units: `M_B` in mag and `flow` in km.
fn mixed_unit_source() -> String {
    SOURCE
        .replace(
            "role phot.magnitude: mag",
            "role phot.magnitude: mag\nrole geo.length: km",
        )
        .replace(
            "flow: phot.magnitude = q[\"M_B\"] - q[\"scale\"]",
            "flow: geo.length = q[\"scale\"]",
        )
}
fn mixed_unit_case(src: &str) -> Case {
    let mut params: serde_json::Value = serde_json::from_slice(&axis(&["M_B", "scale"])).unwrap();
    params["items"][1]["role"] = "geo.length".into();
    params["items"][1]["unit"] = "km".into();
    case(src).with_artifact("parameters", serde_json::to_vec(&params).unwrap())
}

#[test]
fn mixed_unit_fit_view_uses_each_emitted_role() {
    let r = mixed_unit_case(
        &(mixed_unit_source()
            + r#"
theory flat {predict phot.magnitude = 1 mag predict geo.length = 0 m}
theory shifted {predict phot.magnitude = 1 mag predict geo.length = 1000 m}
compare both: ladder.summary ~ flat accept chi2 < 1 by gaussian_ldlt
compare mixed_shift: ladder.summary ~ shifted accept chi2 < 1 by gaussian_ldlt
"#),
    )
    .check();
    r.assert_clean();
    r.assert_class("both", "compared");
    r.assert_conflict("mixed_shift", ConflictKind::CertifiedEnclosure);
}

#[test]
fn a_theory_shift_on_a_mixed_unit_fit_view_uses_the_row_unit() {
    // chi2 = 5 r^2 on the km row: a 100 m box around 50 m passes, a 2.5 km box around 3 km
    // leaves r >= 0.5 km.
    let r = mixed_unit_case(
        &(mixed_unit_source()
            + r#"
assumption numeric.length_model: NumericalApproximation "The length surrogate stays within its error."
bounded near_error: abs(delta) <= 100 m assuming numeric.length_model
bounded far_error: abs(delta) <= 2500 m assuming numeric.length_model
bounded open_error: abs(delta) <= inf assuming numeric.length_model
theory near {predict phot.magnitude = 1 mag predict geo.length = 50 m shared near_error along 1}
theory far {predict phot.magnitude = 1 mag predict geo.length = 3000 m shared far_error along 1}
theory unbounded {predict phot.magnitude = 1 mag predict geo.length = 50 m shared open_error along 1}
compare within_box: ladder.summary ~ near accept chi2 < 1 by gaussian_ldlt
compare beyond_box: ladder.summary ~ far accept chi2 < 1 by gaussian_ldlt
compare unbounded_box: ladder.summary ~ unbounded accept chi2 < 1 by gaussian_ldlt
"#),
    )
    .check();
    r.assert_clean();
    r.assert_class("within_box", "compared");
    r.assert_conflict("beyond_box", ConflictKind::CertifiedEnclosure);
    assert_eq!(
        r.interval("beyond_box", "chi2").lo,
        crate::support::rat(5, 4)
    );
    r.assert_class("unbounded_box", "unresolved");
}
#[test]
fn a_theory_shift_pools_with_the_same_systematic_on_a_fit_factor() {
    use crate::support::rat;
    let theories = |magnitude: &str, extra: &str| {
        format!(
            "theory same {{predict phot.magnitude = {magnitude} shared drift along 1{extra}}}\n\
             theory opposite {{predict phot.magnitude = {magnitude} shared drift along -1{extra}}}\n"
        )
    };
    // h = 1 mag with variance 1/2 and a drift response of 0.1 mag: the same shift cancels
    // exactly, the opposite one doubles.
    let scalar = systematic_source()
        .replace("shared zp along response", "shared drift along response")
        + &theories("1.5 mag", "")
        + r#"
measurement wrapped: phot.magnitude { value ladder.h }
compare factor_same: ladder.h ~ same accept chi2 < 1 by gaussian_ldlt
compare factor_opposite: ladder.h ~ opposite accept chi2 < 1 by gaussian_ldlt
compare wrapped_same: wrapped ~ same accept chi2 < 1 by gaussian_ldlt
compare wrapped_opposite: wrapped ~ opposite accept chi2 < 1 by gaussian_ldlt
"#;
    let scalar = systematic_case(&scalar, [1., 1.]).check();
    // On the mag and km view the drift moves M_B alone and chi2 = 3 r^2.
    let view = mixed_unit_source().replace(
        "noise gaussian(sigma = 1 mag)",
        "shared drift along 1 noise gaussian(sigma = 1 mag)",
    ) + &theories("1.3 mag", " predict geo.length = 0 m")
        + r#"
assumption calib.zero: CalibrationAndInstrument
bounded drift: abs(delta) <= 0.1 mag assuming calib.zero
compare view_same: ladder.summary ~ same accept chi2 < 1 by gaussian_ldlt
compare view_opposite: ladder.summary ~ opposite accept chi2 < 1 by gaussian_ldlt
"#;
    let view = mixed_unit_case(&view).check();
    for (checked, name, lo, hi) in [
        (&scalar, "factor_same", rat(1, 2), rat(1, 2)),
        (&scalar, "factor_opposite", rat(9, 50), rat(49, 50)),
        (&scalar, "wrapped_same", rat(1, 2), rat(1, 2)),
        (&scalar, "wrapped_opposite", rat(9, 50), rat(49, 50)),
        (&view, "view_same", rat(27, 100), rat(27, 100)),
        (&view, "view_opposite", rat(3, 100), rat(3, 4)),
    ] {
        checked.assert_class(name, "compared");
        assert_eq!(checked.interval(name, "chi2").lo, lo, "{name}");
        assert_eq!(checked.interval(name, "chi2").hi, hi, "{name}");
    }
}
#[test]
fn scalar_fit_design_converts_axis_units() {
    let src = r#"role geo.length: m
artifact rows_axis: Axes from "rows.json"
artifact parameters: Axes from "params.json"
artifact design: CSV layout matrix from "design.csv" axes parameters, rows_axis
measurement point: geo.length as m {value 2000 m noise gaussian(sigma=10 m)}
fit result: point ~ linear(design) emit(t:geo.length=q["p"]) accept q["p"] == 2 km by validated_gls"#;
    let ax = |id: &str| {
        serde_json::to_vec(&serde_json::json!({"schema_version":"plumb.axis_manifest/v1","id":"manifest","items":[{"id":id,"role":"geo.length","unit":"km","coordinate":""}]})).unwrap()
    };
    let r = Case::inline("units.plumb", src)
        .with_artifact("parameters", ax("p"))
        .with_artifact("rows_axis", ax("point"))
        .with_artifact("design", b"1\n".to_vec())
        .check();
    r.assert_clean();
    r.assert_class("result", "compared");
    assert_eq!(r.report.emitted["result.t"].mean[0].lo, "2000");
}

#[test]
fn fit_emissions_preserve_parsec_powers() {
    let case = |output_unit: &str, limit: u8| {
        let src = format!(
            r#"
role geo.distance: kpc
role geo.output: {output_unit}
artifact rows_axis: Axes from "rows.json"
artifact parameters: Axes from "params.json"
artifact design: CSV layout matrix from "design.csv" axes parameters, rows_axis
measurement point: geo.distance as kpc {{value 2 kpc noise gaussian(sigma=1 kpc)}}
fit result: point ~ linear(design) emit(t:geo.output=q["p"]) by validated_gls
theory zero {{predict geo.output = 0 {output_unit}}}
compare check_distance: result.t ~ zero accept chi2 <= {limit} by gaussian_ldlt
"#
        );
        let ax = |id: &str| {
            serde_json::to_vec(&serde_json::json!({"schema_version":"plumb.axis_manifest/v1","id":"manifest","items":[{"id":id,"role":"geo.distance","unit":"kpc","coordinate":""}]})).unwrap()
        };
        Case::inline("units.plumb", &src)
            .with_artifact("parameters", ax("p"))
            .with_artifact("rows_axis", ax("point"))
            .with_artifact("design", b"1\n".to_vec())
    };
    let pass = case("pc", 4).check();
    pass.assert_class("check_distance", "compared");
    assert_eq!(pass.report.emitted["result.t"].mean[0].lo, "2000");
    assert_eq!(pass.report.emitted["result.t"].cov_stat[0][0].lo, "1000000");
    case("pc", 3)
        .check()
        .assert_class("check_distance", "conflict");
    case("m", 4)
        .check_expecting_diagnostics()
        .assert_code(Code::NonAffineEmission);
}

#[test]
fn projected_fit_certifies_the_covariance_before_masking_rows() {
    let src = FITS
        .replace(
            "measurement magnitudes",
            r#"
artifact basis: FITS from "basis.fits" axes rows_axis, rank_axis
artifact rank_axis: Axes from "rank.json"
artifact flags: FITS from "flags.fits" axes rows_axis
measurement magnitudes"#,
        )
        .replace(
            "cov = covariance) }",
            "cov = covariance) select mask covariate flags > 0 mag }",
        )
        .replace("  emit", "  projected by basis\n  emit");
    let run = |last_variance: f32, budget: &str| {
        fits_case(
            &src.replace("chi2 <= 3700", budget),
            3,
            1,
            image(&[3], [2., 2., 0.]),
            image(&[1, 3], [1., 1., 1.]),
            image(&[3, 3], [1., 1., 0., 1., 1., 0., 0., 0., last_variance]),
        )
        .with_artifact("flags", image(&[3], [1., 1., 0.]))
        .with_artifact("rank_axis", axis(&["common"]))
        .with_artifact("basis", image(&[3, 1], [1., 1., 0.]))
        .check()
    };
    run(1., "q[\"five_log10_H0\"] == 2 mag").assert_class("ladder", "compared");
    run(1., "q[\"five_log10_H0\"] < 2 mag")
        .assert_conflict("ladder", ConflictKind::CertifiedEnclosure);
    run(-1., "chi2 <= 3700").assert_blocked("ladder", RefusalReason::NonPositiveDefiniteCovariance);
}

const FACTOR_CERTIFICATE: &str = r#"
role phot.magnitude: mag
artifact prior_rows: Axes from "prior.json"
artifact later_rows: Axes from "later.json"
artifact params: Axes from "params.json"
artifact prior_design: CSV layout matrix from "prior.csv" axes params, prior_rows
artifact later_design: CSV layout matrix from "later.csv" axes params, later_rows
measurement prior: phot.magnitude {value 0 mag noise gaussian(sigma = 1 mag)}
measurement later: phot.magnitude {value 4 mag noise gaussian(sigma = 1 mag)}
fit source: prior ~ linear(prior_design)
  valid p in [-1 mag, 5 mag]
  emit (p: phot.magnitude = q["p"])
  by validated_gls
fit stacked: later ~ linear(later_design)
  pin p from source.p
  emit (p: phot.magnitude = q["p"])
  accept chi2 <= 8
  by validated_gls
"#;

fn certificate_case(src: &str) -> Case {
    Case::inline("factor.plumb", src)
        .with_artifact("prior_rows", axis(&["prior"]))
        .with_artifact("later_rows", axis(&["later"]))
        .with_artifact("params", axis(&["p"]))
        .with_artifact("prior_design", b"1\n".to_vec())
        .with_artifact("later_design", b"1\n".to_vec())
}

#[test]
fn exact_factor_certificate_survives_pin_and_serialization() {
    use plumb::domain::{ExecutionState, Factor, Receipt};
    use plumb::evidence::{ReceiptMetadata, build_receipt};
    let result = certificate_case(FACTOR_CERTIFICATE).check();
    result.assert_clean().assert_class("stacked", "compared");
    let expected = serde_json::json!({"lo": "-1", "hi": "5", "unit": "mag"});
    for name in ["source.p", "stacked.p"] {
        let factor = &result.report.emitted[name];
        let json = serde_json::to_value(factor).unwrap();
        assert_eq!(json["validity_domain"]["p"], expected);
        assert_eq!(
            json["gaussianity_defect_bound"],
            serde_json::json!({"lo":"0","hi":"0"})
        );
        assert_eq!(
            serde_json::from_value::<Factor>(json.clone()).unwrap(),
            *factor
        );
        for path in [
            &["unexpected"][..],
            &["validity_domain", "p", "unexpected"][..],
            &["gaussianity_defect_bound", "unexpected"][..],
        ] {
            let mut invalid = json.clone();
            let mut at = &mut invalid;
            for key in path {
                at = &mut at[key];
            }
            *at = serde_json::json!(true);
            assert!(serde_json::from_value::<Factor>(invalid).is_err());
        }
        let mut missing = json;
        missing
            .as_object_mut()
            .unwrap()
            .remove("gaussianity_defect_bound");
        assert!(serde_json::from_value::<Factor>(missing).is_err());
    }
    let receipt = build_receipt(
        ReceiptMetadata {
            workspace_lock_sha256: None,
            audit: None,
            predecessor_attempt_id: None,
            target: "factor.plumb".into(),
            std_lock_sha256: "a".repeat(64),
            inputs_sha256: "b".repeat(64),
            execution: ExecutionState::Completed,
        },
        result.report.to_audit_body(None),
    )
    .unwrap();
    let bytes = serde_json::to_vec(&receipt).unwrap();
    assert_eq!(serde_json::from_slice::<Receipt>(&bytes).unwrap(), receipt);
    let markdown = plumb::report::render_markdown(&receipt);
    assert!(markdown.contains("Validity of `p` is [-1, 5] mag"));
    assert!(markdown.contains("Gaussianity defect in χ² is [0, 0]"));
}

#[test]
fn stacking_widens_chi_square_and_propagates_defect() {
    use crate::support::rat;
    for (budget, class) in [
        (5, "conflict"),
        (7, "unresolved"),
        (9, "unresolved"),
        (10, "compared"),
    ] {
        let src = FACTOR_CERTIFICATE
            .replace("valid p", "defect <= 2\n  valid p")
            .replace("chi2 <= 8", &format!("chi2 <= {budget}"));
        let result = certificate_case(&src).check();
        result.assert_no_errors().assert_class("stacked", class);
        assert_eq!(
            result.interval("stacked", "chi2_min"),
            crate::support::Interval::new(rat(6, 1), rat(10, 1))
        );
        assert_eq!(
            result.interval("stacked", "surrogate_qhat.p"),
            crate::support::Interval::new(rat(2, 1), rat(2, 1))
        );
        assert!(!result.finding("stacked").measures.contains_key("qhat.p"));
        if class == "compared" {
            let factor = &result.report.emitted["stacked.p"];
            assert_eq!(factor.gaussianity_defect_bound.as_ref().unwrap().hi, "2");
            assert!(factor.assumptions.contains("source::defect"));
        }
        let file = SourceFile::new("factor.plumb", &src);
        let formatted = format(&parse(&file).module, &file);
        let second = SourceFile::new("factor.plumb", &formatted);
        assert_eq!(format(&parse(&second).module, &second), formatted);
        assert_eq!(
            result.report.ir_sha256,
            certificate_case(&formatted).check().report.ir_sha256
        );
    }
}

#[test]
fn a_fits_own_defect_widens_its_verdict_and_disqualifies_coordinate_checks() {
    use crate::support::rat;
    let source =
        FACTOR_CERTIFICATE.replace("pin p from source.p", "pin p from source.p\n  defect <= 2");
    for (accept, class) in [
        ("chi2 <= 5", "conflict"),
        ("chi2 <= 7", "unresolved"),
        ("chi2 <= 9", "unresolved"),
        ("chi2 <= 10", "compared"),
        ("(let q = 123 mag in q) == 123 mag", "compared"),
        (r#"q["p"] == 2 mag"#, "unresolved"),
        (r#"(let q = 123 mag in q["p"]) == 2 mag"#, "unresolved"),
        (r#"(let q = 123 mag in q["p"]) == 3 mag"#, "unresolved"),
    ] {
        let src = source.replace("chi2 <= 8", accept);
        let result = certificate_case(&src).check();
        result.assert_no_errors().assert_class("stacked", class);
        assert_eq!(
            result.interval("stacked", "chi2_min"),
            crate::support::Interval::new(rat(6, 1), rat(10, 1))
        );
        if class == "compared" {
            let factor = &result.report.emitted["stacked.p"];
            assert_eq!(factor.gaussianity_defect_bound.as_ref().unwrap().hi, "2");
            assert_eq!(factor.chi2_min.lo, "6");
            assert_eq!(factor.chi2_min.hi, "10");
        }
    }
    let shadowed =
        FACTOR_CERTIFICATE.replace("chi2 <= 8", r#"(let q = 123 mag in q["p"]) == 2 mag"#);
    certificate_case(&shadowed)
        .check()
        .assert_no_errors()
        .assert_class("stacked", "unassessed");
    let result = certificate_case(
        &source
            .replace("valid p", "defect <= 1\n  valid p")
            .replace("chi2 <= 8", "chi2 <= 11"),
    )
    .check();
    result.assert_class("stacked", "compared");
    assert_eq!(
        result.interval("stacked", "chi2_min"),
        crate::support::Interval::new(rat(5, 1), rat(11, 1))
    );
    assert_eq!(
        result.report.emitted["stacked.p"]
            .gaussianity_defect_bound
            .as_ref()
            .unwrap()
            .hi,
        "3"
    );
}

#[test]
fn pins_refuse_outside_and_uncertified_domains() {
    for (upstream, downstream, class) in [
        ("[-1 mag, 1 mag]", "", "blocked"),
        ("[-1 mag, 5 mag]", "valid p in [6 mag, 8 mag]", "blocked"),
        ("[-1 mag, 5 mag]", "valid p in [1 mag, 6 mag]", "blocked"),
        ("[-1 mag, 5 mag]", "valid p in [1 mag, 4 mag]", "compared"),
    ] {
        let src = FACTOR_CERTIFICATE
            .replace("[-1 mag, 5 mag]", upstream)
            .replace(
                "pin p from source.p",
                &format!("pin p from source.p\n  {downstream}"),
            );
        let result = certificate_case(&src).check();
        let finding = result.assert_class("stacked", class);
        if class == "blocked" {
            result.assert_blocked_by("stacked", RefusalReason::DomainViolation, "source.p");
        }
        if class == "blocked" && !downstream.is_empty() {
            assert!(format!("{:?}", finding.disposition).contains("declared validity of `p`"));
        }
        if class != "compared" {
            assert!(format!("{:?}", finding.disposition).contains("axis `p`"));
            assert!(!result.report.emitted.contains_key("stacked.p"));
        }
    }
    let source = SOURCE.replace(
        "view summary",
        "valid scale in [-1 mag, 1 mag]\n  view summary",
    );
    let result = case(
        &(source
            + r#"
theory nominal { predict phot.magnitude = 1 mag }
compare projected: ladder.M_B ~ nominal accept chi2 <= 1 by gaussian_ldlt
"#),
    )
    .check();
    let finding =
        result.assert_blocked_by("projected", RefusalReason::DomainViolation, "ladder.M_B");
    let disposition = format!("{:?}", finding.disposition);
    assert!(disposition.contains("restricted design coordinates `scale`"));
    assert!(disposition.contains("Use a view with an axis"));
    assert!(
        result.report.emitted["ladder.M_B"]
            .gaussianity_defect_bound
            .is_none()
    );
}

#[test]
fn certificate_declarations_require_exact_ordered_bounds_in_the_right_units() {
    for (from, to, code) in [
        ("[-1 mag, 5 mag]", "[-1 km, 5 mag]", Code::DimensionMismatch),
        ("[-1 mag, 5 mag]", "[5 mag, -1 mag]", Code::InvalidFitBound),
        ("valid p", "defect <= -1\n  valid p", Code::InvalidFitBound),
        (
            "valid p",
            "defect <= 2 mag\n  valid p",
            Code::DimensionMismatch,
        ),
    ] {
        certificate_case(&FACTOR_CERTIFICATE.replace(from, to))
            .check_expecting_diagnostics()
            .assert_code(code);
    }
}

#[test]
fn defect_declarations_require_linear_fits_with_emissions() {
    let base = r#"
role phot.magnitude: mag
artifact prior_rows: Axes from "prior.json"
artifact params: Axes from "params.json"
artifact prior_design: CSV layout matrix from "prior.csv" axes params, prior_rows
measurement prior: phot.magnitude {value 0 mag noise gaussian(sigma = 1 mag)}
theory nominal { predict phot.magnitude = 0 mag }
"#;
    for model in [
        "nominal emit (p: phot.magnitude = 0 mag)",
        "linear(prior_design)",
    ] {
        let result = Case::inline(
            "factor.plumb",
            &format!("{base}\nfit source: prior ~ {model} defect <= 2 by validated_gls"),
        )
        .with_artifact("prior_rows", axis(&["prior"]))
        .with_artifact("params", axis(&["p"]))
        .with_artifact("prior_design", b"1\n".to_vec())
        .check_expecting_diagnostics();
        let diagnostic = result.assert_code_at(Code::MethodGoalMismatch, "defect <= 2");
        assert!(
            diagnostic
                .message
                .contains("requires a linear fit with an emission")
        );
        assert!(
            diagnostic
                .help
                .iter()
                .any(|help| help.contains("`emit (...)`"))
        );
    }
}

#[test]
fn comparisons_check_factor_domains_and_budgets() {
    let src = FACTOR_CERTIFICATE.replace("valid p", "defect <= 2\n  valid p")
        + r#"
theory point {
  param p: mag
  predict phot.magnitude = p
}
compare fixed_pass: source.p ~ point at p = 2 mag accept chi2 <= 6 by gaussian_ldlt
compare fixed_straddle: source.p ~ point at p = 2 mag accept chi2 <= 5 by gaussian_ldlt
compare fixed_conflict: source.p ~ point at p = 2 mag accept chi2 <= 1 by gaussian_ldlt
compare fixed_outside: source.p ~ point at p = 6 mag accept chi2 <= 50 by gaussian_ldlt
compare fixed_near_zero: source.p ~ point at p = 0 mag accept chi2 >= 0 by gaussian_ldlt
compare graph_pass: source.p ~ point at p in [1 mag, 3 mag] accept chi2 <= 6 by consistency_graph
compare graph_straddle: source.p ~ point at p = 2 mag accept chi2 <= 5 by consistency_graph
compare graph_conflict: source.p ~ point at p in [2 mag, 3 mag] accept chi2 <= 1 by consistency_graph
compare graph_outside: source.p ~ point at p in [6 mag, 7 mag] accept chi2 <= 50 by consistency_graph
compare graph_crossing: source.p ~ point at p in [4 mag, 7 mag] accept chi2 <= 50 by consistency_graph
compare graph_block_straddle: source.p, later ~ point
  at p = 2 mag accept chi2 <= 10, source.p.chi2 <= 5 by consistency_graph
"#;
    let result = certificate_case(&src).check();
    result.assert_no_errors();
    for prefix in ["fixed", "graph"] {
        result.assert_class(&format!("{prefix}_pass"), "compared");
        result.assert_class(&format!("{prefix}_straddle"), "unresolved");
        result.assert_conflict(
            &format!("{prefix}_conflict"),
            ConflictKind::CertifiedEnclosure,
        );
        result.assert_blocked_by(
            &format!("{prefix}_outside"),
            RefusalReason::DomainViolation,
            "source.p",
        );
    }
    result.assert_class("graph_crossing", "unresolved");
    result.assert_class("graph_block_straddle", "unresolved");
    result.assert_class("fixed_near_zero", "unresolved");

    let bounded = src.replace(
        "value 4 mag noise",
        "value 4 mag bounded offset: abs(delta) <= 1 mag along 1 noise",
    ) + r#"
compare shared_pass: source.p, later ~ point
  at p = 2 mag accept chi2 <= 8, source.p.chi2 <= 6 by consistency_graph
compare shared_conflict: source.p, later ~ point
  at p = 2 mag accept chi2 <= 2 by consistency_graph
"#;
    let result = certificate_case(&bounded).check();
    result.assert_no_errors();
    result.assert_class("shared_pass", "compared");
    result.assert_class("graph_block_straddle", "unresolved");
    result.assert_conflict("shared_conflict", ConflictKind::CertifiedEnclosure);
}

#[test]
fn a_factor_defect_does_not_cover_cross_covariance() {
    let src = FACTOR_CERTIFICATE.to_owned()
        + r#"
correlated pair: source.p, later cov 0.5 mag^2
theory point { predict phot.magnitude = 2 mag }
compare joint: source.p, later ~ point accept chi2 <= 10 by gaussian_ldlt
"#;
    for defect in [0, 2] {
        let result =
            certificate_case(&src.replace("valid p", &format!("defect <= {defect}\n  valid p")))
                .check();
        result.assert_no_errors();
        for name in ["stacked", "joint"] {
            result.assert_blocked_by(name, RefusalReason::UnknownDatasetDependence, "source.p");
        }
    }
}

#[test]
fn equivalent_views_cannot_hide_cross_covariance_from_pins_or_comparisons() {
    use crate::support::rat;
    let source = FACTOR_CERTIFICATE
        .replace(
            "fit source: prior ~ linear(prior_design)",
            "fit source: prior ~ linear(prior_design)\n  defect <= 1\n  view twin(p)",
        )
        .replace("pin p from source.p", "pin p from source.twin")
        + r#"
artifact joint_rows: Axes from "joint_rows.json"
artifact joint_design: CSV layout matrix from "joint.csv" axes params, joint_rows
theory point { predict phot.magnitude = 2 mag }
"#;
    for (cov, budget, expected, exact) in [
        ("0.5", 10, "conflict", rat(16, 1)),
        ("-0.5", 6, "compared", rat(16, 3)),
    ] {
        let src = source.replace("chi2 <= 8", &format!("chi2 <= {budget}"))
            + &format!(
                r#"
compare joint: source.twin, later ~ point accept chi2 <= {budget} by gaussian_ldlt
compare graph_joint: source.twin, later ~ point accept chi2 <= {budget} by consistency_graph
"#
            );
        let run = |src: &str| {
            certificate_case(src)
                .with_artifact("joint_rows", axis(&["prior", "later"]))
                .with_artifact("joint_design", b"1,1\n".to_vec())
                .check()
        };
        let independent = run(&src);
        let independent_class = if expected == "conflict" {
            "compared"
        } else {
            "conflict"
        };
        for name in ["stacked", "joint", "graph_joint"] {
            independent.assert_class(name, independent_class);
        }
        for endpoint in ["source.p", "prior"] {
            let mut src =
                src.clone() + &format!("\ncorrelated pair: {endpoint}, later cov {cov} mag^2\n");
            if endpoint == "prior" {
                src += &format!(
                    "fit original: prior, later ~ linear(joint_design) accept chi2 <= {budget} by validated_gls\n"
                );
            }
            let result = run(&src);
            result.assert_no_errors();
            for name in ["stacked", "joint", "graph_joint"] {
                let finding = result.assert_blocked(name, RefusalReason::UnknownDatasetDependence);
                assert!(format!("{:?}", finding.disposition).contains("cross covariance `pair`"));
            }
            if endpoint == "prior" {
                result.assert_class("original", expected);
                assert_eq!(result.interval("original", "chi2_min").lo, exact);
            }
        }
    }
}

#[test]
fn a_lossy_nuisance_projection_has_no_gaussianity_defect_certificate() {
    use crate::support::rat;
    let src = systematic_source()
        .replace("  emit", "  valid five_log10_H0 in [-1 mag, 5 mag]\n  emit")
        + r#"
theory nominal { predict phot.magnitude = 0 mag }
measurement wrapped: phot.magnitude { value ladder.h }
compare original: magnitudes ~ nominal accept chi2 <= 3 by gaussian_ldlt
compare projected_summary: ladder.h ~ nominal accept chi2 <= 3 by gaussian_ldlt
compare wrapped_summary: wrapped ~ nominal accept chi2 <= 3 by gaussian_ldlt
"#;
    // At zero the raw chi-square is 2²/5 + 2². The factor alone would use
    // mean 2 and variance 1/2 + 1, giving 8/3 and the opposite verdict.
    let result = systematic_case(&src, [2., 0.])
        .with_artifact("numbers", image(&[2], [2., 2.]))
        .check();
    result.assert_no_errors();
    result.assert_conflict("original", ConflictKind::DeclaredBudgetExceeded);
    result.assert_measure("original", "chi2", rat(24, 5));
    let factor = &result.report.emitted["ladder.h"];
    assert!(factor.gaussianity_defect_bound.is_none());
    assert!(factor.validity_domain.contains_key("h"));
    let nuisance = factor.residual_constrained_systematics.first().unwrap();
    assert!(nuisance.ends_with("::zp"));
    for name in ["projected_summary", "wrapped_summary"] {
        let finding =
            result.assert_blocked_by(name, RefusalReason::UnknownDatasetDependence, nuisance);
        let disposition = format!("{:?}", finding.disposition);
        assert!(disposition.contains(&format!("retains the dependence on `{nuisance}`")));
    }
}
