use super::*;
use plumb::check::check;

pub(super) fn axis(store: &mut MemoryStore, path: &str, rows: &[(&str, &str, &str)]) -> String {
    let items = rows
        .iter()
        .map(|(id, role, coord)| json!({"id": id, "role": role, "unit":"m", "coordinate":coord}))
        .collect::<Vec<_>>();
    let manifest =
        json!({"schema_version":"plumb.axis_manifest/v1", "id":"readings", "items":items});
    store.insert_hashed(path, serde_json::to_vec(&manifest).unwrap())
}

pub(super) fn evaluate(src: &str, store: &MemoryStore) -> Report {
    check(&[SourceFile::new("entry.plumb", src)], store)
}

pub(super) fn score(report: &Report, ids: &[&str], class: &str, chi2: &str) {
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    for id in ids {
        let f = &report.findings[*id];
        assert_eq!(f.disposition.class_key(), class, "{f:?}");
        let m = f
            .measures
            .get("chi2")
            .or_else(|| f.measures.get("chi2_min"))
            .unwrap_or_else(|| panic!("{f:?}"));
        if let Some(bounds) = m.as_interval() {
            assert_eq!(
                (bounds.lo.as_str(), bounds.hi.as_str()),
                (chi2, chi2),
                "{f:?}"
            );
        } else {
            assert_eq!(m.as_str(), Some(chi2), "{f:?}");
        }
    }
}

const FIT: &str = r#"
artifact design: CSV layout matrix from "design.csv" axes samples, samples
fit summary: observed ~ linear(design) as q
  emit (near: demo.length = q["release/A"], far: demo.length = q["release/B"])
  view reverse(far, near)
  view single(near)
  by validated_gls
"#;

pub(super) fn fit_data(rows: [&str; 2]) -> MemoryStore {
    let mut store = data(rows);
    store.insert_hashed("design.csv", b"1,0\n0,1\n".to_vec());
    store
}

#[test]
fn refitting_a_view_preserves_row_order_but_compares_named_coordinates_exactly() {
    let src = format!(
        r#"
role lab.radius: m
{DATA}
{FIT}
artifact later: Axes from "later.json"
artifact another_design: CSV layout matrix from "later.csv" axes later, later
fit refit: summary.reverse ~ linear(another_design)
  emit (near: demo.length = q["near"], far: demo.length = q["far"])
  by validated_gls
theory model {{ predict demo.length(z, R) = z * 1 m }}
{CHECK}
"#
    )
    .replace("z: epoch.redshift", "z: epoch.redshift, R: lab.radius")
    .replace("observed ~ model", "refit ~ model");
    let run = |src: &str, coords: [&str; 2], ids: [&str; 2]| {
        let mut store = fit_data(["z=1/2, R=500 m", "z=3, R=2 km"]);
        axis(
            &mut store,
            "later.json",
            &[
                (ids[0], "demo.length", coords[0]),
                (ids[1], "demo.length", coords[1]),
            ],
        );
        store.insert_hashed("later.csv", b"1,0\n0,1\n".to_vec());
        evaluate(src, &store)
    };
    let equivalent = ["R=2000 m, z=3.0", "R=0.5 km, z=0.5"];
    let order = ["far", "near"];
    score(
        &run(&src, equivalent, order),
        &["point", "joint"],
        "compared",
        "0",
    );
    score(
        &run(&src.replace("z * 1 m", "z * 2 m"), equivalent, order),
        &["point", "joint"],
        "conflict",
        "37/4",
    );
    for (coords, ids) in [
        (
            ["R=2000 m, z=3.0000000000000000000001", equivalent[1]],
            order,
        ),
        ([equivalent[0], "R=0.5 m, z=0.5"], order),
        (equivalent, ["near", "far"]),
        ([equivalent[1], equivalent[0]], ["near", "far"]),
    ] {
        diagnostic(
            &run(&src, coords, ids),
            Code::ArtifactShapeMismatch,
            "observation axis",
        );
    }
}

pub(super) fn axis_refusal(report: &Report, ids: &[&str]) {
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    for id in ids {
        let f = &report.findings[*id];
        assert!(
            matches!(
                f.disposition,
                Disposition::Blocked {
                    reason: RefusalReason::AxisMismatch,
                    ..
                }
            ),
            "{f:?}"
        );
    }
}

#[test]
fn observed_and_predicted_axes_resolve_in_their_own_modules() {
    let observer = r#"
role epoch.redshift
role demo.length: m
artifact samples: Axes from "axis.json" coordinates (z: epoch.redshift)
measurement observed: Vector[samples, m] { value 0.5 m noise gaussian(sigma = 1 m) }
"#;
    let src = r#"
import observer (observed, demo.length, epoch.redshift as Z)
role epoch.scale_factor
artifact predicted: Axes from "axis.json" coordinates (z: Z)
prediction reference: Vector[predicted, m] { value 0.5 m derived from benchmark.reference }
compare point: observed ~ reference accept chi2 <= 1 by gaussian_ldlt
compare bound: observed ~ reference accept chi2 <= 1 by bounded_gaussian
"#;
    let run = |entry: &str| run_modules(entry, ["z=1/2", "z=3"], &[("observer", observer)]);
    let ids = ["point", "bound"];
    score(&run(src), &ids, "compared", "0");
    score(&run(&src.replace("0.5 m", "3 m")), &ids, "conflict", "25/2");
    axis_refusal(
        &run(&src.replace("(z: Z)", "(z: epoch.scale_factor)")),
        &ids,
    );
    let shadowed = src
        .replace("observed, demo.length, ", "observed, ")
        .replace("role epoch.scale_factor", "role demo.length: m");
    diagnostic(
        &run(&shadowed),
        Code::RoleMismatch,
        "to match the observation",
    );
}

#[test]
fn shared_release_rows_compare_roles_within_the_defining_module() {
    let observer = r#"
role epoch.redshift
role demo.length: m
release survey: "The complete observation"
artifact samples: Axes from "axis.json" release survey coordinates (z: epoch.redshift)
measurement observed: Vector[samples, m] { value 0.5 m noise gaussian(sigma = 1 m) }
"#;
    let src = r#"
import observer (observed, survey as shared_release, demo.length, epoch.redshift as Z)
role epoch.scale_factor
artifact projection: Axes from "axis.json" release shared_release coordinates (z: Z)
theory model { predict demo.length = 0.5 m }
compare point: observed ~ model accept chi2 <= 1 by gaussian_ldlt
"#;
    let run = |entry: &str| run_modules(entry, ["z=1/2", "z=3"], &[("observer", observer)]);
    score(&run(src), &["point"], "compared", "0");
    score(
        &run(&src.replace("0.5 m", "3 m")),
        &["point"],
        "conflict",
        "25/2",
    );
    diagnostic(
        &run(&src.replace("(z: Z)", "(z: epoch.scale_factor)")),
        Code::ReleaseRowConflict,
        "inconsistent release row",
    );
}

pub(super) const THREE: &[&str] = &["point", "bound", "joint"];

#[test]
fn cross_covariance_matches_the_roles_and_locations_of_both_axes() {
    let source = r#"
role epoch.redshift
role epoch.scale_factor
role demo.length: m
role demo.other: m
artifact first_rows: Axes from "a.json" coordinates (z: epoch.redshift)
artifact second_rows: Axes from "b.json" coordinates (z: epoch.redshift)
artifact matrix_rows: Axes from "rows.json" coordinates (z: epoch.redshift)
artifact matrix_cols: Axes from "cols.json" coordinates (z: epoch.redshift)
artifact coupled: CSV layout matrix from "cross.csv" axes matrix_rows, matrix_cols
measurement first: Vector[first_rows, m] { value 1 m noise gaussian(sigma = 1 m) }
measurement second: Vector[second_rows, m] { value 1 m noise gaussian(sigma = 1 m) }
correlated errors: first, second cov coupled
theory model { predict demo.length = 0 m predict demo.other = 0 m }
compare point: first, second ~ model accept chi2 <= 1.5 by gaussian_ldlt
compare bound: first, second ~ model accept chi2 <= 1.5 by bounded_gaussian
compare joint: first, second ~ model accept chi2 <= 1.5 by consistency_graph
"#;
    let a = ("near", "demo.length", "z=1/4");
    let b = ("far", "demo.other", "z=3");
    let run = |src: &str, row, col, rho: &str| {
        let mut store = MemoryStore::default();
        axis(&mut store, "a.json", &[a]);
        axis(&mut store, "b.json", &[b]);
        axis(&mut store, "cols.json", &[col]);
        store.insert_hashed("cross.csv", format!("{rho}\n").into_bytes());
        let rows = if src.contains("Matrix from") {
            vec![col, row]
        } else {
            vec![row]
        };
        let digest = axis(&mut store, "rows.json", &rows);
        let matrix = json!({"schema_version":"plumb.matrix/v1","id":"cov","labels":[col.0,row.0],
            "axis_manifest_sha256":digest,"entries":[["1",rho],[rho,"1"]],"includes":[]});
        store.insert_hashed("cross.json", serde_json::to_vec(&matrix).unwrap());
        evaluate(src, &store)
    };
    let square = source.replace(
        r#"CSV layout matrix from "cross.csv" axes matrix_rows, matrix_cols"#,
        r#"Matrix from "cross.json" axes matrix_rows"#,
    );
    let transposed = source.replace(
        "axes matrix_rows, matrix_cols",
        "axes matrix_cols, matrix_rows",
    );
    for src in [source, &square, &transposed] {
        score(
            &run(src, (a.0, a.1, "z=0.25"), b, "0.5"),
            THREE,
            "compared",
            "4/3",
        );
        score(&run(src, a, b, "0"), THREE, "conflict", "2");
        score(&run(src, a, b, "-0.5"), THREE, "conflict", "4");
        for (row, col) in [
            ((a.0, a.1, b.2), b),
            (a, (b.0, b.1, a.2)),
            ((a.0, b.1, a.2), b),
            (a, (b.0, a.1, b.2)),
        ] {
            axis_refusal(&run(src, row, col, "0.5"), THREE);
        }
        for file in ["rows.json", "cols.json"] {
            if src == square && file == "cols.json" {
                continue;
            }
            let wrong = src.replace(
                &format!(r#""{file}" coordinates (z: epoch.redshift)"#),
                &format!(r#""{file}" coordinates (z: epoch.scale_factor)"#),
            );
            axis_refusal(&run(&wrong, a, b, "0.5"), THREE);
        }
    }
}

fn noise_conflict(report: &Report, expected: &str) {
    use plumb::evaluate::num::{q_from_str, q_int};

    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    for id in THREE {
        let f = &report.findings[*id];
        assert_eq!(f.disposition.class_key(), "conflict", "{f:?}");
        let m = f
            .measures
            .get("chi2")
            .or_else(|| f.measures.get("chi2_min"))
            .unwrap();
        if let Some(bounds) = m.as_interval() {
            let (lo, hi) = bounds.rationals().unwrap();
            let exact = q_from_str(expected).unwrap();
            assert!(q_int(1) < lo && lo <= exact && exact <= hi, "{f:?}");
        } else {
            assert_eq!(m.as_str(), Some(expected), "{f:?}");
        }
    }
}

#[test]
fn scalar_covariance_and_precision_check_the_declared_physical_row() {
    let source = r#"
role demo.length: m
role demo.other: m
artifact rows_axis: Axes from "a.json"
artifact noise_data: Matrix from "noise.json" axes rows_axis
measurement observed: demo.length { value 1 m noise gaussian(cov = noise_data) }
theory model { predict demo.length = 1 m }
compare point: observed ~ model accept chi2 <= 1 by gaussian_ldlt
compare bound: observed ~ model accept chi2 <= 1 by bounded_gaussian
compare joint: observed ~ model accept chi2 <= 1 by consistency_graph
"#;
    let run = |src: &str, row: (&str, &str, &str)| {
        let mut store = MemoryStore::default();
        axis(&mut store, "a.json", &[row]);
        let matrix = json!({"schema_version":"plumb.matrix/v1","id":"noise","labels":[row.0],
            "entries":[["1"]],"includes":[]});
        store.insert_hashed("noise.json", serde_json::to_vec(&matrix).unwrap());
        store.insert_hashed("noise.csv", b"1\n".to_vec());
        evaluate(src, &store)
    };
    let valid = ("observed", "demo.length", "");
    for src in [
        source.to_owned(),
        source.replace(
            r#"Matrix from "noise.json" axes rows_axis"#,
            r#"CSV layout matrix from "noise.csv" axes rows_axis, rows_axis"#,
        ),
    ] {
        for src in [src.clone(), src.replace("cov =", "precision =")] {
            score(&run(&src, valid), THREE, "compared", "0");
            noise_conflict(
                &run(&src.replace("length = 1 m", "length = 3 m"), valid),
                "4",
            );
            for other in [
                ("other", valid.1, ""),
                (valid.0, "demo.other", ""),
                (valid.0, valid.1, "z=3"),
            ] {
                axis_refusal(&run(&src, other), THREE);
            }
        }
    }
}

#[test]
fn dense_covariance_requires_both_axes_to_identify_the_same_release() {
    let source = r#"
role demo.length: m
release survey: "The measured rows"
release second: "Another release"
artifact samples: Axes from "axis.json" release survey
artifact other: Axes from "axis.json" release survey
artifact noise_data: CSV layout matrix from "noise.csv" axes samples, other
measurement observed: Vector[samples, m] { value 1 m noise gaussian(cov = noise_data) }
theory model { predict demo.length = 1 m }
compare point: observed ~ model accept chi2 <= 1 by gaussian_ldlt
compare bound: observed ~ model accept chi2 <= 1 by bounded_gaussian
compare joint: observed ~ model accept chi2 <= 1 by consistency_graph
"#;
    let mut store = data(["z=0.5", "z=3"]);
    store.insert_hashed("noise.csv", b"1,0\n0,1\n".to_vec());
    let wrong = source.replace(
        r#"other: Axes from "axis.json" release survey"#,
        r#"other: Axes from "axis.json" release second"#,
    );
    let bind = |src: &str| {
        src.replace(
            r#""The measured rows""#,
            r#""The measured rows" covariance noise_data"#,
        )
    };
    for src in [source.to_owned(), bind(source)] {
        score(&evaluate(&src, &store), THREE, "compared", "0");
        noise_conflict(
            &evaluate(&src.replace("length = 1 m", "length = 3 m"), &store),
            "8",
        );
    }
    for mode in ["cov", "precision"] {
        axis_refusal(
            &evaluate(&wrong.replace("cov =", &format!("{mode} =")), &store),
            THREE,
        );
    }
    diagnostic(
        &evaluate(&bind(&wrong), &store),
        Code::ArtifactShapeMismatch,
        "must cover all",
    );
}

const CONDITIONED_CHECK: &str = r#"
compare point: selected ~ model assuming regime.valid accept chi2 <= 1 by gaussian_ldlt
compare bound: selected ~ model assuming regime.valid accept chi2 <= 1 by bounded_gaussian
compare joint: selected ~ model assuming regime.valid accept chi2 <= 1 by consistency_graph
"#;

#[test]
fn scalar_fiducials_preserve_the_observations_fitted_location_through_children() {
    let source = format!(
        r#"
{DATA}{FIT}{MODEL}
assumption regime.valid: RegimeApproximation
inference selected: demo.length {{
  value summary.near
  conditioned on baseline requires regime.valid valid when fiducial >= 0 m
}}
inference nominal: demo.length {{
  value summary.near
  conditioned on baseline requires regime.valid
}}
measurement child: demo.length {{ value selected }}
{CONDITIONED_CHECK}
"#
    );
    let store = fit_data(["z=0.5", "z=3"]);
    for src in [source.clone(), source.replace(": selected ~", ": child ~")] {
        score(&evaluate(&src, &store), THREE, "compared", "0");
        score(
            &evaluate(&src.replace("z * 1 m", "z * 5 m"), &store),
            THREE,
            "conflict",
            "4",
        );
        let restricted = src.replace("fiducial >= 0 m", "fiducial >= 2 m");
        let failed_guard = evaluate(&restricted, &store);
        for id in THREE {
            let f = &failed_guard.findings[*id];
            assert!(
                matches!(
                    f.disposition,
                    Disposition::Blocked {
                        reason: RefusalReason::DomainViolation,
                        ..
                    }
                ),
                "{f:?}"
            );
        }
        let wrong = restricted.replace(
            "summary.near\n  conditioned on baseline requires regime.valid\n",
            "summary.far\n  conditioned on baseline requires regime.valid\n",
        );
        axis_refusal(&evaluate(&wrong, &store), THREE);
        for peer in ["demo.other", "Vector[samples, m]"] {
            let mismatch = format!(
                "role demo.other(z: epoch.redshift): m\n{}",
                src.replace("nominal: demo.length", &format!("nominal: {peer}"))
            );
            axis_refusal(&evaluate(&mismatch, &store), THREE);
        }
        let ambiguous = format!(
            "{src}\ninference another: demo.length {{ value summary.near conditioned on baseline requires regime.valid }}"
        );
        let report = evaluate(&ambiguous, &store);
        assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
        for id in THREE {
            let f = &report.findings[*id];
            assert!(
                matches!(
                    f.disposition,
                    Disposition::Blocked {
                        reason: RefusalReason::IncompatibleConditioning,
                        ..
                    }
                ),
                "{f:?}"
            );
        }
    }
}

#[test]
fn joint_fiducials_follow_their_own_observation_and_each_condition() {
    let source = format!(
        r#"
role epoch.redshift
role demo.length(z: epoch.redshift): m
artifact first_rows: Axes from "a.json"
artifact second_rows: Axes from "b.json"
assumption regime.valid: RegimeApproximation
measurement other: Vector[first_rows, m] {{ value 0.5 m noise gaussian(sigma = 1 m) }}
inference selected: Vector[second_rows, m] {{
  value 3 m
  noise gaussian(sigma = 1 m)
  conditioned on baseline requires regime.valid valid when fiducial >= 2 m
  conditioned on additional requires regime.valid valid when fiducial < 1 m
}}
inference nominal: Vector[second_rows, m] {{
  value 3 m
  conditioned on baseline requires regime.valid
}}
inference alternate: Vector[second_rows, m] {{
  value 0.5 m
  conditioned on additional requires regime.valid
}}
{MODEL}
{CONDITIONED_CHECK}
"#
    );
    let mut store = MemoryStore::default();
    axis(&mut store, "a.json", &[("near", "demo.length", "z=0.5")]);
    axis(&mut store, "b.json", &[("far", "demo.length", "z=3")]);
    for pair in ["other, selected", "selected, other"] {
        let src = source.replace("selected ~", &format!("{pair} ~"));
        score(&evaluate(&src, &store), THREE, "compared", "0");
        score(
            &evaluate(&src.replace("z * 1 m", "z * 2 m"), &store),
            THREE,
            "conflict",
            "37/4",
        );
        for name in ["nominal", "alternate"] {
            let wrong = src.replace(
                &format!("{name}: Vector[second_rows"),
                &format!("{name}: Vector[first_rows"),
            );
            axis_refusal(&evaluate(&wrong, &store), THREE);
        }
    }
}

fn relay_source() -> String {
    format!(
        r#"
{DATA}{FIT}
role epoch.scale_factor
role demo.proxy(z: epoch.redshift): m
role demo.unsigned: m
role demo.other(z: epoch.scale_factor): m
role demo.renamed(t: epoch.redshift): m
measurement intermediate: demo.proxy {{ value summary.near }}
measurement observed_again: demo.length {{ value intermediate }}
theory model {{ predict demo.length(z) = 1.5 m / z }}
compare point: observed_again ~ model at z = 3 accept chi2 <= 1 by gaussian_ldlt
compare bound: observed_again ~ model at z = 3 accept chi2 <= 1 by bounded_gaussian
compare joint: observed_again ~ model at z = 3 accept chi2 <= 1 by consistency_graph
"#
    )
}

#[test]
fn scalar_relays_carry_known_coordinates_through_output_role_changes() {
    let source = relay_source();
    let store = fit_data(["z=0.5", "z=3"]);
    for input in ["summary.near", "summary.single"] {
        let src = source.replace("value summary.near", &format!("value {input}"));
        for role in ["demo.proxy", "demo.unsigned", "demo.length"] {
            let relay = src.replace("intermediate: demo.proxy", &format!("intermediate: {role}"));
            score(
                &evaluate(&relay.replace("1.5 m / z", "z * 1 m"), &store),
                THREE,
                "compared",
                "0",
            );
            score(&evaluate(&relay, &store), THREE, "conflict", "25/4");
            for expr in [
                format!("{input} + 0 m"),
                format!("let v = {input} in v + 0 m"),
            ] {
                let unlocated = relay.replace(&format!("value {input}"), &format!("value {expr}"));
                axis_refusal(&evaluate(&unlocated, &store), THREE);
            }
        }
        for wrong in ["demo.other", "demo.renamed"] {
            let mismatch = src.replace(
                "intermediate: demo.proxy",
                &format!("intermediate: {wrong}"),
            );
            axis_refusal(&evaluate(&mismatch, &store), THREE);
        }
    }
}

#[test]
fn a_located_scalar_cannot_be_broadcast_to_other_coordinates_via_a_proxy() {
    let src = relay_source()
        .replace("intermediate: demo.proxy", "intermediate: demo.unsigned")
        .replace(
            "measurement observed_again: demo.length",
            r#"artifact moved: Axes from "moved.json"
measurement observed_again: Vector[moved, m]"#,
        )
        .replace(" at z = 3", "");
    let run = |source: &str, locations: &[(&str, &str, &str)]| {
        let mut store = fit_data(["z=0.5", "z=3"]);
        axis(&mut store, "moved.json", locations);
        evaluate(source, &store)
    };
    let near = ("copied", "demo.length", "z=1/2");
    let far = ("elsewhere", "demo.length", "z=3");
    score(
        &run(&src.replace("1.5 m / z", "z * 1 m"), &[near]),
        THREE,
        "compared",
        "0",
    );
    score(&run(&src, &[near]), THREE, "conflict", "25/4");
    axis_refusal(&run(&src, &[far]), THREE);
    axis_refusal(&run(&src, &[near, far]), THREE);
}

#[test]
fn an_unsigned_fit_export_cannot_discard_the_design_location() {
    let source = relay_source().replace("near: demo.length =", "near: demo.unsigned =");
    let store = fit_data(["z=0.5", "z=3"]);
    for expr in [r#"q["release/A"]"#, r#"q["release/A"] + 0 m"#] {
        let src = source.replace(r#"q["release/A"]"#, expr);
        score(
            &evaluate(&src.replace("1.5 m / z", "z * 1 m"), &store),
            THREE,
            "compared",
            "0",
        );
        score(&evaluate(&src, &store), THREE, "conflict", "25/4");
        let mismatch = src.replace("intermediate: demo.proxy", "intermediate: demo.other");
        axis_refusal(&evaluate(&mismatch, &store), THREE);
    }
}

#[test]
fn unsigned_fit_views_follow_nonzero_affine_weights_across_let_bindings() {
    let source = format!(
        r#"{DATA}{FIT}
role demo.unsigned: m
theory model {{ predict demo.unsigned(z) = 1.5 m / z }}
compare point: summary.near ~ model at z = 3 accept chi2 <= 1 by gaussian_ldlt
compare bound: summary.near ~ model at z = 3 accept chi2 <= 1 by bounded_gaussian
compare joint: summary.near ~ model at z = 3 accept chi2 <= 1 by consistency_graph
"#
    )
    .replace("near: demo.length =", "near: demo.unsigned =");
    let mut store = fit_data(["z=0.5", "z=3"]);
    axis(&mut store, "moved.json", &[("copy", "demo.length", "z=3")]);
    for expr in [
        r#"q["release/A"] + 0 * q["release/B"]"#,
        r#"q["release/A"] + q["release/B"] - q["release/B"]"#,
        r#"let v = q["release/B"] in q["release/A"]"#,
        r#"let v = q["release/B"] in let v = q["release/A"] in v"#,
    ] {
        let src = source.replace(r#"q["release/A"]"#, expr);
        for target in ["summary.near", "summary.single"] {
            let src = src.replace("summary.near", target);
            score(
                &evaluate(&src.replace("1.5 m / z", "z * 1 m"), &store),
                THREE,
                "compared",
                "0",
            );
            score(&evaluate(&src, &store), THREE, "conflict", "25/4");
        }
        let moved = src
            .replace("summary.near ~ model at z = 3", "moved ~ model")
            .replace("predict demo.unsigned", "predict demo.length")
            .replace(
                "theory model",
                r#"artifact displaced: Axes from "moved.json"
measurement moved: Vector[displaced, m] { value summary.near }
theory model"#,
            );
        axis_refusal(&evaluate(&moved, &store), THREE);
    }
    let mixed = source.replace(r#"q["release/A"]"#, r#"q["release/A"] + q["release/B"]"#);
    diagnostic(
        &evaluate(&mixed, &store),
        Code::RoleMismatch,
        "combines different physical coordinates",
    );
}

#[test]
fn separate_releases_can_compare_the_same_locations_with_their_own_covariance_axes() {
    let source = r#"
role epoch.redshift
role demo.length(z: epoch.redshift): m
release first: "First survey"
release second: "Independent survey"
release third: "Unrelated survey"
artifact unrelated: Axes from "b.json" release third
artifact ax: Axes from "a.json" release first
artifact bx: Axes from "b.json" release second
artifact cross: CSV layout matrix from "cross.csv" axes ax, bx
measurement a: Vector[ax, m] { value 2 m noise gaussian(sigma = 1 m) }
measurement b: Vector[bx, m] { value 0 m noise gaussian(sigma = 1 m) }
correlated pair: a, b cov cross
compare direct: a ~ b accept chi2 <= 1 by gaussian_ldlt
compare reversed: b ~ a accept chi2 <= 1 by gaussian_ldlt
"#;
    let mut store = MemoryStore::default();
    let ids = ["direct", "reversed"];
    axis(&mut store, "a.json", &[("row", "demo.length", "z=0.5")]);
    axis(&mut store, "b.json", &[("row", "demo.length", "z=1/2")]);
    store.insert_hashed("cross.csv", b"0.5\n".to_vec());
    score(
        &evaluate(&source.replace("2 m", "0 m"), &store),
        &ids,
        "compared",
        "0",
    );
    score(&evaluate(source, &store), &ids, "conflict", "4");
    axis_refusal(
        &evaluate(&source.replace("axes ax, bx", "axes ax, unrelated"), &store),
        &ids,
    );
    axis(&mut store, "b.json", &[("row", "demo.length", "z=3")]);
    axis_refusal(&evaluate(source, &store), &ids);
}

#[test]
fn cross_release_row_pairing_requires_the_same_catalogue_for_local_object_ids() {
    let source = r#"
role epoch.redshift
role demo.length(z: epoch.redshift): m
catalogue north: "Local identifiers of the northern targets"
catalogue south: "Local identifiers of unrelated southern targets"
release first: "First visit" objects north
release second: "Second visit" objects south
artifact ax: Axes from "a.json" release first
artifact bx: Axes from "b.json" release second
measurement a: Vector[ax, m] { value 1 m noise gaussian(sigma = 1 m) }
measurement b: Vector[bx, m] { value 3 m noise gaussian(sigma = 1 m) }
compare direct: a ~ b accept chi2 <= 1 by gaussian_ldlt
compare reversed: b ~ a accept chi2 <= 1 by gaussian_ldlt
"#;
    let mut store = MemoryStore::default();
    store.insert_hashed("cross.csv", b"0\n".to_vec());
    let ids = ["direct", "reversed"];
    for file in ["a.json", "b.json"] {
        axis(&mut store, file, &[("visit", "demo.length", "z=1/4")]);
    }
    score(&evaluate(source, &store), &ids, "conflict", "2");
    score(
        &evaluate(&source.replace("3 m", "1 m"), &store),
        &ids,
        "compared",
        "0",
    );

    for file in ["a.json", "b.json"] {
        let rows = json!({"schema_version":"plumb.axis_manifest/v1", "id": file, "items":[{
            "id":"visit", "role":"demo.length", "unit":"m", "coordinate":"z=1/4", "object":"1"
        }]});
        store.insert_hashed(file, serde_json::to_vec(&rows).unwrap());
    }
    let covariance = source.replace(
        "compare direct",
        "artifact C: CSV layout matrix from \"cross.csv\" axes ax, bx\ncorrelated pair: a, b cov C\ncompare direct",
    );
    for src in [source, &covariance] {
        let shared = evaluate(&src.replace("objects south", "objects north"), &store);
        assert!(shared.diagnostics.is_empty(), "{:?}", shared.diagnostics);
        for id in ids {
            let f = &shared.findings[id];
            assert!(
                matches!(
                    f.disposition,
                    Disposition::Blocked {
                        reason: RefusalReason::CircularCalibration,
                        ..
                    }
                ),
                "{f:?}"
            );
        }
        for pair in [src.to_owned(), src.replace("3 m", "1 m")] {
            let report = evaluate(&pair, &store);
            axis_refusal(&report, &ids);
            for id in ids {
                assert!(
                    matches!(&report.findings[id].disposition, Disposition::Blocked { detail, .. } if detail.contains("catalogue"))
                );
            }
        }
    }
    let unscoped = source
        .replace(r#""a.json" release first"#, r#""a.json""#)
        .replace(r#""b.json" release second"#, r#""b.json""#);
    axis_refusal(&evaluate(&unscoped, &store), &ids);
}

#[test]
fn only_an_aligned_independent_prediction_can_break_a_fiducial_tie() {
    let source = format!(
        r#"
{DATA}{MODEL}
assumption regime.valid: RegimeApproximation
artifact shifted: Axes from "shifted.json"
inference selected: Vector[samples, m] {{
  value readings["length"]
  noise gaussian(cov = cov)
  conditioned on baseline requires regime.valid valid when fiducial >= 2 m
}}
prediction template: Vector[samples, m] {{
  value 3 m
  derived from benchmark.template
  conditioned on baseline requires regime.valid
}}
prediction other: Vector[shifted, m] {{
  value 0 m
  derived from benchmark.other
  conditioned on baseline requires regime.valid
}}
{CONDITIONED_CHECK}
"#
    );
    let mut store = data(["z=0.5", "z=3"]);
    axis(
        &mut store,
        "shifted.json",
        &[
            ("release/A", "demo.length", "z=0.75"),
            ("release/B", "demo.length", "z=3"),
        ],
    );
    let aligned = source.replace("Vector[shifted", "Vector[samples");
    let echo = aligned.replace("value 0 m", r#"value readings["length"]"#);
    for src in [source, echo] {
        score(&evaluate(&src, &store), THREE, "compared", "0");
        score(
            &evaluate(&src.replace("z * 1 m", "z * 2 m"), &store),
            THREE,
            "conflict",
            "37/4",
        );
        let report = evaluate(&src.replace("value 3 m", "value 1 m"), &store);
        for id in THREE {
            let f = &report.findings[*id];
            assert!(
                matches!(
                    f.disposition,
                    Disposition::Blocked {
                        reason: RefusalReason::DomainViolation,
                        ..
                    }
                ),
                "{f:?}"
            );
        }
    }
    let report = evaluate(&aligned, &store);
    for id in THREE {
        let f = &report.findings[*id];
        assert!(
            matches!(
                f.disposition,
                Disposition::Blocked {
                    reason: RefusalReason::IncompatibleConditioning,
                    ..
                }
            ),
            "{f:?}"
        );
    }
}
