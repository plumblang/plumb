use super::*;
use plumb::check::check;

fn axis(store: &mut MemoryStore, path: &str, rows: &[(&str, &str, &str)]) -> String {
    let items = rows
        .iter()
        .map(|(id, role, coord)| json!({"id": id, "role": role, "unit":"m", "coordinate":coord}))
        .collect::<Vec<_>>();
    let manifest =
        json!({"schema_version":"plumb.axis_manifest/v1", "id":"readings", "items":items});
    store.insert_hashed(path, serde_json::to_vec(&manifest).unwrap())
}

fn evaluate(src: &str, store: &MemoryStore) -> Report {
    check(&[SourceFile::new("entry.plumb", src)], store)
}

fn score(report: &Report, ids: &[&str], class: &str, chi2: &str) {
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

fn fit_data(rows: [&str; 2]) -> MemoryStore {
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

fn axis_refusal(report: &Report, ids: &[&str]) {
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
