use plumb::check::{MemoryStore, Report, check};
use plumb::domain::{Disposition, RefusalReason};
use plumb::syntax::{diag::Code, span::SourceFile};
use serde_json::json;

const FIT: &str = r#"
role lab.distance: m
artifact samples: Axes from "samples.json"
artifact parameters: Axes from "parameters.json"
artifact design: CSV layout matrix from "identity.csv" axes parameters, samples
measurement observed: Vector[samples, m] { value 0.25 m noise gaussian(sigma = 1 m) }
fit estimate: observed ~ linear(design) as q
  emit (near: lab.distance = q["near"])
  view selected(near)
  by validated_gls
theory model { predict lab.distance(z) = 0.75 m / z }
compare scalar: estimate.near ~ model at z = 3 accept chi2 <= 1 by gaussian_ldlt
compare single: estimate.selected ~ model at z = 3 accept chi2 <= 1 by bounded_gaussian
compare joint: estimate ~ model at z = 3 accept chi2 <= 1 by consistency_graph
"#;

const REFIT: &str = r#"
artifact global: Axes from "global.json"
artifact second: CSV layout matrix from "one.csv" axes global, global
fit next: estimate.near ~ linear(second) as q
  emit (near: lab.distance = q["near"])
  by validated_gls
compare again: next.near ~ model at z = 3 accept chi2 <= 1 by gaussian_ldlt
"#;

fn run(source: &str, parameters: [&str; 2]) -> Report {
    let mut store = MemoryStore::default();
    for (name, coordinates) in [
        ("samples", &["z=1/4", "z=3"][..]),
        ("parameters", &parameters[..]),
        ("global", &[""][..]),
    ] {
        let items = ["near", "other"]
            .into_iter()
            .zip(coordinates)
            .map(|(id, coordinate)| {
                json!({"id": id, "role": "lab.distance", "unit": "m", "coordinate": coordinate})
            })
            .collect::<Vec<_>>();
        let axis = json!({"schema_version":"plumb.axis_manifest/v1", "id":name, "items":items});
        store.insert_hashed(format!("{name}.json"), serde_json::to_vec(&axis).unwrap());
    }
    store.insert_hashed("identity.csv", b"1,0\n0,1\n".to_vec());
    store.insert_hashed("one.csv", b"1\n".to_vec());
    check(&[SourceFile::new("entry.plumb", source)], &store)
}

fn score(report: &Report, id: &str, class: &str, expected: &str) {
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    let finding = &report.findings[id];
    assert_eq!(finding.disposition.class_key(), class, "{finding:?}");
    let chi2 = finding.measures["chi2"].as_interval().unwrap();
    assert_eq!((chi2.lo.as_str(), chi2.hi.as_str()), (expected, expected));
}

fn refused(report: &Report, id: &str, detail: &str) {
    assert!(
        matches!(&report.diagnostics[..], [d] if d.code == Code::RoleMismatch
            && d.message.contains(id) && d.message.contains(detail)),
        "{:?}",
        report.diagnostics
    );
    assert!(report.emitted.is_empty());
    assert!(report.findings.is_empty());
}

#[test]
fn only_a_global_parameter_can_use_the_fallback_and_a_blank_refit_axis() {
    let source = format!("{FIT}{REFIT}");
    let located = run(&source, ["z=1/4", "z=3"]);
    let global = run(&source, ["", "z=3"]);
    for id in ["scalar", "single", "joint"] {
        score(&located, id, "conflict", "121/16");
        score(&global, id, "compared", "0");
    }
    assert!(matches!(
        located.findings["next"].disposition,
        Disposition::Blocked {
            reason: RefusalReason::AxisMismatch,
            ..
        }
    ));
    score(&global, "again", "compared", "0");
}

#[test]
fn malformed_parameter_coordinates_cannot_be_exported_or_refitted() {
    let source = format!("{FIT}{REFIT}");
    for (coordinate, detail) in [
        ("z=1/4, z=1/4", "duplicate coordinate key `z`"),
        ("z=1/4, z=3", "duplicate coordinate key `z`"),
        ("z=0.25 unitless", "invalid unit on coordinate `z`"),
        ("z=", "coordinate `z` needs a number"),
        ("z=1/4, t", "expected a key=value coordinate"),
    ] {
        refused(&run(&source, [coordinate, "z=3"]), "near", detail);
    }
}

#[test]
fn mapped_parameter_errors_are_reported_once_at_the_source_key() {
    let source = FIT.replace(
        r#"artifact parameters: Axes from "parameters.json""#,
        r#"role epoch.redshift
artifact parameters: Axes from "parameters.json" coordinates (z: epoch.redshift from "red")"#,
    );
    let report = run(&source, ["red=1/4, red=1/4", "red=3"]);
    refused(&report, "near", "duplicate coordinate key `red`");
}

#[test]
fn a_valid_term_cannot_hide_a_malformed_location_in_an_affine_sum() {
    let source = FIT.replace(r#"q["near"]"#, r#"(q["near"] + q["other"]) / 2"#);
    for pair in [["z=1/4", "z=0.25"], ["z=1/4", ""], ["", "z=1/4"]] {
        score(&run(&source, pair), "scalar", "conflict", "121/8");
    }
    let invalid = run(&source, ["z=1/4", "z=3, z=3"]);
    refused(&invalid, "other", "duplicate coordinate key");
}
