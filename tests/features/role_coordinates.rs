use plumb::check::{MemoryStore, Report, check_with_modules};
use plumb::domain::{Disposition, RefusalReason};
use plumb::syntax::{
    diag::Code,
    parser,
    span::{FileId, SourceFile},
};
use serde_json::json;
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;

mod catalogue;
mod identity;
mod implicit;

const DATA: &str = r#"
role epoch.redshift
role demo.length(z: epoch.redshift): m
artifact samples: Axes from "axis.json" rows 2
artifact readings: Table from "readings.json" axes samples rows 2
artifact cov: Matrix from "cov.json" axes samples rows 2
measurement observed: Vector[samples, m] {
  value readings["length"]
  noise gaussian(cov = cov)
}
"#;
const MODEL: &str = "theory model { predict demo.length(z) = z * 1 m }";
const CHECK: &str = r#"
compare point: observed ~ model accept chi2 <= 1 by gaussian_ldlt
compare joint: observed ~ model accept chi2 <= 1 by consistency_graph
"#;

fn data(coordinates: [&str; 2]) -> MemoryStore {
    let ids = ["release/A", "release/B"];
    let mut store = MemoryStore::default();
    let axis = json!({
        "schema_version": "plumb.axis_manifest/v1", "id": "untouched",
        "items": ids.iter().zip(coordinates).map(|(id,coordinate)|
            json!({"id": id, "role": "demo.length", "unit":"m", "coordinate": coordinate})).collect::<Vec<_>>(),
    });
    let sha = format!("{:x}", Sha256::digest(serde_json::to_vec(&axis).unwrap()));
    for (name, value) in [
        ("axis.json", axis),
        (
            "readings.json",
            json!({
                "schema_version":"plumb.table/v1","id":"readings","columns":["length"], "axis_manifest_sha256":sha,
                "rows": ids.iter().zip(["1/2","3"]).map(|(id,x)| json!({"label":id,"values":{"length":x}})).collect::<Vec<_>>(),
            }),
        ),
        (
            "cov.json",
            json!({
                "schema_version":"plumb.matrix/v1","id":"cov","labels":ids, "axis_manifest_sha256":sha,
                "entries":[["1","0"],["0","1"]],"includes":[],
            }),
        ),
    ] {
        let bytes = serde_json::to_vec(&value).unwrap();
        store.insert_path(name, format!("{:x}", Sha256::digest(&bytes)), bytes);
    }
    store
}

fn run_modules(src: &str, coordinates: [&str; 2], modules: &[(&str, &str)]) -> Report {
    let modules = modules
        .iter()
        .enumerate()
        .map(|(i, (key, text))| {
            (
                key.to_string(),
                SourceFile::with_id(FileId(i as u32 + 1), format!("{key}.plumb"), *text),
            )
        })
        .collect::<BTreeMap<_, _>>();
    check_with_modules(
        &[SourceFile::new("entry.plumb", src)],
        &modules,
        &data(coordinates),
    )
}

fn run(src: &str, coordinates: [&str; 2]) -> Report {
    run_modules(src, coordinates, &[])
}

fn result(report: &Report, class: &str) {
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    for id in ["point", "joint"] {
        let f = &report.findings[id];
        assert_eq!(f.disposition.class_key(), class, "{f:?}");
        if class == "compared" {
            assert_eq!(f.measures["chi2"], "0", "{f:?}");
        }
    }
}

#[test]
fn a_rule_chain_cannot_rename_a_single_row_coordinate_by_position() {
    let src = format!(
        r#"{}
role demo.base: m
role demo.mid: m
rule first: (demo.base) -> demo.mid {{ demo.mid(z) = base(z) }}
rule second: (demo.mid) -> demo.length {{ demo.length(z) = mid(z) }}
theory model {{ predict demo.base(z) = z * 1 m }}
{CHECK}
compare box_check: observed ~ model accept chi2 <= 1 by bounded_gaussian
"#,
        DATA.replace("length(z: epoch.redshift)", "length")
    );
    let rows = ["z=0.5", "z=3"];
    let pass = run(&src, rows);
    let conflict = run(&src.replace("z * 1 m", "z * 10 m"), rows);
    result(&pass, "compared");
    result(&conflict, "conflict");
    for (report, class) in [(&pass, "compared"), (&conflict, "conflict")] {
        let bounded = &report.findings["box_check"];
        assert_eq!(bounded.disposition.class_key(), class, "{bounded:?}");
    }
    let forwarded = src.replace("demo.length(z) = mid(z)", "demo.length(a) = mid(a)");
    result(
        &run(
            &forwarded.replace("mid(a)", "mid(z = 1 / a - 1)"),
            ["a=2/3", "a=1/4"],
        ),
        "compared",
    );
    for source in [
        src.clone(),
        src.replace(" accept", " at z = 0.5 accept"),
        forwarded.clone(),
        forwarded.replace("mid(a)", "let z = a in mid(z)"),
        forwarded.replace("mid(a)", "mid(let k = a in let z = k in z)"),
    ] {
        let bad = run(&source, ["a=0.5", "a=3"]);
        assert!(bad.diagnostics.is_empty(), "{:?}", bad.diagnostics);
        for id in ["point", "joint", "box_check"] {
            let f = &bad.findings[id];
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
}

fn diagnostic(report: &Report, code: Code, detail: &str) {
    assert!(
        report
            .diagnostics
            .iter()
            .any(|d| d.code == code && d.message.contains(detail)),
        "{code:?} {detail}: {report:?}"
    );
    assert!(report.findings.is_empty(), "{:?}", report.findings);
}

#[test]
fn signed_rows_require_named_coordinates_including_for_constant_predictions() {
    let src = format!("{DATA}{MODEL}{CHECK}");
    let z = ["z=0.5", "z=3"];
    result(&run(&src, z), "compared");
    result(&run(&src.replace("z * 1 m", "z * 10 m"), z), "conflict");
    let constant = src.replace("length(z) = z * 1 m", "length = 10 m");
    result(&run(&constant, z), "conflict");
    for src in [src.as_str(), &constant] {
        for bad in ["a=0.5", "Z=0.5", "z=0.5, a=0.5", "z=1, z=2", "0.5", ""] {
            diagnostic(&run(src, [bad, z[1]]), Code::RoleMismatch, "release/A");
        }
        diagnostic(
            &run(src, [z[0], "z=3 m"]),
            Code::DimensionMismatch,
            "release/B",
        );
    }
    diagnostic(
        &run(&src.replace("length(z) = z", "length(a) = a"), z),
        Code::RoleMismatch,
        "must bind (z)",
    );
    diagnostic(
        &run(&src.replace("z * 1 m", "z * 1 s"), z),
        Code::DimensionMismatch,
        "demo.length",
    );
    diagnostic(
        &run(&src.replace("epoch.redshift):", "epoch.unknown):"), z),
        Code::UnresolvedName,
        "epoch.unknown",
    );
}

#[test]
fn physical_labels_use_declared_axis_keys_and_keep_release_row_ids() {
    let src = format!("{DATA}{MODEL}{CHECK}")
        .replace("epoch.redshift", "ring.radius_ratio")
        .replace(
            "rows 2\nartifact readings",
            "rows 2 coordinates (z: ring.radius_ratio from \"R/R0.3\")\nartifact readings",
        );
    let rows = ["R/R0.3=1/2", "R/R0.3=3"];
    result(&run(&src, rows), "compared");
    result(&run(&src.replace("z * 1 m", "z * 4 m"), rows), "conflict");
    diagnostic(
        &run(&src, ["z=0.5", rows[1]]),
        Code::RoleMismatch,
        "undeclared source coordinate",
    );
    diagnostic(
        &run(&src.replace(" from \"R/R0.3\"", ""), rows),
        Code::RoleMismatch,
        "R/R0.3",
    );
    diagnostic(
        &run(
            &src.replace("role demo.length", "role ring.other\nrole demo.length")
                .replace(
                    "coordinates (z: ring.radius_ratio",
                    "coordinates (z: ring.other",
                ),
            rows,
        ),
        Code::RoleMismatch,
        "ring.other",
    );
    let missing = run(&src.replace("predict demo.length(z) = z * 1 m", ""), rows);
    assert!(missing.diagnostics.is_empty(), "{:?}", missing.diagnostics);
    assert!(
        missing
            .open_goals
            .iter()
            .any(|g| g.coordinate_axes == ["z"]),
        "{:?}",
        missing.open_goals
    );
}

#[test]
fn typed_rule_coordinates_require_a_physical_conversion() {
    let src = format!(
        r#"
role epoch.scale_factor
role epoch.redshift(a: epoch.scale_factor)
role demo.distance(z: epoch.redshift): m
rule convert: (demo.distance) -> epoch.redshift, demo.length {{
  epoch.redshift(a) = 1 / a - 1
  demo.length(a) = distance(redshift(a))
}}
{}
theory model {{ predict demo.distance(z) = z * 1 m }}
{CHECK}"#,
        DATA.replace("role epoch.redshift\n", "")
            .replace("z: epoch.redshift", "a: epoch.scale_factor")
    );
    let rows = ["a=2/3", "a=1/4"];
    result(&run(&src, rows), "compared");
    result(
        &run(&src.replace("1 / a - 1", "1 / a + 1"), rows),
        "conflict",
    );
    for replacement in [
        "distance(a)",
        "distance(z = a)",
        "let z = a in distance(z)",
        "distance(let k = redshift(a) in let k = a in k)",
        "distance(let k = redshift(a) in let k = 1 in k)",
        "distance(a + 0)",
        "distance(1 / a - 1)",
        "distance(z = 1 / a - 1)",
        "distance(z = if a > 0 then redshift(a) else a)",
    ] {
        diagnostic(
            &run(&src.replace("distance(redshift(a))", replacement), rows),
            Code::RoleMismatch,
            "epoch.redshift",
        );
    }
    let shadowed = src.replace(
        "distance(redshift(a))",
        "let z = redshift(a) in let z = a in distance(z)",
    );
    diagnostic(
        &run(&shadowed, rows),
        Code::RoleMismatch,
        "epoch.scale_factor",
    );
    let alias = src.replace(
        "distance(redshift(a))",
        "let z = redshift(a) in distance(z)",
    );
    result(&run(&alias, rows), "compared");
    let nested = src.replace(
        "distance(redshift(a))",
        "distance(let k = a in let k = redshift(k) in k)",
    );
    result(&run(&nested, rows), "compared");
    result(
        &run(&nested.replace("1 / a - 1", "1 / a + 1"), rows),
        "conflict",
    );
}

#[test]
fn positional_arguments_preserve_every_forwarded_label_across_lexical_scopes() {
    let src = format!(
        r#"{DATA}
role demo.base: m
def echo(x) = x
rule read: (demo.base) -> demo.length {{ demo.length(z) = base(let k = z in k) }}
theory model {{ predict demo.base(z) = z * 1 m }}
{CHECK}
compare bound: observed ~ model accept chi2 <= 1 by bounded_gaussian
"#
    );
    let rows = ["z=0.5", "z=3"];
    result(&run(&src, rows), "compared");
    result(&run(&src.replace("z * 1 m", "z * 10 m"), rows), "conflict");
    let other = src.replace("base(z) = z", "base(a) = a");
    result(
        &run(&other.replace("let k = z in k", "a = 1 / z - 1"), rows),
        "conflict",
    );
    result(
        &run(&other.replace("let k = z in k", "a = echo(z)"), rows),
        "compared",
    );
    result(
        &run(
            &other.replace("let k = z in k", "sum(z in range(0, 1), z)"),
            rows,
        ),
        "conflict",
    );
    result(
        &run(&src.replace("let k = z in k", "let v = [z] in v[0]"), rows),
        "compared",
    );
    for expr in [
        "z + 0",
        "z / 1",
        "echo(z)",
        "[z, 1][0]",
        "let v = [z, 1] in v[0]",
        "let v = [z] in if z > 0 then v[0] else 0",
        "sum(i in range(0, 1), z)",
        "integral(k in range(0, 1), z)",
        "integral(z in range(0, z), 1)",
        "let k = z + 0 in k",
        "let k = z in 1 * k",
        "let k = echo(z) in k",
        "let k = z in k",
        "let k = z in let a = k in a",
        "let k = 1 in let k = z in k",
        "if z > 0 then (let k = z in k) else 0",
        "let k = if z > 0 then 0 else z in k",
    ] {
        let report = run(&other.replace("let k = z in k", expr), rows);
        assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
        for id in ["point", "joint", "bound"] {
            let f = &report.findings[id];
            assert!(
                matches!(
                    f.disposition,
                    Disposition::Blocked {
                        reason: RefusalReason::AxisMismatch,
                        ..
                    }
                ),
                "{expr}: {f:?}"
            );
        }
    }
}

#[test]
fn role_aliases_keep_canonical_coordinate_identity_through_selective_imports() {
    let epoch = "role epoch.redshift\nrole epoch.scale_factor";
    let library = r#"import epoch (epoch.redshift as Z)
role demo.distance(z: Z): m
theory model { predict demo.distance(z) = z * 1 m }
"#;
    let src = format!(
        r#"import distance_data (demo.distance as D, model)
import epoch (epoch.redshift as E)
role epoch.redshift
{}
rule project: (D) -> demo.length {{
  demo.length(z) = D(z)
}}
{CHECK}"#,
        DATA.replace("role epoch.redshift\n", "")
            .replace("z: epoch.redshift", "z: E")
    );
    let check = |src: &str| {
        run_modules(
            src,
            ["z=0.5", "z=3"],
            &[("distance_data", library), ("epoch", epoch)],
        )
    };
    result(&check(&src), "compared");
    let distinct_binder = src.replace("z: E", "epoch_input: E").replace(
        "demo.length(z) = D(z)",
        "demo.length(epoch_input) = D(epoch_input)",
    );
    result(
        &run_modules(
            &distinct_binder,
            ["epoch_input=0.5", "epoch_input=3"],
            &[("distance_data", library), ("epoch", epoch)],
        ),
        "compared",
    );
    for different in [
        src.replace("z: E", "z: epoch.redshift"),
        src.replace("epoch.redshift as E", "epoch.scale_factor as E"),
    ] {
        diagnostic(&check(&different), Code::RoleMismatch, "coordinate `z`");
    }
}

#[test]
fn ordered_coordinate_signatures_check_every_call_and_every_binder() {
    let src = format!(
        r#"
roles epoch {{
  redshift
  scale_factor
}}
role demo.input(z: epoch.redshift, a: epoch.scale_factor): m
{}
rule read: (demo.input) -> demo.length {{
  demo.length(z, a) = input(a = a, z = z)
}}
theory model {{ predict demo.input(z, a) = z * 1 m }}
{CHECK}"#,
        DATA.replace("role epoch.redshift\n", "").replace(
            "z: epoch.redshift",
            "z: epoch.redshift, a: epoch.scale_factor"
        )
    );
    let rows = ["a=2/3, z=0.5", "z=3, a=1/4"];
    result(&run(&src, rows), "compared");
    for change in [
        "input(a, z)",
        "input(z, z)",
        "input(z = a, a = z)",
        "input(z)",
        "input(z = z, z = z)",
        "input",
        "input(0.5, a)",
    ] {
        diagnostic(
            &run(&src.replace("input(a = a, z = z)", change), rows),
            Code::RoleMismatch,
            "coordinate",
        );
    }
    let bad = src.replace("demo.input(z, a)", "demo.input(a, z)");
    diagnostic(&run(&bad, rows), Code::RoleMismatch, "declaration order");
    diagnostic(
        &run(
            &src.replace("a: epoch.scale_factor", "z: epoch.scale_factor"),
            rows,
        ),
        Code::DuplicateDefinition,
        "z",
    );
    diagnostic(
        &run(&src.replace("demo.input(z, a)", "demo.input(z, z)"), rows),
        Code::DuplicateDefinition,
        "z",
    );
}

#[test]
fn typed_scalar_inputs_need_an_explicit_at_value_with_the_declared_dimension() {
    let src = format!(
        r#"
role lab.distance: m
role demo.length(x: lab.distance): m
measurement observed: demo.length = 1 +- 0.1 m
theory model {{ predict demo.length(x) = 1 m }}
{CHECK}"#
    );
    let at = src.replace(" accept", " at x = 0.001 km accept");
    result(&run(&at, ["", ""]), "compared");
    for bad in [
        &src,
        &at.replace("0.001 km", "1 s"),
        &src.replace("theory model {", "theory model { param x in [1, 1] m"),
    ] {
        let report = run(bad, ["", ""]);
        assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
        for id in ["point", "joint"] {
            let f = &report.findings[id];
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
}

#[test]
fn signatures_and_source_mappings_round_trip_and_change_the_ir() {
    let src = format!(
        r#"{}{}{}"#,
        DATA.replace(
            "role epoch.redshift",
            "roles epoch { redshift scale_factor }"
        )
        .replace(
            "rows 2\nartifact readings",
            "rows 2 coordinates(z:epoch.redshift from \"z_eff\")\nartifact readings"
        ),
        MODEL,
        CHECK
    );
    let rows = ["z_eff=0.5", "z_eff=3"];
    let file = SourceFile::new("typed.plumb", &src);
    let parsed = parser::parse(&file);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let formatted = parser::format(&parsed.module, &file);
    let roundtrip = SourceFile::new("typed.plumb", &formatted);
    let reparsed = parser::parse(&roundtrip);
    assert_eq!(parser::dump(&parsed.module), parser::dump(&reparsed.module));
    assert_eq!(parser::format(&reparsed.module, &roundtrip), formatted);
    let original = run(&src, rows);
    result(&original, "compared");
    assert_eq!(original.ir_sha256, run(&formatted, rows).ir_sha256);
    let retagged = run(&src.replace("epoch.redshift", "epoch.scale_factor"), rows);
    result(&retagged, "compared");
    assert_ne!(original.ir_sha256, retagged.ir_sha256);
}

#[test]
fn projections_keep_the_design_coordinate_in_vector_and_scalar_fit_views() {
    let source = format!(
        r#"{DATA}{MODEL}
artifact design: CSV layout matrix from "design.csv" axes samples, samples
fit summary: observed ~ linear(design) as q
  emit (near: demo.length = q["release/A"], far: demo.length = q["release/B"])
  view reverse(far, near)
  by validated_gls
compare point: summary.reverse ~ model accept chi2 <= 1 by gaussian_ldlt
compare single: summary.near ~ model accept chi2 <= 1 by gaussian_ldlt
compare joint: summary ~ model accept chi2 <= 1 by consistency_graph
"#
    );
    let mut store = data(["z=0.5", "z=3"]);
    let csv = b"1,0\n0,1\n".to_vec();
    store.insert_path("design.csv", format!("{:x}", Sha256::digest(&csv)), csv);
    let check = |src: &str| plumb::check::check(&[SourceFile::new("fit.plumb", src)], &store);
    let report = check(&source);
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    for id in ["point", "single", "joint"] {
        let f = &report.findings[id];
        assert_eq!(f.disposition.class_key(), "compared", "{f:?}");
    }
    let different = check(&source.replace("z * 1 m", "z * 10 m"));
    assert!(
        different.diagnostics.is_empty(),
        "{:?}",
        different.diagnostics
    );
    for id in ["point", "single", "joint"] {
        let f = &different.findings[id];
        assert_eq!(f.disposition.class_key(), "conflict", "{f:?}");
    }
    let unknown = check(&format!(
        "{source}\nmeasurement independent: demo.length = 1 +- 1 m\ncompare no_axis: independent ~ summary.near accept chi2 <= 1 by gaussian_ldlt"
    ));
    assert!(unknown.diagnostics.is_empty(), "{:?}", unknown.diagnostics);
    assert!(
        matches!(
            unknown.findings["no_axis"].disposition,
            Disposition::Blocked {
                reason: RefusalReason::AxisMismatch,
                ..
            }
        ),
        "{:?}",
        unknown.findings["no_axis"]
    );
    let mix = source.replace(r#"q["release/A"]"#, r#"q["release/A"] + q["release/B"]"#);
    diagnostic(&check(&mix), Code::RoleMismatch, "no verified coordinates");

    let proxy = format!(
        r#"{source}
measurement alias: demo.length {{ value summary.near }}
measurement forwarded: demo.length {{ value alias }}
compare fixed: forwarded ~ model at z = 3 accept chi2 <= 1 by gaussian_ldlt
compare graph: forwarded ~ model at z = 3 accept chi2 <= 1 by consistency_graph
"#
    );
    let pass = check(&proxy);
    assert!(pass.diagnostics.is_empty(), "{:?}", pass.diagnostics);
    for id in ["fixed", "graph"] {
        let f = &pass.findings[id];
        assert_eq!(f.disposition.class_key(), "compared", "{f:?}");
        let upper = f.measures.get("chi2").or_else(|| f.measures.get("chi2.hi"));
        assert_eq!(
            upper.and_then(|m| m
                .as_str()
                .or_else(|| m.as_interval().map(|b| b.hi.as_str()))),
            Some("0"),
            "{f:?}"
        );
    }
    let mixed = check(&format!(
        "{}\nmeasurement independent: demo.length = 1 +- 0.1 m",
        proxy.replace(
            "value summary.near",
            "value (summary.near + independent) / 2"
        ),
    ));
    assert!(mixed.diagnostics.is_empty(), "{:?}", mixed.diagnostics);
    for id in ["fixed", "graph"] {
        let f = &mixed.findings[id];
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
fn dimensional_source_coordinates_are_scaled_and_raw_labels_are_unique() {
    let source = format!("{DATA}{MODEL}{CHECK}")
        .replace("role epoch.redshift", "role epoch.redshift: m")
        .replace("epoch.redshift", "spatial.radius")
        .replace("z * 1 m", "z")
        .replace(
            "rows 2\nartifact readings",
            "rows 2 coordinates (z: spatial.radius from \"R/kpc\")\nartifact readings",
        );
    let rows = ["R/kpc=0.0005 km", "R/kpc=3 m"];
    result(&run(&source, rows), "compared");
    diagnostic(
        &run(&source, ["R/kpc=0.5 s", rows[1]]),
        Code::DimensionMismatch,
        "spatial.radius",
    );
    for invalid in ["R=kpc", "R,kpc", " R/kpc", ""] {
        diagnostic(
            &run(&source.replace("R/kpc", invalid), rows),
            Code::RoleMismatch,
            "invalid axis coordinate label",
        );
    }
    let alias = source.replace(
        "from \"R/kpc\")",
        "from \"R/kpc\", y: spatial.radius from \"R/kpc\")",
    );
    diagnostic(&run(&alias, rows), Code::DuplicateDefinition, "R/kpc");
    let extra = source.replace("from \"R/kpc\")", "from \"R/kpc\", y: spatial.radius)");
    diagnostic(&run(&extra, rows), Code::RoleMismatch, "release/A");
}

#[test]
fn coordinate_declarations_only_come_from_plumb_axes_and_roles() {
    let rows = ["z=0.5", "z=3"];
    let source = format!("{DATA}{MODEL}{CHECK}");
    let pin = "coordinates (z: epoch.redshift)";
    diagnostic(
        &run(
            &source.replace(
                "rows 2\nartifact readings",
                &format!("rows 2 {pin} {pin}\nartifact readings"),
            ),
            rows,
        ),
        Code::DuplicateClause,
        "duplicate `coordinates`",
    );
    diagnostic(
        &run(
            &source.replace(
                "rows 2\nartifact cov",
                &format!("rows 2 {pin}\nartifact cov"),
            ),
            rows,
        ),
        Code::InvalidDataArtifact,
        "only be declared on an Axes",
    );
    for field in [
        "typed_coordinates",
        "role_key",
        "role_module",
        "coordinates",
    ] {
        let axis = json!({
            "schema_version": "plumb.axis_manifest/v1", "id": "untouched",
            "items": [
                {"id":"release/A", "role":"demo.length", "unit":"m", "coordinate": "a=0.5", (field): "z"},
                {"id":"release/B", "role":"demo.length", "unit":"m", "coordinate": "z=3"}
            ],
        });
        let bytes = serde_json::to_vec(&axis).unwrap();
        let mut store = data(rows);
        store.insert_path("axis.json", format!("{:x}", Sha256::digest(&bytes)), bytes);
        let report = plumb::check::check(&[SourceFile::new("entry.plumb", &source)], &store);
        assert!(
            report
                .diagnostics
                .iter()
                .any(|d| d.code == Code::InvalidDataArtifact && d.message.contains(field)),
            "{:?}",
            report.diagnostics
        );
        for id in ["point", "joint"] {
            let f = &report.findings[id];
            assert!(
                matches!(
                    f.disposition,
                    Disposition::Blocked {
                        reason: RefusalReason::MissingAsset,
                        ..
                    }
                ),
                "{f:?}"
            );
        }
    }
}

#[test]
fn a_lookup_axis_can_declare_coordinates_without_a_measured_role() {
    let src = r#"
role lab.radius: m
role demo.length: m
artifact samples: Axes from "axis.json" rows 1
  coordinates (R: lab.radius from "radius")
"#;
    let check = |src: &str, coordinate: &str| {
        let mut store = MemoryStore::default();
        let bytes = serde_json::to_vec(&json!({
            "schema_version": "plumb.axis_manifest/v1", "id": "lookup",
            "items":[{"id":"catalogue/1", "unit":"m", "coordinate": coordinate}]
        }))
        .unwrap();
        store.insert_path("axis.json", format!("{:x}", Sha256::digest(&bytes)), bytes);
        plumb::check::check(&[SourceFile::new("entry.plumb", src)], &store)
    };
    let pass = check(src, "radius=1 m");
    assert!(pass.diagnostics.is_empty(), "{:?}", pass.diagnostics);
    let repeated = format!(
        r#"
release grid: "Lookup radius"
role lab.wavelength: m
{}
artifact copy: Axes from "axis.json" release grid coordinates (R: lab.radius from "radius")
"#,
        src.replace("rows 1", "rows 1 release grid")
    );
    let pass = check(&repeated, "radius=1 m");
    assert!(pass.diagnostics.is_empty(), "{:?}", pass.diagnostics);
    let retyped = repeated.replace(
        "grid coordinates (R: lab.radius",
        "grid coordinates (R: lab.wavelength",
    );
    diagnostic(
        &check(&retyped, "radius=1 m"),
        Code::ReleaseRowConflict,
        "catalogue/1",
    );
    diagnostic(
        &check(src, "radius=1 s"),
        Code::DimensionMismatch,
        "catalogue/1",
    );
    let observed = format!(
        "{src}\nmeasurement observed: Vector[samples, m] {{ value 1 m noise gaussian(sigma = 1 m) }}"
    );
    diagnostic(&check(&observed, "radius=1 m"), Code::RoleMismatch, "role");
}

#[test]
fn aligned_matrices_and_stacked_values_cannot_conflate_different_axis_roles() {
    let source = format!("{DATA}{MODEL}{CHECK}")
        .replace("role demo.length(z: epoch.redshift)", "role epoch.scale_factor\nrole demo.length")
        .replace("rows 2\nartifact readings", "rows 2 coordinates (z: epoch.redshift)\nartifact readings")
        .replace("artifact cov:", "artifact same_bytes: Axes from \"axis.json\" coordinates (z: epoch.redshift)\nartifact cov:")
        .replace("\"cov.json\" axes samples", "\"cov.json\" axes same_bytes");
    let rows = ["z=0.5", "z=3"];
    let proxy = source
        .replace("axes same_bytes rows", "axes samples rows")
        .replace(
            "compare point:",
            "measurement forwarded: Vector[same_bytes, m] { value observed }\ncompare point:",
        )
        .replace(": observed ~ model", ": forwarded ~ model");
    for src in [
        source.clone(),
        source.replace("gaussian(cov =", "gaussian(precision ="),
        proxy,
    ] {
        let pass = run(&src, rows);
        assert!(pass.diagnostics.is_empty(), "{:?}", pass.diagnostics);
        for id in ["point", "joint"] {
            let f = &pass.findings[id];
            assert_eq!(f.disposition.class_key(), "compared", "{f:?}");
        }
        let wrong = src.replace(
            "\"axis.json\" coordinates (z: epoch.redshift)",
            "\"axis.json\" coordinates (z: epoch.scale_factor)",
        );
        let report = run(&wrong, rows);
        assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
        for id in ["point", "joint"] {
            let f = &report.findings[id];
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
}

#[test]
fn a_called_constant_prediction_still_checks_the_coordinate_without_capturing_it() {
    let source = format!(
        r#"{DATA}
role demo.offset(z: epoch.redshift): m
rule project: (demo.offset) -> demo.length {{
  demo.length(z) = offset(z) + z * 1 m
}}
theory model {{
  param z in [0, 0]
  predict demo.offset = z * 1 m
}}
{CHECK}"#
    )
    .replace(" accept", " at z = 0 accept");
    let rows = ["z=0.5", "z=3"];
    result(&run(&source, rows), "compared");
    result(
        &run(&source.replace("offset(z) +", "offset(z = 5) +"), rows),
        "compared",
    );
    diagnostic(
        &run(&source.replace("offset(z) +", "offset(z = 1 s) +"), rows),
        Code::DimensionMismatch,
        "epoch.redshift",
    );
    diagnostic(
        &run(&source.replace("offset(z) +", "offset +"), rows),
        Code::RoleMismatch,
        "missing coordinate",
    );
}

#[test]
fn downstream_fits_cannot_move_an_export_to_another_coordinate_of_the_same_role() {
    let source = format!(
        r#"{DATA}
artifact design: CSV layout matrix from "design.csv" axes samples, samples
fit summary: observed ~ linear(design) as q
  emit (near: demo.length = q["release/A"], far: demo.length = q["release/B"])
  by validated_gls
role lab.scalar: m
artifact later_rows: Axes from "later.json"
artifact params: Axes from "params.json"
artifact later_design: CSV layout matrix from "later.csv" axes params, later_rows
measurement later: lab.scalar = 1 +- 1 m
fit stacked: later ~ linear(later_design)
  pin p from summary.near
  emit (p: demo.length = q["p"])
  by validated_gls
"#
    );
    let source = source
        .replace("role epoch.redshift", "role epoch.redshift: m")
        .replace("epoch.redshift", "lab.radius")
        .replace("z: lab.radius", "R: lab.radius");
    let check = |z: &str, pin: bool| {
        let mut store = data(["R=0.5 m", "R=3 m"]);
        let axis = |id: &str, role: &str, coordinate: &str| {
            serde_json::to_vec(&json!({
                "schema_version":"plumb.axis_manifest/v1", "id":id,
                "items":[{"id":id,"role":role,"unit":"m","coordinate":coordinate}]
            }))
            .unwrap()
        };
        let (src, row, param) = if pin {
            (source.clone(), axis("later", "lab.scalar", ""), z)
        } else {
            (
                source
                    .replace("stacked: later ~", "stacked: summary.near ~")
                    .replace("  pin p from summary.near\n", ""),
                axis("near", "demo.length", z),
                "R=0.5 m",
            )
        };
        for (path, bytes) in [
            ("design.csv", b"1,0\n0,1\n".to_vec()),
            ("later.csv", b"1\n".to_vec()),
            ("later.json", row),
            ("params.json", axis("p", "demo.length", param)),
        ] {
            store.insert_path(path, format!("{:x}", Sha256::digest(&bytes)), bytes);
        }
        plumb::check::check(&[SourceFile::new("pins.plumb", &src)], &store)
    };
    for pin in [true, false] {
        let pass = check("R=0.0005 km", pin);
        assert!(pass.diagnostics.is_empty(), "{:?}", pass.diagnostics);
        let f = &pass.findings["stacked"];
        assert_eq!(f.disposition.class_key(), "compared", "{f:?}");
    }
    diagnostic(
        &check("R=3 m", true),
        Code::RoleMismatch,
        "exported coordinates",
    );
    let moved = check("R=3 m", false);
    assert!(moved.diagnostics.is_empty(), "{:?}", moved.diagnostics);
    let f = &moved.findings["stacked"];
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

#[test]
fn one_scalar_at_binding_cannot_stand_for_two_different_physical_coordinates() {
    let source = r#"
role epoch.redshift
role epoch.scale_factor
role demo.length(x: epoch.redshift): m
role demo.time(x: epoch.redshift): s
measurement length: demo.length = 1 +- 0.1 m
measurement time: demo.time = 1 +- 0.1 s
theory model {
  predict demo.length(x) = x * 1 m
  predict demo.time(x) = x * 1 s
}
compare point: length, time ~ model at x = 1 accept chi2 <= 1 by gaussian_ldlt
compare joint: length, time ~ model at x = 1 accept chi2 <= 1 by consistency_graph
"#;
    result(&run(source, ["", ""]), "compared");
    let bad = run(
        &source.replace("time(x: epoch.redshift)", "time(x: epoch.scale_factor)"),
        ["", ""],
    );
    assert!(bad.diagnostics.is_empty(), "{:?}", bad.diagnostics);
    for id in ["point", "joint"] {
        let f = &bad.findings[id];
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
fn a_model_selector_confirms_the_axis_role_and_every_printed_grid_value() {
    let source = r#"
role lab.distance: m
role lab.wavelength: m
role demo.length: m
artifact samples: Axes from "axis.json" rows 2
  coordinates (range_km: lab.distance from "L/axis")
artifact readings: Table[km, m] from "readings.json" axes samples rows 2
measurement edge: Vector[samples, m] {
  value readings["limit"]
  select model coordinate readings["range_km"] == lab.distance
  noise published_limit(confidence = 0.9)
}
theory model {
  predict lab.distance = 500 m
  predict lab.wavelength = 500 m
  predict demo.length = 1 m
}
compare point: edge ~ model by exclusion_contour
"#;
    let check = |src: &str, second: &str| {
        let mut store = data(["L/axis=500 m", second]);
        let table = serde_json::to_vec(&json!({
            "schema_version": "plumb.table/v1", "id":"scan", "columns":["range_km","limit"],
            "rows":[
                {"label":"release/A","values":{"range_km":"1/2","limit":"2"}},
                {"label":"release/B","values":{"range_km":"3","limit":"4"}}
            ]
        }))
        .unwrap();
        store.insert_path(
            "readings.json",
            format!("{:x}", Sha256::digest(&table)),
            table,
        );
        plumb::check::check(&[SourceFile::new("scan.plumb", src)], &store)
    };
    let alternate = source
        .replace(
            "artifact readings:",
            r#"artifact same_bytes: Axes from "axis.json" rows 2
  coordinates (range_km: lab.wavelength from "L/axis")
artifact readings:"#,
        )
        .replace("axes samples rows", "axes same_bytes rows")
        .replace("== lab.distance", "== lab.wavelength");
    diagnostic(
        &check(&alternate, "L/axis=3 km"),
        Code::RoleMismatch,
        "physical coordinates",
    );
    for source in [
        source.to_string(),
        source.replace(
            "role demo.length:",
            "role demo.length(range_km: lab.distance):",
        ),
    ] {
        for (src, class) in [
            (&source, "compared"),
            (&source.replace("length = 1 m", "length = 5 m"), "conflict"),
        ] {
            let report = check(src, "L/axis=3000 m");
            assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
            assert_eq!(
                report.findings["point"].disposition.class_key(),
                class,
                "{:?}",
                report.findings
            );
        }
        let wrong_role = source.replace("== lab.distance", "== lab.wavelength");
        diagnostic(
            &check(&wrong_role, "L/axis=3 km"),
            Code::RoleMismatch,
            "lab.wavelength",
        );
        let wrong_cell = check(&source, "L/axis=3 m");
        assert!(
            wrong_cell.diagnostics.is_empty(),
            "{:?}",
            wrong_cell.diagnostics
        );
        assert!(
            matches!(
                wrong_cell.findings["point"].disposition,
                Disposition::Blocked {
                    reason: RefusalReason::AxisMismatch,
                    ..
                }
            ),
            "{:?}",
            wrong_cell.findings
        );
    }
}

#[test]
fn validity_guards_resolve_declared_observed_in_its_own_units() {
    let source = r#"
role lab.length: m
def observed = TIME s
assumption regime.valid: RegimeApproximation
inference distance: lab.length {
 value 1 m
 noise gaussian(sigma = 1 m)
 conditioned on calibration requires regime.valid valid when observed >= 0.5 s
}
theory model { predict lab.length = PRED m }
compare point: distance ~ model assuming regime.valid accept chi2 <= 1 by gaussian_ldlt
compare bound: distance ~ model assuming regime.valid accept chi2 <= 1 by bounded_gaussian
compare graph: distance ~ model assuming regime.valid accept chi2 <= 1 by consistency_graph
"#;
    for name in ["observed", "elapsed"] {
        for (time, prediction, expected) in [
            ("1", "1", "compared"),
            ("1", "3", "conflict"),
            ("0", "1", "blocked"),
            ("0", "3", "blocked"),
        ] {
            let study = source
                .replace("observed", name)
                .replace("TIME", time)
                .replace("PRED", prediction);
            let report = run(&study, ["z=0", "z=1"]);
            assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
            for id in ["point", "bound", "graph"] {
                let f = &report.findings[id];
                assert_eq!(f.disposition.class_key(), expected, "{f:?}");
                if expected == "blocked" {
                    assert!(matches!(
                        f.disposition,
                        Disposition::Blocked {
                            reason: RefusalReason::DomainViolation,
                            ..
                        }
                    ));
                }
            }
        }
    }
}
