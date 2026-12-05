use plumb::check::MemoryStore;
use plumb::evaluate::graph::*;
use plumb::syntax::elab::elaborate;
use plumb::syntax::ir::ElaboratedProgram;
use plumb::syntax::ir::LoadedArtifact;
use plumb::syntax::parser::parse;
use plumb::syntax::resolve::resolve_modules;
use plumb::syntax::span::SourceFile;
use sha2::{Digest, Sha256};
use std::collections::BTreeSet;

const SOURCE: &str = r#"
role signal: Dimensionless
artifact ax: Axes from "a"
artifact bx: Axes from "b"
artifact ta: Table[Dimensionless] from "x" axes ax
artifact tb: Table from "y" axes bx
claim folded: sum(r in ta, r["v"]) == 0 by exact_rational
inference summary: signal = 0 +- 1 { derived from folded }
inference twin: signal = 0 +- 1 { derived from folded }
measurement direct: Vector[bx, Dimensionless] { value tb["v"] noise gaussian(sigma = 1) }
inference stack: signal { value summary + twin }
theory fixed { predict signal = 0 }
prediction calibrated: signal { value 0 derived from folded }
theory calibrated_model { predict signal = calibrated }
compare pair: summary, direct ~ fixed accept chi2 <= 1 by gaussian_ldlt
compare stacked: stack ~ fixed by gaussian_ldlt
compare circular: summary ~ calibrated_model by gaussian_ldlt
"#;

fn pin(store: &mut MemoryStore, path: &str, value: serde_json::Value) -> String {
    let bytes = value.to_string().into_bytes();
    let hash = format!("{:x}", Sha256::digest(&bytes));
    store.insert_path(path, &hash, bytes);
    hash
}

fn inputs(source: &str, cross_covariance: &str, alias: bool) -> (SourceFile, MemoryStore) {
    let mut store = MemoryStore::default();
    let axis = |label| {
        serde_json::json!({
            "id": label,
            "role": "signal",
            "unit": "1",
            "coordinate": "z=0"
        })
    };
    let manifest = |items: Vec<serde_json::Value>| {
        serde_json::json!({
            "schema_version": "plumb.axis_manifest/v1",
            "id": "rows",
            "items": items
        })
    };
    let a = pin(&mut store, "a", manifest(vec![axis("a")]));
    let b = pin(&mut store, "b", manifest(vec![axis("b")]));
    for (path, label, hash) in [("x", "a", &a), ("y", "b", &b)] {
        pin(
            &mut store,
            path,
            serde_json::json!({
                "schema_version": "plumb.table/v1",
                "id": "values",
                "axis_manifest_sha256": hash,
                "columns": ["v"],
                "rows": [{"label": label, "values": {"v": "0"}}]
            }),
        );
    }
    if alias {
        let hash = store.path_pins()["x"].clone();
        store.pin_path("y", hash);
    }
    let all = pin(&mut store, "all", manifest(vec![axis("b"), axis("a")]));
    pin(
        &mut store,
        "cov",
        serde_json::json!({
            "schema_version": "plumb.matrix/v1",
            "id": "covariance",
            "axis_manifest_sha256": all,
            "labels": ["b", "a"],
            "includes": [],
            "entries": [["1", cross_covariance], [cross_covariance, "1"]]
        }),
    );
    (SourceFile::new("fold_lineage.plumb", source), store)
}

fn fixture(source: &str, cross_covariance: &str, alias: bool) -> ElaboratedProgram {
    let (file, store) = inputs(source, cross_covariance, alias);
    let parsed = parse(&file);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let (resolved, diagnostics) = resolve_modules(&[parsed.module]);
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
    let (program, diagnostics) = elaborate(resolved, &[file], &store);
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
    program
}

#[test]
fn folded_claim_retains_column_identity_and_obligation_dependency() {
    let program = fixture(SOURCE, "0", false);
    let leaves = observed_leaves(&program, "summary").leaves;
    let LoadedArtifact::Table(_, source) = &program.artifacts["ta"] else {
        panic!("the fixture must load a table");
    };
    let hash = source.dataset_sha256().into_owned();
    assert!(leaves.contains_key(&DataLeaf::TableColumn {
        artifact_sha256: hash.clone(),
        column: "v".into(),
    }));
    assert!(!leaves.contains_key(&DataLeaf::TableWhole {
        artifact_sha256: hash.clone()
    }));
    assert_eq!(
        derived_upstreams(&program, "pair"),
        BTreeSet::from(["folded".into()])
    );
    assert!(detect_aliased_data_leaves(&program, &program.resolved.compares["pair"]).is_none());
    let stacked = detect_aliased_data_leaves(&program, &program.resolved.compares["stacked"])
        .expect("stacked summaries share a fold's input");
    assert_eq!(stacked.measures["overlap.class"], "Duplicate");
    assert!(
        detect_circular_calibration(&program, &program.resolved.compares["circular"]).is_some()
    );
}

#[test]
fn folded_claim_alias_overlaps_direct_column_by_content_hash() {
    let source = SOURCE
        .replace("from \"y\" axes bx", "from \"y\" axes ax")
        .replace(
            "measurement direct: Vector[bx, Dimensionless]",
            "measurement direct: Vector[ax, Dimensionless]",
        );
    let program = fixture(&source, "0", true);
    let hit = detect_aliased_data_leaves(&program, &program.resolved.compares["pair"])
        .expect("fold and direct column share exact bytes under different paths");
    assert_eq!(hit.measures["overlap.class"], "Duplicate");
}

#[test]
fn passing_folded_claim_preserves_refusals_through_pure_check() {
    use plumb::domain::{Disposition, RefusalReason};

    let source = SOURCE
        .replace("from \"y\" axes bx", "from \"y\" axes ax")
        .replace(
            "measurement direct: Vector[bx, Dimensionless]",
            "measurement direct: Vector[ax, Dimensionless]",
        );
    for source in [
        source.clone(),
        source.replace("by exact_rational", "by interval_enclosure"),
    ] {
        let (file, store) = inputs(&source, "0", true);
        let report = plumb::check::check(&[file], &store);
        assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
        assert_eq!(
            report.findings["folded"].disposition.class_key(),
            "conditional_result"
        );
        for (name, reason) in [
            ("pair", RefusalReason::UnknownDatasetDependence),
            ("stacked", RefusalReason::UnknownDatasetDependence),
            ("circular", RefusalReason::CircularCalibration),
        ] {
            assert!(
                matches!(&report.findings[name].disposition, Disposition::Blocked { reason: actual, .. } if actual == &reason),
                "{:?}",
                report.findings[name]
            );
        }
    }
}

#[test]
fn independent_fold_lineage_allows_comparison_and_conflict_through_pure_check() {
    for (source, expected) in [
        (SOURCE.to_string(), "compared"),
        (
            SOURCE.replace("value tb[\"v\"]", "value tb[\"v\"] + 5"),
            "conflict",
        ),
    ] {
        let (file, store) = inputs(&source, "0", false);
        let report = plumb::check::check(&[file], &store);
        assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
        assert_eq!(
            report.findings["folded"].disposition.class_key(),
            "conditional_result"
        );
        assert_eq!(
            report.findings["pair"].disposition.class_key(),
            expected,
            "{:?}",
            report.findings["pair"]
        );
    }
}

#[test]
fn folded_claim_is_scheduled_before_explicit_and_derived_dependents() {
    let source = format!(
        "{SOURCE}\nclaim dependent: 1 == 1 by exact_rational\nscope ordered {{ check dependent after folded }}\n"
    );
    let program = fixture(&source, "0", false);
    let (order, dependencies) = plumb::check::obligation_plan(&program);
    for name in ["dependent", "pair", "stacked", "circular"] {
        assert!(dependencies[name].contains(&"folded".into()));
        let before = order.iter().position(|name| name == "folded").unwrap();
        let after = order
            .iter()
            .position(|scheduled| scheduled == name)
            .unwrap();
        assert!(before < after);
    }
}

#[test]
fn folded_claim_keeps_release_covariance_coupling_in_manifest_order() {
    let source = SOURCE
        .replace(
            "role signal",
            "release survey: \"Synthetic release\" covariance cov\nrole signal",
        )
        .replace("Axes from \"a\"", "Axes from \"a\" release survey")
        .replace("Axes from \"b\"", "Axes from \"b\" release survey")
        + "\nartifact all: Axes from \"all\" release survey\nartifact cov: Matrix from \"cov\" axes all\n";
    let independent = fixture(&source, "0", false);
    assert!(
        detect_aliased_data_leaves(&independent, &independent.resolved.compares["pair"]).is_none()
    );
    let coupled = fixture(&source, "1/10", false);
    let hit = detect_aliased_data_leaves(&coupled, &coupled.resolved.compares["pair"])
        .expect("the folded row remains coupled to the directly read row");
    assert_eq!(hit.measures["overlap.class"], "ReleaseCoupled");
}

#[test]
fn table_primitives_track_columns_and_treat_row_count_as_shape() {
    for (term, reads_column) in [
        (r#"lookup(r in ta where r["v"] == 0, r["v"])"#, true),
        (r#"ta[0]["v"]"#, true),
        ("len(ta) - 1", false),
    ] {
        let source = SOURCE.replace(r#"sum(r in ta, r["v"])"#, term);
        let program = fixture(&source, "0", false);
        let leaves = observed_leaves(&program, "summary").leaves;
        let LoadedArtifact::Table(_, source) = &program.artifacts["ta"] else {
            panic!("the fixture must load a table");
        };
        let hash = source.dataset_sha256().into_owned();
        assert_eq!(
            leaves.contains_key(&DataLeaf::TableColumn {
                artifact_sha256: hash.clone(),
                column: "v".into(),
            }),
            reads_column,
            "{term}: {leaves:?}"
        );
        assert!(!leaves.contains_key(&DataLeaf::TableWhole {
            artifact_sha256: hash.clone()
        }));
    }
}
