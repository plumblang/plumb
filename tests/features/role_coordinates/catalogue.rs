use super::identity::{THREE, axis_refusal, evaluate, score};
use super::*;

const VISITS: &str = r#"
role epoch.redshift
role star.flux(z: epoch.redshift): Jy
catalogue north: "Local identifiers of northern targets"
catalogue south: "Independent identifiers of southern targets"
release first_visit: "First visit" objects north
release second_visit: "Second visit" objects south
artifact ax: Axes from "a.json" release first_visit
artifact bx: Axes from "b.json" release second_visit
measurement a: Vector[ax, Jy] { value 1 Jy noise gaussian(sigma = 1 Jy) }
measurement b: Vector[bx, Jy] { value 3 Jy noise gaussian(sigma = 1 Jy) }
measurement aa: star.flux { value a }
measurement bb: star.flux { value b }
"#;

const DESIGNS: &str = r#"
artifact design_a: CSV layout matrix from "one.csv" axes ax, ax
artifact design_b: CSV layout matrix from "one.csv" axes bx, bx
fit first: a ~ linear(design_a) as q
  emit (visit: star.flux = q["visit"])
  view single(visit)
  by validated_gls
"#;

const MODEL_CHECKS: &str = r#"
theory model { predict star.flux = 1 Jy }
compare point: chosen ~ model accept chi2 <= 1 by gaussian_ldlt
compare bound: chosen ~ model accept chi2 <= 1 by bounded_gaussian
compare joint: chosen ~ model accept chi2 <= 1 by consistency_graph
"#;

fn manifest(store: &mut MemoryStore, path: &str, rows: &[(&str, Option<&str>)], coord: &str) {
    let items = rows
        .iter()
        .map(|(id, object)| {
            let mut row = json!({"id": id, "role": "star.flux", "unit": "Jy", "coordinate": coord});
            if let Some(object) = object {
                row["object"] = json!(object);
            }
            row
        })
        .collect::<Vec<_>>();
    let data = json!({"schema_version":"plumb.axis_manifest/v1", "id":"visits", "items":items});
    store.insert_hashed(path, serde_json::to_vec(&data).unwrap());
}

fn visits(a: Option<&str>, b: Option<&str>) -> MemoryStore {
    let mut store = MemoryStore::default();
    manifest(&mut store, "a.json", &[("visit", a)], "z=1/4");
    manifest(&mut store, "b.json", &[("visit", b)], "z=0.25");
    store.insert_hashed("one.csv", b"1\n".to_vec());
    store
}

#[test]
fn scalar_aliases_and_fit_views_match_objects_in_both_directions() {
    let source = format!(
        r#"{VISITS}{DESIGNS}
fit second: b ~ linear(design_b) as q
  emit (visit: star.flux = q["visit"])
  view single(visit)
  by validated_gls
measurement aaa: star.flux {{ value aa }}
measurement bbb: star.flux {{ value bb }}
compare direct: aaa ~ bbb accept chi2 <= 1 by gaussian_ldlt
compare reverse: bbb ~ aaa accept chi2 <= 1 by gaussian_ldlt
compare whole: first ~ second accept chi2 <= 1 by gaussian_ldlt
compare view: second.single ~ first.single accept chi2 <= 1 by gaussian_ldlt
compare projection: first.visit ~ second.visit accept chi2 <= 1 by gaussian_ldlt
"#
    );
    let ids = &["direct", "reverse", "whole", "view", "projection"];
    let common = source.replace("objects south", "objects north");
    for (src, class, chi2) in [
        (&source, "conflict", "2"),
        (&source.replace("3 Jy", "1 Jy"), "compared", "0"),
    ] {
        score(&evaluate(src, &visits(None, None)), ids, class, chi2);
        axis_refusal(&evaluate(src, &visits(Some("1"), Some("1"))), ids);
    }
    for other in [Some("2"), None] {
        axis_refusal(&evaluate(&common, &visits(Some("1"), other)), ids);
    }
    let report = evaluate(&common, &visits(Some("1"), Some("1")));
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    for &id in ids {
        assert!(matches!(
            report.findings[id].disposition,
            Disposition::Blocked {
                reason: RefusalReason::CircularCalibration,
                ..
            }
        ));
    }
}

#[test]
fn an_alias_cannot_move_a_star_but_distinct_stars_can_be_independent_inputs() {
    let store = visits(Some("1"), Some("1"));
    let source = format!(
        r#"{VISITS}
measurement chosen: Vector[bx, Jy] {{ value aa }}
{MODEL_CHECKS}
compare independent: aa, bb ~ model accept chi2 <= 1 by gaussian_ldlt
"#
    )
    .replace("star.flux = 1 Jy", "star.flux(z) = 1 Jy");
    for report in [
        evaluate(&source, &store),
        evaluate(
            &source.replace("objects south", "objects north"),
            &visits(Some("1"), Some("2")),
        ),
    ] {
        axis_refusal(&report, THREE);
        score(&report, &["independent"], "conflict", "4");
    }
    score(
        &evaluate(
            &source.replace("chosen: Vector[bx", "chosen: Vector[ax"),
            &store,
        ),
        THREE,
        "compared",
        "0",
    );
}

#[test]
fn pins_and_refits_check_the_source_catalogue_against_the_design() {
    let source = format!("{VISITS}{DESIGNS}");
    let tagged = visits(Some("1"), Some("1"));
    for input in ["first", "first.visit", "first.single"] {
        let pin = format!(
            r#"{source}
fit next: b ~ linear(design_b)
  pin visit from {input}
  accept chi2 <= 1 by validated_gls
"#
        );
        score(
            &evaluate(&pin, &visits(None, None)),
            &["next"],
            "conflict",
            "2",
        );
        diagnostic(
            &evaluate(&pin, &tagged),
            Code::RoleMismatch,
            "catalogue object",
        );
    }
    for input in ["visit", "first.visit", "first", "first.single"] {
        let refit = format!(
            r#"{source}
measurement visit: star.flux {{ value aa }}
fit next: {input} ~ linear(design_a) by validated_gls
"#
        );
        score(&evaluate(&refit, &tagged), &["next"], "compared", "0");
        let moved = refit.replace("linear(design_a) by", "linear(design_b) by");
        let report = evaluate(&moved, &tagged);
        if matches!(input, "first" | "first.single") {
            diagnostic(&report, Code::ArtifactShapeMismatch, "observation axis");
            let other_release = moved.replace("objects south", "objects north");
            diagnostic(
                &evaluate(&other_release, &tagged),
                Code::ArtifactShapeMismatch,
                "observation axis",
            );
        } else {
            axis_refusal(&report, &["next"]);
        }
    }
}

const FIELD: &str = r#"
role star.flux: Jy
catalogue sky: "Stars with stable local IDs"
release field: "Survey" objects sky
release followup: "Follow-up" objects sky
artifact ax: Axes from "a.json" release field
artifact bx: Axes from "b.json" release followup
measurement stars: Vector[ax, Jy] { value 1 Jy noise gaussian(sigma = 1 Jy) }
"#;

fn field() -> MemoryStore {
    let mut store = MemoryStore::default();
    manifest(
        &mut store,
        "a.json",
        &[("alpha", Some("1")), ("beta", Some("2"))],
        "",
    );
    store.insert_hashed("design.csv", b"1,0\n0,1\n".to_vec());
    store
}

#[test]
fn object_only_affine_projections_follow_exact_support_even_through_a_change_of_role() {
    let source = format!(
        r#"{FIELD}
artifact design: CSV layout matrix from "design.csv" axes ax, ax
role star.proxy: Jy
fit summary: stars ~ linear(design) as q
  emit (near: star.proxy = q["alpha"] + q["beta"] - q["beta"], far: star.proxy = q["beta"])
  view single(near)
  by validated_gls
measurement relay: star.proxy {{ value summary.near }}
measurement chosen: Vector[bx, Jy] {{ value relay }}
{MODEL_CHECKS}"#
    );
    let mut store = field();
    for input in ["summary.near", "summary.single"] {
        let src = source.replace("value summary.near", &format!("value {input}"));
        manifest(&mut store, "b.json", &[("copy", Some("1"))], "");
        score(&evaluate(&src, &store), THREE, "compared", "0");
        score(
            &evaluate(&src.replace("flux = 1 Jy", "flux = 3 Jy"), &store),
            THREE,
            "conflict",
            "4",
        );
        for object in [Some("2"), None] {
            manifest(&mut store, "b.json", &[("copy", object)], "");
            axis_refusal(&evaluate(&src, &store), THREE);
        }
    }
    let mixed = source.replace(r#" - q["beta"]"#, "");
    diagnostic(
        &evaluate(&mixed, &store),
        Code::RoleMismatch,
        "catalogue objects",
    );
}

#[test]
fn identity_fits_match_the_object_on_each_nonzero_row_and_allow_shared_parameters() {
    let cross = format!(
        r#"{VISITS}
artifact design: CSV layout matrix from "one.csv" axes bx, ax
fit summary: a ~ linear(design) as q
  emit (visit: star.flux = q["visit"])
  by validated_gls
"#
    );
    let tagged = visits(Some("1"), Some("1"));
    axis_refusal(&evaluate(&cross, &tagged), &["summary"]);
    score(
        &evaluate(&cross.replace("objects south", "objects north"), &tagged),
        &["summary"],
        "compared",
        "0",
    );

    let source = format!(
        r#"{FIELD}
artifact design: CSV layout matrix from "design.csv" axes bx, ax
fit summary: stars ~ linear(design) as q
  emit (near: star.flux = q["one"])
  by validated_gls
"#
    );
    let mut store = field();
    manifest(
        &mut store,
        "b.json",
        &[("one", Some("1")), ("two", Some("2"))],
        "",
    );
    score(&evaluate(&source, &store), &["summary"], "compared", "0");
    store.insert_hashed("design.csv", b"0,2\n1,0\n".to_vec());
    axis_refusal(&evaluate(&source, &store), &["summary"]);
    manifest(
        &mut store,
        "b.json",
        &[("one", Some("2")), ("two", Some("1"))],
        "",
    );
    score(&evaluate(&source, &store), &["summary"], "compared", "0");
    manifest(
        &mut store,
        "b.json",
        &[("one", None), ("two", Some("1"))],
        "",
    );
    axis_refusal(&evaluate(&source, &store), &["summary"]);
    manifest(&mut store, "b.json", &[("one", None)], "");
    store.insert_hashed("design.csv", b"1,1\n".to_vec());
    score(&evaluate(&source, &store), &["summary"], "compared", "0");
}

#[test]
fn imports_retain_the_defining_catalogue_or_the_original_unscoped_axis() {
    let store = visits(Some("1"), Some("1"));
    let library = r#"
role star.flux: Jy
catalogue sky: "Original sky"
release survey: "Survey" objects sky
artifact ax: Axes from "a.json" release survey
measurement a: Vector[ax, Jy] { value 1 Jy noise gaussian(sigma = 1 Jy) }
artifact design: CSV layout matrix from "one.csv" axes ax, ax
fit summary: a ~ linear(design)
  emit (visit: star.flux = q["visit"])
  by validated_gls
"#;
    let entry = format!(
        r#"
import lab (summary as published, sky as original, ax as imported_axis, star.flux)
catalogue sky: "Unrelated local catalogue"
release followup: "Independent visit" objects original
artifact target: Axes from "a.json" release followup
measurement chosen: Vector[target, Jy] {{ value published.visit }}
{MODEL_CHECKS}"#
    );
    let run = |source: &str, module: &str| {
        let modules = BTreeMap::from([(
            "lab".into(),
            SourceFile::with_id(FileId(1), "lab.plumb", module),
        )]);
        check_with_modules(&[SourceFile::new("entry.plumb", source)], &modules, &store)
    };
    score(&run(&entry, library), THREE, "compared", "0");
    axis_refusal(
        &run(&entry.replace("objects original", "objects sky"), library),
        THREE,
    );
    let unscoped = library.replace(r#""a.json" release survey"#, r#""a.json""#);
    let fresh = entry.replace(r#""a.json" release followup"#, r#""a.json""#);
    axis_refusal(&run(&fresh, &unscoped), THREE);
    score(
        &run(
            &fresh.replace("Vector[target", "Vector[imported_axis"),
            &unscoped,
        ),
        THREE,
        "compared",
        "0",
    );
}
