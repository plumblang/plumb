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
    serde_json::to_vec(&serde_json::json!({"schema_version":"plumb.axis_manifest/v0","id":"manifest","items":ids.iter().map(|id|serde_json::json!({"id":id,"role":"phot.magnitude","unit":"mag","coordinate":""})).collect::<Vec<_>>() })).unwrap()
}
fn case(src: &str) -> Case {
    Case::inline("ladder.plumb", src)
        .with_artifact("rows_axis", axis(&["a", "b", "c"]))
        .with_artifact("parameters", axis(&["M_B", "scale"]))
        .with_artifact("design", b"1,1,1\n0,1,2\n".to_vec())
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
