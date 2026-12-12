use std::{fs, process::Command};

#[test]
fn readme_prediction_and_its_counterexample_match_the_reported_scores() {
    let (_, block) = include_str!("../../README.md")
        .split_once("```plumb\n")
        .unwrap();
    let (source, _) = block.split_once("\n```").unwrap();
    let project = tempfile::tempdir().unwrap();
    for (prediction, result, score) in [
        ("305 km/s", "compared", "1/4"),
        ("350 km/s", "conflict", "25"),
    ] {
        fs::write(
            project.path().join("demo.plumb"),
            source.replace("305 km/s", prediction),
        )
        .unwrap();
        let output = Command::new(env!("CARGO_BIN_EXE_plumb"))
            .current_dir(project.path())
            .args(["check", "demo.plumb", "--json"])
            .output()
            .unwrap();
        assert!(output.status.success(), "{output:?}");
        let report: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
        let finding = &report["findings"]["agreement"];
        assert_eq!(finding["measures"]["chi2"], score, "{report}");
        assert_eq!(
            finding["disposition"]["outcome"]["outcome"], result,
            "{report}"
        );
    }
}

#[test]
fn csv_quickstart_runs_without_a_lockfile() {
    let guide = include_str!("../../guide/02-quickstart.md");
    let example = guide
        .split_once("## Check your first dataset in 60 seconds\n")
        .unwrap()
        .1
        .split_once("\n## ")
        .unwrap()
        .0;
    let project = tempfile::tempdir().unwrap();
    for (name, language) in [
        ("obs.csv", "csv"),
        ("axes.json", "json"),
        ("analysis.plumb", "plumb"),
    ] {
        let fence = format!("**`{name}`**\n\n```{language}\n");
        let (_, block) = example.split_once(&fence).unwrap();
        let (contents, _) = block.split_once("\n```").unwrap();
        fs::write(project.path().join(name), format!("{contents}\n")).unwrap();
    }

    let output = Command::new(env!("CARGO_BIN_EXE_plumb"))
        .current_dir(project.path())
        .args(["check", "analysis.plumb", "--json"])
        .output()
        .unwrap();
    assert!(output.status.success(), "{output:?}");
    let report: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(report["expectations"]["agreement"], true, "{report}");
    assert!(!project.path().join("plumb.lock").exists());
}
