use super::{
    ControlRelation, FitRelation, Receipt, STUDY, conflict, lock_dir, locked_audit, member, one,
    parse_study,
};
use plumb::domain::verdict::SelectionLineage;
use std::fs;

fn trial(root: &std::path::Path, referee: &str) {
    fs::write(root.join("lab.plumb"), referee).unwrap();
    fs::write(
        root.join("trial.plumb"),
        "theory trial { predict demo.reading = 4 }",
    )
    .unwrap();
    lock_dir(root).unwrap();
}

#[test]
fn a_shared_measured_definition_changes_both_relations_but_equal_literals_do_not() {
    let study = parse_study(
        &STUDY
            .replace("lab.flow", "left.flow")
            .replace("lab.sky", "right.sky"),
    );
    for input in ["0", "sensor"] {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        for (module, observation) in [("left", "flow"), ("right", "sky")] {
            fs::write(
                root.join(format!("{module}.plumb")),
                format!(
                    "import lab
measurement {observation}: demo.reading = {input} +- 1
scope {module}.test {{ check sample: {observation} accept chi2 <= 4 }}"
                ),
            )
            .unwrap();
        }
        trial(root, "role demo.reading\ndef sensor = 0");
        let subject = locked_audit(root, "left.test");
        let control = locked_audit(root, "right.test");
        let result = study
            .analyze(&subject, Some(&control), Some("point"))
            .unwrap();
        let [core] = result.conflict_lineage.as_slice() else {
            panic!("{result:?}")
        };
        if input == "sensor" {
            assert_eq!(core.fit_relation, FitRelation::SharesFitInputs);
            assert_eq!(core.shared_families, ["beam".into()].into());
            assert_eq!(core.control_relation, ControlRelation::SharesControlData);
            assert_eq!(core.unrelated_to_fit_and_control, Some(false));
        } else {
            assert_eq!(core.unrelated_to_fit_and_control, Some(true));
        }
    }
}

#[test]
fn table_aliases_share_selected_columns_even_when_their_filenames_differ() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    fs::write(
        root.join("rows.json"),
        r#"{"schema_version":"plumb.axis_manifest/v1","id":"rows","items":[{"id":"a","role":"demo.reading","unit":"1","coordinate":""}]}"#,
    )
    .unwrap();
    for path in ["first.csv", "copy.csv"] {
        fs::write(root.join(path), "id,reading,other\na,0,0\n").unwrap();
    }
    trial(
        root,
        r#"role demo.reading
artifact rows_axis: Axes from "rows.json"
artifact first: CSV[Dimensionless,Dimensionless] layout table labels "id" from "first.csv" axes rows_axis
artifact copy: CSV[Dimensionless,Dimensionless] layout table labels "id" from "copy.csv" axes rows_axis
measurement flow: Vector[rows_axis, Dimensionless] {
  value first["reading"]
  noise gaussian(sigma = 1)
}
measurement sky: Vector[rows_axis, Dimensionless] {
  value copy["reading"]
  noise gaussian(sigma = 1)
}
measurement sensor: Vector[rows_axis, Dimensionless] {
  value copy["other"]
  noise gaussian(sigma = 1)
}
scope lab.original { check sample: flow accept chi2 <= 4 }
scope lab.alias { check sample: sky accept chi2 <= 4 }
scope lab.separate { check sample: sensor accept chi2 <= 4 }"#,
    );
    let subject = locked_audit(root, "lab.original");
    let mut alias = locked_audit(root, "lab.alias");
    let separate = locked_audit(root, "lab.separate");
    assert_eq!(
        one(&subject, Some(&separate)).unrelated_to_fit_and_control,
        Some(true)
    );
    for lock in [
        alias.envelope.workspace_lock_sha256.clone(),
        Some("b".repeat(64)),
    ] {
        alias.envelope.workspace_lock_sha256 = lock;
        let core = one(&subject, Some(&alias));
        assert_eq!(core.control_relation, ControlRelation::SharesControlData);
        assert_eq!(core.unrelated_to_fit_and_control, Some(false));
    }
}

#[test]
fn an_unmapped_source_still_proves_reuse_and_cannot_prove_disjointness() {
    let mut subject = conflict("block", &["flow"], None);
    let mut control = conflict("block", &["sky"], None);
    member(&mut subject)
        .lineage
        .definitions
        .insert("lab.unmapped".into());
    let core = one(&subject, Some(&control));
    assert_eq!(core.fit_relation, FitRelation::Unknown);
    assert_eq!(core.control_relation, ControlRelation::Unknown);
    assert_eq!(core.unrelated_to_fit_and_control, None);
    member(&mut control)
        .lineage
        .definitions
        .insert("lab.unmapped".into());
    assert_eq!(
        one(&subject, Some(&control)).control_relation,
        ControlRelation::SharesControlData
    );
    control.envelope.inputs_sha256 = "b".repeat(64);
    assert_eq!(
        one(&subject, Some(&control)).control_relation,
        ControlRelation::Unknown
    );
}

#[test]
fn direct_and_derived_observations_can_share_an_input_without_a_common_family() {
    let mut subject = conflict("block", &["flow"], None);
    let control = conflict("block", &["other"], None);
    member(&mut subject)
        .lineage
        .origins
        .insert("lab.other".into());
    for (a, b) in [(&subject, &control), (&control, &subject)] {
        assert_eq!(
            one(a, Some(b)).control_relation,
            ControlRelation::SharesControlData
        );
    }
    let mut joint = conflict(
        "global_joint",
        &["unreviewed", "sky"],
        Some("unreviewed,sky"),
    );
    joint.body.findings.values_mut().next().unwrap().observed[1]
        .lineage
        .tags
        .insert("survey.empty".into());
    member(&mut subject)
        .lineage
        .tags
        .insert("survey.empty".into());
    assert_eq!(
        one(&subject, Some(&joint)).control_relation,
        ControlRelation::SharesControlData
    );
}

#[test]
fn selected_rows_columns_and_objects_share_only_intersecting_members() {
    for field in ["tables", "releases", "objects"] {
        let select = |receipt: &mut Receipt, items: Option<&[&str]>| {
            let lineage = &mut member(receipt).lineage;
            let map = match field {
                "tables" => &mut lineage.tables,
                "releases" => &mut lineage.releases,
                "objects" => &mut lineage.objects,
                _ => unreachable!(),
            };
            map.insert(
                "survey.empty".into(),
                items.map(|ids| ids.iter().map(|id| id.to_string()).collect()),
            );
        };
        let mut subject = conflict("block", &["flow"], None);
        let mut control = conflict("block", &["sky"], None);
        select(&mut subject, Some(&["a", "b"]));
        select(&mut control, Some(&["c"]));
        assert_eq!(
            one(&subject, Some(&control)).unrelated_to_fit_and_control,
            Some(true)
        );
        select(&mut control, Some(&["b", "c"]));
        assert_eq!(
            one(&subject, Some(&control)).control_relation,
            ControlRelation::SharesControlData
        );
        select(&mut control, None);
        for (a, b) in [(&subject, &control), (&control, &subject)] {
            assert_eq!(
                one(a, Some(b)).control_relation,
                ControlRelation::SharesControlData
            );
        }
        select(&mut subject, Some(&[]));
        assert_eq!(
            one(&subject, Some(&control)).control_relation,
            ControlRelation::Unknown
        );
    }
}

#[test]
fn an_unloaded_table_cannot_prove_either_overlap_or_disjointness() {
    let mut subject = conflict("block", &["flow"], None);
    let mut control = conflict("block", &["sky"], None);
    for receipt in [&mut subject, &mut control] {
        member(receipt)
            .lineage
            .tables
            .insert("sha256:unloaded:readings".into(), None);
    }
    let core = one(&subject, Some(&control));
    assert_eq!(core.fit_relation, FitRelation::Unknown);
    assert_eq!(core.control_relation, ControlRelation::Unknown);
}

#[test]
fn a_joint_core_uses_the_union_of_its_selected_columns() {
    let columns = |names: &[&str]| Some(names.iter().map(|name| name.to_string()).collect());
    let mut subject = conflict("block", &["flow"], None);
    let mut control = conflict("global_joint", &["sky", "sensor"], Some("sky,sensor"));
    let finding = control.body.findings.values_mut().next().unwrap();
    finding
        .measures
        .insert("conflict_cores.complete".into(), "true".into());
    for (obs, column) in finding.observed.iter_mut().zip(["a", "b"]) {
        obs.lineage
            .tables
            .insert("survey.empty".into(), columns(&[column]));
    }
    for (column, expected) in [
        ("a", ControlRelation::SharesControlData),
        ("b", ControlRelation::SharesControlData),
        ("c", ControlRelation::OutsideControl),
    ] {
        member(&mut subject)
            .lineage
            .tables
            .insert("survey.empty".into(), columns(&[column]));
        assert_eq!(one(&subject, Some(&control)).control_relation, expected);
    }
}

#[test]
fn shared_conventions_prediction_inputs_and_selection_rules_are_not_shared_values() {
    let mut subject = conflict("block", &["flow"], None);
    let mut control = conflict("block", &["sky"], None);
    for receipt in [&mut subject, &mut control] {
        let obs = member(receipt);
        obs.lineage.prediction_inputs.insert("lab.sensor".into());
        obs.lineage.conventions.insert("benchmark.pair".into());
        obs.lineage.selections.push(SelectionLineage {
            observable: obs.symbol.clone(),
            predicate: "mask covariate x > cut".into(),
            inputs: ["lab.sensor".into()].into(),
            tables: [("survey.empty".into(), None)].into(),
        });
    }
    member(&mut subject)
        .lineage
        .definitions
        .insert("survey.empty".into());
    member(&mut control)
        .lineage
        .prediction_inputs
        .insert("survey.empty".into());
    assert_eq!(
        one(&subject, Some(&control)).unrelated_to_fit_and_control,
        Some(true)
    );
}
