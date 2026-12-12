use plumb::check::{MemoryStore, audit_with_modules_and_fixed};
use plumb::domain::{AuditSummary, EmpiricalResult, SurplusStatus};
use plumb::syntax::span::{FileId, SourceFile};
use std::collections::BTreeMap;

fn audit(
    library: &str,
    proposal: &str,
    seed: &[(&str, &str)],
    fixed: &[(&str, &str)],
) -> AuditSummary {
    let point = |pairs: &[(&str, &str)]| {
        (!pairs.is_empty()).then(|| {
            pairs
                .iter()
                .map(|&(k, v)| (k.to_owned(), v.to_owned()))
                .collect()
        })
    };
    let report = audit_with_modules_and_fixed(
        &[SourceFile::new("proposal.plumb", proposal)],
        &BTreeMap::from([(
            "std.referee".into(),
            SourceFile::with_id(FileId(1), "referee.plumb", library),
        )]),
        &MemoryStore::default(),
        "model",
        "frozen",
        point(seed).as_ref(),
        point(fixed).as_ref(),
    );
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    report.audit_summary.unwrap()
}

#[test]
fn comparison_coordinates_supply_scalar_binders_even_on_a_fixed_probe() {
    let source = r#"
role epoch
role response(z: epoch)
measurement obs: response = 0 +- 1
theory reference { predict response(z) = 0 }
theory model extends reference { param x in [0,8] override predict response(z) = BODY }
compare probe: obs ~ model at z = VALUE accept chi2 <= 1 by consistency_graph
scope frozen { baseline reference check probe }
"#;
    for body in [
        "z*x/6",
        "sin(z*x*1 rad)",
        "certified_root(u in range(-1,1), u-0.5)*z*x/3",
        "x/6",
    ] {
        for value in ["0", "1"] {
            let library = source.replace("BODY", body).replace("VALUE", value);
            for fixed in [&[][..], &[("x", "6")]] {
                let summary = audit(&library, "", &[], fixed);
                assert_eq!(summary.empirical, EmpiricalResult::Agreement, "{library}");
                let result = &summary.predictive_surplus.baselines["reference"];
                let live = value == "1" || body == "x/6";
                assert!(
                    result.unverified_observations.is_empty(),
                    "{library} {result:?}"
                );
                assert_eq!(result.readers["x"].contains("obs"), live);
                assert_eq!(summary.unused_parameters.is_empty(), live);
                assert_eq!(
                    result.status,
                    if live {
                        SurplusStatus::NoBaselineConflict
                    } else {
                        SurplusStatus::NoActiveReaders
                    }
                );
            }
        }
    }
}
