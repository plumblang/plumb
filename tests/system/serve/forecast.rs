use super::{Session, cli};
use plumb::runner::lock_dir;
use serde_json::{Value, json};
use std::fs;
use tempfile::tempdir;

const LAB: &str = r#"role history: mag
role future: mag
role future_neg: mag
role guarded: mag
role positive: mag
assumption calibration.old: regime "Fixed calibration"
bounded host_error: abs(delta) <= 0.003 mag
rule inverse: (future) -> future_neg = -future
rule special: (future) -> guarded requires calibration.old = future
rule nonnegative: (future) -> positive valid when future >= 0 mag = future
measurement training: history = 0 +- 0.001 mag
scope known { check base: training accept chi2 <= 1 }
"#;
const THEORIES: &str = r#"import lab
theory uniform {
  predict history = 0 mag
  predict future = 0 mag shared host_error along 2
}
theory force {
  predict history = 0 mag
  predict future = 0.01290212 mag shared host_error along 2
}
theory traced {
  param x: mag in [-0.01 mag,0.01 mag]
  predict history = x
  predict future = x + 0.02 mag
}
theory constant {
  predict history = 0 mag
  predict future = 0.012 mag
}
theory partial { predict history = 0 mag }
theory environment {
  param e: mag in [0 mag,0.02580424 mag]
  predict history = 0 mag
  predict future = e
}
theory reused {
  predict history = 0 mag shared host_error along 1
  predict future = 0 mag shared host_error along 2
}
theory cancellation {
  predict history = 0 mag
  predict future = 0 mag shared host_error along 2 shared host_error along -2
}
theory uncertain {
  param g in [-1,1]
  predict history = 0 mag
  predict future = (g - g + 1) * 0.012 mag
}
theory wrong {
  predict history = 1 mag
  predict future = 0 mag
}
theory negative {
  predict history = 0 mag
  predict future = -1 mag
}
"#;

#[test]
fn prospective_separation_and_constructive_overlap_are_distinct_from_fit_and_feasibility() {
    let dir = tempdir().unwrap();
    let root = dir.path();
    let cache = root.join("cache");
    let write = |lab: &str| {
        fs::write(root.join("lab.plumb"), lab).unwrap();
        fs::write(root.join("models.plumb"), THEORIES).unwrap();
        lock_dir(root).unwrap();
    };
    write(LAB);
    let command = [
        "coverage",
        "models.plumb",
        "--scope",
        "known",
        "--theory",
        "uniform",
        "--theory",
        "force",
        "--forecast",
        "future",
    ];
    let first = cli(root, &cache, &command);
    let f = &first["forecast"];
    assert_eq!(
        f["comparison"],
        json!({"result":"separated","higher":"force","gap_lower":"22553/25000000"}),
        "{first}"
    );
    assert_eq!(f["predictions"]["uniform"]["outer"]["hi"], "3/500");
    assert_eq!(
        f["predictions"]["force"]["nominal"]["lo"],
        "322553/25000000"
    );
    let mut session = Session::start(root, &cache);
    let query = |a: &str, b: &str, role: &str| json!({"target":"models.plumb","theories":[a,b],"scope":"known","forecast":role});
    let params = query("uniform", "force", "future");
    assert_eq!(session.call(1, "coverage", params.clone())["result"], first);
    let mut forecast = |i: u64, a: &str, b: &str, role: &str| -> Value {
        session.call(i, "coverage", query(a, b, role))["result"]["forecast"].take()
    };
    let env = forecast(2, "environment", "force", "future");
    assert_eq!(env["comparison"]["result"], "overlap");
    assert_eq!(env["comparison"]["value"], "322553/25000000");
    let endpoint = forecast(3, "environment", "uniform", "future");
    assert_eq!(endpoint["comparison"]["result"], "overlap");
    let i = endpoint["comparison"]["point_indices"]["environment"]
        .as_u64()
        .unwrap() as usize;
    assert_eq!(
        endpoint["predictions"]["environment"]["points"][i]["parameters"]["e"],
        "0"
    );
    let tied = forecast(4, "cancellation", "uniform", "future");
    assert_eq!(
        tied["predictions"]["cancellation"]["outer"],
        json!({"lo":"0","hi":"0"})
    );
    let reused = forecast(5, "reused", "uniform", "future");
    assert_eq!(
        reused["predictions"]["reused"]["biases"]["lab::host_error"]["used_in_audit"],
        true
    );
    assert_eq!(reused["comparison"]["result"], "unresolved");
    let uncertain = forecast(6, "uncertain", "uniform", "future");
    assert_eq!(uncertain["comparison"]["result"], "unresolved");
    assert_eq!(uncertain["unavailable"], json!({}));
    let narrowed = forecast(7, "constant", "traced", "future_neg");
    assert_eq!(
        narrowed["predictions"]["traced"]["parameters"]["x"]["narrowed_by"],
        "known::base"
    );
    assert_eq!(
        narrowed["predictions"]["traced"]["points"][0]["parameters"]["x"],
        "0"
    );
    assert_eq!(narrowed["comparison"]["higher"], "constant");
    for (i, name, role, why) in [
        (8, "partial", "future", "no prediction"),
        (9, "wrong", "future", "contradicted"),
        (10, "uniform", "future_neg", "intermediate bounded shift"),
        (11, "negative", "guarded", "calibration.old"),
        (12, "negative", "positive", "nonnegative"),
        (13, "traced", "unknown", "unknown forecast role"),
    ] {
        let rejected = forecast(i, name, "constant", role);
        assert_eq!(rejected["comparison"]["result"], "unresolved", "{rejected}");
        assert!(
            rejected["unavailable"][name]
                .as_str()
                .is_some_and(|s| s.contains(why)),
            "{rejected}"
        );
    }
    let strict = LAB.replace("<= 0.003", "< 0.00322553");
    write(&strict);
    let edge = forecast(14, "force", "uniform", "future");
    assert_eq!(edge["comparison"]["result"], "unresolved", "{edge}");
    write(&LAB.replace("0.003 ", "0.00325 "));
    let blurred = forecast(15, "uniform", "force", "future");
    assert_eq!(blurred["comparison"]["result"], "overlap");
    assert_eq!(
        blurred["comparison"]["adjustments"]["force"]["lab::host_error"],
        "-322553/100000000"
    );
    assert_eq!(
        blurred["comparison"]["adjustments"]["uniform"]["lab::host_error"],
        "322553/100000000"
    );
    session.finish();
    assert_eq!(
        cli(
            root,
            &cache,
            &[
                "coverage",
                "models.plumb",
                "--scope",
                "known",
                "--forecast",
                "future"
            ]
        )["exit_code"],
        2
    );
}
