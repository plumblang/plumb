use serde_json::Value;
use std::fs;
use std::path::Path;
use std::process::Command;

const EXAMPLE: &str = "examples/cosmology/etherington_duality_lean.plumb";
const PROJECT: &str = "examples/cosmology/formal/etherington";
const SCOPE: &str = "std.cosmology.duality";
const BLOCK: &str = "std.cosmology.duality::duality_tilt";
const PREMISE: &str = "math.cand.etherington_reciprocity";
const CLAIM: &str = "etherington_reciprocity";
const THEOREM: &str = "Etherington.reciprocity_and_tolman";
const OBSERVATION: &str = "artola_2026_duality_tilt";
const AXIOM: &str = "propext";

#[test]
fn lean_reciprocity_reaches_the_distance_duality_audit() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let temp = tempfile::tempdir().unwrap();
    let command = |dir: &Path| {
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_plumb"));
        cmd.current_dir(dir)
            .env("PLUMB_LEAN_CACHE", temp.path().join("lean-cache"));
        cmd
    };
    let run = |mut cmd: Command| {
        let output = cmd.output().unwrap();
        assert!(
            output.status.success(),
            "{cmd:?}\n{}\n{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr),
        );
        String::from_utf8(output.stdout).unwrap()
    };
    let mut doctor = command(&root.join(PROJECT));
    doctor.args(["doctor", "--lean", "--json"]);
    let info: Value = serde_json::from_str(&run(doctor)).unwrap();
    let backend = &info["backend"];
    if info["available"] != true
        || backend["lake"].is_null()
        || ["bwrap", "namespace", "sandbox_exec"]
            .iter()
            .all(|p| backend[*p].is_null())
    {
        assert_ne!(
            std::env::var("PLUMB_REQUIRE_LEAN").as_deref(),
            Ok("1"),
            "The flagship audit requires a sandboxed Lean and Lake toolchain: {info}"
        );
        return;
    }

    let mut check = command(root);
    check.args(["check", EXAMPLE, "--json"]);
    let report: Value = serde_json::from_str(&run(check)).unwrap();
    let mut goal = command(root);
    goal.args(["lean", "goal", EXAMPLE, "--json"]);
    let goals: Vec<Value> = serde_json::from_str(&run(goal)).unwrap();
    for (claim, theorem) in [
        (CLAIM, THEOREM),
        (
            "photon_loss_strictly_dims",
            "Etherington.photon_loss_flux_and_eta",
        ),
    ] {
        let formal = &report["findings"][claim];
        assert_eq!(
            formal["disposition"]["outcome"]["outcome"], "conditional_result",
            "{formal}",
        );
        assert_eq!(
            formal["disposition"]["outcome"]["method"], "machine_checked_certificate",
            "{formal}",
        );
        let goal = goals.iter().find(|goal| goal["claim"] == claim).unwrap();
        assert_eq!(goal["carrier"], "OrderedField");
        assert_eq!(
            formal["measures"]["statement_sha256"],
            goal["statement_sha256"]
        );
        assert_eq!(formal["premise_admissibility"]["witness"], theorem);
        assert_eq!(formal["measures"]["axioms"], AXIOM);
    }

    for (theory, status) in [
        ("conserved_metric_photons", "consistent"),
        ("strong_photon_opacity", "contradicted"),
    ] {
        let out = temp.path().join(theory);
        let mut audit = command(root);
        audit
            .args(["audit", EXAMPLE, "--theory", theory, "--scope", SCOPE])
            .arg("--out")
            .arg(&out);
        run(audit);

        let receipt_path = out.join("receipt.json");
        let receipt: Value = serde_json::from_slice(&fs::read(&receipt_path).unwrap()).unwrap();
        let body = &receipt["body"];
        let block = &body["findings"][BLOCK];
        assert_eq!(body["audit_summary"]["status"], status, "{block}");
        let observation = block["observed"]
            .as_array()
            .unwrap()
            .iter()
            .find(|observation| observation["name"] == OBSERVATION)
            .unwrap_or_else(|| panic!("missing {OBSERVATION}: {block}"));
        let origins = observation["lineage"]["origins"].as_array().unwrap();
        for origin in [
            "std.astronomy.supernovae.des_dovekie.dovekie_shape_sample",
            "std.cosmology.lss.desi_dr2_bao.desi_dr2_bao",
        ] {
            assert!(origins.iter().any(|item| item == origin), "{observation}");
        }
        let assumptions = &block["assumptions"]["assumptions"];
        for id in ["stat.gaussian_compressed", "regime.flat_lcdm_background"] {
            assert_eq!(assumptions[id]["id"], id, "{block}");
        }
        if theory == "strong_photon_opacity" {
            assert!(assumptions[PREMISE].is_null(), "{block}");
            continue;
        }

        let proof = &assumptions[PREMISE]["discharged_by"];
        assert_eq!(proof["claim"], CLAIM, "{block}");
        assert_eq!(proof["checker"], "lean", "{block}");
        assert_eq!(proof["theorem"], THEOREM, "{block}");
        assert_eq!(proof["axioms"], serde_json::json!([AXIOM]), "{block}");
        let mut axioms = command(root);
        axioms.args([
            "--json",
            "axioms",
            EXAMPLE,
            "--theory",
            theory,
            "--scope",
            SCOPE,
            "--obligation",
            BLOCK,
        ]);
        let axioms: Value = serde_json::from_str(&run(axioms)).unwrap();
        let discharged = axioms["discharged"].as_array().unwrap();
        let entry = discharged.iter().find(|a| a["id"] == PREMISE);
        assert_eq!(entry.unwrap()["discharged_by"], *proof, "{axioms}");

        let mut trace = command(root);
        trace
            .arg("trace")
            .arg(receipt_path)
            .arg("--obligation")
            .arg(BLOCK);
        let trace = run(trace);
        for line in [
            &format!("discharged by {CLAIM} (lean) via {THEOREM} (axioms: [{AXIOM}])"),
            OBSERVATION,
            "stat.gaussian_compressed",
            "regime.flat_lcdm_background",
        ] {
            assert!(trace.contains(line), "{trace}");
        }
    }
}
