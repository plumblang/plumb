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
const THEOREM: &str = "Etherington.reciprocity_eta_eq_one";
const OBSERVATION: &str = "artola_2026_duality_tilt";
const AXIOMS: [&str; 3] = ["Classical.choice", "Quot.sound", "propext"];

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
    for claim in [CLAIM, "photon_loss_strictly_dims"] {
        let formal = &report["findings"][claim];
        assert_eq!(
            formal["disposition"]["outcome"]["outcome"], "conditional_result",
            "{formal}",
        );
        let axioms = formal["measures"]["axioms"].as_str().unwrap();
        assert!(
            axioms.is_empty() || axioms.split(", ").all(|axiom| AXIOMS.contains(&axiom)),
            "{formal}",
        );
    }

    for (theory, status) in [
        ("conserved_metric_photons", "not_contradicted"),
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
        assert_eq!(proof["theorem"], THEOREM, "{block}");
        assert_eq!(proof["axioms"], serde_json::json!(AXIOMS), "{block}");

        let mut trace = command(root);
        trace.arg("trace").arg(receipt_path).arg(BLOCK);
        let trace = run(trace);
        for line in [
            &format!(
                "discharged by {CLAIM} via {THEOREM} (axioms: [{}])",
                AXIOMS.join(", ")
            ),
            OBSERVATION,
            "stat.gaussian_compressed",
            "regime.flat_lcdm_background",
        ] {
            assert!(trace.contains(line), "{trace}");
        }
    }
}
