use crate::cli;
use serde_json::Value;
use std::fs;

#[test]
fn mathematical_names_survive_import_binding_checking_and_formatting() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    fs::write(
        root.join("library.plumb"),
        "def ρ(α, θ) when θ > 0 = 10 * α + θ\ndef θ = 2\n",
    )
    .unwrap();
    let path = root.join("main.plumb");
    let source = r#"import library (ρ as δ, θ)
def alpha = 7
def α = 3
def σ8=δ(θ=θ,α=α)
def π = 4
def Ω = 5
def ω = 8
def μ = 2
claim named_θ: σ8 == 32 and library.ρ(α, θ) == σ8 by exact_rational
claim different: α == alpha by exact_rational
claim outside: δ(θ = 0, α = 3) == 30 by exact_rational
claim constants: 3 < pi < π by interval_enclosure
claim symbols: μ * 1 um == 2 um and Ω * 1 Ohm == 5 Ohm and ω - Ω == 3 by exact_rational
claim slope: ∀ θ ∈ [0,1], deriv(θ,θ^2)==2*θ by exact_symbolic
role demo.ρ: Dimensionless
measurement observed: demo.ρ = 32 +- 1 {}
theory model {
  param Ω_m in [0, 5]
  predict demo.ρ = δ(α = Ω_m, θ = θ)
}
compare equal: observed ~ model at Ω_m = 3 accept chi2 ≤ 4 expect compared by gaussian_ldlt
compare unequal: observed ~ model at Ω_m = 2 accept chi2 ≤ 4 expect conflict by gaussian_ldlt
"#;
    fs::write(&path, source).unwrap();
    let check = || {
        let out = cli(root, &["--json", "check", "main.plumb"]);
        assert!(out.status.success(), "{out:?}");
        serde_json::from_slice::<Value>(&out.stdout).unwrap()
    };
    let report = check();
    let findings = &report["findings"];
    let outcome = |name: &str| &findings[name]["disposition"]["outcome"]["outcome"];
    for name in ["named_θ", "constants", "symbols", "slope"] {
        assert_eq!(outcome(name), "conditional_result", "{name}: {report}");
    }
    assert_eq!(outcome("different"), "conflict");
    assert_eq!(
        findings["outside"]["disposition"]["reason"],
        "domain_violation"
    );
    assert_eq!(outcome("equal"), "compared");
    assert_eq!(findings["equal"]["measures"]["chi2"], "0");
    assert_eq!(outcome("unequal"), "conflict");
    assert_eq!(findings["unequal"]["measures"]["chi2"], "100");

    assert!(cli(root, &["fmt", "main.plumb"]).status.success());
    let formatted = fs::read_to_string(&path).unwrap();
    assert!(formatted.contains("def σ8 = δ(θ = θ, α = α)"));
    assert!(formatted.contains("forall θ in [0, 1], deriv(θ, θ^2) == 2 * θ"));
    assert!(
        cli(root, &["fmt", "--check", "main.plumb"])
            .status
            .success()
    );
    let after = check();
    assert_eq!(report["ir_sha256"], after["ir_sha256"]);
    assert_eq!(report["findings"], after["findings"]);
    fs::write(&path, formatted.replace("Ω_m", "Omega_m")).unwrap();
    assert_ne!(report["ir_sha256"], check()["ir_sha256"]);
}

#[test]
fn ascii_spellings_cannot_bind_greek_parameters() {
    let dir = tempfile::tempdir().unwrap();
    fs::write(
        dir.path().join("main.plumb"),
        "def ρ(α, θ) = α + θ\ndef res = ρ(alpha = 3, θ = 2)\n",
    )
    .unwrap();
    let out = cli(dir.path(), &["--json", "check", "main.plumb"]);
    assert_eq!(out.status.code(), Some(2), "{out:?}");
    let report: Value = serde_json::from_slice(&out.stdout).unwrap();
    let diagnostics = report["diagnostics"].as_array().unwrap();
    assert_eq!(diagnostics.len(), 2);
    for (diagnostic, column, message) in [
        (&diagnostics[0], 11, "`ρ` is missing argument(s) `α`"),
        (&diagnostics[1], 13, "`ρ` has no parameter `alpha`"),
    ] {
        assert_eq!(diagnostic["code"], "P0301");
        assert_eq!(diagnostic["message"], message);
        assert_eq!(diagnostic["line"], 2);
        assert_eq!(diagnostic["column"], column);
    }
}

#[test]
fn diagnostics_preserve_spelling_and_character_columns() {
    let dir = tempfile::tempdir().unwrap();
    for (source, code, column, message) in [
        ("def α = 2", "P0121", 5, "duplicate definition of `α`"),
        ("def ρ = alpha", "P0120", 9, "`alpha`"),
        ("def ρ = α + Ω", "P0001", 13, "U+2126"),
        ("def ρ = α\u{301}", "P0001", 10, "U+0301"),
        ("def ρ = α\u{200d}", "P0001", 10, "U+200D"),
        ("def ρ = 1 Ω", "P0124", 11, "unknown unit `Ω`"),
        ("def ρ = \\alpha", "P0001", 9, "U+005C"),
    ] {
        let source = format!("def α = 1\n{source}\n");
        fs::write(dir.path().join("main.plumb"), &source).unwrap();
        let out = cli(dir.path(), &["--json", "check", "main.plumb"]);
        assert_eq!(out.status.code(), Some(2), "{out:?}");
        let report: Value = serde_json::from_slice(&out.stdout).unwrap();
        let diagnostics = report["diagnostics"].as_array().unwrap();
        assert_eq!(diagnostics.len(), 1, "{report}");
        let d = &diagnostics[0];
        assert_eq!(d["code"], code, "{source}");
        assert_eq!(d["line"], 2);
        assert_eq!(d["column"], column, "{source}");
        assert!(d["message"].as_str().unwrap().contains(message), "{d}");
    }
}
