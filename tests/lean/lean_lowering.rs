use serde_json::Value;
use std::{fs, path::Path, process::Command};

const INTRO_FIELD: &str = "intro PlumbR PlumbZero PlumbOne PlumbAdd PlumbSub PlumbMul \
    PlumbNeg PlumbInv PlumbLe PlumbLt PlumbAddAssoc PlumbAddComm PlumbZeroAdd \
    PlumbAddLeftNeg PlumbSubEq PlumbMulAssoc PlumbMulComm PlumbOneMul PlumbLeftDistrib \
    PlumbZeroNeOne PlumbMulInvCancel PlumbLeRefl PlumbLeTrans PlumbLeAntisymm PlumbLeTotal \
    PlumbLtIff PlumbAddLe PlumbMulPos PlumbZeroLtOne";

fn cli(root: &Path, args: &[&str]) -> Value {
    let output = Command::new(env!("CARGO_BIN_EXE_plumb"))
        .current_dir(root)
        .env("PLUMB_LEAN_CACHE", root.join("../cache"))
        .env_remove("PLUMB_LEAN_OLEAN_CACHE")
        .args(args)
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{args:?}: {}\n{}",
        String::from_utf8_lossy(&output.stderr),
        String::from_utf8_lossy(&output.stdout)
    );
    serde_json::from_slice(&output.stdout).unwrap()
}

fn check(root: &Path) -> Value {
    cli(root, &["check", "main.plumb", "--json"])
}

fn live_backend(_root: &Path, needs_lake: bool) -> Option<Value> {
    static DOCTOR: std::sync::OnceLock<Value> = std::sync::OnceLock::new();
    let info = DOCTOR.get_or_init(|| {
        let temp = tempfile::tempdir().unwrap();
        let probe_root = temp.path().join("workspace");
        fs::create_dir(&probe_root).unwrap();
        cli(&probe_root, &["doctor", "--lean", "--json"])
    });
    let backend = &info["backend"];
    let available = info["available"] == true
        && (!backend["bwrap"].is_null()
            || !backend["namespace"].is_null()
            || !backend["sandbox_exec"].is_null())
        && (!needs_lake || !backend["lake"].is_null());
    assert!(
        available || std::env::var("PLUMB_REQUIRE_LEAN").as_deref() != Ok("1"),
        "required sandboxed Lean backend is unavailable (Lake required: {needs_lake}): {info}"
    );
    available.then(|| info.clone())
}

fn goal(root: &Path, claim: &str) -> Value {
    cli(
        root,
        &["lean", "goal", "main.plumb", "--claim", claim, "--json"],
    )[0]
    .clone()
}

fn certificate(report: &Value, name: &str) {
    let finding = &report["findings"][name];
    assert_eq!(
        finding["disposition"]["outcome"]["method"], "machine_checked_certificate",
        "{name}: {finding}"
    );
}

fn refused(report: &Value, name: &str) {
    let finding = &report["findings"][name];
    assert_eq!(
        finding["disposition"]["reason"], "domain_violation",
        "{name}: {finding}"
    );
}

#[test]
fn std_proofs_check_quantifiers_algebra_and_definedness() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path().join("workspace");
    fs::create_dir(&root).unwrap();
    let Some(info) = live_backend(&root, false) else {
        return;
    };
    let source = r#"
claim universal : forall x in [0, inf), x >= 0 by lean "universal.lean"
claim existential : exists x in (0, 2], x == 1 by lean "existential.lean"
claim nested : forall x in [0, 1], exists y in [x, x], y == x by lean "nested.lean"
claim derivative : forall x in [-1, 1], deriv(x, x^2 + 3*x) == 2*x + 3 by lean "derivative.lean"
claim piecewise : forall x in [-1, 1], (let y = x in if y != 0 then 1 / y else 0) * x == 1 or not (x != 0) by lean "piecewise.lean"
claim powers : forall x in [1, 2], x^5 == x^4*x by lean "powers.lean"
claim scalar_ops : forall plumb_0 in [0, 1], min(max(0, abs(plumb_0)), 1) == plumb_0 by lean "scalar_ops.lean"
claim empty_closed : forall x in [1, 0], 1 == 2 by lean "trivial.lean"
claim empty_open : forall x in (1, 1), 1 == 2 by lean "trivial.lean"
claim empty_symbolic : forall a in [0, 2], forall x in [a, 0], 1 == 2 by lean "trivial.lean"
claim vacuous : forall a in [1, 2], forall x in [a, 0], x == x by lean "trivial.lean"
claim undefined : forall x in [-1, 1], (1 / x) * 0 == 0 by lean "undefined.lean"
"#;
    let file = root.join("main.plumb");
    fs::write(&file, source).unwrap();
    for (file, body) in [
        ("universal.lean", "intros; assumption"),
        (
            "existential.lean",
            r#"refine ⟨PlumbOne, PlumbZeroLtOne, ?_, rfl⟩
  have base := (PlumbLtIff _ _).mp PlumbZeroLtOne
  have lifted := PlumbAddLe _ _ PlumbOne base.1
  rwa [PlumbAddComm PlumbOne PlumbZero, PlumbZeroAdd] at lifted"#,
        ),
        (
            "nested.lean",
            "intro x _ _\n  exact ⟨PlumbLeRefl x, x, PlumbLeRefl x, PlumbLeRefl x, rfl⟩",
        ),
        ("derivative.lean", "intros; rfl"),
        (
            "piecewise.lean",
            r#"intro x _ _
  constructor
  · exact fun h => h
  · by_cases h : x ≠ PlumbZero
    · left
      rw [if_pos h, PlumbOneMul, PlumbMulComm]
      exact PlumbMulInvCancel x h
    · exact Or.inr h"#,
        ),
        ("powers.lean", "intro x _ _\n  rw [PlumbMulComm]"),
        ("scalar_ops.lean", "intro plumb_0 lo hi\n  simp [lo, hi]"),
        ("trivial.lean", "intros; rfl"),
        (
            "undefined.lean",
            "intro x _ _\n  constructor <;> grind [PlumbZeroAdd, PlumbAddAssoc, PlumbAddLeftNeg, PlumbLeftDistrib]",
        ),
    ] {
        fs::write(root.join(file), format!("by\n  {INTRO_FIELD}\n  {body}")).unwrap();
    }
    let report = check(&root);
    for claim in [
        "universal",
        "existential",
        "nested",
        "derivative",
        "piecewise",
        "powers",
        "scalar_ops",
    ] {
        certificate(&report, claim);
        assert_eq!(
            report["findings"][claim]["measures"]["verifier_mode"],
            info["backend"]["mode"]
        );
    }
    for claim in [
        "undefined",
        "empty_closed",
        "empty_open",
        "empty_symbolic",
        "vacuous",
    ] {
        refused(&report, claim);
    }
    for claim in ["empty_closed", "empty_open"] {
        assert_eq!(
            report["findings"][claim]["disposition"]["detail"],
            "quantifier interval is empty"
        );
    }

    fs::write(root.join("existential.lean"), "by exact True.intro").unwrap();
    fs::write(&file, source.replace("x >= 0", "x >= 1")).unwrap();
    let report = check(&root);
    refused(&report, "universal");
    refused(&report, "existential");
}

#[test]
fn lean_refutations_respect_theory_where_clauses() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path().join("workspace");
    fs::create_dir(&root).unwrap();
    if live_backend(&root, false).is_none() {
        return;
    }
    fs::write(
        root.join("main.plumb"),
        r#"
theory Base {
  param p : 1 in [0, 1]
  where p == 0
}
theory T extends Base {}
theory Split {
  param p : 1 in [0, 1]
  where p == 0 or 1/p == 1
}
theory Guard {
  param p : 1 in [0, 1]
  where (if p == 1 or 1/p == 1 then 1 else 0) == 0
}
theory Empty {
  param p : 1 in [0, 1]
  where p == 0
  where p == 1
}
theory Outside {
  param p : 1 in [0, 1]
  where p == 2
}
theory Negated {
  param p : 1 in [0, 1]
  where not (p == 0 or 1/p == 1)
}
theory Unsupported {
  param p : 1 in [0, 1]
  where p == integral(x in range(0, 1), x)
}
claim in_domain : T.p == 0 by lean "proof.lean"
claim wrong_refutation : T.p == 0 by lean refute "one.lean"
claim right_refutation : T.p == 1 by lean refute "zero.lean"
claim split_proof : Split.p != 0 by lean "nonzero.lean"
claim split_refutation : Split.p != 0 by lean refute "split_zero.lean"
claim undefined_guard : Guard.p != 0 by lean refute "guard_zero.lean"
claim empty_proof : Empty.p != Empty.p by lean "empty.lean"
claim empty_refutation : Empty.p != Empty.p by lean refute "split_zero.lean"
claim outside_proof : Outside.p != Outside.p by lean "empty.lean"
claim negated : Negated.p != 0 by lean "nonzero.lean"
claim unsupported : Unsupported.p == 0 by lean "proof.lean"
"#,
    )
    .unwrap();
    for (file, body) in [
        (
            "guard_zero.lean",
            r#"intro all
  have le := (PlumbLtIff _ _).mp PlumbZeroLtOne
  apply all PlumbZero (PlumbLeRefl _) le.1 _ rfl
  simp [PlumbZeroNeOne]"#,
        ),
        ("nonzero.lean", "intro p lo hi allowed\n  exact allowed.1"),
        (
            "split_zero.lean",
            r#"intro all
  have le := (PlumbLtIff _ _).mp PlumbZeroLtOne
  exact all PlumbZero (PlumbLeRefl _) le.1 (Or.inl rfl) rfl"#,
        ),
        (
            "empty.lean",
            "intro p lo hi zero one\n  exact fun _ => PlumbZeroNeOne (zero.symm.trans one)",
        ),
        ("proof.lean", "intro p lo hi allowed\n  exact allowed"),
        (
            "one.lean",
            r#"intro all
  have le := (PlumbLtIff _ _).mp PlumbZeroLtOne
  exact PlumbZeroNeOne (all PlumbOne le.1 (PlumbLeRefl _)).symm"#,
        ),
        (
            "zero.lean",
            r#"intro all
  have le := (PlumbLtIff _ _).mp PlumbZeroLtOne
  exact PlumbZeroNeOne (all PlumbZero (PlumbLeRefl _) le.1 rfl)"#,
        ),
    ] {
        fs::write(root.join(file), format!("by\n  {INTRO_FIELD}\n  {body}")).unwrap();
    }
    let report = check(&root);
    certificate(&report, "in_domain");
    assert_eq!(
        report["findings"]["in_domain"]["assumptions"]["assumptions"]["Base::where.1"]["introduced_by"],
        "Base",
    );
    assert_eq!(
        report["findings"]["undefined_guard"]["disposition"]["reason"],
        "unsupported",
    );
    refused(&report, "split_proof");
    certificate(&report, "split_refutation");
    assert_eq!(
        report["findings"]["split_refutation"]["disposition"]["outcome"]["outcome"],
        "conflict",
    );
    for name in ["empty_proof", "empty_refutation", "outside_proof"] {
        refused(&report, name);
        let finding = &report["findings"][name];
        assert_eq!(finding["premise_admissibility"]["status"], "unchecked");
        assert!(
            finding["disposition"]["detail"]
                .as_str()
                .unwrap()
                .contains("empty")
        );
    }
    assert_eq!(
        report["findings"]["negated"]["disposition"]["reason"],
        "unsupported"
    );
    refused(&report, "wrong_refutation");
    certificate(&report, "right_refutation");
    assert_eq!(
        report["findings"]["unsupported"]["disposition"]["reason"],
        "unsupported"
    );
    assert_eq!(
        report["findings"]["right_refutation"]["disposition"]["outcome"]["outcome"],
        "conflict"
    );
}

#[test]
fn lake_checks_bounded_parameters_against_a_pinned_statement_and_axiom_policy() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path().join("workspace");
    let formal = root.join("formal");
    fs::create_dir_all(&formal).unwrap();
    let Some(info) = live_backend(&root, true) else {
        return;
    };
    fs::write(
        formal.join("lakefile.toml"),
        "name = \"formal\"\n[[lean_lib]]\nname = \"Demo\"\n",
    )
    .unwrap();
    fs::write(formal.join("Demo.lean"), "import Std").unwrap();
    fs::write(
        root.join("main.plumb"),
        r#"
theory T {
  param p : 1 in [2, 3]
  def f(x : 1) = p + x
}
theory Empty {
  param p : 1 in [3, 2]
}
claim certified : T.f(1) >= 3 by lean theorem Demo.certified from lake "formal" module Demo
claim missing : T.f(1) >= 3 by lean theorem Demo.missing from lake "formal" module Demo
claim tainted : T.f(1) >= 3 by lean theorem Demo.tainted from lake "formal" module Demo
claim rational_only : forall x in [1, 2], x * x != 2 by lean theorem Demo.rational_only from lake "formal" module Demo
claim rational_counter : exists x in [1, 2], x * x == 2 by lean refute theorem Demo.rational_counter from lake "formal" module Demo
claim false_square : forall x in [1, 2], x * x == 0 by lean refute theorem Demo.false_square from lake "formal" module Demo
claim empty_param : Empty.p == Empty.p by lean theorem Demo.certified from lake "formal" module Demo
"#,
    )
    .unwrap();
    let target = goal(&root, "certified");
    assert_eq!(target["carrier"], "OrderedField");
    assert_eq!(target["imports"], serde_json::json!(["Std"]));
    let proposition = target["proposition"].as_str().unwrap();
    let counter_target = goal(&root, "rational_counter");
    let (telescope, body) = counter_target["proposition"]
        .as_str()
        .unwrap()
        .rsplit_once("\n  (¬ ")
        .unwrap();
    let old_target = format!("¬ ({telescope}\n  {body}");
    let false_target = goal(&root, "false_square");
    let false_target = false_target["proposition"].as_str().unwrap();
    fs::write(
        formal.join("Demo.lean"),
        format!(
            r#"
import Std
namespace Demo
abbrev Target := {proposition}
theorem certified : Target := by
  {INTRO_FIELD}
  intro «p_T_p» lo hi
  rw [PlumbAddComm «p_T_p» PlumbOne]
  apply PlumbAddLe
  assumption
axiom rogue : Target
theorem tainted : Target := rogue

theorem rational_only : ∀ (x : Rat), (1 : Rat) ≤ x → x ≤ (2 : Rat) → x * x ≠ (2 : Rat) := by
  intro x _ _ square
  have reduced : Nat.Coprime (x.num * x.num).natAbs (x.den * x.den) := by
    simpa [Int.natAbs_mul, Nat.pow_two] using x.reduced.pow 2 2
  have num := congrArg Rat.num square
  rw [Rat.num_mul, reduced.gcd_eq_one] at num
  have eq : x.num * x.num = 2 := by simpa using num
  have residue := congrArg (fun n : Int => n % 4) eq
  change (x.num * x.num) % 4 = 2 at residue
  rw [Int.mul_emod] at residue
  have cases : x.num % 4 = 0 ∨ x.num % 4 = 1 ∨ x.num % 4 = 2 ∨ x.num % 4 = 3 := by omega
  rcases cases with case0 | case1 | case2 | case3 <;> simp_all

theorem rational_counter : {old_target} := by
  intro universal
  have witness := universal Rat 0 1 (· + ·) (· - ·) (· * ·) Neg.neg Rat.inv
    (· ≤ ·) (· < ·) Rat.add_assoc Rat.add_comm Rat.zero_add Rat.neg_add_cancel
    Rat.sub_eq_add_neg Rat.mul_assoc Rat.mul_comm Rat.one_mul Rat.mul_add
    (by decide) Rat.mul_inv_cancel (fun _ => Rat.le_refl) (fun _ _ _ => Rat.le_trans)
    (fun _ _ => Rat.le_antisymm) (fun _ _ => Rat.le_total)
    (fun _ _ => Rat.lt_iff_le_and_not_ge) (fun _ _ _ => Rat.add_le_add_left.mpr)
    (fun _ _ => Rat.mul_pos) (by decide)
  obtain ⟨x, lo, hi, square⟩ := witness
  have two : (1 : Rat) + 1 = 2 := by decide +kernel
  rw [two] at hi square
  exact rational_only x lo hi square

theorem false_square : {false_target} := by
  {INTRO_FIELD}
  intro all
  have le := (PlumbLtIff _ _).mp PlumbZeroLtOne
  have hi := PlumbAddLe _ _ PlumbOne le.1
  rw [PlumbAddComm PlumbOne PlumbZero, PlumbZeroAdd] at hi
  have square := all PlumbOne (PlumbLeRefl _) hi
  exact PlumbZeroNeOne ((PlumbOneMul PlumbOne).symm.trans square).symm
end Demo
"#
        ),
    )
    .unwrap();
    let report = check(&root);
    certificate(&report, "certified");
    assert_eq!(
        report["findings"]["certified"]["measures"]["verifier_mode"],
        info["backend"]["mode"]
    );
    refused(&report, "missing");
    refused(&report, "tainted");
    refused(&report, "rational_only");
    let mismatch = &report["findings"]["rational_only"]["disposition"]["detail"];
    assert!(
        mismatch.as_str().unwrap().contains("Type mismatch"),
        "{mismatch}"
    );
    refused(&report, "rational_counter");
    assert!(
        report["findings"]["rational_counter"]["disposition"]["detail"]
            .as_str()
            .unwrap()
            .contains("Type mismatch"),
        "{report}"
    );
    certificate(&report, "false_square");
    let conflict = &report["findings"]["false_square"]["disposition"]["outcome"];
    assert_eq!(conflict["outcome"], "conflict", "{conflict}");
    assert_eq!(conflict["kind"], "exact_witness", "{conflict}");
    refused(&report, "empty_param");
    assert_eq!(
        report["findings"]["empty_param"]["disposition"]["detail"],
        "theory parameter interval is empty"
    );
}

#[test]
fn goal_json_identifies_mathlib_and_exact_real_form() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path().join("workspace");
    fs::create_dir(&root).unwrap();
    fs::write(root.join("proof.lean"), "by rfl").unwrap();
    fs::write(
        root.join("main.plumb"),
        r#"
claim real : forall x in [1, 2], sqrt(x) == sqrt(x) and
  exp(ln(x)) == x and sin(90 deg) == 1 and cos(0 rad) == 1 and pi > 3 and
  deriv(x, exp(x / 2)) == exp(x / 2) / 2
  by lean "proof.lean"
"#,
    )
    .unwrap();
    let goal = goal(&root, "real");
    assert_eq!(goal["carrier"], "Real");
    let imports = goal["imports"].as_array().unwrap();
    assert!(
        imports
            .iter()
            .all(|module| module.as_str().unwrap().starts_with("Mathlib."))
    );
    let prop = goal["proposition"].as_str().unwrap();
    for fragment in [
        "∀ (x : Real)",
        "((1 : Rat) : Real)",
        "Real.sqrt",
        "Real.exp",
        "Real.log",
        "Real.sin",
        "Real.cos",
        "Real.pi",
        "deriv (fun x : Real =>",
    ] {
        assert!(prop.contains(fragment), "{fragment}: {prop}");
    }
}

#[test]
fn real_claim_requires_trusted_mathlib() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path().join("workspace");
    fs::create_dir(&root).unwrap();
    if live_backend(&root, false).is_none() {
        return;
    }
    fs::write(root.join("proof.lean"), "by rfl").unwrap();
    fs::write(
        root.join("main.plumb"),
        r#"claim real : exp(0) == exp(0) by lean "proof.lean""#,
    )
    .unwrap();
    let report = check(&root);
    let finding = &report["findings"]["real"]["disposition"];
    assert_eq!(finding["reason"], "backend_unavailable", "{finding}");
    assert!(
        finding["detail"]
            .as_str()
            .unwrap()
            .contains("PLUMB_LEAN_OLEAN_CACHE"),
        "{finding}"
    );
}

#[test]
fn reentering_a_child_restores_its_parameter_box_for_ancestor_reads() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path().join("workspace");
    fs::create_dir(&root).unwrap();
    fs::write(
        root.join("bound.lean"),
        format!("by\n  {INTRO_FIELD}\n  intros\n  first | assumption | constructor <;> (intros; assumption)"),
    )
    .unwrap();
    fs::write(
        root.join("main.plumb"),
        r#"
theory base {
  param p in [0, 1]
  def identity = base.p
  def out = sibling.reenter
  def reenter = proposal.identity
}
theory proposal extends base { override param p in [0, 3] }
theory sibling extends base { override param p in [0, 0] }
claim direct : proposal.p <= 0 by lean "bound.lean"
claim reentered : proposal.out <= 0 by lean "bound.lean"
claim sibling_control : sibling.identity <= 0 by lean "bound.lean"
"#,
    )
    .unwrap();
    assert_eq!(
        goal(&root, "direct")["proposition"],
        goal(&root, "reentered")["proposition"]
    );
    if live_backend(&root, false).is_some() {
        let report = check(&root);
        certificate(&report, "sibling_control");
        refused(&report, "reentered");
    }
}

#[test]
fn lean_checks_unboxed_and_dependent_theory_domains() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path().join("workspace");
    fs::create_dir(&root).unwrap();
    if live_backend(&root, false).is_none() {
        return;
    }
    fs::write(
        root.join("main.plumb"),
        r#"
theory T {
  param p : 1
  where p == 0
}
theory U {
  param p : 1
  where p > 0
}
theory E { param p : 1 in [0, 1] }
theory D {
  param q : 1 in [0, E.p]
  where q <= 1
}
theory H {
  param q : 1 in [0, 1]
  where q == 0
}
theory B { param p : 1 in [0, H.q] }
claim unboxed_eq : T.p == 0 by lean "unboxed.lean"
claim unboxed_refutation : T.p != 0 by lean refute "zero.lean"
claim unboxed_positive : U.p > 0 by lean "unboxed.lean"
claim dependent : D.q <= 1 by lean "dependent.lean"
claim bound_premise : B.p == 0 by lean "bound.lean"
"#,
    )
    .unwrap();
    for (file, body) in [
        ("unboxed.lean", "intro p domain\n  exact domain"),
        ("zero.lean", "intro all\n  exact all PlumbZero rfl rfl"),
        (
            "dependent.lean",
            r#"intro p hlo hhi
  constructor
  · exact hlo
  · intro q qlo qhi domain
    exact domain"#,
        ),
        (
            "bound.lean",
            r#"intro q hqlo hqhi hq
  constructor
  · exact hqlo
  · intro p hplo hphi
    rw [hq] at hphi
    exact PlumbLeAntisymm _ _ hphi hplo"#,
        ),
    ] {
        fs::write(root.join(file), format!("by\n  {INTRO_FIELD}\n  {body}")).unwrap();
    }
    let report = check(&root);
    for name in ["unboxed_eq", "unboxed_positive", "dependent"] {
        certificate(&report, name);
        assert_eq!(
            report["findings"][name]["premise_admissibility"]["status"], "unchecked",
            "{name}: {}",
            report["findings"][name]
        );
    }
    certificate(&report, "unboxed_refutation");
    assert_eq!(
        report["findings"]["unboxed_refutation"]["disposition"]["outcome"]["outcome"],
        "conflict"
    );
    certificate(&report, "bound_premise");
    assert_eq!(
        report["findings"]["bound_premise"]["assumptions"]["assumptions"]["H::where.1"]["introduced_by"],
        "H",
    );
}

#[test]
fn lean_respects_dependent_and_inherited_domain_premises() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path().join("workspace");
    fs::create_dir(&root).unwrap();
    if live_backend(&root, false).is_none() {
        return;
    }
    fs::write(
        root.join("main.plumb"),
        r#"
theory E {
  param p : 1 in [0, 1]
  where p == 1
}
theory D {
  param q : 1 in [1, E.p]
  where q == 1
}
theory Guard {
  param p : 1 in [0, 1]
  where (if 1 < p < 1/p then 1 else 0) == 0
}
theory EmptyExtra {
  param p : 1 in [0, 1]
  param extra : 1
  where p == 0
  where p == 1
}
theory EmptyInverted {
  param p : 1 in [0, 1]
  param extra : 1 in [1, 0]
  where p == 0
  where p == 1
}
theory Base {
  param p : 1 in [0, 1]
  def val = p
  where Base.val == 2
}
theory Wide extends Base {
  override param p : 1 in [0, 2]
}
claim dependent : D.q == D.q by lean refute "dependent.lean"
claim guard : Guard.p != 0 by lean "guard.lean"
claim empty_extra : EmptyExtra.p != EmptyExtra.p by lean "empty.lean"
claim empty_inverted : EmptyInverted.p != EmptyInverted.p by lean "empty.lean"
claim wide : Wide.p == 2 by lean "proof.lean"
"#,
    )
    .unwrap();
    for (file, proof) in [
        (
            "dependent.lean",
            r#"intro all
  have le := (PlumbLtIff _ _).mp PlumbZeroLtOne
  exact le.2 (all PlumbZero (PlumbLeRefl _) le.1).1"#,
        ),
        ("proof.lean", "intro p lo hi allowed\n  exact allowed"),
        ("guard.lean", "intro p lo hi allowed\n  exact allowed.1"),
        (
            "empty.lean",
            "intro p lo hi zero one\n  exact fun _ => PlumbZeroNeOne (zero.symm.trans one)",
        ),
    ] {
        fs::write(root.join(file), format!("by\n  {INTRO_FIELD}\n  {proof}")).unwrap();
    }

    let lowered = goal(&root, "dependent");
    let proposition = lowered["proposition"].as_str().unwrap();
    let premise = proposition.find("«p_E_p» = PlumbOne").unwrap();
    let order = proposition.find("PlumbLe PlumbOne «p_E_p»").unwrap();
    assert!(premise < order, "{proposition}");

    let report = check(&root);
    refused(&report, "dependent");
    for name in ["empty_extra", "empty_inverted"] {
        refused(&report, name);
        assert!(
            report["findings"][name]["disposition"]["detail"]
                .as_str()
                .unwrap()
                .contains("empty"),
            "{name}: {}",
            report["findings"][name]
        );
    }
    assert_eq!(
        report["findings"]["guard"]["disposition"]["reason"],
        "unsupported"
    );
    certificate(&report, "wide");
}

#[test]
fn lean_orders_same_theory_where_before_dependent_bound() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path().join("workspace");
    fs::create_dir(&root).unwrap();
    let live = live_backend(&root, false).is_some();
    fs::write(
        root.join("dependent.lean"),
        format!(
            "by\n  {INTRO_FIELD}\n  intro all\n  have le := (PlumbLtIff _ _).mp PlumbZeroLtOne\n  exact le.2 (all PlumbZero (PlumbLeRefl _) le.1).1"
        ),
    )
    .unwrap();
    for auxiliary in ["z", "b"] {
        fs::write(
            root.join("main.plumb"),
            format!(
                r#"
theory T {{
  param a : 1 in [0, 1]
  param {auxiliary} : 1 in [0, 0]
  param q : 1 in [1, T.a]
  where a + {auxiliary} == 1
}}
claim reflexive : T.q == T.q by lean refute "dependent.lean"
"#
            ),
        )
        .unwrap();

        let lowered = goal(&root, "reflexive");
        let proposition = lowered["proposition"].as_str().unwrap();
        let premise = format!("(PlumbAdd «p_T_a» «p_T_{auxiliary}») = PlumbOne");
        let order = proposition.find("PlumbLe PlumbOne «p_T_a»").unwrap();
        assert!(proposition.find(&premise).unwrap() < order, "{proposition}");
        if live {
            refused(&check(&root), "reflexive");
        }
    }

    if live {
        fs::write(
            root.join("main.plumb"),
            r#"
theory E {
  param p : 1 in [0, 1]
  where E.p == 1
  where E.p == 0
}
claim impossible : E.p != E.p by lean "empty.lean"
"#,
        )
        .unwrap();
        fs::write(
            root.join("empty.lean"),
            format!(
                "by\n  {INTRO_FIELD}\n  intro p lo hi one zero\n  exact fun _ => PlumbZeroNeOne (zero.symm.trans one)"
            ),
        )
        .unwrap();
        let report = check(&root);
        refused(&report, "impossible");
        assert!(
            report["findings"]["impossible"]["disposition"]["detail"]
                .as_str()
                .unwrap()
                .contains("empty")
        );
    }
}

#[test]
fn lean_orders_transitive_where_premises_before_a_dependent_bound() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path().join("workspace");
    fs::create_dir(&root).unwrap();
    fs::write(
        root.join("main.plumb"),
        r#"
theory T {
  param a : 1 in [0, 1]
  param q : 1 in [1, T.a]
  param z : 1 in [0, 1]
  param zz : 1 in [1, 1]
  where a == z
  where z == zz
}
claim reflexive : T.q == T.q by lean refute "refute.lean"
"#,
    )
    .unwrap();
    fs::write(
        root.join("refute.lean"),
        format!(
            "by\n  {INTRO_FIELD}\n  intro all\n  have le := (PlumbLtIff _ _).mp PlumbZeroLtOne\n  exact le.2 (all PlumbZero (PlumbLeRefl _) le.1 PlumbZero (PlumbLeRefl _) le.1 rfl).1"
        ),
    )
    .unwrap();

    let lowered = goal(&root, "reflexive");
    let proposition = lowered["proposition"].as_str().unwrap();
    let bound = proposition.find("PlumbLe PlumbOne «p_T_a»").unwrap();
    for premise in ["«p_T_a» = «p_T_z»", "«p_T_z» = «p_T_zz»"] {
        assert!(proposition.find(premise).unwrap() < bound, "{proposition}");
    }
    if live_backend(&root, false).is_some() {
        refused(&check(&root), "reflexive");
    }
}

const BOUND_DESCENDANT_THEORY: &str = r#"
theory T {
  param a : 1 in [0, 1]
  param q : 1 in [1, T.a]
  param r : 1 in [0, T.q]
  where a == r
}
"#;

#[test]
fn lean_orders_where_premises_on_bound_descendants_after_their_bound() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path().join("workspace");
    fs::create_dir(&root).unwrap();
    fs::write(
        root.join("main.plumb"),
        format!(
            r#"{BOUND_DESCENDANT_THEORY}
claim reflexive : T.q == T.q by lean "proof.lean""#
        ),
    )
    .unwrap();

    let lowered = goal(&root, "reflexive");
    let proposition = lowered["proposition"].as_str().unwrap();
    let bound = proposition.find("PlumbLe PlumbOne «p_T_a»").unwrap();
    let binder = proposition.find("∀ («p_T_r»").unwrap();
    let premise = proposition.find("«p_T_a» = «p_T_r»").unwrap();
    assert!(bound < binder && binder < premise, "{proposition}");
}

#[test]
fn lean_refutation_requires_a_complete_admissible_assignment() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path().join("workspace");
    fs::create_dir(&root).unwrap();
    if live_backend(&root, false).is_none() {
        return;
    }
    fs::write(
        root.join("main.plumb"),
        format!(
            r#"{BOUND_DESCENDANT_THEORY}
claim invalid_counterexample : T.q == T.q by lean refute "partial.lean"
claim valid_counterexample : T.q != T.q by lean refute "complete.lean"
"#
        ),
    )
    .unwrap();
    for (file, proof) in [
        (
            "partial.lean",
            r#"intro all
  have le := (PlumbLtIff _ _).mp PlumbZeroLtOne
  exact le.2 (all PlumbZero (PlumbLeRefl _) le.1).1"#,
        ),
        (
            "complete.lean",
            r#"intro all
  have le := ((PlumbLtIff _ _).mp PlumbZeroLtOne).1
  have refl := PlumbLeRefl PlumbOne
  exact all PlumbOne le refl PlumbOne refl refl PlumbOne le refl rfl refl le rfl"#,
        ),
    ] {
        fs::write(root.join(file), format!("by\n  {INTRO_FIELD}\n  {proof}")).unwrap();
    }
    let report = check(&root);
    refused(&report, "invalid_counterexample");
    certificate(&report, "valid_counterexample");
    assert_eq!(
        report["findings"]["valid_counterexample"]["disposition"]["outcome"]["outcome"],
        "conflict"
    );
}

#[test]
fn lean_where_binds_only_the_active_theory_parameters() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path().join("workspace");
    fs::create_dir(&root).unwrap();
    fs::write(
        root.join("main.plumb"),
        r#"
theory T {
  param p : 1 in [0, 1]
  param k : 1 in [0, 1]
  where T.p == 1
}
theory Replaced extends T {
  override def p : Dimensionless = 1
}
theory Inherited extends T {
}
claim replaced : Replaced.k == Replaced.k by lean "replaced.lean"
claim inherited : Inherited.p == 1 by lean "inherited.lean"
"#,
    )
    .unwrap();
    for (file, proof) in [
        ("replaced.lean", "intro _ k _ _\n  rfl"),
        ("inherited.lean", "intro p _ _ allowed\n  exact allowed"),
    ] {
        fs::write(root.join(file), format!("by\n  {INTRO_FIELD}\n  {proof}")).unwrap();
    }
    let replaced = goal(&root, "replaced");
    let proposition = replaced["proposition"].as_str().unwrap();
    assert!(
        proposition.contains("(PlumbOne = PlumbOne) → ∀ («p_Replaced_k»")
            && !proposition.contains("p_T_p"),
        "{proposition}"
    );
    let inherited = goal(&root, "inherited");
    assert!(
        inherited["proposition"]
            .as_str()
            .unwrap()
            .contains("(«p_Inherited_p» = PlumbOne) → («p_Inherited_p» = PlumbOne)"),
        "{inherited}"
    );
    let live = live_backend(&root, false).is_some();
    if live {
        let report = check(&root);
        certificate(&report, "replaced");
        certificate(&report, "inherited");
    }

    for source in [
        r#"
theory E {
  param p : 1 in [0, 0]
  def m : 1 = p
}
theory S {
  param p : 1 in [1, 1]
  where E.m == 1
}
claim leak : S.p == S.p by lean "replaced.lean"
"#,
        r#"
theory Base {
  param p : 1 in [0, 1]
  def own : 1 = p
}
theory E extends Base {
  def m : 1 = Base.own
}
theory S extends Base {
  where E.m == 1
}
claim leak : S.p == S.p by lean "replaced.lean"
"#,
    ] {
        fs::write(root.join("main.plumb"), source).unwrap();
        if live {
            let report = check(&root);
            let finding = &report["findings"]["leak"]["disposition"];
            assert_eq!(finding["reason"], "unsupported", "{finding}");
            assert!(
                finding["detail"]
                    .as_str()
                    .unwrap()
                    .contains("cannot bind `p` to a parameter of `S`"),
                "{finding}"
            );
        }
    }
}

#[test]
fn lean_claim_and_where_expand_ancestor_parameters_on_the_same_instance() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path().join("workspace");
    fs::create_dir(&root).unwrap();
    if live_backend(&root, false).is_none() {
        return;
    }
    fs::write(
        root.join("main.plumb"),
        r#"
theory Base { param p : 1 in [0, 0] }
theory T extends Base {
  override def p : Dimensionless = 1
  def m : Dimensionless = Base.p
  where m == 1
}
claim wrong : T.m == 0 by lean "base.lean"
claim right : T.m == 1 by lean "instance.lean"
"#,
    )
    .unwrap();
    fs::write(
        root.join("base.lean"),
        format!("by\n  {INTRO_FIELD}\n  intro _ p lo hi\n  exact PlumbLeAntisymm _ _ hi lo"),
    )
    .unwrap();
    fs::write(root.join("instance.lean"), "by intro h; exact h").unwrap();
    let report = check(&root);
    refused(&report, "wrong");
    certificate(&report, "right");
}

#[test]
fn lean_top_level_aliases_preserve_foreign_instances_in_where() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path().join("workspace");
    fs::create_dir(&root).unwrap();
    if live_backend(&root, false).is_none() {
        return;
    }
    fs::write(
        root.join("proof.lean"),
        format!("by\n  {INTRO_FIELD}\n  intro p lo hi h\n  exact h.elim id id"),
    )
    .unwrap();
    for alias in ["convention", "def"] {
        fs::write(
            root.join("main.plumb"),
            format!(
                r#"
theory Base {{ param p : 1 in [0, 0] }}
{alias} imported : Dimensionless = Base.p
theory E extends Base {{ def m : Dimensionless = imported }}
theory S extends Base {{
  override param p : 1 in [0, 1]
  where p == 0 or E.m == 0
}}
claim leak : S.p == 0 by lean "proof.lean"
"#
            ),
        )
        .unwrap();
        let report = check(&root);
        let finding = &report["findings"]["leak"]["disposition"];
        assert_eq!(finding["reason"], "unsupported", "{alias}: {finding}");
        assert!(
            finding["detail"]
                .as_str()
                .unwrap()
                .contains("cannot bind `Base.p` to a parameter of `S`"),
            "{alias}: {finding}"
        );
    }
}
