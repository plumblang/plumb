use plumb::check::artifact::{canonical_module, check_module};
use plumb::check::{MemoryStore, ParseCache};
use plumb::evaluate::linalg::CertificateSession;
use plumb::syntax::parser::parse;
use plumb::syntax::resolve::std_modules;
use plumb::syntax::span::{FileId, SourceFile};

fn canonical(text: &str) -> String {
    canonical_module(&parse(&SourceFile::new("m.plumb", text)).module)
}

#[test]
fn canonical_module_ignores_layout_and_comments_only() {
    let base = canonical("def f(x) = x + 1\n\nclaim c: f(1) == 2\n  by exact_rational\n");
    let relaid = canonical(
        "-- a helper\ndef f(x)   =   x + 1\n\n\n-- the check\nclaim c: f(1) == 2 by exact_rational\n",
    );
    assert_eq!(base, relaid);
    for changed in [
        "def f(x) = x + 2\n\nclaim c: f(1) == 2\n  by exact_rational\n",
        "def f(y) = y + 1\n\nclaim c: f(1) == 2\n  by exact_rational\n",
        "def f(x) = x + 1\n\nclaim c: f(1) == 2\n  by exact_symbolic\n",
        "def f(x) = x + 1\n\nclaim d: f(1) == 2\n  by exact_rational\n",
    ] {
        assert_ne!(base, canonical(changed), "{changed}");
    }
}

fn library(text: &str) -> std::collections::BTreeMap<String, SourceFile> {
    let mut modules = std_modules();
    let mut lib = SourceFile::with_id(FileId(1), "lib.plumb", text);
    lib.module = Some("lib".into());
    modules.insert("lib".into(), lib);
    modules
}

fn checked(text: &str) -> Option<Vec<String>> {
    check_module(
        "lib",
        &library(text),
        &MemoryStore::default(),
        &mut ParseCache::default(),
        &CertificateSession::default(),
    )
    .map(|results| results.obligations.into_keys().collect())
}

#[test]
fn module_results_exclude_lean_and_unevaluated_verdicts() {
    let text = r#"assumption math.lemma: MathematicalPremise "Two exceeds one."
  states 2 > 1

claim lemma: 2 > 1
  discharges math.lemma
  by lean "proof.lean"

claim uses: 3 > 1
  assuming math.lemma
  by exact_rational

claim plain: 3 > 2
  by exact_rational

claim refuted: 3 < 2
  by exact_rational
"#;
    assert_eq!(
        checked(text),
        Some(vec!["plain".to_owned(), "refuted".to_owned()])
    );
}

#[test]
fn modules_that_fail_to_check_yield_no_results() {
    assert_eq!(
        checked("claim broken: undefined_name > 1\n  by exact_rational\n"),
        None
    );
}
