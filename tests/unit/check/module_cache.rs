use plumb::check::module_cache::{ModuleResults, Seeds, check_upstream, seed_requests};
use plumb::check::{MemoryStore, prepare};
use plumb::domain::json::parse_json_strict;
use plumb::evaluate::linalg::CertificateSession;
use plumb::syntax::canonical::canonical_module;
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
    let lib = SourceFile::with_id(FileId(1), "lib.plumb", text).verified_as("lib");
    modules.insert("lib".into(), lib);
    modules
}

fn checked(text: &str) -> Option<Vec<String>> {
    // The entry reaches every upstream claim through the premises those claims discharge.
    let entry = SourceFile::new(
        "main.plumb",
        "import lib\n\nclaim top: 1 == 1\n  assuming math.p_plain, math.p_refuted, math.p_uses\n  by exact_rational\n",
    );
    let prepared = prepare(
        std::slice::from_ref(&entry),
        &library(text),
        &MemoryStore::default(),
        None,
    )
    .ok()?;
    let requests = seed_requests(&prepared);
    let results = check_upstream(
        &prepared,
        &requests,
        &Seeds::default(),
        &CertificateSession::default(),
    );
    Some(
        results
            .into_values()
            .flat_map(|r| r.obligations.into_keys())
            .collect(),
    )
}

#[test]
fn module_results_exclude_lean_and_unevaluated_verdicts() {
    let text = r#"assumption math.lemma: MathematicalPremise "Two exceeds one."
  states 2 > 1

claim lemma: 2 > 1
  discharges math.lemma
  by lean "proof.lean"

claim uses: 3 > 1
  discharges math.p_uses
  assuming math.lemma
  by exact_rational

claim plain: 3 > 2
  discharges math.p_plain
  by exact_rational

claim refuted: 3 < 2
  discharges math.p_refuted
  by exact_rational

assumption math.p_plain: MathematicalPremise "Three exceeds two."
  states 3 > 2

assumption math.p_refuted: MathematicalPremise "Three is below two."
  states 3 < 2

assumption math.p_uses: MathematicalPremise "Three exceeds one."
  states 3 > 1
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

#[test]
fn every_example_module_results_round_trip_through_strict_json() {
    let root = std::path::Path::new("examples");
    let lock = plumb::loader::load_and_verify_lockfile(root, "plumb.lock").unwrap();
    let targets: Vec<_> = lock
        .lockfile
        .modules
        .values()
        .map(|module| root.join(&module.path))
        .collect();
    let workers = std::thread::available_parallelism().map_or(4, |n| n.get());
    let factors: usize = std::thread::scope(|scope| {
        let handles: Vec<_> = targets
            .chunks(targets.len().div_ceil(workers))
            .map(|chunk| scope.spawn(move || chunk.iter().map(|t| round_trip(t)).sum::<usize>()))
            .collect();
        handles.into_iter().map(|h| h.join().unwrap()).sum()
    });
    assert!(factors > 0);
}

/// Checks that every upstream result of `target` survives strict JSON exactly; returns the
/// number of emitted factors among them.
fn round_trip(target: &std::path::Path) -> usize {
    let mut loaded = plumb::loader::load_program(target, None, None).unwrap();
    let Ok(parsed) = plumb::check::ParsedProgram::read(
        std::slice::from_ref(&loaded.entry_file),
        &loaded.modules,
        false,
        &mut loaded.parses,
    ) else {
        return 0;
    };
    let Ok(prepared) = parsed.prepare(&loaded.store, None) else {
        return 0;
    };
    let results = check_upstream(
        &prepared,
        &seed_requests(&prepared),
        &Seeds::default(),
        &CertificateSession::default(),
    );
    let mut factors = 0;
    for results in results.values() {
        let bytes = serde_json::to_vec(results).unwrap();
        let reread: ModuleResults = parse_json_strict(&bytes, "module results").unwrap();
        assert_eq!(&reread, results, "{}", target.display());
        factors += results.factors.len();
    }
    factors
}
