use crate::support::fixtures::{examples_dir, upstream_consumer_examples};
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
fn representative_upstream_results_round_trip_through_strict_json() {
    for rel in upstream_consumer_examples() {
        let target = examples_dir().join(rel);
        let mut loaded = plumb::loader::load_program(&target, None, None).unwrap();
        let parsed = plumb::check::ParsedProgram::read(
            std::slice::from_ref(&loaded.entry_file),
            &loaded.modules,
            false,
            &mut loaded.parses,
        )
        .unwrap_or_else(|_| panic!("{rel} must parse"));
        let prepared = parsed
            .prepare(&loaded.store, None)
            .unwrap_or_else(|_| panic!("{rel} must prepare"));
        let resolved = &prepared.program.resolved;
        let lean: Vec<&String> = prepared
            .obligation_order()
            .iter()
            .filter(|id| {
                resolved
                    .claims
                    .get(*id)
                    .is_some_and(|claim| claim.method.name.text == "lean")
            })
            .collect();
        let results = check_upstream(
            &prepared,
            &seed_requests(&prepared),
            &Seeds::default(),
            &CertificateSession::default(),
        );
        let (mut claims, mut fits, mut factors) = (0, 0, 0);
        for results in results.values() {
            let bytes = serde_json::to_vec(results).unwrap();
            let reread: ModuleResults = parse_json_strict(&bytes, "module results").unwrap();
            assert_eq!(&reread, results, "{rel}");
            for id in results.obligations.keys() {
                assert!(!lean.contains(&id), "{rel}: Lean claim {id} was captured");
                claims += usize::from(resolved.claims.contains_key(id));
                fits += usize::from(resolved.fits.contains_key(id));
            }
            factors += results.factors.len();
        }
        match *rel {
            "cosmology/derivation_tower/audit.plumb" => assert!(claims > 0, "{rel}"),
            "cosmology/derivation_tower/growth_audit.plumb" => assert!(!lean.is_empty(), "{rel}"),
            "cosmology/cmb_firas_distortions.plumb" => {
                assert!(
                    fits > 0 && factors > 0,
                    "{rel}: {fits} fits, {factors} factors"
                );
            }
            other => panic!("{other} is not an upstream consumer"),
        }
    }
}
