use plumb::syntax::lexer::{Kw, MATH_LETTERS};
use plumb::syntax::resolve::std_units;
use serde_json::Value;
use std::collections::BTreeSet;

const GRAMMAR: &str = include_str!("../../editors/vscode/syntaxes/plumb.tmLanguage.json");
const SCANNER: &str = include_str!("../../editors/tree-sitter-plumb/src/scanner.c");
const CLAUSE_WORDS: &[&str] = &[
    "benchmark",
    "on",
    "when",
    "from",
    "after",
    "states",
    "discharges",
    "theorem",
    "lake",
    "module",
    "hdu",
    "mixin",
    "include",
    "where",
    "param",
    "override",
    "relax",
    "defect",
    "projected",
    "discard",
    "contrasts",
    "rounding",
    "precision",
    "note",
    "share",
    "with",
    "q_dmap",
    "exclusion_contour",
    "refute",
    "ode",
    "residual",
    "error",
    "within",
    "approx",
    "coordinates",
    "fixed",
    "published",
    "fix",
    "free",
    "study",
    "datasets",
    "source",
    "pin",
    "uses",
    "reviewed",
    "identity",
];
const SELECT_WORDS: &[&str] = &[
    "mask",
    "covariate",
    "censor",
    "truncate",
    "observed",
    "latent",
];

fn grammar() -> Value {
    serde_json::from_str(GRAMMAR).expect("grammar is valid JSON")
}

fn regexes(value: &Value, out: &mut Vec<String>) {
    match value {
        Value::Object(map) => {
            for (key, v) in map {
                if let ("match" | "begin" | "end", Value::String(re)) = (key.as_str(), v) {
                    out.push(re.clone());
                }
                regexes(v, out);
            }
        }
        Value::Array(items) => items.iter().for_each(|v| regexes(v, out)),
        _ => {}
    }
}

// Escapes such as `\s` and `\w` are dropped so they cannot pass for the words `s` or `w`.
fn words(regex: &str) -> BTreeSet<String> {
    let mut plain = String::new();
    let mut chars = regex.chars();
    while let Some(ch) = chars.next() {
        if ch == '\\' {
            chars.next();
            plain.push(' ');
        } else {
            plain.push(ch);
        }
    }
    plain
        .split(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
        .filter(|w| !w.is_empty())
        .map(str::to_owned)
        .collect()
}

#[test]
fn grammar_highlights_every_keyword_and_contextual_word() {
    let mut all = Vec::new();
    regexes(&grammar(), &mut all);
    let highlighted: BTreeSet<String> = all.iter().flat_map(|re| words(re)).collect();
    let expected = Kw::ALL
        .iter()
        .map(|kw| kw.as_str())
        .chain(CLAUSE_WORDS.iter().chain(SELECT_WORDS).copied());
    let missing: Vec<&str> = expected.filter(|w| !highlighted.contains(*w)).collect();
    assert!(missing.is_empty(), "grammar never mentions {missing:?}");
}

#[test]
fn editor_identifier_alphabets_match_the_compiler() {
    let letters: String = MATH_LETTERS.iter().map(|&(_, letter)| letter).collect();
    let tree: Value = serde_json::from_str(include_str!(
        "../../editors/tree-sitter-plumb/src/grammar.json"
    ))
    .unwrap();
    let identifier = tree["rules"]["identifier"]["value"].as_str().unwrap();
    assert!(identifier.contains(&format!("[{letters}]")));
    assert!(SCANNER.contains(&format!("L\"{letters}\"")));

    let config: Value = serde_json::from_str(include_str!(
        "../../editors/vscode/language-configuration.json"
    ))
    .unwrap();
    let word = config["wordPattern"].as_str().unwrap();
    let ranges = letters
        .replace("αβγδεζηθικλμνξ", "α-ξ")
        .replace("στυφχψω", "σ-ω");
    let name = format!("[A-Za-z_{ranges}][A-Za-z0-9_{ranges}]*");
    assert!(word.contains(&name));
    let grammar = grammar();
    let rules = &grammar["repository"];
    for (rule, field) in [
        ("def-decl", "begin"),
        ("theory-param", "begin"),
        ("member", "match"),
        ("call", "match"),
        ("named-arg", "match"),
    ] {
        assert!(
            rules[rule][field].as_str().unwrap().contains(&name),
            "{rule}"
        );
    }
    for rule in ["import", "unit-decl"] {
        assert!(rules[rule]["begin"].as_str().unwrap().is_ascii());
    }
}

fn assert_known_units<'a>(context: &str, symbols: impl Iterator<Item = &'a str>) {
    let units = std_units();
    let expected: BTreeSet<_> = units.keys().map(String::as_str).chain(["1"]).collect();
    let found: BTreeSet<_> = symbols.collect();
    let missing: Vec<_> = expected.difference(&found).collect();
    let extra: Vec<_> = found.difference(&expected).collect();
    assert!(
        missing.is_empty() && extra.is_empty(),
        "{context}: missing units {missing:?}, extra units {extra:?}"
    );
}

#[test]
fn tree_sitter_scanner_units_match_compiler() {
    let (_, after) = SCANNER
        .split_once("units[] = {")
        .expect("Tree-sitter unit symbol array");
    let (array, _) = after.split_once("};").expect("end of unit symbol array");
    let symbols = array.trim().trim_end_matches(',').split(',').map(|entry| {
        entry
            .trim()
            .strip_prefix('"')
            .and_then(|symbol| symbol.strip_suffix('"'))
            .expect("quoted unit symbol")
    });
    assert_known_units("Tree-sitter scanner", symbols);
}

#[test]
fn textmate_unit_alternations_match_compiler() {
    let grammar = grammar();
    let repository = &grammar["repository"];
    let type_rule = repository["type-content"]["patterns"]
        .as_array()
        .expect("type-content patterns")
        .iter()
        .find(|pattern| pattern["name"] == "keyword.other.unit.plumb")
        .expect("type-content unit rule");
    for (context, rule) in [
        ("type", type_rule),
        ("quantity", &repository["number"]),
        ("interval suffix", &repository["bracket-unit"]),
    ] {
        let regex = rule["match"].as_str().expect("unit match regex");
        // Each context uses one alternation for the first factor and one for the tail.
        let groups: Vec<_> = regex.match_indices(r")(?![\w.])").collect();
        assert_eq!(groups.len(), 2, "{context}: expected two unit symbol lists");
        for (end, _) in groups {
            let (_, symbols) = regex[..end]
                .rsplit_once("(?:")
                .expect("unit symbol alternation");
            assert_known_units(context, symbols.split('|'));
        }
    }
}

#[test]
fn editor_kinds_match_declarations_and_benchmark_is_contextual() {
    use plumb::domain::AssumptionKind;
    let grammar = grammar();
    let repo = &grammar["repository"];
    let snippets: Value =
        serde_json::from_str(include_str!("../../editors/vscode/snippets/plumb.json")).unwrap();
    let expected = AssumptionKind::DECLARABLE.map(AssumptionKind::label);
    for (rule, key, snippet) in [
        ("assumption-decl", "match", &snippets["Assumption"]["body"]),
        (
            "assumptions-block",
            "begin",
            &snippets["Assumption group"]["body"][0],
        ),
    ] {
        let options = snippet.as_str().unwrap().split('|').nth(1).unwrap();
        assert_eq!(
            options.split(',').collect::<BTreeSet<_>>(),
            expected.into_iter().collect()
        );
        let pattern = repo[rule][key].as_str().unwrap();
        assert!(pattern.contains(&expected.join("|")), "{pattern}");
    }
    let decl = repo["observable-decl"]["begin"].as_str().unwrap();
    assert!(words(decl).contains("benchmark"));
    assert!(!words(decl).contains("prediction"));
    assert_eq!(snippets["Benchmark observable"]["prefix"], "benchmark");
    assert_eq!(snippets["Prediction inside a theory"]["prefix"], "predict");
}
