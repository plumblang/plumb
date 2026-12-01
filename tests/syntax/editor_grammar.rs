use plumb::domain::units::KNOWN_UNITS;
use plumb::syntax::lexer::Kw;
use serde_json::Value;
use std::collections::BTreeSet;

const GRAMMAR: &str = include_str!("../../editors/vscode/syntaxes/plumb.tmLanguage.json");
const CLAUSE_WORDS: &[&str] = &[
    "on",
    "when",
    "from",
    "after",
    "states",
    "discharged",
    "theorem",
    "lake",
    "module",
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
fn grammar_never_reads_a_keyword_after_a_number_as_a_unit() {
    let grammar = grammar();
    let guard = grammar["repository"]["number"]["match"]
        .as_str()
        .expect("number rule");
    let guarded = words(guard);
    let expected = Kw::ALL
        .iter()
        .map(|kw| kw.as_str())
        .chain(CLAUSE_WORDS.iter().copied());
    let missing: Vec<&str> = expected.filter(|w| !guarded.contains(*w)).collect();
    assert!(
        missing.is_empty(),
        "number rule would colour {missing:?} as a unit"
    );
}

#[test]
fn grammar_colours_every_known_unit_in_type_positions() {
    let grammar = grammar();
    let unit_rule = grammar["repository"]["type-content"]["patterns"]
        .as_array()
        .expect("type-content patterns")
        .iter()
        .filter_map(|p| p["match"].as_str())
        .find(|re| re.contains("Mpc"))
        .expect("known-unit rule");
    let listed = words(unit_rule);
    let missing: Vec<&str> = KNOWN_UNITS
        .iter()
        .map(|u| u.symbol)
        .filter(|s| !listed.contains(*s))
        .collect();
    assert!(
        missing.is_empty(),
        "type-content unit rule lacks {missing:?}"
    );
}
