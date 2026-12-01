use crate::support::fixtures::{example_names, path_pins, pins, read_example};
use plumb::syntax::parser::{format, parse};
use plumb::syntax::span::SourceFile;
use std::collections::BTreeSet;

const DOMAINS: &[&str] = &[
    "atomic",
    "cosmology",
    "gravity",
    "materials",
    "particle",
    "quantum",
];

#[test]
fn fourteen_examples_cover_six_domains() {
    let names = example_names();
    assert_eq!(names.len(), 14, "{names:?}");
    let domains: BTreeSet<&str> = names.iter().map(|n| n.split('/').next().unwrap()).collect();
    assert_eq!(domains, DOMAINS.iter().copied().collect());
}

#[test]
fn example_artifact_pins_resolve_to_exact_bytes() {
    let store = path_pins();
    let mut pinned = BTreeSet::new();
    for name in example_names() {
        for (artifact, path) in pins(&read_example(&name)) {
            let path = path.unwrap_or_else(|| panic!("{name}: `{artifact}` has no `from` path"));
            assert!(
                store.contains_key(&path),
                "{name}: `{artifact}` references `{path}`, which is not under examples/data"
            );
            pinned.insert(path);
        }
    }
    assert_eq!(
        pinned.len(),
        store.len(),
        "every pinned artifact is used and every data file is pinned"
    );
}

#[test]
fn examples_parse_without_diagnostics() {
    for name in example_names() {
        let file = SourceFile::new(name.clone(), read_example(&name));
        let parsed = parse(&file);
        assert!(
            parsed.diagnostics.is_empty(),
            "{name}: {:?}",
            parsed.diagnostics
        );
    }
}

#[test]
fn examples_format_idempotently_and_reparse_cleanly() {
    for name in example_names() {
        let file = SourceFile::new(name.clone(), read_example(&name));
        let once = format(&parse(&file).module, &file);
        let again_file = SourceFile::new(name.clone(), once.clone());
        let reparsed = parse(&again_file);
        assert!(
            reparsed.diagnostics.is_empty(),
            "{name}: formatted output has {:?}",
            reparsed.diagnostics
        );
        let twice = format(&reparsed.module, &again_file);
        assert_eq!(once, twice, "{name}: format is not idempotent");
        assert_eq!(
            parse(&file).module.items.len(),
            reparsed.module.items.len(),
            "{name}: format lost items"
        );
    }
}
