use crate::support::fixtures::{files_with_extension, repo_root};
use std::fs;

const PURE: &[&str] = &[
    "src/domain",
    "src/bridges",
    "src/evaluate",
    "src/report",
    "src/syntax",
    "src/check.rs",
];
const FORBIDDEN: &[&str] = &[
    "std::fs",
    "std::env",
    "std::net",
    "std::process",
    "SystemTime",
    "Instant::now",
    "HashMap",
    "HashSet",
];

fn code_without_line_comments(text: &str) -> String {
    text.lines()
        .map(|l| l.find("//").map_or(l, |i| &l[..i]))
        .collect::<Vec<_>>()
        .join("\n")
}

#[test]
fn pure_modules_use_no_io_clocks_or_unordered_maps() {
    let root = repo_root();
    let mut checked = 0;
    for rel in PURE {
        let path = root.join(rel);
        let files = if path.is_dir() {
            files_with_extension(&path, "rs")
        } else {
            vec![path]
        };
        for file in files {
            let code = code_without_line_comments(&fs::read_to_string(&file).unwrap());
            for word in FORBIDDEN {
                assert!(
                    !code.contains(word),
                    "pure module {} must not use `{word}`",
                    file.display()
                );
            }
            checked += 1;
        }
    }
    assert!(checked > PURE.len(), "purity scan found too few files");
}
