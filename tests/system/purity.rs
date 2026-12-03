use crate::support::fixtures::{files_with_extension, repo_root};
use std::fs;

const IO_ALLOWED: &[&str] = &[
    "src/bin/",
    "src/evidence/",
    "src/loader/",
    "src/lsp/",
    "src/runner/",
];

const FORBIDDEN: &[&str] = &[
    "std::fs",
    "std::env",
    "std::net",
    "std::process",
    "std::io",
    "std::{fs",
    "read_dir",
    "SystemTime",
    "Instant::now",
    "HashMap",
    "HashSet",
    "env!",
];

fn code_without_line_comments(text: &str) -> String {
    text.lines()
        .map(|l| l.find("//").map_or(l, |i| &l[..i]))
        .collect::<Vec<_>>()
        .join("\n")
}

fn non_test_code(text: &str) -> &str {
    text.split("#[cfg(test)]").next().unwrap_or(text)
}

#[test]
fn pure_modules_use_no_io_clocks_or_unordered_maps() {
    let root = repo_root();
    assert!(
        !root.join("build.rs").exists(),
        "repository must not add a build.rs script"
    );

    let mut checked = 0;
    for file in files_with_extension(&root.join("src"), "rs") {
        let rel = file
            .strip_prefix(&root)
            .unwrap()
            .to_string_lossy()
            .replace('\\', "/");
        if IO_ALLOWED.iter().any(|prefix| rel.starts_with(prefix)) {
            continue;
        }
        let raw = fs::read_to_string(&file).unwrap();
        let code = code_without_line_comments(&raw);
        for word in FORBIDDEN {
            assert!(
                !code.contains(word),
                "pure module {rel} must not use `{word}`"
            );
        }
        // Rust also supports out-of-line unit test modules.
        let standalone_tests = file.ends_with("tests.rs")
            && fs::read_to_string(file.with_file_name("mod.rs")).is_ok_and(|parent| {
                let mut prev_cfg_test = false;
                parent.lines().any(|line| {
                    let trimmed = line.trim();
                    if trimmed == "#[cfg(test)]" {
                        prev_cfg_test = true;
                        false
                    } else if prev_cfg_test && trimmed == "mod tests;" {
                        true
                    } else {
                        if !trimmed.is_empty() && !trimmed.starts_with("//") {
                            prev_cfg_test = false;
                        }
                        false
                    }
                })
            });
        let prod = if standalone_tests {
            String::new()
        } else {
            code_without_line_comments(non_test_code(&raw))
        };
        if prod.contains("include_str!") {
            assert!(
                rel == "src/stdlib.rs",
                "pure production code in {rel} must not use `include_str!` (confined to src/stdlib.rs)"
            );
            for line in prod.lines().filter(|l| l.contains("include_str!")) {
                assert!(
                    line.contains("../std/"),
                    "src/stdlib.rs `include_str!` must only reference `../std/`: {line}"
                );
            }
        }
        checked += 1;
    }
    assert!(checked >= 30, "purity scan found too few files ({checked})");
}
