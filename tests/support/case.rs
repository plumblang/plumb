//! `Case` builds sources and an artifact store; `Checked` asserts on plumb's `Report`.
//! Every assertion about plumb's behaviour panics with `SPEC-RED:`; broken fixtures panic with `HARNESS:`.

use super::edit::{Edit, replace_in};
use super::fixtures;
use super::oracle::{Interval, Rat};
use plumb::check::{MemoryStore, Report, check, check_with_modules};
use plumb::domain::{ConflictKind, Disposition, Finding, Outcome, RefusalReason, UnassessedReason};
use plumb::syntax::diag::{Code, Diagnostic, Severity};
use plumb::syntax::span::{FileId, SourceFile};
use std::collections::{BTreeMap, BTreeSet};
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::{Arc, LazyLock, Mutex};

macro_rules! red {
    ($($arg:tt)*) => {
        panic!("SPEC-RED: {}", format!($($arg)*))
    };
}

fn base_store() -> &'static MemoryStore {
    static BASE_STORE: LazyLock<MemoryStore> = LazyLock::new(|| {
        let mut store = plumb::loader::load_and_verify_lockfile(
            &fixtures::repo_root().join("std"),
            "lock.json",
        )
        .expect("HARNESS: verified standard library artifacts")
        .store;
        for (path, sha) in fixtures::shared_path_pins() {
            store.pin_path(path.clone(), sha.clone());
        }
        for (sha, bytes) in fixtures::shared_blobs() {
            store.insert(sha.clone(), Arc::clone(bytes));
        }
        store
    });
    &BASE_STORE
}

#[derive(Clone, Debug)]
pub struct Case {
    files: Vec<(String, String)>,
    added_pins: BTreeMap<String, String>,
    removed_pins: BTreeSet<String>,
    added_blobs: BTreeMap<String, Arc<[u8]>>,
    removed_blobs: BTreeSet<String>,
    workspace: BTreeMap<String, String>,
}

/// Example modules reachable through non-`std` imports, by module name.
fn example_imports(text: &str, out: &mut BTreeMap<String, String>) {
    for line in text.lines() {
        let Some(rest) = line.strip_prefix("import ") else {
            continue;
        };
        let module = rest.split([' ', '(']).next().unwrap_or_default();
        if module.starts_with("std.") || out.contains_key(module) {
            continue;
        }
        let imported = fixtures::read_example(&format!("{}.plumb", module.replace('.', "/")));
        out.insert(module.to_string(), imported.clone());
        example_imports(&imported, out);
    }
}

impl Case {
    fn pin_sha(&self, path: &str) -> Option<String> {
        if let Some(sha) = self.added_pins.get(path) {
            return Some(sha.clone());
        }
        if self.removed_pins.contains(path) {
            return None;
        }
        fixtures::shared_path_pins().get(path).cloned()
    }

    fn has_blob(&self, sha: &str) -> bool {
        if self.added_blobs.contains_key(sha) {
            return true;
        }
        if self.removed_blobs.contains(sha) {
            return false;
        }
        fixtures::shared_blobs().contains_key(sha)
    }

    fn has_overlay(&self) -> bool {
        !self.added_pins.is_empty()
            || !self.removed_pins.is_empty()
            || !self.added_blobs.is_empty()
            || !self.removed_blobs.is_empty()
    }

    /// An example file with every pinned artifact it references loaded into the store.
    #[track_caller]
    pub fn example(rel: &str) -> Case {
        let text = fixtures::read_example(rel);
        let path_pins = fixtures::shared_path_pins();
        for (artifact, path) in fixtures::pins(&text) {
            if let Some(path) = path {
                assert!(
                    path_pins.contains_key(&path),
                    "HARNESS: `{rel}` pins `{artifact}` from `{path}`, which is not under examples/data"
                );
            }
        }
        let mut workspace = BTreeMap::new();
        example_imports(&text, &mut workspace);
        Case {
            files: vec![(format!("examples/{rel}"), text)],
            added_pins: BTreeMap::new(),
            removed_pins: BTreeSet::new(),
            added_blobs: BTreeMap::new(),
            removed_blobs: BTreeSet::new(),
            workspace,
        }
    }

    pub fn inline(name: &str, text: &str) -> Case {
        Case {
            files: vec![(name.to_string(), text.to_string())],
            added_pins: BTreeMap::new(),
            removed_pins: BTreeSet::new(),
            added_blobs: BTreeMap::new(),
            removed_blobs: BTreeSet::new(),
            workspace: BTreeMap::new(),
        }
    }

    /// Add a further source file to the same check.
    pub fn with_source(mut self, name: &str, text: &str) -> Case {
        self.files.push((name.to_string(), text.to_string()));
        self
    }

    pub fn source(&self) -> &str {
        &self.files[0].1
    }

    pub fn edit(mut self, edit: Edit) -> Case {
        let next = edit.apply(&self.files[0].1);
        self.files[0].1 = next;
        self
    }

    /// Replace the bytes of `artifact` and update its lockfile pin in the store.
    #[track_caller]
    pub fn with_artifact(mut self, artifact: &str, bytes: Vec<u8>) -> Case {
        let path = fixtures::pin_of(self.source(), artifact);
        let new = fixtures::sha256_hex(&bytes);
        self.removed_pins.remove(&path);
        self.added_pins.insert(path, new.clone());
        self.removed_blobs.remove(&new);
        self.added_blobs.insert(new, Arc::from(bytes));
        self
    }

    /// Keep the lockfile pin but drop the bytes: a reference-only artifact.
    #[track_caller]
    pub fn without_bytes(mut self, artifact: &str) -> Case {
        let path = fixtures::pin_of(self.source(), artifact);
        let sha = self
            .pin_sha(&path)
            .unwrap_or_else(|| panic!("HARNESS: `{artifact}` (`{path}`) has no lockfile pin"));
        assert!(
            self.has_blob(&sha),
            "HARNESS: `{artifact}` had no bytes to drop"
        );
        self.added_blobs.remove(&sha);
        self.removed_blobs.insert(sha);
        self
    }

    /// Remove the lockfile pin for `artifact` (an unlocked artifact / hash hole).
    #[track_caller]
    pub fn without_lock_pin(mut self, artifact: &str) -> Case {
        let path = fixtures::pin_of(self.source(), artifact);
        assert!(
            self.pin_sha(&path).is_some(),
            "HARNESS: `{artifact}` (`{path}`) had no lockfile pin to drop"
        );
        self.added_pins.remove(&path);
        self.removed_pins.insert(path);
        self
    }

    /// Serve `bytes` under the existing lockfile pin of `artifact`, as a corrupted store would.
    #[track_caller]
    pub fn with_corrupt_bytes(mut self, artifact: &str, bytes: Vec<u8>) -> Case {
        let path = fixtures::pin_of(self.source(), artifact);
        let sha = self
            .pin_sha(&path)
            .unwrap_or_else(|| panic!("HARNESS: `{artifact}` (`{path}`) has no lockfile pin"));
        assert!(
            fixtures::sha256_hex(&bytes) != sha,
            "HARNESS: corrupt bytes hash to the pin"
        );
        self.removed_blobs.remove(&sha);
        self.added_blobs.insert(sha, Arc::from(bytes));
        self
    }

    pub fn sources(&self) -> Vec<SourceFile> {
        self.files
            .iter()
            .enumerate()
            .map(|(i, (name, text))| {
                SourceFile::with_id(FileId(i as u32), name.clone(), text.clone())
            })
            .collect()
    }

    fn run(&self, sources: &[SourceFile], store: &MemoryStore) -> Report {
        if self.workspace.is_empty() {
            return check(sources, store);
        }
        let mut library = plumb::syntax::resolve::std_modules();
        for (idx, (module, text)) in self.workspace.iter().enumerate() {
            let path = format!("examples/{}.plumb", module.replace('.', "/"));
            library.insert(
                module.clone(),
                SourceFile::with_id(FileId(0x4000_0000 + idx as u32), path, text.clone()),
            );
        }
        check_with_modules(sources, &library, store)
    }

    pub(crate) fn store(&self) -> MemoryStore {
        let mut store = base_store().clone();
        for path in &self.removed_pins {
            store.remove_path(path);
        }
        for sha in &self.removed_blobs {
            store.remove_bytes(sha);
        }
        for (path, sha) in &self.added_pins {
            store.pin_path(path.clone(), sha.clone());
        }
        for (sha, bytes) in &self.added_blobs {
            store.insert(sha.clone(), Arc::clone(bytes));
        }
        store
    }

    /// Add raw bytes to the store without pinning them anywhere in the source.
    pub fn with_blob(mut self, bytes: Vec<u8>) -> Case {
        let sha = fixtures::sha256_hex(&bytes);
        self.removed_blobs.remove(&sha);
        self.added_blobs.insert(sha, Arc::from(bytes));
        self
    }

    /// Check a fixture that must be syntactically valid: any lexer or parser diagnostic (`P00xx`,
    /// `P01xx`) means the fixture or its edit is broken, never that plumb misbehaved.
    #[track_caller]
    pub fn check(&self) -> Checked {
        let checked = self.check_expecting_diagnostics();
        let syntax: Vec<String> = checked
            .report
            .diagnostics
            .iter()
            .map(|d| d.code.as_str())
            .filter(|c| c.starts_with("P00") || c.starts_with("P01"))
            .collect();
        assert!(
            syntax.is_empty(),
            "HARNESS: `{}` has unexpected syntax diagnostics {syntax:?}",
            self.files[0].0
        );
        checked
    }

    /// Check a fixture whose spec asserts on syntax-level diagnostics itself.
    pub fn check_expecting_diagnostics(&self) -> Checked {
        let sources = self.sources();
        let report = if self.has_overlay() {
            self.run(&sources, &self.store())
        } else {
            self.run(&sources, base_store())
        };
        Checked { report, sources }
    }

    /// `check` must be total: a panic inside plumb is a red spec, not a harness failure.
    pub fn check_total(&self) -> Checked {
        let sources = self.sources();
        let result = if self.has_overlay() {
            let store = self.store();
            catch_unwind(AssertUnwindSafe(|| self.run(&sources, &store)))
        } else {
            catch_unwind(AssertUnwindSafe(|| self.run(&sources, base_store())))
        };
        match result {
            Ok(report) => Checked { report, sources },
            Err(_) => red!("`check` panicked on `{}`", self.files[0].0),
        }
    }

    /// Cached check of an unmodified example, shared across read-only assertions in the same test
    /// binary while determinism and mutation tests still run fresh `Case::check()` calls.
    #[track_caller]
    pub fn checked_example(rel: &str) -> Arc<Checked> {
        static CACHE: LazyLock<Mutex<BTreeMap<String, Arc<Checked>>>> =
            LazyLock::new(|| Mutex::new(BTreeMap::new()));
        if let Some(hit) = CACHE.lock().unwrap().get(rel) {
            return Arc::clone(hit);
        }
        let checked = Arc::new(Case::example(rel).check());
        let mut guard = CACHE.lock().unwrap();
        Arc::clone(guard.entry(rel.to_string()).or_insert(checked))
    }
}

pub struct Checked {
    pub report: Report,
    sources: Vec<SourceFile>,
}

fn kind_name(kind: ConflictKind) -> &'static str {
    match kind {
        ConflictKind::ExactWitness => "exact_witness",
        ConflictKind::CertifiedEnclosure => "certified_enclosure",
        ConflictKind::DeclaredBudgetExceeded => "declared_budget_exceeded",
    }
}

impl Checked {
    pub fn diagnostics(&self) -> &[Diagnostic] {
        &self.report.diagnostics
    }

    pub fn span_text(&self, d: &Diagnostic) -> &str {
        let span = d.primary.span;
        self.sources
            .iter()
            .find(|f| f.id == span.file)
            .and_then(|f| f.text.get(span.start as usize..span.end as usize))
            .unwrap_or("")
    }

    fn codes(&self) -> Vec<String> {
        self.report
            .diagnostics
            .iter()
            .map(|d| d.code.as_str())
            .collect()
    }

    pub fn assert_clean(&self) -> &Checked {
        if !self.report.diagnostics.is_empty() {
            red!("expected no diagnostics, got {:?}", self.codes());
        }
        self
    }

    pub fn assert_no_errors(&self) -> &Checked {
        if self
            .report
            .diagnostics
            .iter()
            .any(|d| d.severity == Severity::Error)
        {
            red!("expected no error diagnostics, got {:?}", self.codes());
        }
        self
    }

    pub fn assert_code(&self, code: Code) -> &Diagnostic {
        self.report
            .diagnostics
            .iter()
            .find(|d| d.code == code)
            .unwrap_or_else(|| red!("expected {}, got {:?}", code.as_str(), self.codes()))
    }

    /// A diagnostic with `code` whose primary span covers exactly `text`.
    pub fn assert_code_at(&self, code: Code, text: &str) -> &Diagnostic {
        let d = self.assert_code(code);
        self.report
            .diagnostics
            .iter()
            .find(|d| d.code == code && self.span_text(d) == text)
            .unwrap_or_else(|| {
                red!(
                    "expected {} on `{text}`, its primary span covers `{}`",
                    code.as_str(),
                    self.span_text(d)
                )
            })
    }

    pub fn assert_no_code(&self, code: Code) -> &Checked {
        if self.report.diagnostics.iter().any(|d| d.code == code) {
            red!("unexpected {}", code.as_str());
        }
        self
    }

    pub fn finding(&self, name: &str) -> &Finding {
        self.report.findings.get(name).unwrap_or_else(|| {
            red!(
                "no finding `{name}` (findings: {:?}, diagnostics: {:?})",
                self.report.findings.keys().collect::<Vec<_>>(),
                self.codes()
            )
        })
    }

    pub fn class(&self, name: &str) -> &'static str {
        self.finding(name).disposition.class_key()
    }

    pub fn assert_class(&self, name: &str, class: &str) -> &Finding {
        let f = self.finding(name);
        if f.disposition.class_key() != class {
            red!("`{name}`: expected `{class}`, got {:?}", f.disposition);
        }
        f
    }

    pub fn assert_not_class(&self, name: &str, class: &str) -> &Finding {
        let f = self.finding(name);
        if f.disposition.class_key() == class {
            red!("`{name}`: must not be `{class}`, got {:?}", f.disposition);
        }
        f
    }

    pub fn assert_conflict(&self, name: &str, kind: ConflictKind) -> &Finding {
        let f = self.finding(name);
        match &f.disposition {
            Disposition::Evaluated {
                outcome: Outcome::Conflict { kind: k, .. },
            } if *k == kind => f,
            other => red!(
                "`{name}`: expected conflict `{}`, got {other:?}",
                kind_name(kind)
            ),
        }
    }

    pub fn assert_blocked(&self, name: &str, reason: RefusalReason) -> &Finding {
        let f = self.finding(name);
        match &f.disposition {
            Disposition::Blocked { reason: r, .. } if *r == reason => f,
            other => red!("`{name}`: expected blocked {reason:?}, got {other:?}"),
        }
    }

    /// Blocked for `reason` with `blocked_by` exactly `culprit` (a bias stage, assumption or upstream
    /// obligation). Prose in `detail` and the active-bias stack never stand in for the culprit.
    pub fn assert_blocked_by(&self, name: &str, reason: RefusalReason, culprit: &str) -> &Finding {
        let f = self.assert_blocked(name, reason);
        if let Disposition::Blocked { blocked_by, .. } = &f.disposition
            && blocked_by.as_deref() != Some(culprit)
        {
            red!("`{name}`: blocked {reason:?} by {blocked_by:?}, expected `{culprit}`");
        }
        f
    }

    pub fn assert_not_blocked_for(&self, name: &str, reason: RefusalReason) -> &Finding {
        let f = self.finding(name);
        if let Disposition::Blocked { reason: r, .. } = &f.disposition
            && *r == reason
        {
            red!("`{name}`: must not be blocked {reason:?}");
        }
        f
    }

    pub fn assert_unassessed(&self, name: &str, reason: UnassessedReason) -> &Finding {
        let f = self.finding(name);
        match &f.disposition {
            Disposition::Unassessed { reason: r } if *r == reason => f,
            other => red!("`{name}`: expected unassessed {reason:?}, got {other:?}"),
        }
    }

    pub fn assert_systematics_limited(&self, name: &str, by: &str) -> &Finding {
        let f = self.finding(name);
        match &f.disposition {
            Disposition::Evaluated {
                outcome: Outcome::SystematicsLimited { limited_by, .. },
            } if limited_by.iter().any(|l| l == by) => f,
            other => red!("`{name}`: expected systematics_limited by `{by}`, got {other:?}"),
        }
    }

    pub fn measure(&self, name: &str, key: &str) -> Rat {
        let f = self.finding(name);
        let raw = f.measures.get(key).unwrap_or_else(|| {
            red!(
                "`{name}` has no measure `{key}` (measures: {:?})",
                f.measures
            )
        });
        raw.as_str()
            .and_then(Rat::parse_canonical)
            .unwrap_or_else(|| red!("`{name}`.{key} = `{raw}` is not a canonical exact rational"))
    }

    pub fn interval(&self, name: &str, key: &str) -> Interval {
        let bound = self.finding(name).measures[key]
            .as_interval()
            .unwrap_or_else(|| red!("`{name}`.{key} is not an interval"));
        let parse = |s: &str| {
            Rat::parse_canonical(s)
                .unwrap_or_else(|| red!("`{name}`.{key} has a noncanonical endpoint `{s}`"))
        };
        Interval::new(parse(&bound.lo), parse(&bound.hi))
    }

    pub fn assert_measure(&self, name: &str, key: &str, expected: Rat) -> &Checked {
        let got = self.measure(name, key);
        if got != expected {
            red!("`{name}`.{key}: expected {expected}, got {got}");
        }
        self
    }

    /// The interval at `key` must overlap the oracle bracket (both contain the true value) and be
    /// at most `max_width` wide. Containing the whole oracle bracket is neither needed nor sufficient.
    pub fn assert_encloses(
        &self,
        name: &str,
        key: &str,
        oracle: Interval,
        max_width: Rat,
    ) -> &Checked {
        let Interval { lo, hi } = self.interval(name, key);
        if !(lo <= oracle.hi && oracle.lo <= hi) {
            red!(
                "`{name}`.{key}: [{lo}, {hi}] is disjoint from the oracle bracket [{}, {}]",
                oracle.lo,
                oracle.hi
            );
        }
        if hi - lo > max_width {
            red!(
                "`{name}`.{key}: enclosure width {} exceeds {max_width}",
                hi - lo
            );
        }
        self
    }

    /// The transitive assumption ledger must equal `expected` exactly.
    pub fn assert_assumptions(&self, name: &str, expected: &[&str]) -> &Checked {
        let got: BTreeSet<&str> = self
            .finding(name)
            .assumptions
            .assumptions
            .keys()
            .map(String::as_str)
            .collect();
        let want: BTreeSet<&str> = expected.iter().copied().collect();
        if got != want {
            red!("`{name}` ledger: expected {want:?}, got {got:?}");
        }
        self
    }

    pub fn assumptions(&self, name: &str) -> BTreeSet<String> {
        self.finding(name)
            .assumptions
            .assumptions
            .keys()
            .cloned()
            .collect()
    }

    pub fn assert_expectation(&self, name: &str, holds: bool) -> &Checked {
        match self.report.expectations.get(name) {
            Some(&v) if v == holds => self,
            other => red!("`{name}`: expected expectation {holds}, got {other:?}"),
        }
    }

    pub fn assert_expectations_hold(&self, names: &[String]) -> &Checked {
        let declared: BTreeSet<&str> = names.iter().map(String::as_str).collect();
        let reported: BTreeSet<&str> = self
            .report
            .expectations
            .keys()
            .map(String::as_str)
            .collect();
        if declared != reported {
            red!("expectations reported for {reported:?}, declared on {declared:?}");
        }
        for (name, holds) in &self.report.expectations {
            if !holds {
                red!(
                    "expectation on `{name}` does not hold: {:?}",
                    self.report.findings.get(name)
                );
            }
        }
        self
    }

    pub fn ir_hash(&self) -> &str {
        let h = &self.report.ir_sha256;
        if h.len() != 64
            || !h
                .bytes()
                .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
        {
            red!("ir_sha256 must be 64 lowercase hex digits, got `{h}`");
        }
        h
    }

    pub fn json(&self) -> String {
        serde_json::to_string(&self.report)
            .unwrap_or_else(|e| red!("report does not serialise: {e}"))
    }

    pub fn assert_has_findings(&self) -> &Checked {
        if self.report.findings.is_empty() {
            red!("no findings at all (diagnostics: {:?})", self.codes());
        }
        self
    }

    /// Disposition plus measures per finding, for comparing verdicts across equivalent sources.
    pub fn verdicts(&self) -> BTreeMap<String, String> {
        self.assert_has_findings();
        self.report
            .findings
            .iter()
            .map(|(k, f)| {
                let disposition = serde_json::to_string(&f.disposition).unwrap_or_default();
                let measures = serde_json::to_string(&f.measures).unwrap_or_default();
                (k.clone(), format!("{disposition} {measures}"))
            })
            .collect()
    }

    pub fn classes(&self) -> BTreeMap<String, &'static str> {
        self.assert_has_findings();
        self.report
            .findings
            .iter()
            .map(|(k, f)| (k.clone(), f.disposition.class_key()))
            .collect()
    }
}

/// Two reports must agree on every verdict after mapping names through `rename`.
pub fn assert_same_verdicts(a: &Checked, b: &Checked, rename: &[(&str, &str)]) {
    let map: BTreeMap<&str, &str> = rename.iter().copied().collect();
    let left: BTreeMap<String, String> = a
        .verdicts()
        .into_iter()
        .map(|(k, v)| (map.get(k.as_str()).map_or(k.clone(), |s| s.to_string()), v))
        .collect();
    let right = b.verdicts();
    if left.keys().ne(right.keys()) {
        red!(
            "finding sets differ: {:?} vs {:?}",
            left.keys().collect::<Vec<_>>(),
            right.keys().collect::<Vec<_>>()
        );
    }
    for (k, v) in &left {
        let w = &right[k];
        let strip = |s: &str| {
            rename
                .iter()
                .fold(s.to_string(), |acc, (old, new)| acc.replace(old, new))
        };
        if strip(v) != *w {
            red!("`{k}` changed: {v} vs {w}");
        }
    }
}

/// Names of `claim`, `compare`, and `fit` items that declare an `expect`, read textually.
pub fn declared_expectations(source: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut current: Option<String> = None;
    for line in source.lines() {
        if let Some(rest) = line
            .strip_prefix("claim ")
            .or_else(|| line.strip_prefix("compare "))
            .or_else(|| line.strip_prefix("fit "))
        {
            current = Some(
                rest.chars()
                    .take_while(|c| c.is_ascii_alphanumeric() || *c == '_')
                    .collect(),
            );
        } else if !line.starts_with([' ', '\t']) && !line.trim().is_empty() {
            current = None;
        }
        if line.trim_start().starts_with("expect ")
            && let Some(name) = &current
            && !out.contains(name)
        {
            out.push(name.clone());
        }
    }
    out
}

/// Names of every `claim`, `compare`, and `fit` item plus every scope `open` entry, read textually.
pub fn declared_obligations(source: &str) -> Vec<String> {
    let mut out = Vec::new();
    for line in source.lines() {
        if let Some(rest) = line
            .strip_prefix("claim ")
            .or_else(|| line.strip_prefix("compare "))
            .or_else(|| line.strip_prefix("fit "))
        {
            out.push(
                rest.chars()
                    .take_while(|c| c.is_ascii_alphanumeric() || *c == '_')
                    .collect(),
            );
        } else if let Some(rest) = line.trim_start().strip_prefix("open ")
            && line.starts_with([' ', '\t'])
        {
            out.push(
                rest.chars()
                    .take_while(|c| c.is_ascii_alphanumeric() || *c == '_' || *c == '.')
                    .collect(),
            );
        }
    }
    out
}
