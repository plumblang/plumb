//! Inspect the same verified inputs as a check without invoking proof tools,
//! launching a backend, accepting cached external evidence, or writing receipts.
use super::{
    AuditMode, Diagnostic, LoadedProgram, Path, RunOptions, RunnerError, experiments,
    load_audit_program_in, load_program_in, modules::CheckCache, prepare_embedded_std,
    structure_diagnostics,
};
use plumb_check::ParsedProgram;
use plumb_check::audit::Audit;
use plumb_check::inspect::{Index, Inspection, Snapshot};
use plumb_syntax::span::FileId;
use std::path::PathBuf;

pub enum Request {
    Expand(Option<String>),
    Impact(String),
}

impl Request {
    fn project(self, index: Index, file: String) -> Result<Inspection, RunnerError> {
        match self {
            Self::Expand(theory) => index.expand(file, theory.as_deref()),
            Self::Impact(symbol) => index.impact(file, &symbol),
        }
        .map_err(RunnerError::Validation)
    }
}

pub(super) struct Cached {
    inputs: Inputs,
    index: Index,
}

// The loader hashes verified module and data bytes. Navigation also depends
// on the source names and identities, which are outside that hash.
#[derive(PartialEq, Eq)]
struct Inputs {
    root: PathBuf,
    inputs_sha256: String,
    std_lock_sha256: String,
    sources: Vec<(FileId, String, Option<String>)>,
}

impl From<&LoadedProgram> for Inputs {
    fn from(loaded: &LoadedProgram) -> Self {
        Self {
            root: loaded.workspace_root.clone(),
            inputs_sha256: loaded.inputs_sha256.clone(),
            std_lock_sha256: loaded.std_lock_sha256.clone(),
            sources: std::iter::once(&loaded.entry_file)
                .chain(loaded.modules.values())
                .map(|s| (s.id, s.name.clone(), s.module().map(str::to_owned)))
                .collect(),
        }
    }
}

pub fn run(
    target: &Path,
    request: Request,
    options: RunOptions<'_>,
    cache: &mut CheckCache,
) -> Result<Inspection, RunnerError> {
    let RunOptions {
        std_root,
        locked,
        offline,
        ..
    } = options;
    prepare_embedded_std(target, options.cache)?;
    let mut loaded = load_program_in(target, std_root, locked, offline, cache.artifacts())?;
    let entry = loaded.parses.get(&loaded.entry_file);
    experiments::check_parse(target, &loaded.entry_file, &entry)?;
    let plans = experiments::plans(&entry.module)?;
    // An experiment file spanning multiple scopes has multiple loader
    // manifests. Never reuse its combined graph from the first one alone.
    let one_scope = plans
        .first()
        .is_none_or(|first| plans.iter().all(|p| p.scope == first.scope));
    let inputs =
        (options.cache && cache.is_in_memory() && one_scope).then(|| Inputs::from(&loaded));
    if let Some(inputs) = &inputs
        && let Some(cached) = cache.inspection.as_deref()
        && cached.inputs == *inputs
    {
        // The entry pins each witness, but the witness bytes are separate
        // from the loader manifest and must still match that pin.
        for plan in &plans {
            plan.witness_bytes(target)?;
        }
        return request.project(cached.index.clone(), loaded.entry_file.name);
    }
    let mut index = Index::default();
    let mut scope = plans.first().map(|plan| plan.scope.as_str());
    let mut parsed = read(target, &mut loaded, scope)?;
    if plans.is_empty() {
        let snapshot = Snapshot::prepare(&parsed, &loaded.store, None)
            .map_err(|d| diagnostics(target, &loaded, d))?;
        index.add(snapshot, None, &lake_sources(&loaded));
    }
    // A scope can bring in its own pinned referee modules and data. Share a
    // parsed snapshot across experiments against the same scope.
    for plan in &plans {
        if scope != Some(&plan.scope) {
            let next = load_audit_program_in(
                target,
                std_root,
                Some(&plan.scope),
                Some(&plan.name),
                locked,
                offline,
                cache.artifacts(),
            )?;
            if next.entry_file.text != loaded.entry_file.text {
                return Err(RunnerError::Validation(
                    "the entry changed during inspection".into(),
                ));
            }
            loaded = next;
            parsed = read(target, &mut loaded, Some(&plan.scope))?;
            scope = Some(&plan.scope);
        }
        let bytes = plan.witness_bytes(target)?;
        let witness = experiments::witness(bytes.as_deref(), Some(plan))?;
        let audit = Audit {
            theory: &plan.theory,
            scope: &plan.scope,
            fixed: (!plan.fixed.is_empty()).then_some(&plan.fixed),
            witness: witness.seed.as_ref(),
            mode: AuditMode::Search,
        };
        let snapshot = Snapshot::prepare(&parsed, &loaded.store, Some(&audit))
            .map_err(|d| diagnostics(target, &loaded, d))?;
        plan.record(snapshot.prepared(), &witness.repeated_fixed)?;
        index.add(snapshot, Some(&plan.name), &lake_sources(&loaded));
    }
    if let Some(inputs) = inputs {
        cache.inspection = Some(Box::new(Cached {
            inputs,
            index: index.clone(),
        }));
    }
    request.project(index, loaded.entry_file.name)
}

fn lake_sources(loaded: &LoadedProgram) -> Vec<&str> {
    loaded
        .store
        .path_pins()
        .keys()
        .filter(|path| crate::loader::lake_source(Path::new(path)))
        .map(String::as_str)
        .collect()
}

fn read(
    target: &Path,
    loaded: &mut LoadedProgram,
    scope: Option<&str>,
) -> Result<ParsedProgram, RunnerError> {
    ParsedProgram::read(
        std::slice::from_ref(&loaded.entry_file),
        &loaded.modules,
        scope,
        &mut loaded.parses,
    )
    .map_err(|d| diagnostics(target, loaded, d))
}

fn diagnostics(target: &Path, loaded: &LoadedProgram, errors: Vec<Diagnostic>) -> RunnerError {
    let sources: Vec<_> = std::iter::once(&loaded.entry_file)
        .chain(loaded.modules.values())
        .cloned()
        .collect();
    let diagnostics = structure_diagnostics(&errors, &sources);
    RunnerError::Diagnostics {
        path: target.display().to_string(),
        rendered: diagnostics.iter().map(|d| d.rendered.as_str()).collect(),
        diagnostics,
    }
}
