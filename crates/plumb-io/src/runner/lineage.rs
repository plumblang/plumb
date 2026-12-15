use super::{RunnerError, load_receipt, structure_diagnostics};
use crate::evidence::sha256_hex;
use plumb_check::lineage::{Analysis, Study};
use plumb_syntax::diag::Severity;
use plumb_syntax::parser::parse;
use plumb_syntax::span::SourceFile;
use serde::Serialize;
use std::fs;
use std::path::Path;

#[derive(Debug, Serialize)]
pub struct LineageReport {
    pub study_sha256: String,
    #[serde(flatten)]
    pub analysis: Analysis,
}

#[derive(Serialize)]
pub struct Inventory {
    #[serde(skip)]
    pub(crate) source_text: String,
    pub study_sha256: String,
    #[serde(flatten)]
    pub study: Study,
}

pub fn inventory(path: &Path) -> Result<Inventory, RunnerError> {
    let path_name = path.display().to_string();
    let text = fs::read_to_string(path).map_err(|source| RunnerError::IoPath {
        path: path_name.clone(),
        source,
    })?;
    let source = SourceFile::new(&path_name, text);
    let diagnostics = |errors: &[_]| {
        let diagnostics = structure_diagnostics(errors, std::slice::from_ref(&source));
        RunnerError::Diagnostics {
            path: path_name.clone(),
            rendered: diagnostics.iter().map(|d| d.rendered.as_str()).collect(),
            diagnostics,
        }
    };
    let parsed = parse(&source);
    if parsed
        .diagnostics
        .iter()
        .any(|d| d.severity == Severity::Error)
    {
        return Err(diagnostics(&parsed.diagnostics));
    }
    let declaration = parsed.module.study.as_ref().ok_or_else(|| {
        RunnerError::Validation(format!("expected a standalone `study` in `{path_name}`"))
    })?;
    let study = Study::resolve(declaration).map_err(|e| diagnostics(&[*e]))?;
    Ok(Inventory {
        study_sha256: sha256_hex(source.text.as_bytes()),
        source_text: source.text,
        study,
    })
}

pub fn run_lineage(
    path: &Path,
    receipt: &Path,
    control: Option<&Path>,
    fit: Option<&str>,
) -> Result<LineageReport, RunnerError> {
    let Inventory {
        study_sha256,
        study,
        ..
    } = inventory(path)?;
    let receipt = load_receipt(receipt)?;
    let control = control.map(load_receipt).transpose()?;
    let analysis = study
        .analyze(&receipt, control.as_ref(), fit)
        .map_err(RunnerError::Validation)?;
    Ok(LineageReport {
        study_sha256,
        analysis,
    })
}
