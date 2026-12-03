use serde::{Deserialize, Serialize};

#[derive(Clone, Copy, Debug, Deserialize, Serialize)]
pub(super) struct Position {
    pub line: u32,
    pub character: u32,
}

#[derive(Clone, Copy, Debug, Serialize)]
pub(super) struct Range {
    pub start: Position,
    pub end: Position,
}

#[derive(Deserialize)]
pub(super) struct DocumentId {
    pub uri: String,
}

#[derive(Deserialize)]
pub(super) struct DocumentParams {
    #[serde(rename = "textDocument")]
    pub document: DocumentId,
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
pub(super) struct PositionParams {
    pub text_document: DocumentId,
    pub position: Position,
}

#[derive(Deserialize)]
pub(super) struct OpenParams {
    #[serde(rename = "textDocument")]
    pub document: OpenDocument,
}

#[derive(Deserialize)]
pub(super) struct OpenDocument {
    pub uri: String,
    pub version: i32,
    pub text: String,
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
pub(super) struct ChangeParams {
    pub text_document: VersionedDocument,
    pub content_changes: Vec<ContentChange>,
}

#[derive(Deserialize)]
pub(super) struct VersionedDocument {
    pub uri: String,
    pub version: i32,
}

#[derive(Deserialize)]
pub(super) struct ContentChange {
    pub text: String,
    pub range: Option<serde_json::Value>,
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
pub(super) struct SaveParams {
    pub text_document: DocumentId,
    pub text: Option<String>,
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
pub(super) struct InitializeParams {
    pub workspace_folders: Option<Vec<DocumentId>>,
    pub root_uri: Option<String>,
    pub root_path: Option<String>,
}
