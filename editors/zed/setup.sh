#!/usr/bin/env bash
set -euo pipefail

if [[ $# -ne 1 ]]; then
  echo "Usage: bash editors/zed/setup.sh NEW_EXTENSION_DIRECTORY" >&2
  exit 2
fi

repo=$(git -C "$(dirname "${BASH_SOURCE[0]}")" rev-parse --show-toplevel)
grammar=editors/tree-sitter-plumb
revision=$(git -C "$repo" rev-parse HEAD)
git -C "$repo" cat-file -e "$revision:$grammar/src/parser.c"
mkdir -- "$1"
cd -- "$1"
mkdir -p languages/plumb src
git -C "$repo" show "$revision:$grammar/queries/highlights.scm" > languages/plumb/highlights.scm
toml_repo=${repo//\\/\\\\}
toml_repo=${toml_repo//\"/\\\"}

cat > extension.toml <<MANIFEST
id = "plumb"
name = "Plumb"
version = "0.0.1"
schema_version = 1

[grammars.plumb]
repository = "file://$toml_repo"
rev = "$revision"
path = "$grammar"

[language_servers.plumb]
name = "Plumb"
languages = ["Plumb"]
language_ids = { Plumb = "plumb" }
MANIFEST

cat > languages/plumb/config.toml <<'LANGUAGE'
name = "Plumb"
grammar = "plumb"
path_suffixes = ["plumb"]
line_comments = ["-- "]
tab_size = 2
LANGUAGE

cat > Cargo.toml <<'CARGO'
[package]
name = "plumb-zed"
version = "0.0.1"
edition = "2021"

[lib]
crate-type = ["cdylib"]

[dependencies]
zed_extension_api = "0.7"
CARGO

cat > src/lib.rs <<'RUST'
use zed_extension_api as zed;
struct Plumb;

impl zed::Extension for Plumb {
    fn new() -> Self {
        Self
    }

    fn language_server_command(&mut self, _: &zed::LanguageServerId, worktree: &zed::Worktree) -> zed::Result<zed::Command> {
        let command = worktree.which("plumb").ok_or("Put plumb on Zed's PATH")?;
        Ok(zed::Command { command, args: vec!["lsp".into()], env: vec![] })
    }
}

zed::register_extension!(Plumb);
RUST
