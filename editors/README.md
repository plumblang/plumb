# Editing Plumb

Tree-sitter highlights `.plumb` files using the grammar from a local checkout.
For language-server features, install a Plumb build that includes `plumb lsp`
and put it on your editor's PATH.

## VS Code, Cursor, Windsurf and VSCodium

Install the **Plumb** extension (`sprajs.plumb`) from the
[Visual Studio Marketplace](https://marketplace.visualstudio.com/items?itemName=sprajs.plumb)
(VS Code) or [Open VSX](https://open-vsx.org/extension/sprajs/plumb)
(Cursor, Windsurf, VSCodium) for syntax highlighting, snippets, and `plumb lsp`
integration. You can also download the signed `.vsix` from
[GitHub Releases](https://github.com/plumblang/plumb/releases/latest) or build
locally with `npm ci && npm test && npm run package` in [editors/vscode/](vscode/).

Open a local `.plumb` file and choose **Plumb: Open Study View** to inspect
live expression holes, select a named experiment, check saved obligations
and follow their explanations. The [Study walkthrough](vscode/README.md)
also covers dependency navigation, receipt changes and offline replay.

## Neovim

This recipe uses Neovim 0.11+ APIs and the `main` branch of
`nvim-treesitter`, which currently requires Neovim 0.12+.
Add this to `init.lua`, set the grammar path, run `:TSInstall plumb`,
and restart Neovim.

```lua
vim.filetype.add({ extension = { plumb = "plumb" } })
vim.api.nvim_create_autocmd("User", { pattern = "TSUpdate", callback = function()
  require("nvim-treesitter.parsers").plumb = {
    install_info = { path = "/path/to/plumb/editors/tree-sitter-plumb", queries = "queries" },
  }
end })
vim.api.nvim_create_autocmd("FileType", { pattern = "plumb", callback = function()
  vim.treesitter.start()
end })
vim.lsp.config("plumb", {
  cmd = { "plumb", "lsp" }, filetypes = { "plumb" },
  root_markers = { "plumb.lock", ".git" },
})
vim.lsp.enable("plumb")
```

## Helix

Add this to `languages.toml` in your Helix config directory and set the
grammar path.

```toml
[language-server.plumb]
command = "plumb"
args = ["lsp"]

[[language]]
name = "plumb"
scope = "source.plumb"
file-types = ["plumb"]
comment-token = "--"
roots = ["plumb.lock", ".git"]
language-servers = ["plumb"]

[[grammar]]
name = "plumb"
source = { path = "/path/to/plumb/editors/tree-sitter-plumb" }
```

In your Helix config directory, create `runtime/grammars/` and
`runtime/queries/plumb/`. Copy `editors/tree-sitter-plumb/queries/helix/highlights.scm`
to `runtime/queries/plumb/highlights.scm`. To build just Plumb, temporarily set
`use-grammars = { only = ["plumb"] }` at the top of `languages.toml` and run
`hx --grammar build`.

## Zed

From your Plumb checkout, run `bash editors/zed/setup.sh ~/plumb-zed` to
create a local extension pinned to the checked-out commit. In Zed, choose
**Install Dev Extension** in the Extensions view and select that directory.
See [Zed's dev-extension prerequisites](https://zed.dev/docs/extensions/developing-extensions).

If Zed needs an explicit path to Plumb, merge this into `settings.json`.

```json
{
  "lsp": {
    "plumb": { "binary": { "path": "/path/to/plumb", "arguments": ["lsp"] } }
  }
}
```
