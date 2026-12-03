# Plumb for Visual Studio Code

Edit `.plumb` files with syntax highlighting and snippets. With the Plumb CLI installed, the extension starts `plumb lsp` for editor diagnostics and navigation.

1. Install [Plumb](https://plumb-lang.sh).
2. Open a `.plumb` file. If VS Code cannot find `plumb` on `PATH`, set `plumb.path` to the absolute path of the executable.

The language server runs in trusted workspaces with files on disk. Use **Plumb: Restart Language Server** from the Command Palette to restart it. Turn off `plumb.enable` to stop the server while editing. Set `plumb.trace.server` to `messages` or `verbose` to inspect the **Plumb Trace** output channel.
