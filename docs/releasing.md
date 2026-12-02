# Release & Packaging Strategy

## Current Status: Pre-`0.1.0` (`0.0.x`, Unfrozen)

Plumb is in active pre-`0.1.0` development. Language syntax, receipt schemas, and `std/` modules remain unfrozen on `main` until `v0.1.0` is deliberately cut.

- **Manual releases only.** Pushes, tags, and pull requests do not trigger Actions. The maintainer dispatches **Release** on `main` when ready to verify or publish a candidate.
- **Versioning policy (`0.x.y`, major pinned to `0`):**
  - Pre-`0.1.0` releases start at **`v0.0.1`**.
  - Use a patch bump for regular releases (`0.0.1` → `0.0.2`) and a minor bump for a milestone (`0.0.x` → `0.1.0`). The major stays `0`.
- **`Cargo.toml` and `Cargo.lock` match the released tag.** Commit the version bump on `main` so the source and compiled binaries report the same version.
- **Published as GitHub `Latest` (not `--prerelease`):** `https://plumb-lang.sh/install.sh` and `https://plumb-lang.sh/install.ps1` redirect to GitHub's `/releases/latest/download/plumb-installer.sh` and `/releases/latest/download/plumb-installer.ps1`. Because GitHub's `/releases/latest` endpoint skips releases marked `--prerelease`, `v0.0.x` releases are published as normal `latest` releases, with the `0.0.x` semver and release note banner clearly marking them as pre-`0.1.0`.

## Cutting a Manual Release

Run the [local verification checks](../CONTRIBUTING.md#verification-checklist-before-opening-a-pr). When ready, bump and commit the version on `main`.

```sh
version=$(python3 .github/scripts/set-version.py --next patch)
python3 .github/scripts/set-version.py --set "$version"
git add Cargo.toml Cargo.lock
git commit -m "Release v$version"
git push origin main
gh workflow run release.yml --ref main -f publish=true
```

Use `--next minor` for a minor release. In GitHub, choose **Actions → Release → Run workflow**, select `main`, and enable **Publish a GitHub release after verification and packaging**. Leave that box unchecked, or omit `-f publish=true`, to verify and package without publishing or creating a tag.

Each run uses the commit on `main` at dispatch. You can keep pushing while it runs. Start a maintenance branch from a release tag if an older release line needs fixes after `main` moves on.

### What the Workflow Does

1. **Plan.** Read the committed Cargo version and generate the eight-target `cargo-dist` matrix. Publishing requires an unused version tag.
2. **Verify and package in parallel.** Linux runs formatting, Clippy, and the full test suite with sandboxed Lean. The tests verify both checked-in lockfiles, runnable guide examples, and validation of `std` and `examples`. The build matrix produces all eight archives and both Windows MSI installers and runs `plumb validate` with binaries matching the runner architecture.
3. **Assemble and publish.** After verification and packaging pass, assemble the global installers and verify the checksums. A publishing run also attests the artifacts and creates the GitHub release and version tag at the tested commit.

## Cross-Platform Packaging

End-users (physicists and their AI agents) install a prebuilt single binary rather than compiling from source:

- **Linux (`x86_64` & `aarch64`, `gnu` + static `musl`):** `curl -LsSf https://plumb-lang.sh/install.sh | sh`
- **macOS (`aarch64` Apple Silicon & `x86_64`):** `curl -LsSf https://plumb-lang.sh/install.sh | sh`
- **Windows (`x86_64` & `aarch64`):** `irm https://plumb-lang.sh/install.ps1 | iex` or `.msi` installer from GitHub Releases
- **Integrity:** every release archive ships with SHA-256 checksums (`sha256.sum`), individual `.sha256` files, Homebrew formula (`plumb.rb`), and GitHub Artifact Attestations (SLSA provenance).

## Docs Website & Single Source of Truth

- [guide/](../guide/SUMMARY.md) and [llms.txt](../llms.txt) are the single source of truth for both the built-in CLI (`plumb doc`) and the public docs website (`https://plumb-lang.sh`, serving `/llms.txt`, `/llms-full.txt`, and raw Markdown routes for user AI agents).
- The release test suite verifies every `<!-- plumb:check -->` example in `guide/`.
