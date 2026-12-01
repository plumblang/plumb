# Release & Packaging Strategy

## Current Status: Pre-`0.1.0` (`0.0.x`, Unfrozen)

Plumb is in active pre-`0.1.0` development. Language syntax, receipt schemas, and `std/` modules remain unfrozen on `main` until `v0.1.0` is deliberately cut.

- **Manual releases only:** There are **no** automatic release builds on push to `main` or on tag pushes. Every release is explicitly triggered via GitHub Actions `workflow_dispatch` on `main`.
- **Versioning policy (`0.x.y`, major pinned to `0`):**
  - Pre-`0.1.0` releases start at **`v0.0.1`**.
  - Normal manual releases use the default **`bump=patch`**: `0.0.1` → `0.0.2` → `0.0.3` ... (and `0.1.0` → `0.1.1` after `0.1.0`).
  - Minor bumps (`0.0.x` → `0.1.0`, `0.1.x` → `0.2.0`) happen **only** when explicitly requested with **`bump=minor`**.
  - Major stays `0` indefinitely; `.github/scripts/set-version.py` and `.github/workflows/release.yml` do not offer a major bump.
- **`Cargo.toml` and `Cargo.lock` match the released tag:** The release workflow bumps both files to the exact version being released (`0.0.1`, `0.0.2`, ...) so `plumb --version`, `plumb doctor`, `source.tar.gz`, and emitted `receipt.json` files record the released version.
- **Published as GitHub `Latest` (not `--prerelease`):** `https://plumb-lang.sh/install.sh` and `https://plumb-lang.sh/install.ps1` redirect to GitHub's `/releases/latest/download/plumb-installer.sh` and `/releases/latest/download/plumb-installer.ps1`. Because GitHub's `/releases/latest` endpoint skips releases marked `--prerelease`, `v0.0.x` releases are published as normal `latest` releases, with the `0.0.x` semver and release note banner clearly marking them as pre-`0.1.0`.

## Cutting a Manual Release

Before triggering a release, make sure `main` is clean, pushed, and passes local verification:

```sh
cargo fmt --all -- --check
cargo clippy --all-targets --locked -- -D warnings
cargo test --locked
cargo run --locked --bin plumb -- validate
cargo run --locked --bin plumb -- lock --check std
cargo run --locked --bin plumb -- lock --check examples
```

Then dispatch the **Release** workflow (`.github/workflows/release.yml`) from `main`:

- **Normal patch release (`0.0.x` → `0.0.(x+1)`, default):**
  ```sh
  gh workflow run release.yml --ref main -f bump=patch
  ```
- **Explicit minor release (`0.0.x` → `0.1.0`, only when explicitly requested):**
  ```sh
  gh workflow run release.yml --ref main -f bump=minor
  ```
- Or in the GitHub UI: **Actions → Release → Run workflow** on `main` and choose `patch` (default) or `minor`.

### What the Workflow Does

1. **`plan`:** Verifies the workflow was dispatched on `main`, computes the next `0.x.y` version via `.github/scripts/set-version.py`, verifies tag `v<version>` does not already exist, and plans the 8-target `cargo-dist` build matrix. Nothing is pushed yet.
2. **`build`:** Builds all 8 target archives and both Windows WiX `.msi` installers with `Cargo.toml` and `Cargo.lock` set to the target release version. If any target fails, `main` and tags remain untouched.
3. **`release`:** Verifies `origin/main` has not moved during the build, commits the `Cargo.toml` + `Cargo.lock` version bump (`Release v<version>`) and annotated tag `v<version>`, assembles global installers (`plumb-installer.sh`, `plumb-installer.ps1`, `plumb.rb`, `source.tar.gz`, `sha256.sum`), verifies `sha256.sum` and installer presence, pushes commit + tag atomically (`git push --atomic`), generates GitHub Artifact Attestations (`actions/attest-build-provenance`), and creates the GitHub Release with `--latest`.

## Cross-Platform Packaging

End-users (physicists and their AI agents) install a prebuilt single binary rather than compiling from source:

- **Linux (`x86_64` & `aarch64`, `gnu` + static `musl`):** `curl -LsSf https://plumb-lang.sh/install.sh | sh`
- **macOS (`aarch64` Apple Silicon & `x86_64`):** `curl -LsSf https://plumb-lang.sh/install.sh | sh`
- **Windows (`x86_64` & `aarch64`):** `irm https://plumb-lang.sh/install.ps1 | iex` or `.msi` installer from GitHub Releases
- **Integrity:** every release archive ships with SHA-256 checksums (`sha256.sum`), individual `.sha256` files, Homebrew formula (`plumb.rb`), and GitHub Artifact Attestations (SLSA provenance).

## Docs Website & Single Source of Truth

- [guide/](../guide/SUMMARY.md) and [llms.txt](../llms.txt) are the single source of truth for both the built-in CLI (`plumb doc`) and the public docs website (`https://plumb-lang.sh`, serving `/llms.txt`, `/llms-full.txt`, and raw Markdown routes for user AI agents).
- Every `<!-- plumb:check -->` example in `guide/` is verified on every CI run.
