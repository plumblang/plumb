# Release & Packaging Strategy

## Current Status: Pre-`0.1.0` (Unfrozen)

Plumb is in active pre-release development. **No versioned public release has been cut yet**, and language syntax, receipt schemas, and `std/` modules remain unfrozen on `main`.

- Our **first public release will be `v0.1.0`**, cut manually once the core language, verification kernels, receipts, `std/` library, and user guide are ready to freeze.
- Until `v0.1.0` is cut, all notable changes accumulate under `## [Unreleased]` in [CHANGELOG.md](../CHANGELOG.md).

## Release Channels (Target Model)

Plumb separates fast daily development from deliberate public releases so `main` is never artificially frozen:

1. **`nightly` / Canary Pre-Releases (when enabled):**
   - Triggered manually (`workflow_dispatch`) or on a schedule from a green `main`.
   - Tagged with immutable prerelease semver tags (`v<next>-nightly.YYYYMMDD`) and marked as GitHub prereleases (`publish-prereleases = false`, so nightlies never push to Homebrew, WinGet, or crates.io).
   - Intended for early testers and CI smoke validation across platforms.
2. **Stable Releases (`v0.1.0`, `v0.1.1`, `v0.2.0`, ...):**
   - Cut manually after a deliberate freeze/verification pass (`cargo fmt`, `cargo clippy`, `cargo test --locked`, `plumb validate`, `plumb lock --check`, and clean user-agent trials).
   - Backport branches (`release/0.1`) are created only if a patch release is needed after `main` has moved on.

## Target Cross-Platform Packaging

End-users (physicists and their AI agents) will install a prebuilt single binary rather than compiling from source:

- **Linux (`x86_64` & `aarch64`, `gnu` + static `musl`):** `curl -LsSf <install-url> | sh`, Homebrew (Linuxbrew), `cargo-binstall`
- **macOS (`aarch64` Apple Silicon & `x86_64`):** `curl -LsSf <install-url> | sh`, Homebrew tap, `cargo-binstall`
- **Windows (`x86_64` & `aarch64`):** `powershell -ExecutionPolicy ByPass -c "irm <install-url> | iex"`, `.msi` / WinGet, `cargo-binstall`
- **Integrity:** every release archive ships with SHA-256 checksums (`sha256.sum`) and GitHub Artifact Attestations (SLSA provenance).

## Docs Website & Single Source of Truth

- [guide/](../guide/SUMMARY.md) and [llms.txt](../llms.txt) are the single source of truth for both the built-in CLI (`plumb doc`) and the public docs website (deployed on Vercel, serving `/llms.txt`, `/llms-full.txt`, and raw Markdown routes for user AI agents).
- Every `<!-- plumb:check -->` example in `guide/` is verified on every CI run.
