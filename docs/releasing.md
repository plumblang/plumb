# Release & Packaging Strategy

## Current Status: `0.x` Releases (`v0.1.0`+)

Plumb is in active `0.x` development with zero backwards-compatibility guarantees until the papers are published (expected many `0.x` minor releases later). Minor releases (`0.1.0`, `0.2.0`, …) may introduce breaking language, schema, or `std/` changes as documented in [CHANGELOG.md](../CHANGELOG.md).

- **Manual releases only.** Pushes, tags, and pull requests do not trigger **Release** (automated Linux CI runs separately in `.github/workflows/ci.yml`). The maintainer dispatches **Release** on `main` when ready to verify or publish a candidate.
- **Versioning policy (`0.x.y` while in version 0):**
  - **Patch (`0.x.y` → `0.x.(y+1)`):** Bug fixes, efficiency/performance improvements, internal refactors, or CI/build/packaging fixes that do not require updating user-facing documentation.
  - **Minor (`0.x.y` → `0.(x+1).0`):** Changes that require updating user-facing documentation — new language features, CLI/UX or format changes, documented `std/` additions or changes, and (while still in `0.x`) breaking language or syntax changes.
  - **Major (`1.0.0`, `2.0.0`, …):** Complete language or syntax overhauls after `1.0`. While Plumb is in `0.x`, breaking changes (even full language/syntax rewrites) are expected and bump the minor version rather than the major.
- **`Cargo.toml` and `Cargo.lock` match the released tag.** Every workspace crate inherits the `[workspace.package]` version. Commit the version bump on `main` so the source and compiled binaries report the same version.
- **Published as GitHub `Latest` (not `--prerelease`):** `https://plumb-lang.sh/install.sh` and `https://plumb-lang.sh/install.ps1` redirect to GitHub's `/releases/latest/download/plumb-installer.sh` and `/releases/latest/download/plumb-installer.ps1`. Because GitHub's `/releases/latest` endpoint skips releases marked `--prerelease`, releases are published as normal `latest` releases.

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

Use `--next minor` for a minor release. In GitHub, choose **Actions → Release → Run workflow**, select `main`, and enable **Publish the verified release and distribution packages**. Leave that box unchecked, or omit `-f publish=true`, to verify and package without publishing or creating a tag.

Each run uses the commit on `main` at dispatch. You can keep pushing while it runs. Start a maintenance branch from a release tag if an older release line needs fixes after `main` moves on.

### What the Workflow Does

1. Read the committed Cargo version and plan the seven-target `cargo-dist` build. A publishing run requires an unused tag.
2. Run the full Linux test suite with sandboxed Lean and smoke-test the native packages. Generate the Homebrew, Scoop and WinGet manifests, and check the npm package contents. These checks also run with `publish=false`.
3. Require SHA-256 verification in both installers before extraction. The shell installer requires `sha256sum`, `shasum` or `openssl`. The PowerShell installer uses `Get-FileHash`. Both pin the archive digests from the release. The npm launcher verifies its platform archive against the digest in the package before installing it to the user's cache, then verifies the binary before each launch.
4. Upload every asset to a draft GitHub Release, compare the uploaded digests with the assembled files, and attest the files. Publish the draft as Latest after those checks pass.
5. Publish the package channels in independent jobs after the GitHub Release goes live. If a channel fails, correct its configuration and rerun the failed jobs from the original workflow run. WinGet submissions enter Microsoft's review queue.

If a failed publish run leaves a draft release, delete that draft before starting a new run for the same tag. Rerunning the failed jobs from the original run reuses its draft.

The GitHub Release ships all seven Linux, macOS (Apple Silicon) and Windows archives, both Windows MSI installers, the shell and PowerShell installers, the Homebrew formula (`plumb.rb`), `source.tar.gz`, `dist-manifest.json`, `sha256.sum`, and individual `.sha256` files for release artifacts. You can verify GitHub artifact provenance with `gh attestation verify FILE --repo plumblang/plumb`.

### One-Time Setup

Linux and macOS build and verification jobs run on [Blacksmith](https://docs.blacksmith.sh/) runners, so the Blacksmith GitHub App must be installed on the `plumblang` organization with access to `plumb`. Windows builds, release assembly, attestation and the publish jobs stay on GitHub-hosted runners: Blacksmith has no Windows ARM64 runner, assembly runs beside GitHub artifact storage, and npm Trusted Publishing and provenance accept only GitHub-hosted runners. CI honours the `CI_RUNNER` repository variable when it is set.

In **Settings → General → Releases**, turn on **Enable release immutability** for new GitHub releases. [GitHub documentation](https://docs.github.com/en/code-security/how-tos/secure-your-supply-chain/establish-provenance-and-integrity/prevent-release-changes)

Add the following repository secrets in **Settings → Secrets and variables → Actions**.

| Channel | Setup |
| --- | --- |
| Homebrew | `HOMEBREW_TAP_TOKEN` with Contents write access to `plumblang/homebrew-tap`. The job updates `Formula/plumb.rb`. |
| Scoop | `SCOOP_BUCKET_TOKEN` with Contents write access to `plumblang/scoop-bucket`. The job updates `bucket/plumb.json` for x64 and ARM64. |
| WinGet | Fork `microsoft/winget-pkgs` as `sprajs/winget-pkgs` and set `WINGET_TOKEN` to a classic personal access token with `public_repo` and `workflow` scopes. The `workflow` scope allows `gh repo sync` to bring upstream workflow changes into the fork. Keep the fork's `master` ready to sync from upstream. The job can submit the first `sprajs.plumb` version and subsequent updates from the verified x64 and ARM64 MSIs. |
| Open VSX | `OVSX_PAT` for the `sprajs` Open VSX namespace. |

On npm, add a GitHub Actions trusted publisher for the existing `plumb-lang` package. Set the owner to `plumblang`, repository to `plumb`, workflow filename to `release.yml`, and allowed action to `npm publish`. Leave the environment field blank. The workflow uses OIDC and requests provenance. [npm documentation](https://docs.npmjs.com/trusted-publishers/)

On the Visual Studio Marketplace, add a GitHub Actions Trusted Publishing policy under the `sprajs` publisher with repository `plumblang/plumb`, workflow filename `release.yml`, and a blank environment. The workflow publishes `sprajs.plumb` with `vsce publish --oidc` without a stored Marketplace PAT.

## Docs Website & Single Source of Truth

- [guide/](../guide/SUMMARY.md) and [llms.txt](../llms.txt) are the single source of truth for both the built-in CLI (`plumb doc`) and the public docs website (`https://plumb-lang.sh`, serving `/llms.txt`, `/llms-full.txt`, and raw Markdown routes for user AI agents).
- The release test suite verifies every `<!-- plumb:check -->` example in `guide/`.
