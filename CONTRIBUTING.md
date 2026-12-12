# Contributing to Plumb

Plumb is an open-source formal verification language for empirical and theoretical physics. **Contributions from both humans and AI agents are warmly welcomed.**

AI-assisted pull requests are completely fine — we judge contributions by scientific accuracy, provenance, test coverage, and mechanical verification, not by whether a human or an agent typed the code. That said, AI assistance is never a substitute for citing primary papers, verifying numbers against published releases, or running the full test suite.

> **Using Plumb vs. Building Plumb:**
> - If you want to **use** Plumb for physics work, start with [guide/](guide/SUMMARY.md), [llms.txt](llms.txt), or `plumb doc`.
> - If you want to **build or extend** Plumb (the Rust kernel, CLI, `std/` library, or user guide), you are in the right place! Builder AI agents should also read [AGENTS.md](AGENTS.md) and [docs/architecture.md](docs/architecture.md).

---

## Ways to Contribute

### 1. Extending the Standard Library (`std/`)

The highest-leverage open-source contributions to Plumb are **verified `.plumb` standard-library modules** — new physical constants, established measurements, distance-ladder or domain rungs, shared systematics, standard theories, and reviewed bridges.

When adding or updating a module in `std/`:

1. **`.plumb` all the way up:** Author all constants, assumptions, shared nuisances/bounds, measurements, theories, and bridges in `.plumb`. External files under `std/data/` are strictly raw numeric JSON (`Axes`, `Table`, `Matrix`) with quoted decimal/rational strings.
2. **Pin exact provenance:** Cite the exact paper/data release, table/equation number, units, reference frame, axis order, conditioning assumptions, and dataset license/redistribution terms.
3. **Keep `ontology` off raw `measurement`s:** Model-dependent summaries (like CMB posteriors or template-compressed BAO) must be declared as `inference ... conditioned on ... requires ...`. Never hide dark matter, dark energy, or fiducial templates inside a `measurement`.
4. **Separate deterministic bounds from statistical covariance:** Put worst-case systematic limits in `bounded`, never inside `gaussian(...)`. Share cross-rung calibration errors by canonical symbol so they pool coherently and cancel cleanly in differences.
5. **Re-lock and register embedded parity:**
   - Run `cargo run --locked --bin plumb -- lock std` to regenerate `std/lock.json` (in `0.x`, overwriting lockfiles freely is expected — nothing is frozen yet).
   - Register any new `std/` `.plumb` module in `crates/plumb-stdlib/src/lib.rs` (`EMBEDDED_STD`). Raw files under `std/data/` are pinned in `std/lock.json` and synced to `https://data.plumb-lang.sh/sha256/<hex>` on push to `main` and on release (they are not compiled into the binary).
6. **Ship a triad of checks:** Include passing identities/comparisons, intended conflicts (where applicable), and refusal cases (e.g., incompatible conditioning, circular calibration, or shared-posterior double-counting).

### 2. Improving the Compiler, Verification Kernels, or CLI (`crates/`, `src/`)

- **Respect the pure-core boundary:** the Cargo workspace splits Plumb into the pure crates `plumb-domain`, `plumb-stdlib`, `plumb-syntax`, `plumb-evaluate`, `plumb-report`, and `plumb-check`, the I/O crate `plumb-io` (loader, evidence, runner, lsp), and the thin `plumb` binary in `src/` (see [docs/architecture.md](docs/architecture.md#rust-crate-dag)). Pure crates must stay 100% pure (no `std::fs`, `SystemTime`, `HashMap`, `HashSet`, or `build.rs`): `crates/clippy.toml` bans these APIs, and `tests/system/purity.rs` scans their sources and keeps their dependencies to an allowlist. Classify any new crate there.
- **Pre-`0.1.0` unfrozen:** Nothing is frozen yet (manual `0.0.x` releases; see [docs/releasing.md](docs/releasing.md)). Do not add backwards-compatibility shims or keep dead code around; update tests, examples, and lockfiles cleanly in place.
- **One focused change per commit:** Keep commits atomic (one claim/rung/checker/fix per commit). Never weaken a tolerance or drop rows just to turn CI green.

### 3. Improving User Documentation (`guide/`, `llms.txt`, `plumb doc`)

- Write strictly for **Plumb end-users** (human physicists and their AI agents using the installed CLI or docs website) — keep contributor rules and Rust internals out of `guide/`.
- Mark full standalone `.plumb` examples with `<!-- plumb:check -->` directly above the ```` ```plumb ```` fence so `cargo test --locked` automatically verifies that every example compiles and passes its `expect` clauses.
- If you add a new guide page, register it in `guide/SUMMARY.md`, `llms.txt`, and `crates/plumb-io/src/runner/doc.rs` (`DOC_PAGES`).

---

## Verification Checklist Before Opening a PR

Every PR must pass all four checks cleanly:

```sh
cargo fmt --all -- --check
cargo clippy --all-targets --locked -- -D warnings
cargo test --locked
cargo run --locked --bin plumb -- validate
```

The workspace's default members include every crate, so these commands cover the whole workspace from its root. Run these checks locally. When Lean 4 is installed, use `PLUMB_REQUIRE_LEAN=1 cargo test --locked` so the Lean integration tests fail loudly instead of skipping. Contributors can open pull requests against `main`. Only the maintainer can update `main`, including by merging a pull request or pushing directly.

CI is kept cheap: each push to `main` runs formatting, lint, the test suite without Lean, and `plumb validate` on a 2-vCPU Linux runner, a newer push cancels a running check, and changes that touch only prose, editors, or release tooling skip it. Dispatch CI with `lean` to require the Lean-backed tests, `cross_os` for macOS and Windows library tests, or `slow_examples` to certify `examples/slow/` on a release build, which CI also does weekly. The verify job of [Release](docs/releasing.md) always runs the full suite with Lean.

Linux CI packs the MuLan library and checks it in a clean workspace. For three days the `mulan-linux` artifact holds its tar and three receipts. To repeat the transfer at the same commit, extract the artifact into a new directory and run `python3 .github/scripts/library_transfer.py target/debug/plumb <directory>`. The macOS job does this on `cross_os` runs. The receiving build must reproduce each scientific result from the source files. Strict replay of a receipt from a different executable must refuse.

If you touched `std/` or `examples/`, also verify lockfiles:

```sh
cargo run --locked --bin plumb -- lock --check std
cargo run --locked --bin plumb -- lock --check examples
cargo run --locked --bin plumb -- lock --check examples/slow
```

`examples/slow/` holds certificates that take minutes. It has its own lockfile, so it is a separate workspace that `plumb validate` and the example sweeps in `cargo test` skip; `cargo test` only compiles it without evaluating, and `cargo test --locked --release --test features -- --ignored the_full_peebles_history` certifies it locally.

## Review & Admission Policy

- Changes to `std/`, `crates/plumb-evaluate/`, `crates/plumb-syntax/`, `schemas/`, or `tests/` require domain-owner sign-off ([.github/CODEOWNERS](.github/CODEOWNERS)).
- Passing `plumb check` never auto-promotes a candidate result into `std/`; standard-library admission is always a separate reviewed commit.
- See [docs/releasing.md](docs/releasing.md) for our pre-`0.1.0` development status, release channels, and packaging model.
