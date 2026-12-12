# AGENTS.md

**Audience: AI agents and maintainers BUILDING Plumb** (the Rust compiler, verification kernels, CLI, standard library `std/`, and website/user docs).
**Not for Plumb end-users:** End-users (human physicists and their AI agents) install the packaged `plumb` binary and read `plumb doc`, `guide/`, `llms.txt`, and `README.md` — they do not clone this repository or read `AGENTS.md`.

Read [CONTRIBUTING.md](CONTRIBUTING.md), [docs/architecture.md](docs/architecture.md), and [docs/vocabulary.md](docs/vocabulary.md) for contributor workflow, module boundaries, and domain terms. If the private sibling checkout `../notes` exists on this machine, read `../notes/AGENTS.md` and `../notes/plumb/BIG_IDEA.md` first for the full guiding rationale and past design decisions.

No PRs — work is pushed straight to `main` from several machines (including after `0.1.0`). Before starting new work, run `git fetch origin` and start from the latest `origin/main` (`git pull --rebase` on `main`; new worktrees branch from `origin/main`). Push finished work to `main` promptly.

## Guiding Direction

Plumb is a **strict referee for empirical and theoretical physics** — a Lean/Mathlib-inspired formal verification language whose primary end-users are **physicists and their AI agents**.

Like Lean for mathematical proofs, Plumb follows a **compile-to-validate** model: a domain builds and locks its self-discoverable observational backbone once, and any proposer (human physicist or AI agent) testing new physics writes a self-contained `.plumb` specification and must get it to compile and clear the framework against every applicable observation. Until it compiles cleanly—identifying direct observable bridges, respecting assumption boundaries, declaring overlaps, and surviving counter-constraints—the claim is not validated; every gap or extra assumption required to make it pass is forced into the open. Plumb stays a small, sharp verifier (a unit-test referee that agents can iterate against), never a theory-generation swarm or orchestration platform.

Most serious mistakes in physics happen in hidden plumbing: smuggling theory ontology into raw measurements, mixing deterministic systematic bounds into statistical variance, double-counting or failing to cancel shared calibration errors, circular calibration, treating correlated marginals as independent, or missing multi-step indirect contradictions. Plumb makes all of that explicit and mechanically auditable:

- **Everything semantic is written in `.plumb` all the way up**, stacking new results on independently verified `.plumb` standard-library (`std/`) modules (e.g., building the astronomical & cosmological distance ladder from foundational metrology up to $H_0$, alongside broad multi-field examples that prepare the same compile-to-validate workflow for other domains). Never add new semantic JSON schemas or perpetuate hardcoded Rust physics/bridges.
- **Keep user documentation strictly separate from builder/contributor docs.**
  - **User-facing (`guide/`, `llms.txt`, `README.md`, `plumb doc`):** Written strictly for physicists and user AI agents using the installed `plumb` CLI and docs website. Never leak Rust internals, contributor rules, or internal dev decision history here.
  - **Contributor-facing (`AGENTS.md`, `CONTRIBUTING.md`, `docs/architecture.md`, `docs/vocabulary.md`, `docs/releasing.md`):** Written for open-source humans and builder agents modifying Plumb itself.
  - **Private maintainer notes (`../notes`, if present):** Personal strategy, infra/release planning, and decision history kept out of the public repository. Write new plans there and push them, never into this repository; `.local/` (gitignored) holds machine-local secrets only.

## Non-negotiable engineering & scientific rules

1. **Pure core, strict crate DAG.** The workspace crates `plumb-domain`, `plumb-stdlib`, `plumb-syntax`, `plumb-evaluate`, `plumb-report`, and `plumb-check` (under `crates/`) must remain pure: no `std::fs`, no wall-clock calls, no `HashMap`/`HashSet` iteration order (use `BTreeMap`/`BTreeSet`). `crates/clippy.toml` and `tests/system/purity.rs` enforce this. All I/O belongs in `crates/plumb-io` (loader, evidence, runner, lsp) and the thin `plumb` binary in `src/`.
2. **`.plumb` all the way up; raw files are data only.** Units, constants, assumptions, shared biases, standard measurements, theories, bridges, and scopes belong in `.plumb` (`std/` and user modules). External files are strictly raw numeric data artifacts (JSON/CSV/FITS) or pinned Lean projects (pinned by `sha256`), content-addressed lockfiles, and emitted `receipt.json`.
3. **One scientific claim, ladder rung, bias, or bridge change per commit.** Pin the exact paper/release, equation or dataset, units, axis order, conditioning assumptions, and what the check cannot establish.
4. **Pass / conflict / refusal triad.** Every checker, graph rule, and `RefusalReason` must ship with an intended pass, an intended conflict (where applicable), and an intended refusal fixture. Never weaken a tolerance, drop rows, or regenerate golden receipts just to turn CI green.
5. **Never bake model ontology into raw measurements.** Dark matter, dark energy, fiducial templates, and metric-coupling assumptions belong in `ontology` assumptions or `inference ... conditioned on` — never hidden inside an empirical `measurement`.
6. **Deterministic bounds != statistical covariance.** Never add bounded systematics or numerical truncation errors in quadrature with statistical variance. Shared nuisances and shared bounded systematics pool by canonical symbol so they add coherently and cancel cleanly without double-counting.
7. **`0.x` unfrozen (zero backwards compatibility) & strict data parsing.** Nothing in this repo is frozen during `0.x` (`0.1.0` does **not** start a compatibility freeze; `Cargo.toml` tracks manual `0.x.y` releases cut via `.github/workflows/release.yml`; see `docs/releasing.md`): keep zero backwards compatibility and zero legacy code, edit tests/examples/`std/` freely, and overwrite lockfiles freely with `plumb lock` whenever files change. Backwards-compatibility and immutability rules will only begin once the papers are actually published (expected many `0.x` minor releases later). Always reject duplicate JSON keys and unknown fields in JSON data artifacts, lockfiles, and receipts.
8. **Release versioning & no version names.** Until a major release is deliberately cut, Plumb is just "Plumb": never label the language, syntax, kernels, docs, papers or flagship results as `v1`/`v2`/`v3`, waves, generations, alpha or beta. Name a build by its commit or `0.x.y` release tag. Releases are manual (never tag or publish unasked); when recommending a bump, use **patch** (`0.x.(y+1)`) for bug fixes, efficiency improvements, or internal changes requiring no user-doc updates, **minor** (`0.(x+1).0`) whenever user-facing docs change (new features, CLI/UX or format changes, documented `std/` additions/changes, and breaking language/syntax changes while in `0.x`), and reserve **major** (`1.0+`) for complete language/syntax overhauls after `1.0`. Earlier designs are not a "version" to stay compatible with; replace them outright.
9. **Reuse mature ecosystems; build purpose-fit kernels cleanly.** Do not reimplement Lean 4 / Physlib or general MCMC/inference frameworks inside Plumb. Build focused, auditable Rust verification kernels (exact rationals, validated intervals, certified quadrature, LDLT/GLS, bias forward models, cycle/consistency graphs) and integrate external tools behind explicit, versioned backends.
10. **Code speaks for itself.** Keep comments minimal (only non-obvious invariants or physics/numeric traps) and avoid adding extra prose markdown files.

## Flagship requirements

Plumb’s standard library owns the reviewed Hubble observational reductions, uncertainty model, primary scope and companion scopes. The flagship in `../hubble-tension` owns the baseline control, one analysis per proposed idea, and the resulting study receipts. Paper II uses these for standardized reanalysis of the literature. Use its `ROADMAP.md` as a requirements input for the language, kernels, receipts and standard library. In particular, check them against:

- the verdict semantics: `Contradicted`, `Incomplete`, `Consistent`, `SystematicsLimited`, `Unaffected`, `Unresolved`, and `Accommodation` (with per-block budgets and one shared witness; campaign-level `Explains` scoring is deferred);
- the cross-module affine-Gaussian-plus-box factor form (`fit ... emit` / `pin`);
- the fidelity tiers and conditioning-driven promotion;
- the per-candidate latency targets;
- the do-not-build list (Plumb is the checker, not an autonomous swarm or orchestrator).

Open items in `../hubble-tension/GAPS_FOR_PLUMB.md` are Plumb bugs or capabilities to fix on `main`. Flagship results never enter `std/` without separate review.

## Verification before finishing work

```sh
cargo fmt --all -- --check
cargo clippy --all-targets --locked -- -D warnings
cargo test --locked
cargo run --locked --bin plumb -- validate
```
