# Architecture

## Guiding Vision

Plumb is a Lean/Mathlib-inspired formal verification language for empirical and theoretical physics.

Everything semantic — physical units, constants, assumptions, shared biases, accepted measurements, standard theories, reviewed predictions, verified claims, and frozen audit scopes — is written in **`.plumb` all the way up**. New physics insights are formally verified by stacking on top of independently verified standard-library (`std`) modules built from first principles: for example, constructing the astronomical and cosmological distance ladder from foundational metrology and geometric parallax through Cepheids/TRGB/Type Ia supernovae to local $H_0$, alongside the early-universe atomic/recombination/CMB/BAO chain, so every assumption, bias cancellation, circular calibration, and indirect tension is mechanically auditable.

Lean source sidecars and local Lake projects are pinned with the modules that reference them. **Bulk numeric data artifacts** (tables, covariance matrices, axis manifests — in whatever data format fits best: JSON, CSV, Parquet, FITS, etc.), content-addressed **lockfiles**, and emitted machine-readable **receipts** live outside `.plumb`.

## Layered Stack (Single Unified Pipeline — No Bi-State)

```text
Layer 3: Research & Candidate Modules (.plumb)
           import std modules, define candidate theories/predictions, run claims & comparisons
Layer 2: Standard Library (std/, written in .plumb)
           canonical assumptions, shared nuisances/systematics, independently verified
           measurements & ladders (astronomy -> cosmology, quantum, particle, gravity),
           standard theories, reviewed predictions, and frozen audit scopes
Layer 1: Standard Foundation (std.core, written in .plumb)
           exact unit scales with their authorities, CODATA constants (tagged convention or
           measurement), math/physics helpers
Layer 0: Tiny Trusted Rust Kernel + Raw Data Artifacts
           parser, resolver, unit declarations and dimensions, unit/role/epistemic
           typechecker, bias algebra, deterministic
           verification kernels (exact rationals, intervals, LDLT, vertex bounds, Lean target lowering),
           dependency/cycle/consistency graph engine + SHA-256 pinned data blobs
```

## User Documentation vs Contributor Docs

Plumb's primary end-users are human physicists and their AI agents:
- **`guide/` + `llms.txt` + `plumb doc` (`crates/plumb-io/src/runner/doc.rs`):** Website-ready, agent-readable documentation written strictly for Plumb **users**, embedded into the `plumb` CLI with automated parity and runnable-example verification.
- **`docs/architecture.md`, `docs/vocabulary.md`, `AGENTS.md`, `CONTRIBUTING.md`:** Internal engineering contracts and contributor rules.
- **`../notes` (private sibling checkout, if present):** Maintainer rationale, planning and design-decision history, kept out of the public repository. `.local/` (gitignored) holds machine-local secrets only.

## Rust Crate DAG

Plumb is a Cargo workspace. Each crate lists the workspace crates it depends on:

```text
crates/plumb-domain    pure  []                     assumptions, biases, observables, units, scopes,
                                                     verdicts, receipts, ArtifactStore, raw data parsers
crates/plumb-stdlib    pure  []                     embedded std/ .plumb modules and std/lock.json
crates/plumb-syntax    pure  [domain, stdlib]       .plumb lexer, parser, multi-module resolver,
                                                     type/bias elaborator, IR
crates/plumb-evaluate  pure  [domain, syntax]       exact rationals, intervals, Taylor models, quadrature,
                                                     LDLT, bias forward models, Lean target lowering,
                                                     dependency/cycle & indirect-consistency graph engine
crates/plumb-report    pure  [domain]               AuditBody / Report -> terminal / Markdown projection
crates/plumb-check     pure  [domain, stdlib,       check / audit / goals / axioms orchestration
                              syntax, evaluate]     over in-memory sources
crates/plumb-io        I/O   [all pure crates]      loader (module loader, lockfile verifier, artifact
                                                     SHA-256), evidence (atomic receipt.json + report.md),
                                                     runner (Lean, CLASS, CAMB, memo cache, plumb doc), lsp
plumb (src/)           I/O   [plumb-io, pure crates] thin CLI (src/main.rs) + exit codes; src/lib.rs
                                                     re-exports the crates as plumb::{domain, syntax, ...}
```

The pure crates must remain strictly pure (no filesystem, environment, clock, process, network, or non-deterministic `HashMap`/`HashSet` iteration). Crate boundaries keep `plumb-io` and its dependencies out of their reach. `crates/clippy.toml` bans the corresponding std APIs by resolved path (`crates/plumb-io/clippy.toml` opts the I/O crate out), and `tests/system/purity.rs` scans their sources, requires every crate under `crates/` to be classified as pure or I/O, forbids build scripts in pure crates and keeps their dependencies to an allowlist. `PLUMB_BUILD_ID` comes from `crates/plumb-io/build.rs`, which hashes the workspace `Cargo.toml`, `Cargo.lock`, `crates/`, `src/` and `std/`. The root package is the default workspace member alongside every crate, so `cargo build`, `cargo clippy` and `cargo test` at the root cover the whole workspace.

## Compositional Stacking, Bias Algebra & Graph Verification

1. **Real `.plumb` module graph & lockfile:** `import` resolves versioned `.plumb` modules from `std/` and local workspaces, pinned by exact-byte SHA-256 (for both `.plumb` sources and referenced data artifacts) in a content-addressed lockfile. A workspace that has a `plumb.lock` is checked as locked: every pinned module and artifact must match its pin, imported or not, and an unpinned entry is refused. A selective import (`import m (x)`) loads `x` together with the items of `m` it depends on. Names the entry declares or selects take precedence over the prelude's (`std.core`) and over a selection's dependencies of the same spelling; those stay reachable as `module.name` (`std.core.c`) and keep their own meaning inside library modules. A name that the entry and a wildcard-imported module both declare is a duplicate (`P0121`).
2. **Result stacking:** Verified `claim`s, `compare`s, and derived `inference`s can be referenced as typed inputs/constraints by downstream `.plumb` modules, transitively carrying their `AssumptionLedger`, conditioning requirements, and bias lineage.
3. **Bias composition & cancellation:** Each measurement declares an ordered forward model (`transform`, `shared`, `bounded`, `noise`, `select`, `conditioned on`). Module-scoped `nuisance` (Gaussian) and `bounded` (deterministic) systematic symbols pool by nominal identity across imported measurements — adding coherently when combined, cancelling in differences/derived observables, rejecting double-counting (`P0315`), and forbidding deterministic bounds from entering Gaussian covariance (`P0312`).
4. **Circular dependency detection:** A pure graph pass over the unified IR rejects structural cycles (`import`, `def`, `extends`, `rule`, `derived from`, `after`) and detects epistemic/calibration loops (for example, a measurement conditioned on a model or constant that was itself calibrated or inferred from that measurement).
5. **Role plans:** Observables record declared `role`s; a theory’s `predict` declaration maps its parameters and definitions onto roles and a `rule` maps roles onto roles. `crates/plumb-evaluate/src/roles.rs` resolves, per comparison, the one arm that produces each observed role: the nearest prediction along the theory's `extends` chain, else a unique chain of at most six rules. Missing and ambiguous routes produce the receipt reasons `missing_bridge` and `ambiguous_bridge`. The ledger, the conditioning gate, the dependency graph and both comparison kernels read that one plan, so a grant counts only where its prediction or rule is evaluated, and an inherited prediction stops granting once the compared theory replaces a member or role it reads.
6. **Indirect contradiction detection:** Beyond explicit joint `compare a, b ~ theory` obligations, the graph analyzer tracks connected components of measurements and inferences coupled through chains of predictions and shared parameters across imported modules, surfacing indirect contradictions (even when no direct edge connects two measurements) along with minimal conflicting subsets and their exact assumption ledgers.

The data identity walk keys a fixed definition by its defining module and
original name. Its memo key also records whether the current path constructs
an empirical value or a theoretical reference. A value used on both paths
keeps its empirical origin. Functions can share an implementation, and exact
conventions can be shared, while dependencies reached through their bodies
remain visible. The same walk drives overlap, calibration, fits, selection
and audit lineage. Noise scales stay distinct from observed values.

## From a model change to a prospective test

The discovery loader reads source and pinned axis roles. `plumb-check::discover`
follows any affected input forward, then requires all inputs on each proposed
return route. Keep alternatives, open responses and search limits explicit.
Discovery cannot change a grant, a witness or an audit result.

The coverage runner audits each selected theory once on the same loaded
snapshot. `plumb-evaluate::compare::forecast` checks empirical comparability,
prediction enclosures and attainable points. Both named forecasts and
suggestions use these checks. A paired difference subtracts signed loadings
by canonical systematic before bounding and joins points on the full
parameter assignment. Every component contributes its premises and data
inputs. Pairwise separations can guide a search without implying joint
identifiability, a realizable instrument or independent observations.

Only a separate `.plumb` study fixes the observations, weights and test.
The runner binds that design and both audits to a commitment, verifies it
before outcome I/O and checks for reuse of development data.

## Units

`plumb_syntax::ir::BASE_UNITS` fixes the eight coherent units (`m`, `s`, `kg`, `A`, `K`, `mol`, `arcsec`, `mag`) and their dimensions. Unity is implicit. Each derived unit in `std/core.plumb` declares a symbol, a display name, a dimension in coherent factors, a scale and an authority. The parser bootstraps the vocabulary from the embedded or explicitly selected `std.core`. It uses provisional header tokens only to parse the prelude, then exports actual unit declarations for disambiguating quantities, reciprocal suffixes, boxes and type arguments. The parse cache is scoped to this vocabulary. Workspace declarations have no authority (`P0125`).

`crates/plumb-syntax/src/resolve/units.rs` collects signatures before evaluating scales. Alternate libraries retain every embedded symbol and its dimension. The resolver diagnoses missing, duplicate and unknown declarations (`P0125`, `P0121`, `P0124`), checks scale dimensions against signatures (`P0301`), rejects non-exact or non-positive scales (`P0125`) and detects cycles through units and conventions (`P0330`). Scales are rational multiples of integer powers of pi in coherent units. Resolution uses an explicit dependency stack and refuses intermediate numerators or denominators above 1,048,576 bits before repeated powers can exhaust memory. Both `rad` and `pc` carry `pi^-1`. The canonical IR commits to the resolved names, dimensions, scales and authorities. Elaboration, evaluation, Lean lowering and coordinate parsing read the selected program's units.

A data-artifact element type may prefix a unit with the printed decimal scale of its column (`TypeArg::Scaled`, parsed only inside `Table`/`CSV`/`FITS`/`Matrix` artifact types, `P0112` elsewhere); `plumb_evaluate::num::type_arg_scale` multiplies that decimal into the unit's scale, so every column and matrix read goes through one conversion and the raw file keeps the printed numbers.

## Receipt & Storage Invariants

- **Offline role discovery.** `plumb lock std` copies the sorted, distinct role names of each `Axes` manifest into its artifact pin. The installed `discover` command reads this derived index from the embedded lock. A local standard library uses its verified manifest bytes and rejects a conflicting index. `plumb lock --check std` recomputes the index. Evidence loading and audit decisions still use the pinned data.
- **Exact-byte SHA-256 in lockfiles (`from "..."` + `plumb lock`):** `.plumb` modules reference external data files cleanly by path (`artifact desi_axes : Axes from "data/desi_bao.axes.json" rows 13`), while exact-byte SHA-256 digests and byte lengths for every `.plumb` module and data artifact are pinned in `std/lock.json` and workspace `plumb.lock` (`*.json -text` and `plumb.lock -text` in `.gitattributes`) via `plumb lock`.
- **Pre-`0.1.0` unfrozen lockfiles:** Before `v0.1.0`, `std/lock.json` and `examples/plumb.lock` are freely regenerated/overwritten via `plumb lock` whenever modules or artifacts change; published-revision immutability rules will be decided once `v0.1.0` has external users.
- **Two-part receipt.** `Receipt` separates the deterministic `AuditBody` from its `AttemptEnvelope`. The unkeyed attempt digest covers the serialized envelope with its ID, timestamp and certificate hits cleared. This binds the body, IR, build ID, running executable, standard library lock, inputs, audit selection, target, predecessor and execution state. Only a verified workspace lock contributes `workspace_lock_sha256`.
- **Receipt tools.** CLI and `serve` use the same strict reader. `compare/identity.rs` captures the empirical inputs during evaluation, before residuals, nuisance pooling or score rounding can erase a difference. The comparison gate checks these inputs separately from candidate predictions and build provenance. `diff` walks all serialized fields and reports the comparison gate's refusals for affected findings. `replay` reloads the locked study offline, bypasses cached results and external tools, and compares the entire recomputed body. Neither command writes to the attempt.
- **Atomic writes:** `receipt.json` is written via temp-file + `sync_all` + rename before `report.md`; existing attempt directories are never overwritten.

## CLI Exit Codes

- `0` — Command completed cleanly and produced a valid audit result. Scientific `Conflict`, `Blocked`, `NonIdentifiable`, and `Unresolved` dispositions are valid completed outcomes, not crashes.
- `1` — A completed check or audit matched `--deny`, or a completed replay produced a different body.
- `2` — Preflight or input error: bad CLI usage, syntax/type/cycle diagnostic, malformed data artifact, duplicate JSON key, lockfile or artifact SHA-256 mismatch, unpinned module in a locked workspace, missing declared file, or refused overwrite of an existing attempt directory.
- `3` — Internal or partial execution failure.

## Backend Boundary

Plumb owns the `.plumb` language, module & dependency graph, assumption closures, bias composition/cancellation, comparability gates, deterministic verification kernels (exact rationals, validated intervals, certified quadrature, LDLT, convex vertex bounds), and receipts. External formal proofs (`Lean 4` / `Physlib`), certified arithmetic (`Gappa`), and heavy numerical solvers attach as explicit, versioned verification backends — never as arbitrary shell commands inside library modules.

For Lean 4 (`crates/plumb-io/src/runner/lean.rs`), pure checking (`crates/plumb-evaluate/src/lean.rs`) lowers claims to a deterministic Lean proposition and consumes only non-deserializable `VerifiedLeanProof` handles constructed by the runner. Toolchains with `lake comparator` and `bwrap`, or on macOS with `leanexport` under Seatbelt, also verify an isolated declaration export; on macOS Lake judges only exports that `leanexport` wrote under Seatbelt (`--inadvisably-no-sandbox`), as it judges exports in its own process under `bwrap` too. On a fresh verification, `VerifyKernel.lean` imports the proposed environment with `loadExts := false` and replays only the transitive dependencies of `plumb_checked` into an independent target environment. It checks definitional equality with the target and walks the replayed declarations to cross-check `#print axioms`. Lake projects require a sandbox. Without a sandbox, only closed sidecar tactics from the runner's allowlist can run. On macOS, where Seatbelt always exists, a Seatbelt that cannot start Lean makes the backend unavailable instead of unsandboxed. Proof verification subprocesses have a bounded timeout (`PLUMB_LEAN_TIMEOUT_SECS`, default 120 seconds).

`PLUMB_LEAN_OLEAN_CACHE` selects the compiled library cache. It defaults to `<private_cache>/oleans`. The root must be an absolute path owned by the current user with permissions `0700`, outside the workspace and Git repositories. Plumb resolves existing ancestors and skips cache entries containing symlinks.

| Library | Path under the cache root |
| --- | --- |
| Prebuilt Git package | `packages/<name>/<rev>/<lean-version>/lib/lean` |
| Prebuilt manifest bundle | `manifests/<manifest-sha256>/<lean-version>/lib/lean` |
| Standalone library bundle for real targets | `lib/lean` |
| Builds saved by Plumb | `builds/<key>/` |

Use the package's single-component `name` and 40-character lowercase hexadecimal `rev` from `lake-manifest.json`. For a manifest bundle, use the SHA-256 hex digest of the exact manifest bytes and put all module paths in the bundled `lib/lean`. Get the toolchain directory name, such as `4.36.0`, from `olean_cache_toolchain` in `plumb doctor --lean --json`. Plumb derives internal build keys from the backend identity and version, target module, and pinned project files.

Plumb mounts prebuilt libraries read-only. Direct compilation follows the source imports of the requested module. Lake builds handle custom settings when prebuilt libraries are unavailable. These builds run offline and use dependencies available locally.

Plumb discovers compatible prebuilt libraries under a local project's `.lake/packages`, including nested packages. It can use the project's own `.lake/build/lib/lean` for a module built with custom Lake configuration. Plumb mounts these libraries read-only for direct compilation and replay. For projects with Lake build traces, it lets Lake check freshness in a private copy. The independent target sees the Lean toolchain and, for real-valued claims, only libraries from the explicitly configured `PLUMB_LEAN_OLEAN_CACHE`. The runner first replays the real target's declaration dependencies into the toolchain's standard environment, then replays the proof dependencies against that target.

Project and workspace toolchain files give discovery preferences. A missing preferred installation falls back to an available Lean installation. Receipts record the toolchain that ran and the package entries present in the manifest. Toolchain and manifest files can be absent, and generated libraries stay outside workspace lockfiles.

The embedded standard library is one bundle (`loader::EmbeddedStd`) whose `.plumb` sources and `std/lock.json` ship inside the binary while raw `std/data/` artifacts resolve lazily through `loader/data.rs` (in-memory process cache → content-addressed `<cache>/sha256/<hex>` → local `std/` checkout in dev/tests → `file://`/`https://` mirrors defaulting to `https://data.plumb-lang.sh`, verified against the embedded lock's `byte_length` and `sha256` on every read). `loader::embedded_std` hands the bundle out only once this process verified all embedded `.plumb` module pins in full or accepted an authenticated seal (`plumb.std_seal/v1`, binding the build ID, std lock digest and `StdFacts { scopes }`). Verification of the embedded `.plumb` modules is a pure, deterministic function of the binary (zero network), and only the std artifacts referenced by modules actually reached by a check or audit are fetched, decoded, and cached. A run with the cache disabled verifies in full in its own process whatever seal the process accepted before, which `tests/unit/loader.rs` checks in a fresh process.

Checked modules (`plumb.checked_module/v1`) live in the private cache's `modules/` bucket (`crates/plumb-io/src/runner/modules.rs`, pure parts in `crates/plumb-check/src/module_cache.rs`). Resolution and elaboration stay whole-program; a checked module holds only the kernel results of the claims and fits a module declares, with the factors they emit, captured inside `evaluate_obligations` before the dependency merge and computed inside the importing program (`module_cache::check_upstream`). The blocker gate, upstream ledgers and `DischargedBy` marks are never stored: importers recompute them from their own plan on every run, because scopes, discharges and sibling modules anywhere in the loaded set change an upstream obligation's dependencies. Kernels also scan program-wide maps (correlations, bridges, reductions, scopes, the audit selection), so the key includes `module_cache::context_sha256`: every canonical elaborated item, imports, symbol origins, the audit fields and the audit selection, leaving out only the claims and comparisons declared in the entry module, which no upstream kernel can reach (entry definitions stay in: correlations and other program-wide items read them). Obligations ordered after a comparison, an open obligation, a Lean claim or an unevaluated verdict are excluded. The key also hashes the build ID, std lock, module name, exact source bytes, referenced data pins and the interface hash of every import (including the implicit `std.core`). An interface hashes the span- and comment-free serde form of the parsed module with its data pins and its imports' interfaces; std modules use the std lock as their interface. The importer seeds only obligations whose canonical elaborated item matches the stored one. The MAC is verified before deserialization, the body echoes build ID, key, module, source and interface hashes, and every nested type rejects unknown fields; any mismatch re-checks silently. `--no-cache` disables seeding entirely, which is the differential baseline in `tests/system/module_cache.rs` (every example, plus importers whose scopes, discharges, siblings and correlations change upstream results).

Baseline replays (`plumb.baseline_replay/v1`, same bucket) are the one comparison result reused across runs. An audit summary prices baseline grants on a replay that clones the elaborated program, points every active scope block at the scope's `baseline` and keeps only its `accept` cuts, then evaluates the plan of the active scopes' own obligations (`audit::scope_obligations`; an inline audit's standalone entry claims are not replay roots) with blocks no scheduled obligation consumes stopped at their supersession decision (`audit_summary::summarize`). With a memo, `module_cache::project` restricts that program to what the referee loads on its own: `Audit::prepare` already resolves the frozen scope's module without the candidate, and its symbol origins become `ResolvedProgram::referee_symbols`. Items whose origin is outside that set are dropped with their side tables; originless items follow their file, prelude units are always kept (canonical items carry them) and a bridge also needs a reached theory (`ResolvedProgram::retain_items` destructures every field, so a new table must be classified). The replay runs on that projection with its own `ComparisonMemo`, no module seeds and the shared certificate session, and is keyed to it: canonical items recomputed on the rewritten, specialized projection, symbol origins, roots, ordered plan, `routing_only`, scope and backend fields, the typer's `subscript_lengths`, a `Debug` digest of the projected elaboration tables, and each reached file's `FileId` with its identity from the runner (module name for std, whose bytes the outer key's verified std lock pins; module name and text hash otherwise). Audits of different candidates, theories, witnesses or `--fix` points against one frozen scope therefore share a replay, while any edit to a reached referee file misses. `project` fails closed, running the full program and storing nothing, when the referee is unresolved, a reached file is a candidate file or holds a candidate grant, a reached theory has a candidate mixin member, the plan leaves the projection or holds a Lean claim, a reached artifact did not load, dropping items changes `has_def_guards`, or a dropped item could still be selected program-wide: any kind outside `INERT_KINDS`, an alias of a reached symbol, an observation from a reached module (supersession routes and conditioned peers scan by module), a role sharing a reached role's leaf (axis rows match by leaf) or a prediction for a reached theory. A projected miss that reroutes or refuses a supersession is re-run on the full program and never stored; a hit returns no routes. In debug builds every hit and stored miss is also evaluated on the full program and must match. `ReplaySession` mirrors `CertificateSession`: `summarize` asks it for each replay inside the main pass, and the runner persists fresh replays afterwards under `(BUILD_ID, verified std lock, context)`. Only `plumb audit` and `serve` audits pass a memo-backed session; checks, parity points and backend points evaluate replays in place on the full program.

`plumb serve` (`src/serve.rs`) lives in the binary because its responses must be exactly the CLI's `--json` output: each command function in `src/main.rs` writes its JSON to an `Out` sink, which is stdout for the CLI and a captured `RawValue` for the server, so there is no second serializer to drift. A server holds one `runner::modules::CheckCache` in memory mode: checked modules keyed exactly as on disk (memory first, then the authenticated disk bucket, then a fresh check) and SPD certificates shared through `memo::WarmMemo`, which consults memory before disk and persists to both. Nothing is trusted by path or mtime: every request reloads its files through the loader, and content-addressed keys decide reuse. The cache's `loader::ArtifactMemo` (`loader/artifacts.rs`) is the one memo the loader sees: every artifact read (locked pins, standard library pins under `--std`, unlocked references and local referees) streams the file in 64 KiB chunks against the bytes last read at that path and reuses that digest, those immutable bytes and their FITS decodings only when every byte and the length match; on the first difference it keeps the matched prefix, reads the rest, hashes it and validates afresh. Successful validations are kept by `(digest, declared formats)` and FITS decodings by `(digest, fits::Config)`; formats-free files (Lake metadata, plain JSON) are path-dependent and always revalidated. Hashing now precedes validation, but a file still reports a decode error before a pin mismatch. The memo is held under a byte budget that counts bytes and decodings, evicting the least recently used digest and never holding a file larger than the budget; `invalidate` clears it and `no_cache` requests (a fresh `CheckCache`) bypass it, as do one-shot CLI runs. With a memo, the embedded standard library's FITS decodings are made once per process (`EmbeddedStd::kept_fits`, also filled by full verification) and copied into each load's store. Responses report the memo's `read`, `reused`, `hashed` and `decoded` counts as `artifacts`. A `no_cache` request uses a fresh `CheckCache`, and the runner verifies the embedded standard library in full for it even after the process accepted a seal. Requests and params must be JSON objects (serde would otherwise accept a struct as an array) and are parsed with `parse_json_strict` and `deny_unknown_fields`; `serve::backend_params` re-applies clap's `requires`/`conflicts_with` rules for the CLASS/CAMB options. The stdin process is only a relay to a `plumb serve --worker` child that holds the caches: the `dist` profile aborts on panic and stack overflows abort in every profile, so `catch_unwind` could not keep a server alive. When the worker dies mid-request the relay answers `internal_error` and starts a fresh worker; nothing in memory survives and disk writes are atomic and MAC-authenticated, so later answers equal a new server's. `tests/system/serve.rs` drives a scripted session against the CLI's output.

A verification memo for the private cache binds the statement, premises, proof sources, backend, axiom policy, and a digest of mounted compiled libraries. The runner rechecks real-valued targets and local Lake builds on every verification.

## Flagship Requirements

The Hubble-tension flagship (`../hubble-tension`, parked until Plumb is close to finished) is the reference workload for Layer 3. Its `ROADMAP.md` fixes verdict semantics, cross-module factor passing, fidelity tiers, latency targets and the trusted-kernel boundary. Under that boundary, external fitters propose and the pure kernel certifies; there are no in-kernel samplers, evidences or Boltzmann solvers.

Linear fits share the comparison forward model and carry verified statistical
covariance, affine emissions, and canonical systematic responses through the
obligation DAG. Pinning adds independent identity-prediction rows to the
normal equations. The residual-constraint gate requires an exact column-space
certificate before sharing a systematic through a factor. The checker keeps
dense SPD certificates separate from data-dependent Gram and residual work.
Only the runner authenticates or writes the private certificate memo.
