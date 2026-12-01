# 6. Verdicts, Receipts & CLI Reference

Plumb never collapses a physics audit into a single pass/fail percentage. Every obligation (`claim`, `compare`, or `open`) receives one explicit **Disposition**.

## Complete Table of Dispositions & `expect` Syntax

You can assert the expected disposition right inside a `claim` or `compare` with `expect ...` (checked automatically by `plumb validate`):

| Disposition / Outcome | `expect` syntax | Meaning |
| --- | --- | --- |
| `Evaluated(Compared)` | `expect compared` | Empirical comparison succeeded and stayed within the acceptance budget. |
| `Evaluated(ConditionalResult)` | `expect conditional_result` | Theoretical or mathematical `claim` certified under its declared assumptions. |
| `Evaluated(Conflict)` | `expect conflict exact_witness`<br>`expect conflict certified_enclosure`<br>`expect conflict declared_budget_exceeded` | Proven contradiction (exact point witness, certified enclosure across the full domain/box, or fixed-point budget exceeded). |
| `Evaluated(NonIdentifiable)` | `expect non_identifiable` | Exact structural degeneracy / unbounded direction along a nonzero response. |
| `Evaluated(SystematicsLimited)` | `expect systematics_limited` | Deterministic bounded systematic box straddles the acceptance budget. |
| `Evaluated(Unresolved)` | `expect unresolved bound_too_loose`<br>`expect unresolved timeout`<br>`expect unresolved optimizer_inconclusive`<br>`expect unresolved insufficient_power` | Checker could not certify pass or conflict within its precision/node budget. |
| `Blocked` | `expect blocked <reason> [from <id>]` | Scientific prerequisite failed (see refusal reasons below). |
| `OutOfScope` | `expect out_of_scope out_of_claimed_scope`<br>`expect out_of_scope regime_not_applicable` | Explicitly excluded from the scope. |
| `Unassessed` | `expect unassessed no_catalogue_entry`<br>`expect unassessed no_applicable_checker` | Declared `open` or no applicable checker exists. |

### `RefusalReason` Values (for `expect blocked <reason>`)

| Reason | When Plumb emits it |
| --- | --- |
| `missing_bridge` | No bridge of the theory (own or inherited) targets an observed role and no chain of at most six reductions reaches it, or the named bridge does not target the role. |
| `ambiguous_bridge` | Two bridges of the same theory target an observed role, or two reductions both reach it. Name one bridge as the model, or remove the duplicate route. |
| `missing_asset` | Referenced artifact is missing bytes or not pinned in the lockfile. |
| `missing_assumption` | Required statistical/calibration premise is absent. |
| `domain_violation` | Expression undefined on domain (e.g. division by zero, `log` of non-positive), empty quantifier box, or `valid when` premise failed / could not be certified. |
| `incompatible_conditioning` | Observable's `conditioned on ... requires ...` assumption is not granted by the theory or by a bridge or reduction the comparison evaluates (an inherited bridge stops granting once the child theory replaces something it reads). |
| `unknown_dataset_dependence` | Two combined observables share a data leaf (same file SHA-256 + column or shared posterior origin), share a hidden `includes` covariance nuisance, or multiple alternative models share one observation (`joint(...)`). |
| `axis_mismatch` | Row labels, row order, lengths, physical dimensions, or axis manifest digests do not match. |
| `non_positive_definite_covariance` | Covariance matrix fails exact $LDL^T$ SPD check or has non-positive $\sigma$. |
| `unconsumed_bias` | Outcome truncation (`select truncate observed`), outcome-dependent covariate mask, unconsumed bounded systematic under `gaussian_ldlt`, or post-selected Bell bound below Larsson threshold. |
| `blocked_by_upstream` | An upstream obligation referenced via `scope ... after` or `derived from` did not pass. |
| `circular_calibration` | The model side reads a data leaf that is also measured on the observed side. |
| `backend_unavailable` | A Lean obligation was reached on a host without a capable Lean/Lake backend (or with `PLUMB_LEAN_DISABLE=1`). |

## Receipt Format (`plumb.receipt/v1`)

Running `plumb check target.plumb --out runs/attempt-1` writes:
- `runs/attempt-1/receipt.json`
- `runs/attempt-1/report.md`

A receipt has two strictly separated parts:
1. **`envelope`** (`AttemptEnvelope`) — run metadata: `attempt_id`, `timestamp_utc`, `plumb_version`, `target`, `std_lock_sha256`, `inputs_sha256`, `ir_sha256`, `body_sha256`, and `execution`.
2. **`body`** (`AuditBody`, `plumb.audit_body/v1`) — 100% deterministic across machines and timestamps: `ir_sha256`, `coverage` (`CoverageMatrix` with exact counts per disposition class), `findings` (each with `disposition`, `assumptions` ledger, `active_biases`, `checker_id`, `bridge_id`, and `measures` such as `chi2`, `chi2.lo`, `chi2.hi`, `witness.*`, `at.<param>.lo`, `at.<param>.hi`, `conflict_core`, `conflict_core.minimal`, `conflict_core.size`, `conflict_core.assumptions`, `chi2_min.lo`, `core.chi2_min.lo`), and `expectations`.

## Auditing a candidate theory

`plumb audit candidate.plumb --theory my_theory --scope std.cosmology.hubble_audit` runs the frozen Planck, SH0ES and DESI obligations against the candidate's declared parameter boxes. The referee supplies the observations and acceptance budgets. A candidate supplies assumptions, theories, definitions, bridges and claims. Its bridge can target a role in another field through a library reduction.

The `global_joint` finding tests the covered blocks at one shared parameter assignment and retains each block's cuts. Its `joint.blocks` measure identifies the included blocks. If some blocks share a data source, `joint.excluded` explains each exclusion. If every pair overlaps, the joint finding reports the dependence. A successful check can report `param.<name>.lo` and `param.<name>.hi`, the outer bounds of the surviving parameter range in the recorded units.

Use `--witness point.json` to propose a point such as `{"H0":"70.02 km/s/Mpc","Omega_m":"0.285"}`. Supply all free parameters used by the tested blocks. The receipt records the outcome for each block, including missing bridges, missing conditioning grants and explicitly open phenomena.

## External MCMC & Fitter Parity (`plumb parity`)

Before launching an external MCMC sampler (Cobaya, emcee, NumPyro, Stan) or numerical optimizer, export Plumb's exact per-block $\chi^2$ and Gaussian log-likelihood (`-0.5 * chi2`, excluding the normalization constant) at a few fixed parameter points (including an off-optimum point with nonzero shared nuisance response):

```sh
plumb parity candidate.plumb --theory my_theory --scope std.cosmology.hubble_audit --points points.json --json
```

`points.json` accepts either a single JSON parameter map (`{"H0": "70 km/s/Mpc", "Omega_m": "0.3"}`) or an array of maps. Unlike `plumb audit --witness`, `plumb parity` evaluates **strictly at each fixed point** without searching parameter boxes, so external scripts can confirm zero unit, sign, axis-order, or shared-nuisance drift before running chains.

## Comparing Two Receipts (`plumb compare`)

`plumb compare left/receipt.json right/receipt.json` checks the union of all obligation IDs across both receipts (exiting `0` with per-obligation `COMPARABLE` or `REFUSED` lines, or structured JSON with `--json`). An obligation is `Comparable` when both receipts evaluated it to `Compared` on the exact same dataset (matching `axis_sha256`, `observation_sha256`, `covariance_sha256`, `conditioning`, `metric`, `unit`, and `active_biases`), while allowing candidate predictions (`prediction_sha256`) to differ.

Typical 2-model pattern:
1. Put shared artifacts and observables in `data_module.plumb`.
2. Create `model_a.plumb` and `model_b.plumb`, each doing `import data_module` and declaring `compare main_fit: my_obs ~ ...` with the same obligation name `main_fit`.
3. Run `plumb check model_a.plumb --out runs/a`, `plumb check model_b.plumb --out runs/b`, and `plumb compare runs/a/receipt.json runs/b/receipt.json`.

## CLI Reference & Exit Codes

All commands support `--json` for machine-readable output.

| Command | Purpose |
| --- | --- |
| `plumb check <file.plumb> [--out <dir>] [--std <dir>]` | Check a `.plumb` module and optionally write an atomic receipt + report. |
| `plumb audit <file.plumb> --theory <name> --scope <name> [--witness <file.json>] [--out <dir>] [--std <dir>]` | Test a theory against a frozen library scope. |
| `plumb parity <file.plumb> --theory <name> --scope <name> --points <file.json> [--std <dir>]` | Export exact per-block $\chi^2$ and Gaussian log-likelihood at fixed parameter points for external MCMC/fitter parity checks. |
| `plumb fmt <file.plumb>... [--check]` | Format one or more `.plumb` modules into canonical layout. |
| `plumb lock [path] [--check]` | Generate or verify `plumb.lock` (or `std/lock.json` for `std`), automatically pinning referenced `.lean` proofs and local Lake inputs. |
| `plumb validate [path]` | Verify lockfiles, strict JSON schemas, every module, and every `expect`. |
| `plumb trace <receipt.json> [obligation]` | Print the full transitive assumption, bias, and discharged-premise/Lean-axiom chain for a receipt. |
| `plumb compare <left.json> <right.json>` | Run the comparability gate across two receipts. |
| `plumb show <receipt.json \| checker \| std.<module>>` | Summarize a receipt, describe a checker, or print a `std` module verbatim. |
| `plumb list checkers` | List all 19 built-in `by <method>` verification checkers. |
| `plumb explain <CODE>` | Explain a diagnostic code (e.g., `plumb explain P0315`). |
| `plumb lean goal <file.plumb> [--claim <name>]` | Print the Plumb-generated Lean 4 theorem target for the selected claim. |
| `plumb lean init <file.plumb> --claim <name> [--force]` | Scaffold a sidecar `.lean` proof file for a `by lean "..."` claim. |
| `plumb doctor [--lean]` | Inspect installed system Lean/Lake/comparator capabilities and local verification cache. |
| `plumb doc [topic \| std.<module> \| --all \| --search <q> \| --llms]` | Read, search, or export this built-in user guide or any `std` module. |

### Exit Codes

- **`0`** — Completed cleanly. Note that scientific `Conflict`, `Blocked`, `NonIdentifiable`, `SystematicsLimited`, and `Unresolved` dispositions are valid audit outcomes and exit **`0`**!
- **`2`** — Preflight or input error: bad CLI usage, syntax/type/cycle diagnostic, malformed JSON or duplicate JSON key, lockfile or SHA-256 mismatch, missing file, failed `expect` during `validate`, or refusing to overwrite an existing `--out` attempt directory.
- **`3`** — Internal or I/O execution error.
