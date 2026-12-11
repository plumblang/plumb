# 6. Verdicts, Receipts & CLI Reference

Plumb reports a verdict for each check and an overall result for an audit.

## Read a check's verdict

Use `expect ...` in a `claim` or `compare` to record its intended result.
`plumb validate` verifies those expectations.

| Verdict | `expect` syntax | Meaning |
| --- | --- | --- |
| `Compared` | `expect compared` | Empirical comparison succeeded and stayed within the acceptance budget. |
| `ConditionalResult` | `expect conditional_result` | Theoretical or mathematical `claim` certified under its declared assumptions. |
| `Conflict` | `expect conflict exact_witness`<br>`expect conflict certified_enclosure`<br>`expect conflict declared_budget_exceeded` | Certified conflict (exact point witness, certified enclosure across the full domain/box, or declared budget exceeded at the fixed point). |
| `NonIdentifiable` | `expect non_identifiable` | Exact structural degeneracy / unbounded direction along a nonzero response. |
| `SystematicsLimited` | `expect systematics_limited [from <id>, ...]` | Deterministic bounded systematic box straddles the acceptance budget. |
| `Unresolved` | `expect unresolved bound_too_loose`<br>`expect unresolved work_limit`<br>`expect unresolved optimizer_inconclusive` | Checker could not certify pass or conflict within its precision or work limits. |
| `Blocked` | `expect blocked <reason> [from <id>]` | Scientific prerequisite failed (see refusal reasons below). |
| `OutOfScope` | `expect out_of_scope out_of_claimed_scope`<br>`expect out_of_scope regime_not_applicable` | Reserved for explicit scope exclusions. Current checks do not emit this disposition. |
| `Unassessed` | `expect unassessed open_obligation`<br>`expect unassessed no_applicable_checker` | Declared `open` or no applicable checker exists. |

A Lean proof check can also report `unresolved timeout`.

`unresolved work_limit` means the check stopped at a fixed work limit before it
could decide. Examples are the evaluation step budget of a claim or comparison,
expressions nested more than 128 levels deep, the cell or panel limit of a box
search or ODE certificate, the search caps of `consistency_graph`
(`max_bb_nodes`, `max_validated_boxes`, `max_sweeps`, `max_box_dimensions`,
`max_shared_box_nodes`), and more than `max_box_dimensions` (10) bounded
systematics in one `bounded_gaussian` or `gaussian_ldlt` comparison or
`validated_gls` fit. The detail names the limit and how to stay within it,
for example by binding repeated subexpressions with `let`. `unresolved
optimizer_inconclusive` is reserved for genuinely inconclusive non-budget
outcomes (for example, a strict open bound whose optimum lies on the boundary).

### Why a check was blocked

| Reason | When Plumb emits it |
| --- | --- |
| `missing_bridge` | No prediction of the theory (own or inherited) targets an observed role and no chain of at most six rules reaches it, or the named prediction does not target the role. |
| `ambiguous_bridge` | Two predictions of the same theory target an observed role, or two rules both reach it. Name one prediction as the model, or remove the duplicate route. |
| `missing_asset` | A checker needs an asset it could not load, such as a missing Lean sidecar in a live run. Check the referenced path. Missing declared data files are caught before the check. |
| `missing_assumption` | Required statistical/calibration premise is absent. |
| `unsupported` | A `where` clause cannot be expressed as a Lean hypothesis; a `certified_root` residual contains an integral whose limits move with the root variable; an `ode_residual` system or surrogate cannot be differentiated; an `ode_enclosure` read has a time without an enclosure, a negative or non-exact error bound, a disallowed parameter argument, or sits under a binder; or an element unit is declared on a fit design/basis matrix, a `correlated` cross covariance, or a CSV or large FITS covariance whose unit differs from the observation's unit squared. |
| `backend_unavailable` | A Lean obligation was reached on a host without a capable Lean/Lake backend (or with `PLUMB_LEAN_DISABLE=1`). |
| `domain_violation` | Expression undefined on domain (e.g. division by zero, `log` of non-positive), empty quantifier box, a definition's `when` guard is proved false, or a rule's `valid when` premise failed / could not be certified. |
| `incompatible_conditioning` | Observable's `conditioned on ... requires ...` assumption is not granted by the theory or by a prediction or rule the comparison evaluates (an inherited prediction stops granting once the child theory replaces something it reads). |
| `unknown_dataset_dependence` | Two combined observables share a data leaf (the same data column or a shared posterior), share a hidden `includes` covariance nuisance, or multiple alternative models share one observation (`joint(...)`). |
| `unspecified_uncertainty` | A measurement or inference supplies a numerical value to a statistical comparison without a declared uncertainty model. The finding names the source. |
| `axis_mismatch` | Row labels, row order, lengths, physical dimensions, or axis manifest digests do not match. |
| `non_positive_definite_covariance` | The covariance is not positive definite or a standard deviation is zero or negative. |
| `unconsumed_bias` | Outcome truncation (`select truncate observed`), outcome-dependent covariate mask, a bounded systematic under a checker without a box term (such as `gaussian_bound` or `published_null_test`), a rule or sibling prediction arm reading a role whose prediction carries a bounded shift, or a post-selected Bell bound below Larsson's threshold. |
| `blocked_by_upstream` | An upstream check referenced via `scope ... after` or `derived from` did not pass. |
| `circular_calibration` | The model side reads a data leaf that is also measured on the observed side. |

A definition's `when` guard is checked on the inputs to the call. A guard proved
false yields `blocked domain_violation`. A guard that Plumb cannot certify over
the input range yields `unresolved bound_too_loose`, or `unresolved work_limit`
when `consistency_graph` runs out of `max_validated_boxes` splitting the box.
The detail names the guarded definition. In an audit, a blocked comparison contributes to `incomplete`, and
an unresolved comparison contributes to `unresolved`.

## Save and inspect a receipt

Run `plumb check target.plumb --out runs/attempt-1` to save `report.md` and
the machine-readable `receipt.json` (`plumb.receipt/v1`). Ordinary checks
record the digests of the files they actually read. Pass `--force` with
`--out` to replace an existing attempt.

- The `envelope` records the attempt ID, optional `predecessor_attempt_id`, time, Plumb version, target, execution state, and evidence digests. Passing `--parent <receipt.json>` on `plumb check` or `plumb audit` verifies the parent receipt's digests, completed execution state, and matching scope before linking `predecessor_attempt_id` (exiting `2` if tampered, missing, incomplete, or from a different scope). When `--parent` is passed with `--json` (even without `--out`), stdout emits the full `Receipt` JSON so the attempt chain stays intact.
- The `body` records coverage counts, findings, expectation checks, `axiom_summary`, `open_goals` when anything is missing, and (for audits) `audit_summary`. Each finding gives its disposition, assumptions, active biases, checker and relevant measures. Active biases list the observation's stages in declared order, then each bounded shift a theory's prediction carries as `<theory>.shared.<bounded>`. The `bridge_id` field identifies the prediction or rule chain when applicable.
- In an audit, `coverage.incomplete` counts individually blocked and unassessed obligations. `coverage.joint_excluded` lists evaluated Gaussian blocks skipped by `global_joint` because they share data with included blocks, or because shared nuisances are already absorbed into the reported covariances and the cross-covariance is unknown. Published endpoint blocks (`by exclusion_contour`) are evaluated individually and recorded in `global_joint.measures["joint.endpoints"]` rather than `coverage.joint_excluded`. The field is omitted when the list is empty. The terminal summary and `report.md` show the count and IDs when any blocks were skipped.

## What a result rests on (`plumb axioms`)

`plumb axioms target.plumb` lists every assumption the module's checks reach,
including those inherited through imports, predictions and rules. It sorts
each assumption into exactly one of five groups:

| Group | Contains | How it changes |
| --- | --- | --- |
| **Discharged** | Premises proved by a passing claim. Shows the claim, its checker, and for Lean the theorem and the axioms it uses. | Grows as you prove more. |
| **Postulates** | Unproved `PhysicalOntology`, the physical claims that define the theory. | Can only be tested against data, never proved away. |
| **Empirical floor** | Unproved `CalibrationAndInstrument` and `StatisticalModel` premises behind the measurements. | Changes only with deeper raw observations or new systematics. |
| **Open premises** | Unproved `RegimeApproximation`, `NumericalApproximation` and `MathematicalPremise` premises. | Shrinks as you replace approximations with proved results. |
| **Tested domain** | The parameter ranges a verdict is quantified over: each `compare ... at <param> in [lo, hi]` box and each theory parameter box a search uses when `at` leaves the parameter unbound (ids `<compare>::box.<param>`), each exact `at <param> = <value>` point of a conflict (`<compare>::fixed.<param>`), and each theory `where` constraint (`<theory>::where.<n>`). | Widen or narrow them by changing the box, point or constraint. They are not proof obligations. |

Add `--theory <name>` or `--scope <name>` to inspect an audit, with the same
defaults as `plumb audit`. Add `--obligation <name>` to keep only what one claim,
comparison or scope check reaches. `--json` prints the five groups as sorted
arrays with their `counts`. A name that was not checked, or a module that does
not compile, exits with code `2`.

Every receipt records the five counts in `body.axiom_summary.counts` and the
ids of the open premises in `body.axiom_summary.open_premise_ids`. `check --json`,
`audit --json` and `plumb serve` carry the same `axiom_summary` at the top level, and `report.md` lists the counts and open premise ids under **Assumptions**. Track the
number of open premises across attempts to see a study's assumptions being
proved; a contradiction over a wider tested domain is a stronger result, not a
larger debt.

## Auditing a candidate theory

```sh
plumb audit candidate.plumb --scope std.cosmology.expansion
```

Plumb selects the theory when the candidate file declares only one. Use
`--theory <name>` to choose among several. A workspace referee scope must
match its lockfile, including its dependencies. Embedded `std.*` scopes are
already pinned.

An audit tests the candidate's predictions over its declared parameter
ranges against a scope's observations and budgets. Use `accept chi2 <= alpha`
to derive a block's χ² cutoff from the scope's significance level and the
number of selected Gaussian rows. A numeric cut sets a fixed budget.
See [Scopes and audit policies](03-language.md#scopes-and-audit-policies).
To use a conditioned observation, the comparison must establish its
required premises. These can come from the trusted theory, an explicitly
allowed candidate premise, a verified library claim, or a prediction or rule
evaluated for those rows. Candidate assumptions use `*.cand.*` and appear in
the receipt.

Declare `audit my_theory against std.cosmology.expansion` in the file to run
the same audit with `plumb check`.

The `observed` array lists the observations each block tested. Match its
`name` to the conflict-core entry and use `lineage` to inspect upstream
observations, source tags, releases and objects. A `null` selection names
the entire release or catalogue.

The receipt's `audit_summary.status` gives the overall verdict:

| Status | Meaning |
| --- | --- |
| `contradicted` | At least one required test establishes a conflict. |
| `incomplete` | One or more required observations or joint checks could not be evaluated. |
| `unaffected` | The scope imposes no discriminating constraint on some of the theory's freedom: the theory exceeds a complexity limit, or has parameters the scope never reads or cannot identify. |
| `unresolved` | The check could not certify a verdict. |
| `systematics_limited` | The verdict depends on the allowed systematic shift. |
| `accommodation` | Added freedom addresses a baseline conflict without affecting other observations in the scope. |
| `consistent` | One shared parameter point clears every applicable observation and budget in the scope. |

The first five statuses take precedence in table order. When several apply,
the rest appear in `secondary_statuses`. Use `next_action` as a starting point.
For example, `provide_bridge` calls for a missing prediction or rule and
`escalate_tier` calls for an observation with usable conditioning.

- `complexity` counts new free parameters, numerical literals and assumptions.
  The reported `price` adds `free_parameters`, `numeric_literals` and
  `dropped_assumptions`. Non-degenerate boxes contribute free parameters.
  When a candidate extends the baseline, only added free parameters count.
  A fixed box contributes its fixed value once. Constant expressions count
  as their simplified value, with structural values $0$, $\pm1$, $\pm2$ and
  $\pm1/2$ excluded when dimensionless, and zero excluded in any unit.
  The $\pi$ inside an angle unit is not a literal, so `37 deg` costs the
  same one literal as `37`.
  Numbers inside standard-library or referee definitions and tables are
  not counted, so folding over a reviewed rule such as
  `std.math.quadrature`'s `gauss_legendre_8` adds no literals.
- `exceeded_limits` lists failed scope limits. `unused_parameters` lists
  newly added free parameters that cancel out or affect none of the planned
  checks. A parameter used by another loaded referee scope can still count
  as measured.
  `unsatisfied_conditioning` lists premises that still block a comparison.
- `accommodation` lists added parameters that affect only observations in
  certified conflict cores for a `baseline` in the linked audit. Plumb checks
  each baseline against the active scopes and reports the `conflict_core`
  and `relabeled_assumptions` for confirmed cases. If an incomplete refit
  leaves a parameter's membership in a conflict core uncertain, the gate
  can report `unresolved`.

### Open goals

An `incomplete` result says that something is missing. The receipt's
`body.open_goals` says what. Each goal names one gap, the block it blocks and
the step that closes it, so a physicist or an agent can act on it without
reading the findings:

| Kind | Meaning | Typical next step |
| --- | --- | --- |
| `missing_prediction` | The theory supplies no prediction for an observed role. The goal names the `role`, its `expected_unit`, the observation's `coordinate_axes` and the `theory`. | `add_prediction`: add `predict <role> = ...` to the theory. |
| `broken_premise` | A conditioned observation requires premises the model does not grant. `missing_premises` lists every one, including premises an extending theory withdrew. | `grant_premises`: grant the premises through a reviewed prediction or rule. `promote_observation`: test against the deeper observations named in `promotion_targets` instead (through their `supersedes` routes), together when a replacement budget runs them together. When the dropped premises are also required at the next tier, `promotion_targets` names the deepest tier the `supersedes` routes reach and the summary lists the promotion chain. When the scope refused that route, or two tiers compete for the next step, the summary says why and each competing observation gets its own path. |
| `missing_data` | The gap is empirical: an `open` phenomenon, combined observations whose shared data is unknown, a comparison whose data artifact is unpinned or absent, or a value without an uncertainty model. | `supply_empirical_input`, with the `reason` (`open_obligation`, `unknown_dataset_dependence`, `missing_asset` or `unspecified_uncertainty`). |
| `unproved_assumption` | One goal per open premise that `plumb axioms` reports: an undischarged `MathematicalPremise`, `RegimeApproximation` or `NumericalApproximation`. | `discharge_assumption` with the checkers that could prove it, for a declared `MathematicalPremise` or `NumericalApproximation` that a claim in your module may discharge; `needs_statement` is `true` when the premise has no `states <proposition>` yet, which it needs first. It closes when a passing claim discharges it. Other goals have no next step: standard library premises are discharged only inside the standard library, an audit candidate cannot discharge referee premises, and a `RegimeApproximation` closes only when you restate it as a proved premise or derive it. |

Missing data is never reported as a missing prediction: the first three kinds
separate gaps in the published data from gaps in the candidate theory.
`unproved_assumption` goals are a to-do list and never change a check's
disposition or the audit status, so a `consistent` audit stays `consistent`.

A goal on a blocked check is attributed to the check that caused it, so a
check blocked only by an upstream check adds no goal of its own. Blocks
refused for other reasons, such as an axis mismatch or a non-positive-definite
covariance, keep their disposition and add no goal. An `incomplete` audit can
therefore have fewer goals than blocked checks.

Each goal has a stable `id` of the form `goal:<block>:<kind>:<target>`, where
the block is the blocked check, or `module` for an `unproved_assumption` goal,
and the target is the role, observation, check or assumption. Goals are sorted by kind, block,
observation and `id`. `report.md` shows them in an **Open Goals** table under
the audit summary, where an `unproved_assumption` goal shows the premise's
kind. `plumb check` and `plumb audit` print the goal counts and the first three
goals that block a verdict or have a next step; run `plumb goals` for the rest.

Run `plumb goals` to get only the work list:

```sh
plumb goals candidate.plumb --scope std.cosmology.expansion
plumb goals candidate.plumb --scope std.cosmology.expansion --json
```

Without `--theory` or `--scope`, `plumb goals` checks the file as `plumb check`
does, including an `audit ... against ...` declaration in it. With `--json` it
prints `{"status": ..., "open_goals": [...]}`, where `status` is the audit
status, or `null` when the file runs no audit. Close goals one at a time and
rerun: a closed `missing_prediction` or `broken_premise` can expose a
certified conflict that was hidden behind the gap.

`scope_notes` records the text and optional name of each `note` grouped by scope. These entries are included in `report.md`. Use `open` when a phenomenon should count as an unassessed obligation.

Plumb evaluates `accept q_dmap <= T` in search mode. A declared `q_dmap` cut has its own finding. Its measures give the threshold, the certified bounds when available, and the result. The cut passes when the upper bound is at or below the threshold. It contradicts the audit when the lower bound is above the threshold.

If the audited scope links other scopes through `share witness with`, the
receipt includes their findings and a combined `shared_witness` finding.
Its measures identify the linked scopes (`joint.scopes`), Gaussian blocks
(`joint.blocks`) and evaluated published contours (`joint.endpoints`).
An observation checked in more than one block enters the joint likelihood
once. Every declared cut still applies. If all observation checks are
published contours that enclose the prediction over the entire admitted
box, the box itself certifies the shared witness. Any unresolved or
uncertified obligation withholds the shared witness.

### Tier routing with `supersedes`

A candidate that drops an observation's conditioning premise is never excused from that observation. If the referee library declares a deeper-tier observation that supersedes it, the scope block faces that observation instead:

<!-- plumb:check -->
```plumb
assumption ontology.lcdm_early : PhysicalOntology
role cosmo.rd : Dimensionless
role cosmo.theta : Dimensionless

inference rd_planck : cosmo.rd = 147 +- 1 {
  conditioned on lcdm_fit requires ontology.lcdm_early
}

measurement cmb_early : cosmo.theta = 1.0411 +- 0.0003 {
  supersedes rd_planck when not ontology.lcdm_early
}

scope early {
  check ruler: rd_planck accept chi2 <= 4
    when cmb_early accept chi2 < 9
}
```

When a candidate that does not grant `ontology.lcdm_early` reaches a block checking `rd_planck`, the block is evaluated against `cmb_early`. The candidate then needs a prediction for `cosmo.theta`, and it can pass or conflict there. The finding records the substitution in its `supersession` measure, for example `rd_planck -> cmb_early when not ontology.lcdm_early`, and the global joint uses the substituted observations. Only observations in the modules the scope's own module imports, directly or transitively, can supersede. A candidate cannot declare observations (`P0342`), so it cannot choose its own deeper tier. When no observation supersedes the summary, the block stays `blocked incompatible_conditioning`, and the audit is `incomplete` / `escalate_tier` with the requirement in `unsatisfied_conditioning`.

In the example, a candidate that retains the premise faces the inclusive cut of 4 on the summary. A routed candidate faces the strict cut of 9 on the deeper observation, both in the block and at the shared witness in `global_joint`. The receipt records the applied `when` clause in `supersession`. These numbers illustrate the syntax. The referee must justify each cut for its observable and covariance.

A `when a, b accept chi2 <= 9` clause names the **complete routed block**, including observations retained from the original block. It replaces the joint cut and keeps any cuts that name retained observations, such as `b.chi2 <= 1`. Write a nonnegative, dimensionless number with `<` or `<=`. If the route takes several steps, provide a complete matching budget at every step when the block declares replacement budgets. A missing, partial, or competing budget leaves the audit `incomplete`.

A scalar-to-scalar route can carry the original joint cut when the scope declares no replacement budgets. Box search, `--witness`, and `--fix` apply this rule to blocks of distinct scalar roles too. A block whose sole acceptance cut is a calibrated `chi2 <= alpha` automatically adjusts its degrees of freedom after routing, including for multi-row vectors and repeated scalar roles. If the block has an explicit numeric cut such as `chi2 <= 6`, or adds another cut such as `b.chi2 <= 1` alongside `chi2 <= alpha`, supply a replacement budget when routing changes the degrees of freedom or the routed observations share a role. In these blocks, supply a budget for routes involving vectors as well. A replacement budget is also required, even for a block whose sole cut is a calibrated `chi2 <= alpha`, when one summary has more than one superseding observation for the same dropped premise, when two routes converge on the same observation, or when different dropped premises point to different replacements for the same summary. A named cut on an observation being replaced requires an explicit replacement budget even for a scalar-to-scalar route. Plumb refuses unrecognized acceptance cuts when applying a replacement budget. A route in a scope that declares a `backend` also needs a complete replacement budget if it involves multiple observations. The predictive surplus check refits the baseline against the same observations and cuts the candidate faced after routing.

The `global_joint` finding tests the covered Gaussian blocks at one shared parameter assignment and retains each block's cuts. Its `joint.blocks` measure identifies the included blocks. Its `joint.endpoints` measure lists evaluated `by exclusion_contour` endpoint blocks (recorded on a `conditional_result` `global_joint` finding in search mode when fewer than two Gaussian blocks are evaluated). The `joint.excluded` measure explains each exclusion listed in `coverage.joint_excluded`. Exclusions contribute `incomplete` to the audit verdict, including as a secondary status when the included blocks establish a conflict. If every pair overlaps, the joint finding reports the dependence. A successful check reports `param.<name>.lo`, `param.<name>.hi`, and `param.<name>.unit` in the parameter's declared unit.

Use `--witness point.json` to propose a point such as `{"H0":"70.02 km/s/Mpc","Omega_m":"0.285"}`. Supply all free parameters used by the tested blocks. Use `--fix fixed.json` (same JSON map format) to hold a subset of parameters strictly at their supplied points (never searching outside them or falling back to the theory box) while profiling the remaining free parameters over their declared boxes and keeping `complexity`/`price` computed from the original theory declaration. Unknown parameters or values outside the declared box are refused with exit code `2`. The receipt records the outcome for each block, including missing predictions, missing conditioning grants and explicitly open phenomena.

## External MCMC & Fitter Parity (`plumb parity`)

Before launching an external MCMC sampler (Cobaya, emcee, NumPyro, Stan) or numerical optimizer, export Plumb's exact per-block $\chi^2$ and Gaussian log-likelihood (`-0.5 * chi2`, excluding the normalization constant) at a few fixed parameter points (including an off-optimum point with nonzero shared nuisance response):

```sh
plumb parity candidate.plumb --theory my_theory --scope std.cosmology.expansion --points points.json --json
```

`points.json` accepts either a single JSON parameter map (`{"H0": "70 km/s/Mpc", "Omega_m": "0.3"}`) or an array of maps. Every point must specify all declared parameters of the theory as quoted quantity strings and stay inside each parameter's declared `[lo, hi]` box (missing or out-of-box parameters are refused with exit code `2`). Unlike `plumb audit --witness`, `plumb parity` evaluates **strictly at each fixed point** without searching parameter boxes, so external scripts can confirm zero unit, sign, axis-order, or shared-nuisance drift before running chains. The joint disposition still checks each block's cut at that point, including any cut applied during promotion.

## Comparing Two Receipts (`plumb compare`)

`plumb compare left/receipt.json right/receipt.json` checks the union of all check IDs across both receipts (exiting `0` with per-check `COMPARABLE` or `REFUSED` lines, or structured JSON with `--json`). A check is `Comparable` when both receipts evaluated it to `Compared` on the exact same dataset (matching `axis_sha256`, `observation_sha256`, `covariance_sha256`, `conditioning`, `metric`, `unit`, and `active_biases`), while allowing candidate predictions (`prediction_sha256`) to differ. A bounded shift on a candidate's prediction is part of `active_biases` and names the candidate's theory, so a check on which a candidate carries such a shift is comparable only with a receipt of the same theory carrying the same shift.

Typical 2-model pattern:
1. Put shared artifacts and observables in `data_module.plumb`.
2. Create `model_a.plumb` and `model_b.plumb`, each doing `import data_module` and declaring `compare main_fit: my_obs ~ ...` with the same check name `main_fit`.
3. Run `plumb check model_a.plumb --out runs/a`, `plumb check model_b.plumb --out runs/b`, and `plumb compare runs/a/receipt.json runs/b/receipt.json`.

## A long-lived checker for agents (`plumb serve`)

An agent iterating on a module can keep one `plumb serve` process open instead
of starting `plumb` for every check. The server reads one JSON request per line
on standard input and writes exactly one JSON response line per request to
standard output, in order. It exits with code `0` when standard input closes.
Relative paths resolve against the server's working directory.

```json
{"id": 1, "method": "check", "params": {"target": "audit.plumb"}}
{"id": 1, "exit_code": 0, "result": {"axiom_summary": {...}, "diagnostics": [], "findings": {"rvm_fits": {...}, ...}, ...}, "modules": {"reused": 1, "checked": 0, "obligations_reused": 2, "baseline_replays_reused": 0}, "artifacts": {"read": 0, "reused": 0, "hashed": 0, "decoded": 0}}
```

The response's `result` is the same JSON value that the matching command prints
with `--json`, written on one line, and `exit_code` is the code that command
would exit with. A
command that fails before producing JSON output, such as `show` with an
unknown name, answers with a `message` instead of a `result`, and
`invalidate` answers with only its `id` and `exit_code`. Plumb re-reads
every file a request touches in full, so an edit is always seen by the next
request, and each verdict is identical to a fresh command-line run. A data
file whose bytes are identical to the last read is not hashed or decoded
again, whatever its modification time.

| `method` | `params` | Matches |
| --- | --- | --- |
| `check` | `target`, optional `std`, `locked`, `no_cache`, `out`, `force`, `parent`, `deny` | `plumb --json check` |
| `audit` | the `check` parameters plus optional `theory`, `scope`, `witness`, `fix`, `class`, `class_sha256`, `camb`, `camb_sha256`, `camb_template_sha256` | `plumb --json audit` |
| `goals` | `target`, optional `theory`, `scope`, `std`, `locked`, `no_cache` | `plumb --json goals` |
| `axioms` | `target`, optional `theory`, `scope`, `obligation`, `std`, `locked`, `no_cache` | `plumb --json axioms` |
| `show` | `target`: a receipt, checker, module or scope | `plumb --json show` |
| `invalidate` | none | Drops the checked module results, baseline replays, covariance certificates and data files held in memory; the private cache is untouched. |

Flags are booleans, `deny` is a list of `--deny` statuses, and `force`
requires `out`. As on the command line, `class_sha256` requires `class`,
`camb_sha256` and `camb_template_sha256` require `camb`, and a backend cannot
be combined with the other backend, `witness` or `fix`. `no_cache` evaluates that request without any cached result
in memory or in the private cache, as `--no-cache` does; the server also
verifies its built-in standard library in full before the first such request.
`params` is a JSON object. An `id` is a whole number from 0 to 2^64 − 1 or a
string and is echoed back unchanged. For `check`, `audit`, `goals` and `axioms`, `modules` counts the
imported modules whose checked results were `reused` or freshly `checked`,
the upstream claims and fits whose results were reused from them
(`obligations_reused`), and the audit-summary baseline replays reused across
audits (`baseline_replays_reused`), and `artifacts` counts the data files
`read`, those whose bytes were `reused` unchanged, those `hashed` because they
were new or changed, and the FITS selections `decoded`; a `no_cache` request or
one that fails has neither `modules` nor `artifacts`. Editing only the claims
and comparisons of the module you check reuses the results of the modules it
imports, and auditing against the same frozen scope reuses its baseline replay.

A request that cannot be served gets a structured error, and the server keeps
running:

```json
{"id": 2, "error": {"code": "invalid_params", "message": "params: unknown field `scopes` ..."}}
```

| `code` | Cause |
| --- | --- |
| `parse_error` | The line is not UTF-8 JSON. The `id` is `null`. |
| `invalid_request` | The request is not a JSON object, or has an unknown `method`, an unknown or duplicate key, or a missing or invalid `id`. The `id` is echoed only when the request is otherwise a well-formed object without duplicate keys. |
| `invalid_params` | `params` is not an object, or a parameter is unknown, missing, of the wrong type or inconsistent. |
| `internal_error` | The checker stopped while answering this request, which is a Plumb bug. The server restarts it with nothing held in memory and answers later requests as a new server would. |

## CLI Reference & Exit Codes

Use `--json` for machine-readable CLI output. On `plumb check --json`, `plumb audit --json`, `plumb goals --json` and `plumb axioms --json`, static errors (syntax, type, audit-policy, lock, or validation errors) emit a structured JSON error report (`status: "error"`, `exit_code: 2` — or `3` for I/O/internal failures — and `diagnostics: [...]`) to stdout and, when `--out <dir>` is passed, atomically write `<dir>/diagnostics.json`.

| Command | Purpose |
| --- | --- |
| `plumb init [dir] [--template basic \| data \| audit \| lean]` | Create a starter project. |
| `plumb check <file.plumb> [--locked] [--out <dir>] [--force]` | Run a module's checks. Use `--locked` to verify pinned inputs and `--force` to replace an existing output attempt. |
| `plumb audit <file.plumb> --scope <name> [--theory <name>] [--locked] [--out <dir>] [--force]` | Test a theory against a frozen scope and emit `audit_summary`. |
| `plumb goals <file.plumb> [--scope <name>] [--theory <name>] [--locked]` | List the open goals of a check or audit, grouped by kind. With `--json`, print `{"status": ..., "open_goals": [...]}`. |
| `plumb parity <file.plumb> --theory <name> --scope <name> --points <file.json> [--locked] [--std <dir>]` | Export exact per-block $\chi^2$ and Gaussian log-likelihood at fixed parameter points for external MCMC/fitter parity checks. |
| `plumb fmt <file.plumb>... [--check]` | Format one or more `.plumb` modules into canonical layout. |
| `plumb lock [path] [--check]` | Generate or verify `plumb.lock` (or `std/lock.json` for `std`), automatically pinning referenced `.lean` proofs and local Lake inputs. |
| `plumb validate [path]` | Verify lockfiles, strict JSON schemas, every module, and every `expect`. |
| `plumb axioms <file.plumb> [--theory <name>] [--scope <name>] [--obligation <name>] [--locked]` | Group the assumptions a module, audit or obligation rests on into discharged, postulates, empirical floor, open premises and tested domain. |
| `plumb trace <receipt.json> [--obligation <name>]` | Print the full transitive assumption, bias, and discharged-premise/Lean-axiom chain for a receipt. |
| `plumb compare <left.json> <right.json>` | Run the comparability gate across two receipts. |
| `plumb show <receipt.json \| checker \| module \| scope>` | Inspect a receipt, checker, standard library module or scope. |
| `plumb list <units \| roles \| modules \| scopes \| checkers> [--filter <q>]` | List entries, optionally filtering by substring. |
| `plumb explain <CODE>` | Explain a diagnostic code (e.g., `plumb explain P0315`). |
| `plumb lean goal <file.plumb> [--claim <name>]` | Print the Plumb-generated Lean 4 theorem target for the selected claim. |
| `plumb lean init <file.plumb> --claim <name> [--force]` | Scaffold a sidecar `.lean` proof file for a `by lean "..."` claim. |
| `plumb cache status` | Show the private cache location, build ID, and cached entry counts. |
| `plumb cache clean [--all]` | Clear cached certificates, scope packs, checked module results, and audit results (add `--all` to also clear cached Lean proof builds). |
| `plumb data fetch [--all \| <module>...]` | Download and verify pinned standard-library data files into the local cache (`--all` fetches every file; naming modules or scopes fetches only their dependencies). |
| `plumb data path` | Print the local content-addressed data cache directory (`--json` includes configured mirrors and cached totals). |
| `plumb data clean` | Clear downloaded standard-library data files from the local cache. |
| `plumb doctor [--lean]` | Show Plumb’s version. Use `--lean` for backend and cache diagnostics. The JSON report includes those diagnostics with either spelling. |
| `plumb doc [topic \| module \| --all \| --search <q> \| --llms]` | Read or search the guide and print standard library modules. `plumb doc units` lists every unit with its std.core scale and authority. |
| `plumb lsp` | Start the editor language server over standard input and output. See the [editor setup](../editors/README.md). |
| `plumb serve` | Answer `check`, `audit`, `goals`, `axioms` and `show` requests as JSON lines over standard input and output, keeping checked modules warm between requests. See [above](#a-long-lived-checker-for-agents-plumb-serve). |

Use `plumb show <scope>` for a scope's observations and budgets.
`plumb doc <name>` prints the module when that name also identifies a module.

### Exit Codes

- **`0`** means the check completed. Scientific conflicts and blocked or
  unresolved findings are valid outcomes. For example, a missing Lean sidecar
  can yield `blocked missing_asset` in a live run.
- **`1`** means a completed `check` or `audit` matched a repeatable
  `--deny <status>` filter in a finding or the audit summary.
- **`2`** means an input or validation error. Examples include a missing
  `.plumb` entry or declared data file, malformed data, failed expectations
  during `validate`, a missing or stale pin under `--locked`, a tampered or
  unpinned local referee, and an existing `--out` attempt without `--force`.
- **`3`** means an internal or I/O execution error.

Dense covariance checks can reuse an authenticated positive-definiteness certificate in your private cache, recording reused certificate keys in `certificate_memo_hits`. Repeated `plumb audit` runs with unchanged inputs, witness/fix files, lockfiles, flags, and Plumb build ID can also reuse an authenticated cached audit result to skip redundant consistency searches while emitting a deterministic receipt and report. Plumb also caches the checked claims and fits of each imported module. Editing comments, layout or the checks of the file you run reuses them, any other change checks them again, and cached results never change a verdict, receipt or report. Use `--no-cache` with `check`, `audit`, `goals`, `axioms`, `parity`, or `validate` to force a fresh uncached evaluation. Set `PLUMB_CACHE_DIR` to choose an owner-only cache directory outside the workspace, and use `plumb cache status` or `plumb cache clean` to inspect or clear it.

Standard-library `.plumb` modules and `std/lock.json` ship inside the `plumb` binary, while raw standard-library data files are fetched on demand from `https://data.plumb-lang.sh/sha256/<hex>` (or any comma-separated `https://` / `file://` base listed in `PLUMB_DATA_MIRROR`) and cached under `<PLUMB_CACHE_DIR>/sha256/<hex>`. Every downloaded or cached file is verified against its exact byte length and SHA-256 pin in the embedded lockfile; a hash or length mismatch is a hard error, and plaintext `http://` mirrors are refused. Pass `--offline` (or set `PLUMB_OFFLINE=1`) to forbid network sockets: cached files and `file://` mirrors still work, and any missing data file fails with its path, hash, and the `plumb data fetch` command to populate it. To build an air-gapped mirror for an offline machine or compute cluster, run `PLUMB_CACHE_DIR=/mnt/usb/plumb-data plumb data fetch --all` and set `PLUMB_DATA_MIRROR=file:///mnt/usb/plumb-data` with `--offline`.

A successful linear fit writes its emitted views under `body.emitted`. Each
view includes named axes with roles and units, certified mean and statistical
covariance intervals, input digests, assumptions, and the minimum chi-square
of the upstream fit. A comparison uses one joint view when it needs multiple
coordinates from the same fit. Two separate projections share the fit's data
identity and would count the same evidence twice.

A factor produced using a pin also carries the upstream data identity and
assumption ledger. Its downstream chi-square measures the agreement of the
new data with the pinned estimates.

The `validity_domain` map gives exact closed bounds and units for restricted
axes. The `gaussianity_defect_bound` gives a dimensionless error enclosure
for the factor's chi-square contribution. Exact GLS factors carry
`{"lo":"0","hi":"0"}` when the view retains the required likelihood
information. A null bound means the view lacks a certificate for pinning or
comparison. When a view drops restricted design coordinates, the receipt
names them under `omitted_validity_coordinates`.
With a positive defect, the factor's mean describes the affine approximation.
