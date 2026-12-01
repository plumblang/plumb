# 7. Built-In Checkers & Diagnostics

## Built-In Claim Checkers (`claim ... by <method>`)

| Method | Best for | What it certifies |
| --- | --- | --- |
| `exact_rational` | Exact arithmetic identities & inline `table` sums/products | Exact rational arithmetic (`Q`) with zero rounding error. |
| `exact_enumeration` | Finite discrete checks (e.g., Bell/CHSH local vertices) | Exhaustive exact evaluation over finite sets. |
| `exact_symbolic` | Polynomial & radical-field identities | Symbolic equality/inequality in exact polynomial/radical form. |
| `exact_scaling` | Structural non-identifiability (`forall s in (0, inf), invariant prediction under ...`) | Exact multiplicative scaling invariance (even through integrals like `I_flat`). |
| `exact_witness` | Existential or counterexample witnesses (`witness x = ...`) | Exact evaluation of the supplied witness point. |
| `sos_certificate` | Global polynomial positivity | Sum-of-squares positivity certificate. |
| `finite_monotone_bound` | Theory correspondence on finite intervals (`T supports cond(...)` / `T conflicts cond(...)`) | Certified finite-domain enclosure and monotone error bounds. |
| `interval_enclosure` | Inequalities involving `log10`, `ln`, `exp`, `sqrt`, `pi`, `pc` | Outward-rounded validated interval arithmetic. |
| `exact_quadrature` | Exact polynomial integrals | Exact integration of polynomial integrands. |
| `certified_quadrature` | Transcendental integrals (e.g., `r_d_comoving`, `I_flat`) | Certified adaptive Gauss-Legendre quadrature with rigorous remainder bounds. |
| `asymptotic_ratio` | Limit ratios with explicit remainder premises | Asymptotic limit ratio verification. |
| `lean` | External machine-checked Lean 4 proofs | Checks a Lean proof term from `:= by lean "proofs/file.lean"` against the elaborated claim. Use `plumb lean init` to create the proof file and `plumb lock` to pin it. |

### Lean proofs

Run `plumb lean goal model.plumb --claim balance` to see the exact proposition and `plumb lean init model.plumb --claim balance` to create a sidecar containing a Lean proof term. For closed rational arithmetic, `by decide +kernel` checks the decision procedure in the kernel. Paths are relative to the workspace root. Run `plumb lock` after changing a proof in a locked workspace.

To use a theorem from a local Lake project, write `:= by lean theorem Model.balance from lake "formal" module Model`. Plumb stages the pinned local sources and checks the theorem against its own target. Use `plumb doctor --lean` to inspect the selected Lean toolchain and verifier. A machine without Lean reports `blocked backend_unavailable` for Lean checks.

A `MathematicalPremise` can declare `states <proposition>` followed by `discharged by <claim>`. The supplying claim must establish the same proposition. Its own assumptions remain on the dependent finding’s ledger. Use `plumb trace` to inspect the supplying claim and Lean axioms.

## Built-In Compare Checkers (`compare ... by <method>`)

| Method | Best for | What it certifies |
| --- | --- | --- |
| `gaussian_ldlt` | Point comparisons with Gaussian noise + shared Gaussian nuisances (no bounded systematics) | Exact rational/interval $LDL^T$ SPD check and $\chi^2$ / pull evaluation; refuses unconsumed bounded systematics or outcome truncation. |
| `bounded_gaussian` | Point comparisons with Gaussian noise + deterministic `bounded` systematics | Exact $LDL^T$ combined with box/vertex evaluation over bounded systematics (`compared`, `conflict`, or `systematics_limited`). |
| `consistency_graph` | Multi-observable networks over compact parameter boxes (`at p in [lo, hi]`) | Certified joint feasibility witness OR proven `Conflict(CertifiedEnclosure)` with deterministic Minimal Conflict Core (MUS). |
| `gaussian_bound` | Scalar Gaussian upper/lower bound tests (e.g., Bell/CHSH without post-selection) | Certified Gaussian bound comparison. |
| `postselected_bound` | Post-selected Bell/CHSH tests (`noise postselected(efficiency = eta)`) | Enforces Larsson's post-selected local bound $4/\eta - 2$ before testing. |
| `published_null_test` | Comparing a theory against a published null interval/bound | Certified null-bound test. |
| `exclusion_contour` | Comparing a theory against a `published_limit(confidence = ...)` contour | Certified exclusion-contour test. |

## Common Diagnostic Codes (`plumb explain <CODE>`)

| Code | Name | Quick fix |
| --- | --- | --- |
| `P0107` | `Juxtaposition` | Insert `*` between a number and an identifier or call (`2 * pi`, not `2 pi`). |
| `P0108` | `MixedChain` | Keep comparison chains monotonic (`0 <= x <= 1`) or join with `and`. |
| `P0109` | `LooseUnit` | Attach exponents directly to the unit (`2 kpc^2`) or parenthesize (`(2 kpc)^2`). |
| `P0120` | `UnresolvedName` | Check spelling/qualification or add the missing `import`. A `...` role, prediction target, or rule input must be a declared `role`. |
| `P0121` | `DuplicateDefinition` | Rename the colliding symbol (watch out for `std.core` constants like `c`, `h`, `G` when `import std.core` is active — or use selective imports!). |
| `P0124` | `UnknownUnit` | Use a symbol from the unit table in `plumb doc language`. For unlisted prefixes, write the scale explicitly, as in `1e-3 s`. |
| `P0207` | `MethodGoalMismatch` | Pick a verification method matching your goal shape (see tables above). |
| `P0301` | `DimensionMismatch` | Fix unit arithmetic so both sides of `==`, `<=`, `+`, `-`, or parameter/return annotations have matching physical dimensions. Also raised when an observable's unit, a prediction or rule arm, a parameter's default box, or a member that replaces an inherited one does not have the dimension it must. |
| `P0302` | `RoleMismatch` | Compare observables with matching roles, or connect a theory via an inline prediction. Also raised when an axis manifest row names a role that is not declared (or a bare name several roles share), an arm is labelled with a role that is not a target, or a target has no arm. |
| `P0312` | `BoundedInCovariance` | Keep `bounded` systematics out of `gaussian(...)`; attach them with `bounded` or `shared` and use `bounded_gaussian` / `consistency_graph`. |
| `P0315` | `NuisanceDoubleCounted` | Do not declare `shared u` on an observable whose covariance already `includes u` (or duplicate `shared u`). |
| `P0321` | `PredictionWithoutLineage` | Add `derived from <inputs>` to every `prediction`. |
| `P0322` | `OntologyInMeasurement` | Move `PhysicalOntology` assumptions off `measurement`; declare the model-conditioned quantity as `inference ... conditioned on ... requires ...`. |
| `P0330` | `DependencyCycle` | Break the circular dependency in imports, `def`s, observables, predictions, rules, `extends`, or `scope after`. |
| `P0341` | `CandidateShadowing` | Give a candidate declaration or import alias a name distinct from the referee and standard library. |
| `P0342` | `CandidateForbiddenItem` | Keep observations, rules, acceptance budgets and the audit scope in the referee library. |
| `P0401` | `RowCountMismatch` | Match the `rows N` pin on `artifact` with the actual number of rows in the JSON file. |
| `P0402` | `ArtifactHashMismatch` | File bytes differ from `plumb.lock`; verify the change and re-run `plumb lock`. |
| `P0403` | `HashHole` | Run `plumb lock` so the artifact's SHA-256 is recorded in `plumb.lock`. |
