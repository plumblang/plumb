# 7. Built-In Checkers & Diagnostics

## Built-In Claim Checkers (`claim ... by <method>`)

| Method | Best for | What it certifies |
| --- | --- | --- |
| `exact_rational` | Exact arithmetic identities and finite sums/products over inline tables and typed `Table` artifacts | Exact rational arithmetic (`Q`) with zero rounding error. |
| `exact_enumeration` | Finite discrete checks (e.g., Bell/CHSH local vertices) | Exhaustive exact evaluation over finite sets. |
| `exact_symbolic` | Polynomial, radical-field, and domain-guarded transcendental identities | Symbolic equality/inequality in exact polynomial/radical form, symbolic `deriv`, and domain-checked `exp`/`ln`/`sqrt` reductions. |
| `exact_scaling` | Structural non-identifiability (`forall s in (0, inf), invariant prediction under ...`) | Exact multiplicative scaling invariance (even through integrals like `I_flat`). |
| `exact_witness` | Existential or counterexample witnesses (`witness x = ...`) | Exact evaluation of the supplied witness point. |
| `sos_certificate` | Polynomial lower bounds `forall x in [a, b], forall y in [0, inf), p(x, y) >= m` with `p` at most quadratic in `y` | The exact minimum, located at a rational critical point and certified by exact Sturm-sequence and discriminant checks. It is not a general sum-of-squares search: other shapes, more variables or an irrational minimizer are `unresolved`. |
| `finite_monotone_bound` | Theory correspondence on finite intervals (`T supports cond(...)` / `T conflicts cond(...)`) | Certified finite-domain enclosure and monotone error bounds. |
| `interval_enclosure` | Inequalities involving `sin`/`cos`/`tan`, `sinh`/`cosh`/`tanh`, `atan`/`asin`/`acos`, `log10`/`ln`/`exp`/`sqrt`, `let`, `if`, `deriv`, `certified_root`, `pi`, `pc` | Outward-rounded validated interval arithmetic, including finite sums and products over pinned typed tables in claim goals. |
| `exact_quadrature` | Exact polynomial integrals | Exact integration of polynomial integrands. |
| `certified_quadrature` | Transcendental integrals (e.g., `r_d_comoving`, `I_flat`) | Certified adaptive Gauss-Legendre quadrature with rigorous remainder bounds. |
| `asymptotic_ratio` | Limit ratios with explicit remainder premises | Asymptotic limit ratio verification. |
| `lean` | External machine-checked Lean 4 proofs | Verifies a sidecar proof (`by lean "proofs/file.lean"`) or local Lake theorem (`by lean theorem Mod.thm from lake "formal" module Mod`) against the Plumb-generated target and audits exact transitive axioms. |

### When & How to Use Lean 4 (`by lean`)

Plumb's built-in checkers intentionally cover a compact set of exact rational, polynomial/radical, scaling, polynomial lower-bound, interval, derivative, quadrature, and asymptotic shapes. When a closed comparison `claim` needs a machine-checked proof, for example to discharge a `MathematicalPremise`, **use Lean 4** rather than working around `Unresolved`. Plumb lowers only closed rational comparisons to a Lean target: exact rational arithmetic, unit quantities, integer powers, `def` calls and sums and products over inline tables. Any other claim, including one with free variables, `sqrt` or trigonometric functions, is `blocked domain_violation`. A verified proof gives a `conditional_result` with `machine_checked_certificate` evidence. A rejected proof is `blocked domain_violation` with Lean's error in the detail, a timeout is `unresolved timeout`, and a missing backend is `blocked backend_unavailable`. Lean never reports a `conflict`.

- **Sidecar proofs (`by lean "proofs/file.lean"`):** Run `plumb lean goal model.plumb --claim balance` to inspect the exact Lean theorem target Plumb generates, and `plumb lean init model.plumb --claim balance` to scaffold the sidecar proof file. For closed rational arithmetic and table folds, `by decide +kernel` checks the decision procedure in Lean's kernel. Paths are relative to the workspace root (or `std/` for standard-library proofs). Run `plumb lock` after changing a proof in a locked workspace.
- **Existing Lake projects:** Write `by lean theorem Model.balance from lake "formal" module Model`. Plumb auto-pins the local Lake sources and builds them offline in the sandbox before verifying the theorem against its independently generated target. Because builds run offline without network access, external dependencies such as Mathlib or Physlib must already be locally vendored/staged inside the pinned Lake project rather than fetched during `plumb check`.
- **System Lean, verification modes, caching, and diagnostics:** Plumb automatically discovers system Lean / `~/.elan` (honoring `lean-toolchain` when present). When `lake comparator` and sandboxing are available, Plumb verifies exported proof terms in isolation without loading untrusted `.olean` files; on older toolchains without `lake comparator`, Plumb compiles in the sandbox and replays the kernel environment without loading untrusted extensions (cross-checking `#print axioms`). Verification subprocesses are bounded by a timeout (`PLUMB_LEAN_TIMEOUT_SECS`, default `120` seconds). Verified results are cached in a private (`0700`) user cache outside the workspace and project git repositories so warm checks run in milliseconds. Run `plumb doctor --lean` to inspect backend mode and whether the local cache is active (or why it is disabled). A machine without Lean reports `blocked backend_unavailable` only on reachable Lean checks.
- **Discharging premises:** A `MathematicalPremise` can declare `states <proposition>` followed by `discharged by <claim>`. The supplying claim must establish the same proposition; its own assumptions and exact Lean axioms remain visible in `receipt.json` and `plumb trace`.

## Built-In Compare Checkers (`compare ... by <method>`)

| Method | Best for | What it certifies |
| --- | --- | --- |
| `gaussian_ldlt` | Point comparisons with Gaussian noise and shared Gaussian nuisances | Checks positive definiteness and evaluates $\chi^2$ with shared nuisances. Large and decimal covariance blocks support certified enclosures with bounded offsets. |
| `bounded_gaussian` | Point comparisons with Gaussian noise + deterministic `bounded` systematics | Exact $LDL^T$ combined with box/vertex evaluation over bounded systematics (`compared`, `conflict`, or `systematics_limited`). |
| `consistency_graph` | Multi-observable networks over compact parameter boxes (`at p in [lo, hi]`) | Certified joint feasibility witness with two-sided $\chi^2_{\min}$ enclosure, declared-unit bounds/witnesses, and `q_dmap` partition tension — OR proven `Conflict(CertifiedEnclosure)` with MARCO all-MUS minimal conflict cores (`conflict_cores`). |
| `gaussian_bound` | Scalar Gaussian upper/lower bound tests (e.g., Bell/CHSH without post-selection) | Certified Gaussian bound comparison. |
| `postselected_bound` | Post-selected Bell/CHSH tests (`select truncate latent coincidence(efficiency = eta)`) | Enforces Larsson's post-selected local bound $4/\eta - 2$ before testing. |
| `published_null_test` | Comparing a theory against a published null interval/bound | Certified null-bound test. |
| `exclusion_contour` | Testing a prediction against a published upper limit or a scalar `published_interval` | Membership in the released set, including its endpoints. |

For Gaussian comparisons, covariance blocks with more than 64 rows and decimal CSV covariance matrices produce certified bounds `chi2.lo` and `chi2.hi`. For a joint budget `chi2 <= B`, an upper bound at or below `B` establishes agreement and a lower bound above `B` establishes conflict. A bound that straddles the budget can leave the result `unresolved bound_too_loose`, as can a covariance too close to singularity to certify. Shared Gaussian uncertainties enter once per declared nuisance. Bounded offsets retain their declared ranges.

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
| `P0323` | `InvalidSupersession` | Declare `supersedes_for` on a `measurement` or `inference` that replaces a different `measurement` or `inference`, naming only assumptions from that observation's `conditioned on ... requires` clause. In a scope replacement budget, list each observation once and use one fixed upper cut on the group’s `chi2`. |
| `P0330` | `DependencyCycle` | Break the circular dependency in imports, `def`s, observables, predictions, rules, `extends`, or `scope after`. |
| `P0341` | `CandidateShadowing` | Give a candidate declaration or import alias a name distinct from the referee and standard library. |
| `P0342` | `CandidateForbiddenItem` | Keep observations, rules, acceptance budgets and the audit scope in the referee library. |
| `P0343` | `CandidateAssumptionNamespace` | Declare each new candidate premise under `<family>.cand.<name>`. |
| `P0401` | `RowCountMismatch` | Match the `rows N` pin on `artifact` with the actual number of rows in the JSON file. |
| `P0402` | `ArtifactHashMismatch` | File bytes differ from `plumb.lock`; verify the change and re-run `plumb lock`. |
| `P0403` | `HashHole` | Run `plumb lock` so the artifact's SHA-256 is recorded in `plumb.lock`. |
| `P0404` | `InvalidDataArtifact` | Supply complete bytes in the declared format. For a Git LFS pointer, run `git lfs pull`. |
| `P0405` | `ArtifactShapeMismatch` | Check covariance dimensions, manifest identity and axis order. |
| `P0406` | `ReleaseRowConflict` | Check the release statement, object catalogue, duplicate IDs and metadata for repeated rows. |
| `P0407` | `InvalidFoldTable` | Supply a pinned, nonempty typed `Table` with matching axes, complete numeric columns and values within the fold resource limits. |

`validated_gls` is the method for a linear `fit`. P0316 flags an emission that cannot be expressed as an affine function of the named fitted coordinates with exact rational coefficients.

A linear fit reports a certified interval for the minimum chi-square, its
degrees of freedom and each fitted coordinate. The `qhat` receipt measures
and `q["axis_id"]` in acceptance conditions use the same Gaussian-marginalized
covariance as the minimum chi-square. With bounded shifts they enclose
the fitted coordinate over all allowed shifts. A dependent design returns
`non_identifiable`. If a covariance null direction carries a data contrast,
inspect `nullspace.contrast`. A declared `projected by B` fits the projected
data and design after checking the range basis against the covariance. The
receipt identifies the basis and its rank.

`P0317` identifies split pins from one fit. Declare the needed coordinates in
one upstream view and pin that view once. `P0302` identifies a role mismatch
between a pinned axis and the consuming parameter.

## CLASS thermodynamics at one cosmological point

A frozen scope can admit a T3 point diagnostic with `backend class` or
`backend class_ede` inside its braces. In the candidate entry, bind an output
explicitly inside the selected theory. For example, this CLASS-EDE binding names
the comoving sound horizon at baryon drag:

```text
ruler : Mpc from class_ede.drag_horizon(0.7087, 0.022606, 0.12736, 0.09, 3.54, 2.76, 0.01 Mpc)
```

The first six numbers give little *h*, physical baryon and cold-dark-matter
densities, the peak EDE fraction, log₁₀ of the critical redshift, and the
initial field angle. The final argument declares an absolute code/model
discrepancy at this point. The 0.01 Mpc value illustrates the syntax. A study
must justify its own discrepancy. A coordinate may also name a dimensionless
parameter declared with equal literal bounds in the same theory. All remaining
theory parameters, including inherited ones, need singleton bounds.

| Backend binding | Quantity | Model settings |
| --- | --- | --- |
| `class.drag_horizon(h, wb, wc, n_ur, me, error)` | Comoving drag horizon in Mpc | Flat background, mass ratio *me* before an instantaneous transition at redshift 50, fixed fine-structure constant. `n_ur` counts the ultra-relativistic component separately from the massive state. |
| `class.theta_star(h, wb, wc, n_ur, me, error)` | Dimensionless angle where Thomson optical depth reaches one | Same model. Plumb divides the reported 100θ by 100. |
| `class_ede.drag_horizon(h, wb, wc, f, logz, theta_i, error)` | Comoving drag horizon in Mpc | Axion-like scalar with index 3, `CC_scf = 1` and `N_ur = 2.0328`. |
| `class_ede.theta_s(h, wb, wc, f, logz, theta_i, error)` | Dimensionless angle at maximum visibility | Same EDE model. The visibility maximum and unit optical depth define distinct epochs. |

Both configurations use HyRec, BBN helium, one 0.06 eV massive neutrino
and a 2.7255 K photon temperature. The public CLASS build uses its 2025 BBN
table. The EDE build uses its 2017 table. Use a reviewed build of
[CLASS v3.4.4](https://github.com/lesgourg/class_public/tree/3ad9caf3f9425cc7d6e17298e82c5b7b61f7bee3)
or [CLASS-EDE](https://github.com/mwt5345/class_ede/tree/5a131c91d657dd9a7c6364cc45b038710f8d0d97),
with the release's `external/` tables beside the executable. Supply the
expected SHA-256 of that build.

```sh
plumb lock .
plumb audit point.plumb --theory proposal --scope frozen \
  --class "$CLASS_BINARY" --class-sha256 "$EXPECTED_SHA256" --out point-attempt
```

Use the bound names in ordinary predictions. Each observation keeps its
conditioning. A referee-declared `supersedes_for` can route a dropped premise
from a single-observation block to a unique deeper observation under that block's cut. The referee should
specify a companion block with its own cut when that statistic changes.

The receipt's `backend_point` records the configuration, executable and table
digests, typed outputs, and discrepancy and print-rounding allowances. Each
comparison propagates the entire declared interval through its prediction.
An interval crossing an acceptance boundary can leave the finding unresolved.
These are backend-evaluated point diagnostics. They provide neither a whole-box
audit verdict nor a spectra likelihood. Numerical bounds remain conditional on
the stated discrepancies. The host runtime and dynamically linked system libraries
are part of the external solver trust boundary. The private cache reuses matching solver output;
`--no-cache` executes the solver again.
