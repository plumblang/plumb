# 7. Built-In Checkers & Diagnostics

## When you can omit `by`

<!-- plumb:check -->
```plumb
claim conversion: 1 km == 1000 m
  expect conditional_result

role demo.length: m
measurement reading: demo.length = 5 +- 1 m
theory fixed { predict demo.length = 6 m }
compare agreement: reading ~ fixed
  accept chi2 <= 1
  expect compared
```

`conversion` uses `exact_rational`. Plumb recognises closed comparisons of rational quantities, including unit conversions with rational scales, integer powers, unguarded arithmetic definitions and conjunctions with `and`.

`agreement` uses `gaussian_ldlt`. Compare one measurement with explicit Gaussian errors (σ, covariance or precision) against a theory or named prediction. Fix every theory parameter with `at` and give one upper cut on `chi2` or, for a scalar, `abs(pull)`. The bindings and cut must be closed rational expressions. Measurements and σ can also come from direct table columns. Here χ² is exactly 1, so changing `<=` to `<` gives a conflict.

Plumb never supplies a noise model, assumption or threshold. Other cases need an explicit method (`P0106`), including symbolic or interval proofs, Lean proofs, fits, coordinate-dependent predictions, bounded shifts and parameter searches. The selected checker has the same evidence requirements as an explicit check. A refusal or inconclusive result never triggers a second method. `plumb fmt` preserves the omission. `plumb show`, `plumb trace` and the receipt’s `checker_id` identify the checker.

To give a comparison a name, put it in a top-level definition and select
`by exact_rational` explicitly when you use it as a claim.

<!-- plumb:check -->
```plumb
def same_length(a: m, b: m) = a == b
claim equivalent: same_length(1 km, 1000 m)
  expect conditional_result
  by exact_rational
claim locally_equivalent: let distance = 1 km in same_length(distance, 1000 m)
  expect conditional_result
  by exact_rational
```

A claim can bind a value before its comparison or named predicate with `let`.
A predicate expresses a condition. For a numerical indicator use
`if a == b then 1 else 0`. Write the comparison directly inside
`if` and `when` guards.

## Built-In Claim Checkers (`claim ... by <method>`)

| Method | Best for | What it certifies |
| --- | --- | --- |
| `exact_rational` | Exact arithmetic, table lookups, ordered row access, finite sums and products, and `and` conjunctions | Exact rational arithmetic, including top-level and table-quantified `and` conjunctions. |
| `exact_enumeration` | Finite discrete checks (e.g., Bell/CHSH local vertices) | Exhaustive exact evaluation over finite sets. |
| `exact_symbolic` | Polynomial, radical-field, and domain-guarded transcendental identities | Symbolic equality/inequality in exact polynomial/radical form, symbolic `deriv`, and domain-checked `exp`/`ln`/`sqrt` reductions. |
| `exact_scaling` | Structural non-identifiability (`forall s in (0, inf), invariant prediction under ...`) | Exact multiplicative scaling invariance (even through integrals like `I_flat`). |
| `exact_witness` | Existential or counterexample witnesses (`witness x = ...`) | Exact evaluation of the supplied witness point. |
| `sos_certificate` | Polynomial lower bounds `forall x in [a, b], forall y in [0, inf), p(x, y) >= m` with `p` at most quadratic in `y` | The exact minimum, located at a rational critical point and certified by exact Sturm-sequence and discriminant checks. It is not a general sum-of-squares search: other shapes, more variables or an irrational minimizer are `unresolved`. |
| `finite_monotone_bound` | Theory correspondence on finite intervals (`T supports cond(...)` / `T conflicts cond(...)`) | Certified finite-domain enclosure and monotone error bounds. |
| `interval_enclosure` | Inequalities involving `sin`/`cos`/`tan`, `sinh`/`cosh`/`tanh`, `atan`/`asin`/`acos`, `log10`/`ln`/`exp`/`sqrt`, `let`, `if`, `deriv`, `certified_root`, `pi`, `pc` | Outward-rounded interval bounds, including table folds and reads whose row selection is determined throughout the input enclosure. When the whole `forall` box is undecided, Plumb bisects it into cells; integrals need `certified_quadrature`. Top-level and `forall`-quantified `and` conjunctions (outside `exists`) check each conjunct separately. |
| `exact_quadrature` | Exact polynomial integrals | Exact integration of polynomial integrands. |
| `certified_quadrature` | Transcendental integral bounds at a point or over a finite `forall` parameter box | Adaptive integration panels and parameter cells with outward-rounded enclosures. A cell those enclosures leave undecided is retried with Taylor models in the parameters, so a rule and the integral it approximates keep their shared dependence; a cell where the claim fails throughout is reported as a counterexample. |
| `ode_residual` | A proposed approximate solution (surrogate) of an ODE system, at a point or over a finite `forall` parameter box | The residual bound and a uniform error bound between the surrogate and the unique true solution, from Taylor-model cells and a logarithmic-norm Grönwall bound. |
| `ode_enclosure` | Bounds on the solution of an ODE that a stated premise certifies, read as `<premise>.<state>(t, p, ...)` | An interval enclosure of the claim with each read replaced by the surrogate plus every offset within the premise's error bound. It trusts the cited premise, which `ode_residual` discharges. |
| `asymptotic_ratio` | Limit ratios with explicit remainder premises | Asymptotic limit ratio verification. |
| `lean` | External machine-checked Lean 4 proofs and counterproofs | Verifies a sidecar proof (`by lean "proofs/file.lean"`), local Lake theorem (`by lean theorem Mod.thm from lake "formal" module Mod`), or explicit counterproof (`by lean refute ...`) against the generated target and checks the axioms it depends on. |

In a quantified `interval_enclosure` or `certified_quadrature` claim, Plumb splits the parameter box into cells and each cell must satisfy the comparison. A certified violation on a cell gives a conflict. If the search reaches its limit of 1,024 cells, or 16,384 quadrature panels, before Plumb decides the whole box, the claim returns `unresolved work_limit`. A cell that remains undecided after 40 bisections returns `unresolved bound_too_loose`. Use an explicit error inequality to check the accuracy of a quadrature result over a box.

With `interval_enclosure`, an outer `forall` over a table can give each row its own interval bounds. The row boxes share the cell budget. A conflict names the failing case in enumeration order, starting at one. The [CPL distance example](../examples/cosmology/cpl_gl8_bernstein.plumb) uses this form to tile a Bernstein ellipse and bound the error of the eight-point Gauss–Legendre rule.

The [CPL age example](../examples/cosmology/cpl_gl8_age.plumb) bounds the same rule with quadratic-weighted Chebyshev moments and a cutoff-tail estimate. The [CPL early-distance example](../examples/cosmology/cpl_gl8_early_distance.plumb) checks the branch of the massive-neutrino square root on both integration panels. Both examples check the ellipse contour and use the argument principle to extend the bound through the interior.

### Certify an ODE surrogate

An `ode` proposition states that a closed-form surrogate tracks the solution of an initial value problem:

```plumb
-- Degree-8 Taylor polynomial of exp(-k t).
def decay_hat(t, k) = 1 - k * t + (k * t)^2 / 2 - (k * t)^3 / 6 + (k * t)^4 / 24 - (k * t)^5 / 120 + (k * t)^6 / 720 - (k * t)^7 / 5040 + (k * t)^8 / 40320

claim decay_certificate: forall k in [0.5, 1],
  ode t in [0, 1] { y' = -k * y from 1 approx decay_hat(t, k) } residual <= 0.00003, error <= 0.0001
  by ode_residual
```

Each equation `y' = F from y0 approx s` names a state `y`, its right-hand side `F`, its initial value `y0` at the start of the interval and the surrogate `s`. Separate equations with commas. Write `y' = F from y0 within d0 approx s` when the initial value is only known to within `d0`: the claim then covers every solution that starts within `d0` of `y0`, so `d0` adds to the initial error the certificate starts from. `F` can read the time variable, every state and the enclosing `forall` parameters. A `def ... when` guard that reads a state must hold on the whole tube within `error` of the surrogates, because that is where the certificate evaluates `F`. The surrogate can read the time variable and the parameters. The initial value, its tolerance and both bounds can only read the parameters. `F` has the dimension of the state per unit of the time variable. The residual bound has that dimension too, and the error bound has the dimension of the state.

The `residual <= eps, error <= delta` after `}` applies to every state. A surrogate can state its own bounds instead, `y' = F from y0 approx s residual <= eps, error <= delta`, which states of different dimensions need (`P0301` otherwise). Bounds that apply to no surrogate are `P0105`, and a surrogate without bounds is `P0106`.

A solution with a sharp transition is easier to approximate in pieces. Declare the system once without surrogates, then list contiguous pieces `on [a, b] { y approx s, ... }`, each followed by its own bounds:

```plumb
claim decay_in_two_pieces: forall k in [0.5, 1],
  ode t in [0, 2] { y' = -k * y from 1 }
  on [0, 1] { y approx decay_hat(t, k) } residual <= 0.00003, error <= 0.0001
  on [1, 2] { y approx decay_hat(1, k) * decay_hat(t - 1, k) } residual <= 0.0001, error <= 0.001
  by ode_residual
```

Every piece gives a surrogate for every state. The pieces must tile the interval in order with exactly equal ends. Write surrogates either inline on every equation or in `on` pieces, not both (`P0110`).

The claim holds when, for every parameter point in the box, the system has a unique solution on the interval and every component stays within `error` of its surrogate. Plumb certifies this in three steps:

- It differentiates each surrogate exactly and encloses its residual, the surrogate's derivative minus `F` evaluated on the surrogates, on adaptively split cells of the time-parameter box. Every enclosure must lie within `residual`.
- It bounds the logarithmic norm (the largest row sum of the Jacobian of `F`, counting the diagonal entry with its sign and the others by magnitude, each scaled by the ratio of the error bounds) over the tube within `error` of the surrogates. For a single state, it can also split the tube across the state axis to tighten an inconclusive contraction bound.
- It chains a Grönwall bound across the cells, starting from the surrogates' miss at the initial values. The bound, as a fraction of each state's `error`, must stay strictly below 1. The true solution therefore never leaves the tube, which also proves that it exists and is unique.
- With pieces, each piece starts from the error certified at the end of the previous piece plus the jump between the two surrogates at the knot.

| Result | Meaning |
| --- | --- |
| `conditional_result` | Both bounds hold over the whole box. The receipt records `cells`, `log_norm.hi` and, for each state `y`, `residual.y.hi`, `initial_defect.y.hi` and `error.y.hi`. With pieces it also records `piece.k.cells` and `piece.k.error_fraction.hi` for each piece `k`, counted from 0. |
| `conflict` | The residual at a certified point exceeds `residual`, a surrogate misses an initial value (anywhere within `d0` of `y0`) by more than `error`, or a surrogate jumps at a knot by more than the previous piece's certified error plus `error`. The detail names the state and the point. |
| `blocked domain_violation` | The interval or a parameter range is unbounded or empty, a bound is not a positive exact number, the pieces do not tile the interval, or `F` is undefined or has no bounded Jacobian on the tube (`sqrt(y)` at zero, a pole, `abs` at its kink). Without a Lipschitz bound, the solution need not be unique. |
| `blocked unsupported` | A surrogate or `F` cannot be differentiated (for example, it reads a table row selected by a varying value). |
| `unresolved work_limit` | A fixed work limit ran out: 4,096 cells (across all pieces, enclosing the residual or refining the Grönwall bound), 750,000 lowering steps, 4,096 definition calls, or the symbolic differentiation nesting limit (96 input levels, 128 output levels). Simplify the surrogate, shrink the box, or split into more pieces. |
| `unresolved bound_too_loose` | The Grönwall bound reached `error` on some piece, or `exp(mu h)` could not be enclosed. Tighten the surrogate, split into more pieces, or declare a larger `error`. |

Discharge a `numerical` premise that states the same `ode` proposition. Its consumers then rest on the checked bound instead of an unproved approximation. Lean cannot check `ode` goals.

### Use a certified solution downstream

A claim checked `by ode_enclosure` reads the solution that a stated `ode` premise certifies. Write `<premise>.<state>(t, p, ...)`: the time comes first, then one argument for each `forall` parameter of the premise, in order.

```plumb
claim survival_today: forall k in [0.5, 1],
  0.36 < numeric.decay_surrogate.y(1, k) < 0.61
  by ode_enclosure
```

Plumb replaces each read by the surrogate of the piece that contains `t`, plus an offset anywhere within that piece's `error`, and checks the claim as an interval enclosure over the offsets. Reads of one state with the same arguments share one offset, because they are the same value of the solution. The claim cites the premise, so its verdict rests on the premise and `plumb axioms` lists it as discharged or open.

A conflict requires a point or region of the physical inputs where the claim
fails across the entire certified error range. For example, a value enclosed
in `[0.47, 0.48]` proves `y > 0.46` and contradicts `y > 0.49`. That
enclosure alone leaves `y > 0.475` unresolved. Choosing one possible
numerical error cannot establish a counterexample.

When two reads resolve to the same state, premise, arguments and pieces,
their difference is exactly zero wherever both reads are defined. Plumb
recognizes equivalent exact times such as `q`, `q + 0` and `2 * q / 2`.
Two independent inputs with equal ranges still represent distinct times. A direct
comparison of these reads records `difference` in the receipt. The domain
checks and the premise still apply. A bound on a state value alone gives
no bound on its derivative.

- The time is an exact constant or an expression of exact constants and the claim's `forall` variables, such as `y(0.5 / k, k)`. Plumb encloses it once over those variables' boxes, and the enclosure must lie inside the `ode` interval; an open end of the interval is excluded.
- When the enclosure crosses knots, each time reads the earlier piece whose span contains it, with that piece's own offset, so the receipt lists one `read.k` per piece, marked `on [a, b]`. The pieces must cover the enclosure without gaps. At a knot, the earlier piece's bound applies.
- Each error bound the claim reads must be a nonnegative exact number.
- Each parameter argument is an exact constant or a `forall` variable of the claim. Its range must lie inside the premise's box.
- You can bind a read with `let` and use the resulting value. Keep the read itself outside the body of a `let`, fold, lookup or derivative. A local alias cannot supply a missing derivative bound.

| Result | Meaning |
| --- | --- |
| `conditional_result` | The claim holds for every solution the premise admits. The receipt records each distinct read and its error bound as `read.k`, counted from 0. |
| `conflict` | The claim fails throughout the certified error range at a physical input or within a region of inputs. |
| `unresolved` | The enclosure leaves both outcomes possible, or the search reached its work limit. |
| `blocked domain_violation` | A time's enclosure leaves the `ode` interval or meets a gap between pieces, or a parameter range leaves the premise's box. |
| `blocked unsupported` | A time has no enclosure over the claim's boxes, an error bound is not a nonnegative exact number, a parameter is neither a constant nor a `forall` variable, or a read sits under a binder. |

Only an `ode_enclosure` claim can read a certified state, and such a claim must read at least one (`P0207`). A claim of this kind can discharge another `numerical` premise, for example the error it propagates to an observable, which a `bounded` systematic then assumes.

### External solver certificates

A stiff solver, an emulator or an AI agent can propose a surrogate, but Plumb never runs it. The proposer writes the surrogate's coefficients, its parameter box and its claimed bounds as table data. The `.plumb` module reads them and states the `ode` claim. Then `ode_residual` checks every number again with outward-rounded arithmetic. A wrong or over-optimistic proposal gives a conflict or an unresolved result, never a pass.

- Write the surrogate as a finite sum over coefficient rows, for example `sum(r in coefficients, r["c"] * chebyshev(r["i"], u))` with `u` the time mapped onto `[-1, 1]`. `chebyshev` expands to exact polynomials, so `deriv` is exact.
- Keep the degree modest. The work grows with the size of the expanded surrogate, and the cell budget is fixed. Degree 10 in time and 4 in one parameter certifies in a few seconds.
- Claim a residual with a safety margin over the measured one (twice is typical). Estimate `error` from the same chained bound with a padded logarithmic norm.
- Carry the certified error to observables with an `ode_enclosure` claim, or with `forall` offsets bounded by `error` around the surrogate when an expression must cancel them by hand. Then declare the result as a `bounded` systematic and attach it to the theory's prediction with `shared <bounded> along 1`, not to the observation and not as variance. Declare one systematic per separately certified error: two predictions that share a systematic are assumed to shift together.

[`examples/cosmology/ode_surrogate/`](../examples/cosmology/ode_surrogate/quintessence.plumb) certifies a thawing-quintessence trajectory from a SciPy-fitted Chebyshev surrogate, bounds `w_phi` today and compares the resulting `Omega_phi` with a reading, with the propagated surrogate error carried by the prediction. Its producer script pins its Python, NumPy and SciPy versions and reproduces the committed data exactly. [`bounded_projection.plumb`](../examples/cosmology/ode_surrogate/bounded_projection.plumb) checks the same `Omega_phi` error under `consistency_graph` across two blocks that share `lam`: the error widens what one block allows by its half-width, cancels against a reading that carries it, and blocks a rule that reads the shifted prediction. [`peebles.plumb`](../examples/cosmology/ode_surrogate/peebles.plumb) certifies a two-piece Chebyshev surrogate for Peebles hydrogen recombination across the visibility maximum from a stated Saha-start premise and encloses the acoustic angle with `certified_quadrature`.

### Check a proof with Lean 4

Use `by lean` to check a mathematical claim or refutation in Lean 4:

- **Closed rational comparisons** (exact rational arithmetic, unit quantities,
  integer powers, `def` calls, and row counts, indexed reads, sums and products
  over inline tables) lower to `Rat` and check offline with `Std`.
- **Quantified or symbolic algebraic claims** (`forall`, `exists`, theory
  parameters, `if`/`let`, boolean connectives, and polynomial `deriv`) lower to
  universal ordered-field targets that hold over the reals and check offline
  with `Std`. Empty intervals are refused.
- **Real-valued claims** involving `sqrt`, `exp`, `ln`, `log10`, trigonometric
  or hyperbolic functions, `pi`, `pc`, fractional powers, or Mathlib's `deriv`
  lower to `Real` and require a prebuilt Mathlib library configured in
  `PLUMB_LEAN_OLEAN_CACHE`.

Run `plumb lean goal model.plumb --claim balance` to see the exact statement.
Use `by lean "proofs/balance.lean"` with a tactic body or a complete module
that declares `theorem plumb_checked`.
`plumb lean init model.plumb --claim balance` creates a sidecar with the
proposition in a `-- Target:` comment. To use a theorem in a Lake project,
write `by lean theorem Model.balance from lake "formal" module Model`. Add
`refute` after `by lean` (`by lean refute "proofs/counter.lean"` or
`by lean refute theorem Mod.disproof from lake "formal" module Mod`) to verify
the negation and report `conflict` (`exact_witness`). See the
[worked examples](02-quickstart.md#plug-in-your-existing-lean-4-proof-in-60-seconds)
and [the Etherington distance-duality audit](../examples/cosmology/etherington_duality_lean.plumb).

Plumb tries the project's declared Lean 4 toolchain and falls back to an
available installed toolchain if needed. For a Lake proof, it reuses local
`.lake` builds and packages read-only in the sandbox without rebuilding
Mathlib or Physlib, and builds offline. Compiled `.lake/` files never enter
`plumb.lock`. Use `plumb doctor --lean` to inspect toolchain and cache status.

Lean checks that the proof establishes the generated statement. Plumb
replays the theorem's dependency closure in the Lean kernel and verifies
the axiom report. The permitted axioms are `Classical.choice`, `Quot.sound`
and `propext`. A proof that relies on `sorry` or another axiom is blocked.

Theory `where` clauses, including inherited clauses, become hypotheses of the Lean target. Plumb refuses proofs and refutations of claims over a provably empty `where` domain with `blocked domain_violation`.

| Result | Meaning |
| --- | --- |
| `conditional_result` | The proof passed. The receipt records the actual `toolchain`, proof inputs and axioms, plus `declared_toolchain` and `lake_packages` when available. |
| `conflict` | A `by lean refute` counterproof verified the negation (`exact_witness`) using only permitted axioms. A failed counterproof is `blocked`, never `conflict`. |
| `blocked missing_asset` | The Lean sidecar or project proof sources are unavailable. Check the path. |
| `blocked unsupported` | Plumb cannot express a theory’s `where` clause as a Lean hypothesis. |
| `blocked domain_violation` | The claim is outside the supported fragment (or has an empty interval or a provably empty `where` domain), or Lean rejected the proof, statement or axioms. Read the finding detail. |
| `blocked backend_unavailable` | Plumb could not find a usable Lean backend or required `PLUMB_LEAN_OLEAN_CACHE` library for a `Real` target, or Lean could not start inside the macOS sandbox (for example because `plumb` itself runs inside another sandbox). Run `plumb doctor --lean`. |
| `unresolved timeout` | Verification ran out of time. Set `PLUMB_LEAN_TIMEOUT_SECS` to change the 120-second timeout. |

Declare `assumption math.balance: mathematical states <proposition>`
and write `discharges math.balance` on the claim to use a
verified claim as a premise (a refuted claim cannot discharge a premise). The
proof must establish the same proposition. A `numerical` premise that
states its error bound can be discharged the same way. A claim that discharges
one premise can leave out its proposition, `claim <name> discharges <premise>`,
and proves exactly what the premise states. Use `plumb trace` or
`plumb axioms` to see the proof's assumptions and axioms in downstream checks.

## Built-In Compare Checkers (`compare ... by <method>`)

| Method | Best for | What it certifies |
| --- | --- | --- |
| `gaussian_ldlt` | Point comparisons with Gaussian noise and shared Gaussian nuisances | Checks positive definiteness and evaluates $\chi^2$ with shared nuisances. Large and decimal covariance blocks support certified enclosures with bounded offsets. |
| `bounded_gaussian` | Point comparisons with Gaussian noise + deterministic `bounded` systematics | Exact $LDL^T$ combined with box/vertex evaluation over bounded systematics (`compared`, `conflict`, or `systematics_limited`). |
| `consistency_graph` | Multi-observable networks over compact parameter boxes (`at p in [lo, hi]`) | Bounds on the joint minimum $\chi^2$ and a shared parameter witness when certified. For a proven conflict, see `conflict_cores`. |
| `gaussian_bound` | Scalar Gaussian upper/lower bound tests (e.g., Bell/CHSH without post-selection) | Certified Gaussian bound comparison. |
| `postselected_bound` | Post-selected Bell/CHSH tests (`select truncate latent coincidence(efficiency = eta)`) | Enforces Larsson's post-selected local bound $4/\eta - 2$ before testing. |
| `published_null_test` | Comparing a theory against a published null interval/bound | Certified null-bound test. |
| `exclusion_contour` | Testing a prediction against a published upper limit or a scalar `published_interval` | Membership in the released set, including its endpoints. |

For Gaussian comparisons, covariance blocks with more than 64 rows and decimal CSV covariance matrices produce a certified interval in `measures["chi2"]` with endpoints `lo` and `hi`. For a joint budget `chi2 <= B`, an upper bound at or below `B` establishes agreement and a lower bound above `B` establishes conflict. A bound that straddles the budget can leave the result `unresolved bound_too_loose`, as can a covariance too close to singularity to certify. Shared Gaussian uncertainties enter once per declared nuisance. Bounded offsets retain their declared ranges.

When this search over a parameter box reaches its box limit, Plumb encloses the residuals of the remaining boxes with Taylor models: polynomials in the parameters with a rigorous remainder. They keep cancellations, such as `exp(x) * exp(-x)` or a near-singular combination of rows, that plain interval bounds lose. A Taylor-model bound can exclude every remaining box, which gives a conflict, or propose a parameter point, which must still pass the ordinary check at that point. A `certified_root` inside the model keeps its dependence on the parameters in the same way. The receipt then records `search.escalation = taylor_model`. Budgets, tolerances and search limits stay the same, and a function the models cannot enclose, such as `ln` over a range that contains zero, leaves the result as it was. When the interval search excludes every box but the lower endpoint `measures["chi2"]["lo"]` clears the budget by at most 1, or by a twentieth of the budget when that is larger, Plumb encloses the whole parameter box with the same Taylor models and, while the margin stays that thin, its four lowest-scoring boxes, keeping whichever lower bound is tighter. The conflict stays the same, the lower endpoint can only rise, and the receipt records `search.margin_recovery = taylor_model`.

`noise gaussian(precision = P)` applies the same comparison to a released inverse covariance. Plumb refuses mismatched axes and matrices it proves asymmetric or non-positive-definite. For dense inputs it reports certified bounds on the precision-weighted score. Operations that need an explicit covariance block, such as stacking observations, can return unresolved when the block exceeds the conversion budget.

## Fix a diagnostic

Run `plumb explain <CODE>` for details about a diagnostic you encountered.

| Code | Name | Quick fix |
| --- | --- | --- |
| `P0107` | `Juxtaposition` | Insert `*` between a number and an identifier or call (`2 * pi`, not `2 pi`). |
| `P0108` | `MixedChain` | Keep comparison chains monotonic (`0 <= x <= 1`) or join with `and`. |
| `P0109` | `LooseUnit` | Attach exponents directly to the unit (`2 kpc^2`) or parenthesize (`(2 kpc)^2`). |
| `P0110` | `MalformedGoal` | Put a theory name or application before `supports` or `conflicts`, followed by the tested condition. In an `ode` proposition, place surrogates either inline on every equation or in `on` pieces, not both. |
| `P0112` | `InvalidScaledUnit` | Write a scaled column unit as a positive decimal, a space and a unit, as in `1e-8 erg/cm^2/s`, and only among a `Table`, `CSV`, `FITS` or `Matrix` artifact's element types. |
| `P0120` | `UnresolvedName` | Check spelling/qualification or add the missing `import`. A `...` role, prediction target, or rule input must be a declared `role`. |
| `P0121` | `DuplicateDefinition` | Rename the colliding symbol (watch out for `std.core` constants like `c`, `h`, `G` when `import std.core` is active — or use selective imports!), or keep one claim discharging each premise. |
| `P0123` | `UnknownAssumptionKind` | Declare one of `ontology`, `regime`, `numerical`, `calibration`, `statistical` or `mathematical`. Plumb records tested parameter domains automatically. |
| `P0124` | `UnknownUnit` | Use a symbol from the unit table in `plumb doc language`. For unlisted prefixes, write the scale explicitly, as in `1e-3 s`. |
| `P0125` | `InvalidUnitDeclaration` | Only `std.core` declares units. Outside it, write the scale as a quantity, as in `201.168 m`. |
| `P0207` | `MethodGoalMismatch` | Pick a verification method matching your goal shape (see tables above). Only a `mathematical` or `numerical` premise may declare `states` or be discharged. A discharging claim must prove the premise's exact proposition; standard library premises are discharged only inside the standard library. Certified ODE state reads (`<premise>.<state>(...)`) are allowed only in `ode_enclosure` claims, which must contain at least one. |
| `P0301` | `DimensionMismatch` | Fix unit arithmetic so both sides of `==`, `<=`, `+`, `-`, or parameter/return annotations have matching physical dimensions. Also raised when an observable's unit, a prediction or rule arm, a parameter's default box, or a member that replaces an inherited one does not have the dimension it must. |
| `P0302` | `RoleMismatch` | Compare observables with matching roles, or connect a theory via an inline prediction. Also raised when an axis manifest row names a role that is not declared (or a bare name several roles share), an observable or fit axis manifest omits `role`, an arm is labelled with a role that is not a target, or a target has no arm. |
| `P0303` | `InvalidArgument` | Pass a value the function accepts, such as a whole-number `chebyshev` degree from 0 to 64. |
| `P0304` | `UnfilledHole` | Replace each `?` with an expression. Check the expected units and the physical meaning of any suggested local. |
| `P0312` | `BoundedInCovariance` | Give bounded shifts their own `bounded` or `shared` stage and use `bounded_gaussian` or `consistency_graph`. |
| `P0315` | `NuisanceDoubleCounted` | Do not declare `shared u` on an observable whose covariance already `includes u` (or duplicate `shared u`). |
| `P0321` | `PredictionWithoutLineage` | Add `derived from <inputs>` to every `benchmark`. |
| `P0322` | `OntologyInMeasurement` | Move `ontology` assumptions off `measurement`; declare the model-conditioned quantity as `inference ... conditioned on ... requires ...`. |
| `P0323` | `InvalidSupersession` | Declare `supersedes` on a `measurement` or `inference` that replaces a different `measurement` or `inference`, naming only assumptions from that observation's `conditioned on ... requires` clause. In a scope replacement budget, list each observation once and use one fixed upper cut on the group’s `chi2`. |
| `P0324` | `InvalidComposition` | Mark each replacement with `override` and name an existing member or predicted role. Use `relax` only for a premise granted by the parent or an active parent prediction. |
| `P0325` | `InvalidBackendRange` | Bind a multipole range only from `camb.lensed_tt`, `camb.lensed_ee`, `camb.lensed_te` or `camb.lens_potential_pp`, as `param tt(l in range(lo, hi))`, with integer literal bounds, `lo` below `hi`, multipoles from 2 through 9000, and the binder passed once as the multipole argument. |
| `P0330` | `DependencyCycle` | Break the circular dependency in imports, `def`s, observables, predictions, rules, `extends`, or `scope after`. |
| `P0341` | `CandidateShadowing` | Give a candidate declaration or import alias a name distinct from the referee and standard library. |
| `P0342` | `CandidateForbiddenItem` | Keep observations, rules, acceptance budgets and the audit scope in the referee library. A candidate claim may discharge only candidate premises. |
| `P0343` | `CandidateAssumptionNamespace` | Declare each new candidate premise under `<family>.cand.<name>`. |
| `P0401` | `RowCountMismatch` | Match the `rows N` pin on `artifact` with the actual number of rows in the JSON file. |
| `P0402` | `ArtifactHashMismatch` | File bytes differ from `plumb.lock`; verify the change and re-run `plumb lock`. |
| `P0403` | `HashHole` | A required file is absent from the lockfile. For a locked check or CI replay, verify the file and run `plumb lock .` to record it. |
| `P0404` | `InvalidDataArtifact` | Supply complete bytes in the declared format. For a Git LFS pointer, run `git lfs pull`. |
| `P0405` | `ArtifactShapeMismatch` | Check covariance dimensions, manifest identity and axis order. |
| `P0406` | `ReleaseRowConflict` | Check the release statement, object catalogue, duplicate IDs and metadata for repeated rows. |
| `P0407` | `InvalidFoldTable` | Supply a nonempty typed `Table` with matching axes, complete numeric columns and values within the fold resource limits. |

## Linear fits and emitted factors

`validated_gls` is the method for a linear `fit`. P0316 flags an emission that cannot be expressed as an affine function of the named fitted coordinates with exact rational coefficients.

Every output inherits the observations, pins and offset used in the fit.
A view also inherits the inputs and assumptions of the emissions it selects.
For example, `q["p"] + reading` carries the calibration `reading` into any
comparison or pin that uses this output. If `reading` supplies the centre of
an observation already in the fit, using it again in the offset or an
emission blocks the fit with `circular_calibration`. Use the fitted coordinate
to propagate the measurement and its uncertainty.

An independent calibration has uncertainty too. Using its bare centre as
an offset or emission would omit that uncertainty. Plumb refuses the fit
with `unspecified_uncertainty`. Include the calibration as a fitted input,
or use a [fixed reference](05-composition-and-ladders.md) if the question
explicitly conditions on its centre. That choice remains in the assumptions
of each affected output.

If only one emission omits this uncertainty, the complete fit and all views
that include the emission are withheld. A separately certified view can
still be compared or pinned when it uses only unaffected outputs. An
uncertain offset affects every output.

A linear fit reports a certified interval for the minimum chi-square and its
degrees of freedom. With zero Gaussianity defect, the `qhat` receipt measures
and `q["axis_id"]` in acceptance conditions use the same Gaussian-marginalized
covariance as the minimum chi-square. With bounded shifts they enclose
the fitted coordinate over all allowed shifts. With any nonzero Gaussianity
defect, `surrogate_qhat` measures describe the minimizer of the affine
approximation. Acceptance conditions that read a fitted coordinate then
return `unresolved`. A dependent design returns
`non_identifiable`. If a covariance null direction carries a data contrast,
inspect `nullspace.contrast`. A declared `projected by B` checks the
covariance range and requires the discarded data, design, and systematic
contrasts to vanish. If the covariance was rounded, `projected by B rounding
<= r` gives the absolute error bound per covariance entry in the numerical
coordinates of the observations. It does not give the data any extra
uncertainty. Use `projected by B discard contrasts` to fit the marginal
experiment on the retained coordinates. If needed, place the rounding
allowance after `discard contrasts`. The receipt records the rank, discarded
contrasts, and any covariance rounding allowance.

`P0317` identifies split pins from one fit. Declare the needed coordinates in
one upstream view and pin that view once. `P0302` identifies a role mismatch
between a pinned axis and the consuming parameter.
`P0318` identifies invalid fit bounds, such as reversed validity endpoints or
a negative Gaussianity defect.

## CLASS thermodynamics at one cosmological point

A scope can use a CLASS calculation at one point with `backend class` or
`backend class_ede` inside its braces. In the candidate entry, bind an output
explicitly inside the selected theory. For example, this CLASS-EDE binding names
the comoving sound horizon at baryon drag:

```text
param ruler : Mpc from class_ede.drag_horizon(0.7087, 0.022606, 0.12736, 0.09, 3.54, 2.76, 0.01 Mpc)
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
| `class.drag_horizon(h, wb, wc, n_ur, me, error)` | Comoving drag horizon in Mpc | Flat background, `reio_parametrization = reio_none`, mass ratio *me* before an instantaneous transition at redshift 50, fixed fine-structure constant. `n_ur` counts the ultra-relativistic component separately from the massive state. |
| `class.theta_star(h, wb, wc, n_ur, me, error)` | Dimensionless angle where Thomson optical depth excluding reionization reaches one | Same public CLASS model (`reio_parametrization = reio_none`). Plumb divides the reported 100θ by 100. |
| `class_ede.drag_horizon(h, wb, wc, f, logz, theta_i, error)` | Comoving drag horizon in Mpc | Axion-like scalar with index 3, `CC_scf = 1` and `N_ur = 2.0328`. |
| `class_ede.theta_s(h, wb, wc, f, logz, theta_i, error)` | Dimensionless angle at maximum visibility | Same EDE model. The visibility maximum and unit optical depth define distinct epochs. |

Both configurations use HyRec, BBN helium, one 0.06 eV massive neutrino
and a 2.7255 K photon temperature. The public CLASS configuration uses
`reio_parametrization = reio_none` and the 2025 BBN table, and refuses
non-standard `me` or `n_ur` coordinates whenever the theory claims standard
recombination, standard `N_eff = 3.046` neutrinos, or early-LCDM compression
premises. The EDE configuration uses the 2017 BBN table. Use an
installed CLASS or CLASS-EDE executable that supports the selected
configuration, with its `external/` tables beside it. The adapter follows the
settings and output formats in the reference sources.
[CLASS reference](https://github.com/lesgourg/class_public/tree/3ad9caf3f9425cc7d6e17298e82c5b7b61f7bee3),
[CLASS-EDE reference](https://github.com/mwt5345/class_ede/tree/5a131c91d657dd9a7c6364cc45b038710f8d0d97)

```sh
plumb audit point.plumb --scope frozen --class "$CLASS_BINARY" --out point-attempt
```

`--class` uses the executable and tables on disk and records their digests
in the receipt. Supply `--class-sha256` to verify the executable against a
known digest and the tables against the reference digests. `--locked`
requires that executable pin and verifies workspace inputs. The example's
local `frozen` scope and its dependencies must already be in `plumb.lock`.

Use the bound names in ordinary predictions. Each observation keeps its
conditioning. A referee-declared `supersedes` can route a dropped premise
from a single-observation block to a unique deeper observation under that block's cut. The referee should
specify a companion block with its own cut when that statistic changes.

The receipt's `backend_point` records the reported solver version,
configuration, executable and table digests, typed outputs, and discrepancy
and print-rounding allowances. Each
comparison propagates the entire declared interval through its prediction.
An interval crossing an acceptance boundary can leave the finding unresolved.
These are backend-evaluated point diagnostics. They provide neither a whole-box
audit verdict nor a spectra likelihood. Numerical bounds remain conditional on
the stated discrepancies. The host runtime and dynamically linked system libraries
are part of the external solver trust boundary. The private cache reuses matching solver output;
`--no-cache` executes the solver again.

## CAMB thermodynamics and spectra at one cosmological point

A frozen scope authorizes these point diagnostics with `backend camb`. Place
the bindings inside the selected theory and use the bound names in predictions.

```text
param rd : Mpc from camb.drag_horizon(0.674, 0.0224, 0.12, 3.044, 1.0146666666666666, 0.000644866570625114, 0.245, 2.1e-9, 0.965, 0.054, 0.01 Mpc)
param theta : rad from camb.theta_s(0.674, 0.0224, 0.12, 3.044, 1.0146666666666666, 0.000644866570625114, 0.245, 2.1e-9, 0.965, 0.054, 0.0000001 rad)
param tt : Dimensionless from camb.lensed_tt(0.674, 0.0224, 0.12, 3.044, 1.0146666666666666, 0.000644866570625114, 0.245, 2.1e-9, 0.965, 0.054, 2000, 1e-14)
```

All bindings at a point take the same ten dimensionless coordinates in this order.

| Position | Coordinate | Domain |
| --- | --- | --- |
| 1–3 | Little *h*, physical baryon density *ω*<sub>b</sub>, physical cold-dark-matter density *ω*<sub>c</sub> | Each positive |
| 4–6 | Total *N*<sub>eff</sub>, degeneracy *g*<sub>ν</sub> of the one massive eigenstate, its physical density *ω*<sub>ν</sub> | 0 < *g*<sub>ν</sub> ≤ *N*<sub>eff</sub>, *ω*<sub>ν</sub> > 0 |
| 7 | Helium mass fraction *Y*<sub>He</sub> | 0 ≤ *Y*<sub>He</sub> < 1 |
| 8–10 | Scalar amplitude *A*<sub>s</sub> at 0.05 Mpc⁻¹, scalar tilt *n*<sub>s</sub>, reionization optical depth *τ* | *A*<sub>s</sub> and *n*<sub>s</sub> positive, 0 < *τ* < 1 |

Use decimal literals or local parameters with equal literal bounds. For a fit
made with CAMB's Python interface, read the massive species' degeneracy from
`params.nu_mass_degeneracies[0]` and its density from `params.omnuh2` after
`set_cosmology`. The latter is a physical density. Supplying a mass in eV
would change the model. Recompute both values when varying the radiation
content or neutrino prescription. [CAMB density conversion](https://github.com/cmbant/CAMB/blob/53c1f1c0208f75223cf3da2b163187deb7310f42/camb/model.py#L693-L709)
and [eigenstate allocation](https://github.com/cmbant/CAMB/blob/53c1f1c0208f75223cf3da2b163187deb7310f42/fortran/model.f90#L253-L276).

| Binding | Quantity |
| --- | --- |
| `camb.drag_horizon` | Comoving sound horizon at baryon drag in Mpc |
| `camb.theta_s` | Sound horizon angle at CAMB's recombination redshift *z*<sub>*</sub>, in radians |
| `camb.lensed_tt`, `camb.lensed_ee`, `camb.lensed_te` | Dimensionless lensed *D*<sub>ℓ</sub> = ℓ(ℓ+1)*C*<sub>ℓ</sub>/(2π), with `CMB_outputscale = 1` |
| `camb.lens_potential_pp` | Dimensionless lensing-potential power [*L*(*L*+1)]²*C*<sub>*L*</sub><sup>φφ</sup>/(2π), the `PP` column of CAMB's lens-potential output |

For the spectra, append a literal integer multipole `ell` from 2 through
9000 after the cosmological coordinates. The final argument in every
binding is a positive absolute discrepancy in the output's units. The
example values illustrate syntax. Justify these allowances for your study.

To bind a range of multipoles, name the multipole after the binding and
pass that name as the multipole argument:

```text
param tt(l in range(576, 6326)) : Dimensionless from camb.lensed_tt(
  0.674, 0.0224, 0.12, 3.044, 1.0146666666666666, 0.000644866570625114, 0.245, 2.1e-9, 0.965, 0.054, l, 1e-18)
```

`tt(l)` then reads the spectrum at multipole `l` from 576 through 6325, and
the discrepancy applies to each multipole. Reading a multipole outside the
range fails the binding's domain guard, so the check is `blocked
domain_violation`. The receipt reports each multipole
as `tt[l]`. Only `camb.lensed_tt`, `camb.lensed_ee`, `camb.lensed_te` and
`camb.lens_potential_pp` take a range. Its bounds must be integer literals with `lo` below `hi`, and
the multipoles must lie from 2 through 9000; anything else is `P0325`.

Pass a range binding to a release's band helper to get band averages.
`act_dr6_band_mean(tt, b)` from `std.cosmology.cmb.act_dr6_spectra` averages
`tt(l)` over the ACT DR6 top-hat window of row `b`, and `act_dr6_camb_power`
converts the CAMB *D*<sub>ℓ</sub> to K²:

```text
predict cmb.act_dr6_tt_bandpower(band) =
  act_dr6_tt_response(act_dr6_camb_power(act_dr6_band_mean(tt, band)), A_act)
```

TT, TE and EE share the 45 window definitions: rows 0 to 44 of
`act_dr6_cmbonly_bandpowers` give the TT windows, and rows 45 to 89 (TE)
and 90 to 134 (EE) repeat them. `act_dr6_band_mean(te, band)` and
`act_dr6_band_mean(ee, band)` therefore average `te(l)` and `ee(l)` over
the same windows.

For the Planck 2018 Plik-lite bands of `std.cosmology.cmb.plik_lite`,
`plik_lite_band_sum(tt, b)` sums `tt(l)` over band `b` with the released
per-multipole weights, giving the band's *C*<sub>ℓ</sub>, and
`plik_lite_camb_power` converts it to μK². TE and EE band `b` share TT
band `b`'s multipoles:

```text
param tt(l in range(30, 2509)) : Dimensionless from camb.lensed_tt(
  0.674, 0.0224, 0.12, 3.044, 1.0146666666666666, 0.000644866570625114, 0.245, 2.1e-9, 0.965, 0.054, l, 1e-18)
predict cmb.plik_lite_tt_bandpower(band) =
  plik_lite_response(plik_lite_camb_power(plik_lite_band_sum(tt, band)), A_planck)
```

For the joint ACT, Planck and SPT lensing bandpowers of
`std.cosmology.cmb.aps_lensing`, `aps_lensing_band_sum(pp, b)` sums `pp(L)`
over the released window of band `b`. It reads `pp` only where the window
is nonzero, which across the 38 bands is *L* = 8 through 3073, so bind at
least that range. `cmb_convergence_cl_from_pp` multiplies by π/2 to give
the convergence power *C*<sub>*L*</sub><sup>κκ</sup>:

```text
param pp(L in range(8, 3074)) : Dimensionless from camb.lens_potential_pp(
  0.674, 0.0224, 0.12, 3.044, 1.0146666666666666, 0.000644866570625114, 0.245, 2.1e-9, 0.965, 0.054, L, 1e-15)
predict cmb.aps_convergence_bandpower(band) =
  cmb_convergence_cl_from_pp(aps_lensing_band_sum(pp, band))
```

These lensing bandpowers marginalize the primary CMB spectra in their
covariance. They do not supply the response to TT, TE or EE that a joint
fit with primary CMB bandpowers needs.

CAMB sets *z*<sub>*</sub> where the optical depth **excluding reionization**
reaches one and prints 100 times the corresponding angle. Plumb divides it
by 100. Plumb runs public CLASS with `reio_parametrization = reio_none`
so `class.theta_star` uses the same unit-optical-depth convention for
*z*<sub>*</sub>. CLASS-EDE exposes the angle at peak visibility as
`class_ede.theta_s`. [CAMB recombination source](https://github.com/cmbant/CAMB/blob/53c1f1c0208f75223cf3da2b163187deb7310f42/fortran/results.f90#L2135),
[CLASS thermodynamics source](https://github.com/lesgourg/class_public/blob/3ad9caf3f9425cc7d6e17298e82c5b7b61f7bee3/source/thermodynamics.c#L3955)

The native configuration uses a flat ΛCDM background, Recfast, a 2.7255 K
photon temperature and one massive neutrino. With `share_delta_neff = F`,
CAMB uses the supplied `nu_mass_degeneracies` and `omnuh2` and assigns the
remaining *N*<sub>eff</sub> − *g*<sub>ν</sub> to massless species.
The configuration sets `accurate_reionization = T`. Thermodynamics alone
runs with `do_lensing = F` and `do_nonlinear = 0`. A spectrum runs at the
lensing accuracy of the ACT DR6 likelihood's CAMB theory, carried up to the
adapter's multipole limit of 9000: `do_lensing = T`, HMcode 2020 nonlinear
lensing (`do_nonlinear = 2`, `halofit_version = 9`), `l_max_scalar = 11050`,
`k_eta_max_scalar = 144000`, `l_accuracy_boost = 1.2` and
`do_late_rad_truncation = F`. Unlike the likelihood's theory, it uses
Recfast rather than CosmoRec, keeps CAMB's default
`min_l_logl_sampling = 5000` rather than 6000, and omits the matter-power
settings `kmax = 10` and `k_per_logint = 130`. A spectrum point takes minutes rather than seconds.
The lensing potential uses the same configuration. Plumb reads `PP` from
the [lens-potential file](https://github.com/cmbant/CAMB/blob/53c1f1c0208f75223cf3da2b163187deb7310f42/fortran/results.f90#L2956-L3000).
Its accompanying temperature and polarization spectra are unlensed.
Plumb checks their numeric format but only requires nonnegative power
for `PP` in that file. Lensed TT, EE and TE come from a separate file.
[CAMB Python configuration](https://github.com/cmbant/CAMB/blob/53c1f1c0208f75223cf3da2b163187deb7310f42/camb/model.py#L956),
[ACT DR6 likelihood CAMB settings](https://github.com/ACTCollaboration/DR6-ACT-lite/blob/880eacb40d66722eb1c32d7b5621e91662b4d808/yamls/theories/camb.yaml)

Use an installed native CAMB executable that accepts the requested settings
and reports compatible point outputs. Place
`HighLExtrapTemplate_lenspotentialCls.dat` beside it.
[CAMB reference](https://github.com/cmbant/CAMB/tree/53c1f1c0208f75223cf3da2b163187deb7310f42)

```sh
plumb audit point.plumb --scope frozen --camb "$CAMB_BINARY" --out point-attempt
```

`--camb` uses the executable and template on disk and records their digests.
Supply `--camb-sha256` to verify the executable and the reference template.
Use `--camb-template-sha256` to verify a reviewed replacement template.
`--locked` requires the executable pin and verifies workspace inputs.
The local `frozen` scope and its dependencies must already be in `plumb.lock`.

The receipt records the reported solver version, settings, binary and
template digests, and typed quantities with their print-rounding and
declared discrepancy allowances. Each finding is conditional on those
allowances at this point. In `report.md`, each spectrum range shows its
inclusive endpoints, multipole count and largest print rounding. Read
`receipt.json` for the individual values and error allowances.

The discrepancy is your claim about the solver. Plumb checks only that it
is positive, then widens each printed value *v* with print radius *p* to
[*v* − *p* − *e*, *v* + *p* + *e*]. To qualify a discrepancy *e* for a study, run the same
physical model and fixed parameters through a separately bounded reference
and show that this interval contains the reference at every spectrum and
multipole the check reads. The differences between this configuration and
a likelihood's own theory settings, listed above, can move the spectra
beyond a small allowance. Spreads between runs at different accuracy
settings, or against a finer run, do not bound the error. To bound the
error of a whole band instead, declare a band-level interval that
encloses the signed window sum and calibration. Never add a solver
discrepancy to a Gaussian covariance.
