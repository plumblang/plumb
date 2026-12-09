# 2. Quickstart & Everyday Workflow

In an empty directory, run `plumb init` and `plumb check main.plumb`.
To start with a different example, pass `--template basic|data|audit|lean`
and choose one of the four names.

## Check your first theory in 60 seconds

Save this as `demo.plumb`. It compares two predicted speeds with a measurement
of 300 km/s and a Gaussian standard deviation of 10 km/s.

<!-- plumb:check -->
```plumb
assumption stat.gaussian_demo: StatisticalModel "Independent Gaussian measurement error."

role demo.speed: km/s "Speed of the demo carrier."

measurement obs_speed: demo.speed = 300 +- 10 km/s assuming stat.gaussian_demo

theory constant_speed {
  v: km/s
  predict demo.speed = v
}

compare check_consistent: obs_speed ~ constant_speed
  at v = 305 km/s
  accept chi2 <= 4
  expect compared
  by gaussian_ldlt

compare check_conflict: obs_speed ~ constant_speed
  at v = 350 km/s
  accept chi2 <= 4
  expect conflict declared_budget_exceeded
  by gaussian_ldlt
```

Run `plumb check` to see both verdicts.

```sh
plumb check demo.plumb
```

Plumb reports `compared` for 305 km/s ($\chi^2 = 0.25$) and
`conflict declared_budget_exceeded` for 350 km/s ($\chi^2 = 25$). Both checks
complete successfully. The declared budget is 4.

## Check your first dataset in 60 seconds

Create these three files in an empty folder. This example treats the two readings
as independent, each with a Gaussian standard deviation of 10 km/s.

**`obs.csv`**

```csv
id,speed
first,300
second,310
```

**`axes.json`**

```json
{
  "schema_version": "plumb.axis_manifest/v1",
  "id": "speed_readings",
  "items": [
    {"id": "first", "role": "demo.speed", "unit": "km/s", "coordinate": "trial=1"},
    {"id": "second", "role": "demo.speed", "unit": "km/s", "coordinate": "trial=2"}
  ]
}
```

**`analysis.plumb`**

```plumb
assumption stat.independent: StatisticalModel "Independent Gaussian errors."
role demo.speed: km/s "Carrier speed."

artifact speed_axes: Axes from "axes.json"
artifact readings: CSV layout table labels "id" from "obs.csv" axes speed_axes

measurement speeds: Vector[speed_axes, km/s] {
  value readings["speed"]
  noise gaussian(sigma = 10 km/s) assuming stat.independent
}

theory constant_speed {
  predict demo.speed = 305 km/s
}

compare agreement: speeds ~ constant_speed
  accept chi2 <= 4
  expect compared
  by gaussian_ldlt
```

Run the comparison from that folder.

```sh
plumb check analysis.plumb
```

Plumb reports `compared` with $\chi^2 = 0.5$. The Axes file lists the rows in
CSV order and gives each a role, unit and trial number. For your own data,
match the row IDs and declare the uncertainty. Use a covariance matrix for
correlated errors. [Data artifact formats](03-language.md#strict-json-schemas-for-data-artifacts)

## Plug in your existing Lean 4 proof in 60 seconds

Plumb can check Lean proofs of closed rational comparisons. It checks that
the proof matches the generated statement, verifies its dependency closure
in the Lean kernel, and checks the axioms used. A proof that relies on
`sorry` or an unapproved axiom is blocked.

**A standalone proof file.** Save this as `balance.plumb`.

```plumb
claim balance: 1 / 2 + 1 / 2 == 1
  by lean "balance.lean"
```

Run `plumb lean goal balance.plumb --claim balance` to see the Lean statement.
Save the proof term from your theorem (the part after `:=`) as
`balance.lean` next to the claim. For this example, use the following tactic
body.

```lean
by decide +kernel
```

```sh
plumb check balance.plumb
```

The same sidecar can be a complete module with a theorem named
`plumb_checked`. Replace the tactic body with the following module and run
the same check.

```lean
import Std

theorem plumb_checked : (1 : Rat) / 2 + (1 : Rat) / 2 = 1 := by decide +kernel
```

**A theorem in a Lake project.** If your local Lake project is in `formal/` and
`formal/Model.lean` defines `Model.balance`, use the theorem name and module
instead of the proof file.

```plumb
claim balance: 1 / 2 + 1 / 2 == 1
  by lean theorem Model.balance from lake "formal" module Model
```

A matching theorem in `Model.lean` could be:

```lean
import Std

theorem Model.balance : (1 : Rat) / 2 + (1 : Rat) / 2 = 1 := by decide +kernel
```

Run `plumb check balance.plumb` again. Plumb builds the module offline and
reuses the project's `.lake` cache, including available Mathlib or Physlib
dependencies, without writing to the original cache.

Plumb tries the project's declared Lean toolchain when available and can
fall back to another installed Lean 4 toolchain. A verified proof gives
`conditional_result`. Add `--out runs/balance` to save the actual
`toolchain`, the `declared_toolchain` and `lake_packages` when available,
and the proof inputs and axioms. Run `plumb doctor --lean` to check setup.
See [Lean proof checks](07-checkers-and-diagnostics.md#check-a-proof-with-lean-4)
for supported statements and results.

## Everyday workflow

Use `check` to run the checks in your file. Use `audit` to test a theory against
the observations and budgets in a library scope.

```sh
plumb check demo.plumb --out runs/attempt-1
plumb trace runs/attempt-1/receipt.json --obligation check_consistent
plumb audit candidate.plumb --scope std.cosmology.expansion
```

`--out` writes `receipt.json` and `report.md` to a new directory. `trace` shows the
assumptions and biases behind a finding. Omit `--obligation` to see the full
trace. If the candidate file declares one theory, `audit` selects it
automatically.

For a model comparison, run each model against the same data with matching
check names and save each receipt. Then run:

```sh
plumb compare runs/model-a/receipt.json runs/model-b/receipt.json
```

Plumb checks that the observations, uncertainties and test conditions match
before comparing results.

| Command | Use |
| --- | --- |
| `plumb fmt demo.plumb` | Format the file in place. |
| `plumb doc quickstart` | Read a guide page offline. |
| `plumb doc --search "covariance"` | Search the guide. |
| `plumb list units --filter pc` | Find units. Also list `roles`, `checkers`, `modules`, or `scopes`. |
| `plumb show std.cosmology.expansion` | Inspect an audit scope. This also accepts a checker, module or receipt. |
| `plumb explain P0312` | Look up a diagnostic you encountered. |

## Pin inputs for archival or CI

For archival or CI, pin the inputs of a shared study from its project folder.

```sh
plumb lock .
plumb check analysis.plumb --locked
plumb validate .
```

`lock` records source and data files in `plumb.lock`. `--locked` verifies
those pins for a single `check`, `audit`, or `parity` run. `validate` verifies
the pins and reruns the checks and expectations in the project. Keep the
lockfile with the study and regenerate it after intentional changes. A
subfolder with its own `plumb.lock` is a separate project: the outer `lock`
and `validate` skip it, so slow checks can live there and run on their own.

A scope defined in your workspace and used as an audit referee must already
be locked with its dependencies, even for a live audit or an inline
`audit ... against ...`. Embedded `std.*` scopes are already pinned.
