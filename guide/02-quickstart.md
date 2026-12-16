# 2. Quickstart & Everyday Workflow

In an empty directory, run `plumb init` and `plumb check main.plumb`.
Other examples are available with `--template data`, `--template audit`,
`--template laboratory` or `--template lean`.

The basic example works offline. A standard observation may need a
one-time data download. For `plumb init --template audit`, run
`plumb data fetch std.gravity.cassini` while online. Then try
`plumb --offline check main.plumb`. For another scope, substitute its
name or use the fetch command in the missing-data diagnostic.

## Find an experiment offline

Try a synthetic timing problem. Start with one change to the model.
You can leave the other files unopened while you search.

```sh
plumb init timing --template laboratory
cd timing
plumb discover candidate.plumb
```

Plumb finds an elapsed-time counter and an independent pulse monitor.
It can already match the pulse to the monitor. To predict elapsed time
it also needs the trigger time `origin`. The matching scope is `bench`.
Lock the local referee and check four proposed completions.

```sh
plumb lock
plumb coverage candidate.plumb --scope bench --locked
plumb coverage models.plumb --scope bench --suggest --size 0.005 --power 0.90 --locked
```

The first audit is incomplete. In the second command, `wrong_origin`
conflicts with elapsed time. Plumb [traces the conflict](06-verdicts-and-receipts.md#find-predictions-to-revisit)
to `pulse` and `origin`. Changing either could affect the result. It also
flags the monitor as a check to repeat if you change `pulse`. The
`moved_pulse` model does exactly that. It gets elapsed time right but
fails the monitor. Both `common` and `delayed` use the other trigger time
and pass both checks.

Plumb proposes measuring `echo - reference`. Either reading alone can fit
both models. Subtracting them cancels a shared clock offset. Inspect the
[reason and assumptions](06-verdicts-and-receipts.md#find-a-control-that-cancels-a-shared-error).

Now inspect `study.plumb`. The test assumes independent Gaussian noise,
a 0.5% false-positive rate and 90% target power. Save the predictions and
score the supplied synthetic readings.

```sh
plumb forecast models.plumb --study study.plumb --locked --out frozen
plumb forecast models.plumb --study study.plumb --locked --verify "$(cat frozen/commitment.sha256)" --outcomes synthetic.csv
```

The difference is one second. The test rejects `common`. The example
ships with the answers, so it only exercises the software. In a real
experiment, record the digest independently before obtaining the outcomes.

## Check your first theory in 60 seconds

Save this as `demo.plumb`. It compares two predicted speeds with a measurement
of 300 km/s and a Gaussian standard deviation of 10 km/s.

<!-- plumb:check -->
```plumb
assumption stat.gaussian_demo: statistical "Independent Gaussian measurement error."

role demo.speed: km/s "Speed of the demo carrier."

measurement obs_speed: demo.speed = 300 +- 10 km/s assuming stat.gaussian_demo

theory constant_speed {
  param v: km/s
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
assumption stat.independent: statistical "Independent Gaussian errors."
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
plumb check analysis.plumb --locked --out runs/archived
plumb replay runs/archived --target analysis.plumb
plumb validate .
```

`lock` records source and data files in `plumb.lock`. `--locked` verifies
those pins for a single `check`, `audit`, or `parity` run. `validate` verifies
the pins and reruns the checks and expectations in the project. Keep the
lockfile with the study and regenerate it after intentional changes. A
subfolder with its own `plumb.lock` is a separate project: the outer `lock`
and `validate` skip it, so slow checks can live there and run on their own.

An ordinary `--out` run saves evidence you can inspect. Strict
[`plumb replay`](06-verdicts-and-receipts.md#reproduce-a-locked-attempt-offline-plumb-replay)
requires the original run to have verified the pins with `--locked`.
Save the matching executable, inputs and lock alongside the receipt.

A scope defined in your workspace and used as an audit referee must already
be locked with its dependencies, even for a live audit or an inline
`audit ... against ...`. Embedded `std.*` scopes are already pinned.

When testing a proposal against someone else's locked study, leave the
study and its lock untouched. Import the observation module by name
(`import observations` for `observations.plumb`) and put just the proposed
theory in a new candidate file. For example, if the supplied scope is
`weighing` and the theory is `proposal`, run
`plumb audit candidate.plumb --scope weighing --theory proposal --out result`.
Omit `--locked` when the supplied lock predates your new candidate.
The audit still checks the referee's pins. An ordinary `check` can use a
local observation that hides an imported name. An audit refuses to let
the proposal supply its own observations or cuts. To archive your new
candidate for strict replay, make a separate copy of the complete study,
verify the original pins and lock the copy with your candidate included.

## Share an independent library

A library is a folder of ordinary modules under `vendor/<namespace>/`. Choose a
lowercase identifier such as `decay`. Use lowercase filenames and keep any CSV,
JSON or FITS data under the same folder, with paths from the project root.
Libraries can import `std` and other vendored libraries. No registry or change
to Plumb is needed.

In a new folder called `author`, save **`vendor/decay/exponential.plumb`**.

```plumb
-- For survival probability exp(-rate * time), the mean lifetime is 1 / rate.
def mean_lifetime(rate: Hz): us when rate > 0 Hz = 1 / rate
```

From `author`, check the files and make a portable archive.

```sh
plumb lock
plumb --offline validate .
plumb library pack decay
```

Share `decay.tar` or the locked folder. The archive includes the requested
namespace, its transitive library dependencies, their referenced data and
`plumb.lock`. It excludes the author's local studies and referees.

In a new folder beside `author`, inspect the archive and install a local copy.

```sh
plumb library list --from ../author/decay.tar
plumb library add decay ../author/decay.tar
plumb library list decay
```

For a folder, use `plumb library add decay ../author` instead. Plumb reuses
identical dependencies and refuses to replace conflicting files or refresh
your referee. The hashes verify contents. Verify the publisher separately.

Save **`test.plumb`** alongside the new `plumb.lock`.

```plumb
import vendor.decay.exponential

claim half_second: mean_lifetime(2 Hz) == 0.5 s
  by exact_rational
```

Run `plumb --offline check test.plumb`. To pin your own study too, run
`plumb lock` and repeat the check with `--locked`.

### Verify an archive from another group

Ask the publisher for the archive digest through a channel you already
trust. For a tar file, `pack`, `list` and `add` print the digest and include
`archive_sha256` in JSON. A digest sent alongside a download by the same
unknown party cannot establish who published it.

With the trusted 64-digit hexadecimal value in `$pin`, use the same value
for inspection and installation. Each command verifies the exact bytes it
will read, even if the file changed between the two commands.

```sh
plumb library list --from decay.tar --sha256 "$pin"
plumb library add decay decay.tar --sha256 "$pin"
```

For example, a group that already signs files with OpenSSH can sign a
one-line file containing the lowercase digest. In the author's folder, run
the following with the group's own signing key.

```sh
shasum -a 256 decay.tar | awk '{print $1}' > decay.sha256
ssh-keygen -Y sign -f "$signing_key" -n plumb-library@plumb-lang.sh decay.sha256
```

Send the tar, digest and `decay.sha256.sig`. On the receiving side, use
an [allowed signers file](https://man.openbsd.org/ssh-keygen#ALLOWED_SIGNERS)
you maintain independently. Replace `decay@example.org` with the expected
publisher's identity in that file. Stop if verification fails.

```sh
pin=$(cat decay.sha256) &&
  printf '%s\n' "$pin" | ssh-keygen -Y verify -f "$allowed_signers" \
    -I decay@example.org -n plumb-library@plumb-lang.sh -s decay.sha256.sig &&
  plumb library list --from decay.tar --sha256 "$pin"
```

After reviewing the listing, install with the verified `$pin` as above.
The signature authenticates the publisher's digest. You still need to
review the physical assumptions and decide which premises your study allows.

### Review a local referee

Installing a library never authorizes a candidate grant or sets a budget.
Libraries cannot contain scopes, audit directives or Lean sidecars. To use
library observations in a referee, review the modules your scope reaches,
including their imports, raw data, units and conditioning. Write the scope and
its allowed premises in a separate local `.plumb` file. After review, run
`plumb lock --review-libraries`. This updates the **whole workspace** lock.
The same review is required to change pinned library contents. If you receive
a complete study, review its local scopes and lock before trusting the results.

The [muon lifetime study](../examples/particle/muon_decay/rates.plumb) uses
a [local referee](../examples/particle/muon_decay/referee.plumb) and two libraries.
It tests illustrative fixed decay rates against [MuLan's combined lifetime,
Eq. (22) and Table V](https://arxiv.org/pdf/1211.0960#page=28). From that
study's folder, run the three audits.

```sh
plumb --offline check rates.plumb --locked
plumb --offline audit rates.plumb --locked --scope muon.decay --theory fast_rate
plumb --offline audit rates.plumb --locked --scope muon.decay --theory unspecified_shape
```

At a budget of 9, 455,170 per second passes and 455,172 conflicts. The last
model matches the mean but leaves the single-exponential premise open, so
Plumb blocks the comparison. This tests the published summary only.

For offline replay, keep `vendor/`, `plumb.lock`, the local files and the
same Plumb build. Library imports never download data. If a standard module
needs additional data, fetch it explicitly with `plumb data fetch <module>` before
going offline or bring a local mirror. Verify the study with
`plumb --offline validate .` on the receiving machine.
