# Plumb

Plumb checks physics predictions against measurements under explicit assumptions.
It tracks shared calibration, keeps worst-case systematics separate from
statistical uncertainty, and checks whether the same parameters can satisfy
several observations. Each verdict applies to the data, error model and test
you declare.

## Install

On macOS or Linux:

```sh
curl -LsSf https://plumb-lang.sh/install.sh | sh
```

On Windows, in PowerShell:

```powershell
irm https://plumb-lang.sh/install.ps1 | iex
```

Prebuilt binaries and Windows installers are available on [GitHub Releases](https://github.com/plumblang/plumb/releases).
Run `plumb doc quickstart` for the guide that matches your installation. The
[guide in this repository](guide/SUMMARY.md) can include language changes
that have yet to ship.

## Run your first check

In an empty directory, run `plumb init` to create `main.plumb`, then check it.

```sh
plumb check main.plumb
```

## Check a prediction

Save this as `demo.plumb`. The reading has a Gaussian error with a standard
deviation of 10 km/s.

```plumb
role demo.speed: km/s "Carrier speed."

measurement reading: demo.speed {
  value 300 km/s
  noise gaussian(sigma = 10 km/s)
}

theory constant_speed {
  predict demo.speed = 305 km/s
}

compare agreement: reading ~ constant_speed
  accept chi2 <= 4
  by gaussian_ldlt
```

```sh
plumb check demo.plumb
```

Plumb reports `compared` because $\chi^2 = ((300 - 305)/10)^2 = 0.25$ is within
the budget of 4. Change the prediction to `350 km/s` and run the check again to
see `conflict`.

- [Check your first dataset in 60 seconds](guide/02-quickstart.md#check-your-first-dataset-in-60-seconds)
- [Plug in your existing Lean 4 proof in 60 seconds](guide/02-quickstart.md#plug-in-your-existing-lean-4-proof-in-60-seconds)

## Use Plumb in a study

Import measurements and models from the [standard library](guide/08-std-reference.md).
Run [`plumb discover theory.plumb`](guide/06-verdicts-and-receipts.md#find-observations-a-theory-has-yet-to-address) to find related observations, alternative model inputs and shared data. Use [`plumb coverage theory.plumb --scope NAME`](guide/06-verdicts-and-receipts.md#start-from-an-observation) to see how each theory fares against the same evidence. Add [`--suggest`](guide/06-verdicts-and-receipts.md#find-a-discriminating-measurement) to find measurements that could distinguish the surviving theories. Use [`plumb forecast`](guide/06-verdicts-and-receipts.md#check-a-proposed-experiment) to test a proposed experiment, commit predictions and score fresh measurements.
Use `plumb audit` to test a theory against a library scope, and `plumb parity`
to compare fixed-point likelihoods with an external fitter.

Add `--out runs/attempt-1` to save a receipt and report. Use `plumb trace` on the
receipt to see which assumptions and uncertainties contributed to a result. For
archival or CI, `plumb lock` records exact inputs and `plumb validate` verifies
them and reruns the checks.

## Onboard your agent

Give your coding agent the [Plumb skill](skills/plumb/SKILL.md) with your
question, data and acceptance criteria. The skill shows how to run a check
and explain which assumptions and observations determine its outcome.
For a project with an existing locked scope, give the agent the
[study skill](skills/plumb-study/SKILL.md) and ask it to propose only the
theory. If `plumb doc --help` lists `--skill`, print the bundled instructions
with `plumb doc --skill` or `plumb doc --skill study`.

## Documentation

Read the [guide](guide/SUMMARY.md) or visit [plumb-lang.sh](https://plumb-lang.sh).

```sh
plumb doc
plumb doc quickstart
plumb doc --search "covariance"
plumb list scopes
```

Use `plumb lsp` for live editor diagnostics, go-to-definition and
formatting. See the [editor setup](editors/README.md) and the
[command index for AI agents](llms.txt).

## License

[BSD 3-Clause](LICENSE).
