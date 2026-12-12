# Plumb in Julia

Run the installed `plumb` command from Julia 1.10+ or a notebook. Use a
build whose `plumb audit --help` lists both `--offline` and `--case`. Put
`plumb` on `PATH` or set `ENV["PLUMB_BIN"]` to the executable's path.
In your notebook's Julia environment, add this folder and its JSON.jl
dependency once.

```julia
import Pkg
Pkg.develop(path="/path/to/integrations/julia")
```

Try the included [GW170817 timing example](examples/timing.plumb) from any
directory. Plumb reports `consistent` for the delayed arrival trial and
`contradicted` for simultaneous arrival. Predicting only an emission lag
leaves the audit `incomplete`.

```julia
using Plumb

timing = pkgdir(Plumb, "examples", "timing.plumb")
goals = serve() do session
    for trial in experiments(timing)
        report = audit(session, timing; case=trial.name)
        println(trial.name, " ", report.audit_summary.status)
    end
    request(session, "goals"; target=timing, case="missing_path")
end
println([goal.kind for goal in goals.open_goals])

# Search the theory's full range.
report = audit(timing; theory="timing", scope="std.gravity.gw_propagation")
println(report.audit_summary.status)
```

For your own file, use `check("analysis.plumb")` or
`audit("analysis.plumb"; case="control")`. Pass `out="runs/control"` to
write `receipt.json` and `report.md` and return the full receipt. Use
`validate(".")` to verify a directory pinned with `plumb lock`.

The client always passes `--offline`. Fetch missing data explicitly with
the `plumb data fetch` command in the diagnostic. Paths are relative to
the checker's starting directory. A session re-reads edited files.
Use [serve parameters](../../guide/06-verdicts-and-receipts.md#a-long-lived-checker-for-agents-plumb-serve)
as keywords, including `locked=true` and `deny=["conflict"]`.

Results are the CLI's JSON values. Keep thresholds in `.plumb` and read the
verdict from the report. Conflicts and blocked findings return normally.
Catch `PlumbError` for a matched `deny` (exit 1), input error (2) or
execution failure (3). Inspect `err.exit_code`, `err.result` and
`err.diagnostics`. A rejected server request has `err.code` such as
`"invalid_params"` and no command exit code.
