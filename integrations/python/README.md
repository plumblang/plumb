# Plumb in Python

Run the installed `plumb` command from Python 3.10+ or a notebook. Use a
build whose `plumb audit --help` lists both `--offline` and `--case`.
Install this folder into your Python environment with
`python -m pip install /path/to/integrations/python`. The client has no
runtime dependencies. Put `plumb` on `PATH` or set `PLUMB_BIN` to the
executable's path.

Try the included [lunar ranging example](src/plumb/lunar.plumb) from any
directory. Plumb reports `consistent` for constant gravity and
`contradicted` for the rapid drift trial. Withholding the ephemeris
assumption leaves the audit `incomplete`.

```python
from importlib.resources import files
import plumb

lunar = files(plumb) / "lunar.plumb"
with plumb.serve() as session:
    for trial in plumb.experiments(lunar):
        report = session.audit(lunar, case=trial["name"])
        print(trial["name"], report["audit_summary"]["status"])
    goals = session.request("goals", target=lunar, case="unconditioned")
    print([goal["kind"] for goal in goals["open_goals"]])

# Search the theory's full range.
report = plumb.audit(lunar, theory="drift", scope="std.gravity.lunar_ranging")
print(report["audit_summary"]["status"])
```

For your own file, use `plumb.check("analysis.plumb")` or
`plumb.audit("analysis.plumb", case="control")`. Pass `out="runs/control"`
to write `receipt.json` and `report.md` and return the full receipt. Use
`plumb.validate(".")` to verify a directory pinned with `plumb lock`.

The client always passes `--offline`. Fetch missing data explicitly with
the `plumb data fetch` command in the diagnostic. Paths are relative to
the checker's starting directory. A session re-reads edited files.
Use [serve parameters](../../guide/06-verdicts-and-receipts.md#a-long-lived-checker-for-agents-plumb-serve)
as keywords, including `locked=True` and `deny=["conflict"]`.

Results are the CLI's JSON values. Keep thresholds in `.plumb` and read the
verdict from the report. Conflicts and blocked findings return normally.
Catch `plumb.PlumbError` for a matched `deny` (exit 1), input error (2) or
execution failure (3). Inspect `err.exit_code`, `err.result` and
`err.diagnostics`. A rejected server request has `err.code` such as
`"invalid_params"` and no command exit code.
