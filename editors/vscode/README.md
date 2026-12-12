# Plumb for Visual Studio Code

Write `.plumb` studies with highlighting, snippets, diagnostics and navigation.
Open **Plumb** in the Activity Bar or run **Plumb: Open Study View**. The
**Study** view follows the last Plumb file you selected. Its title shows
which file the actions use.

Install [Plumb](https://plumb-lang.sh) and open a trusted local folder.
If your study uses a `plumb.lock`, include its folder in the workspace.
The extension uses `plumb` on your PATH. Set `plumb.path` to an absolute
executable path if needed. Use a build with the study commands described
below. No compiler or data downloads run from the view.

## From a draft to a finding

Save this example as `light.plumb` in your study folder.

```plumb
theory light_time {
  param offset in [-1, 1]
  predict gravity.ppn_gamma_minus_one = offset assuming regime.ppn_metric
}

audit null: light_time against std.gravity.cassini { fix offset = 0 }
audit shifted: light_time against std.gravity.cassini { fix offset = 1e-4 }
```

1. Try replacing the `offset` after `=` in the prediction with `?`.
   **Live expression holes** shows the type, unit, enclosing role and matching
   locals that the language server can infer. Use **Go to hole** to select
   the token. Candidates are suggestions. Restore the expression and save.
2. Choose **Select Experiment** to see each case's theory, scope and
   coordinates. Selecting a case leaves the source untouched. **Check Saved
   Study** runs the selected case, or the file's own checks when there are
   no named experiments. It shows the empirical result, scope coverage and
   study admission separately for audits.
3. Open an **Obligation** and follow a prerequisite or a required role.
   A role links back to every obligation requiring it. For large reports,
   use **Find an obligation or role** to search by name or reason.
   Choose **Explain this finding** or the question mark on its row to run `plumb why` and see the
   reason, upstream findings and next check. Select a detail to read the
   full record beside the editor. Use **Back** to retrace a link.
4. To inspect obligations before checking a candidate, choose **Inspect
   Frozen Scope** and enter `std.gravity.cassini`. This asks Plumb for the
   scope declarations alone.

## Plan an edit

**Expand Theories and Quantities** shows effective members, inherited
definitions, units, expressions and current findings across all experiments.
Use **Find in graph** to search names, aliases or IDs. Select a node to
follow **Depends on**, **Used by** and **Structural links**. **Go to
source** opens a declaration when its source exists in the workspace.
Embedded library sources may only be available as graph details.

Choose **Trace Possible Impact** on a node or enter a symbol such as
`light_time.offset`. Plumb reports which checks could be affected and
which it currently evaluated. Check again after making an edit to learn
its actual effect.

## Inspect receipts

Keep the study open and pick files inside its workspace folder.

- **Compare Receipt Changes** takes the earlier and later `receipt.json`
  files in that order. Inspect scientific changes, provenance, packaging
  and comparison refusals. Use `plumb compare` to establish comparability.
- **Replay Receipt Offline** uses the open study as the target and the
  experiment recorded in the receipt. Select **Use recorded inputs** unless
  the original run took external `--witness` or `--fix` files. Supply the
  original files when prompted. Replay needs an attempt saved with
  `--locked`, its lockfile, the same Plumb executable and the original local
  inputs. A mismatch shows both body hashes and the reported changes.

## Local execution and settings

Only the language server reads unsaved edits. Before a study action, save
or revert edited files in the study folder, including imports and data.
The extension never saves edits, inserts suggestions, updates locks or
writes receipts. Changing files or switching studies clears the displayed
results. Use **Cancel Study Action** to stop a request.

The study tools use the local CLI in offline mode with Lean disabled and
no external solver arguments. Missing data or external evidence may leave
checks blocked. Open the **Plumb** output channel for language server errors.
Use **Plumb: Restart Language Server** to reconnect. Set `plumb.trace.server`
to `messages` or `verbose` for the **Plumb Trace** channel. Turn off
`plumb.enable` to disable both the server and study actions.
