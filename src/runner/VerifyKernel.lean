import Lean.Replay
import Lean.Util.FoldConsts

open Lean

-- Inspect kernel declarations directly. Imported elaborator extensions can carry
-- their own axiom summaries, so they are never evidence for this check.
partial def axiomsOf (env : Environment) (todo : List Name)
    (seen axioms : NameSet) : IO NameSet := do
  match todo with
  | [] => return axioms
  | n :: rest =>
    if seen.contains n then return ← axiomsOf env rest seen axioms
    let some c := env.toKernelEnv.find? n | throw (IO.userError "missing proof dependency")
    let used := c.getUsedConstantsAsSet.toList
    let axioms := if c.isAxiom then axioms.insert n else axioms
    axiomsOf env (used ++ rest) (seen.insert n) axioms

set_option linter.deprecated false in
unsafe def main (args : List String) : IO Unit := do
  let trusted :: libs := args | throw (IO.userError "missing target")
  let sysroot ← findSysroot
  initSearchPath sysroot [⟨trusted⟩]
  let base ← importModules #[{module := `PlumbTarget}] {}
  initSearchPath sysroot (libs.map System.FilePath.mk)
  let proposed ← importModules #[{module := `Solution}] {} (loadExts := false)
  let added := proposed.constants.map₁.fold (init := {}) fun acc n c =>
    if base.contains n then acc else acc.insert n c
  let env ← base.replay added
  let some (.thmInfo proof) := env.toKernelEnv.find? `plumb_checked | throw (IO.userError "missing theorem")
  unless Kernel.isDefEqGuarded env {} proof.type (.const `PlumbChallenge.Target []) do
    throw (IO.userError "theorem type differs from the independent target")
  let axioms ← axiomsOf env [`plumb_checked] {} {}
  IO.println (String.intercalate "," (axioms.toList.map toString))
