import Lean.Replay
import Lean.Util.FoldConsts

open Lean

partial def replayDependencies (base proposed : Kernel.Environment) (todo : List Name)
    (added : Std.HashMap Name ConstantInfo) : IO (Std.HashMap Name ConstantInfo) := do
  match todo with
  | [] => return added
  | n :: rest =>
    if base.find? n |>.isSome then return ← replayDependencies base proposed rest added
    if added.contains n then return ← replayDependencies base proposed rest added
    let some c := proposed.find? n | throw (IO.userError s!"missing proof dependency: {n}")
    -- Replay reconstructs whole inductive families and checks their constructors and recursors.
    let family := match c with
      | .inductInfo v => v.all ++ v.ctors
      | .ctorInfo v => [v.induct]
      | .recInfo v => v.all
      | .quotInfo _ => [`Eq]
      | _ => []
    replayDependencies base proposed (c.getUsedConstantsAsSet.toList ++ family ++ rest)
      (added.insert n c)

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
  let added ← replayDependencies base.toKernelEnv proposed.toKernelEnv [`plumb_checked] {}
  let env ← base.replay added
  let some (.thmInfo proof) := env.toKernelEnv.find? `plumb_checked | throw (IO.userError "missing theorem")
  unless Kernel.isDefEqGuarded env {} proof.type (.const `PlumbChallenge.Target []) do
    throw (IO.userError "theorem type differs from the independent target")
  let axioms ← axiomsOf env [`plumb_checked] {} {}
  IO.println (String.intercalate "," (axioms.toList.map toString))
