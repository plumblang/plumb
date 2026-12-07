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

partial def replayClosure (base proposed : Kernel.Environment) (todo : List Name)
    (added : Std.HashMap Name ConstantInfo) : IO (Std.HashMap Name ConstantInfo) := do
  match todo with
  | [] => return added
  | n :: rest =>
    if (base.find? n).isSome || added.contains n then
      return ← replayClosure base proposed rest added
    let some c := proposed.find? n | throw (IO.userError s!"missing proof dependency: {n}")
    -- Replay rebuilds a mutual inductive declaration from all its types and constructors.
    let family := match c with
      | .inductInfo info => info.all ++ info.ctors
      | .ctorInfo info => [info.induct]
      | .recInfo info => info.all
      | .quotInfo _ => [`Eq]
      | _ => []
    let used := c.getUsedConstantsAsSet.toList
    replayClosure base proposed (family ++ used ++ rest) (added.insert n c)

set_option linter.deprecated false in
def verifyChecked (base : Environment) (added : Std.HashMap Name ConstantInfo) : IO NameSet := do
  let env ← base.replay added
  let some (.thmInfo proof) := env.toKernelEnv.find? `plumb_checked | throw (IO.userError "missing theorem")
  unless Kernel.isDefEqGuarded env {} proof.type (.const `PlumbChallenge.Target []) do
    throw (IO.userError "theorem type differs from the independent target")
  axiomsOf env [`plumb_checked] {} {}

def parseLibraries (args target : List String) : IO (List String × List String) :=
  match args with
  | "--target" :: lib :: rest => parseLibraries rest (lib :: target)
  | ["--target"] => throw (IO.userError "missing target library")
  | "--" :: libs => pure (target.reverse, libs)
  | libs => pure (target.reverse, libs)

set_option linter.deprecated false in
unsafe def main (args : List String) : IO Unit := do
  let trusted :: libs := args | throw (IO.userError "missing target")
  let (targetLibs, libs) ← parseLibraries libs []
  let builtin ← getBuiltinSearchPath (← findSysroot)
  let setPath (extra : List String) := searchPathRef.set (builtin ++ extra.map System.FilePath.mk)
  let base ← if targetLibs.isEmpty then
    setPath [trusted]
    importModules #[{module := `PlumbTarget}] {} (loadExts := false)
  else
    setPath []
    let core ← importModules #[{module := `Std}] {} (loadExts := false)
    setPath (trusted :: targetLibs)
    let target ← importModules #[{module := `PlumbTarget}] {} (loadExts := false)
    let added ← replayClosure core.toKernelEnv target.toKernelEnv [`PlumbChallenge.Target] {}
    core.replay added
  if (base.toKernelEnv.find? `plumb_checked).isSome then
    throw (IO.userError "reserved proof name in the independent target")
  setPath libs
  let proposed ← importModules #[{module := `Solution}] {} (loadExts := false)
  let added ← replayClosure base.toKernelEnv proposed.toKernelEnv [`plumb_checked] {}
  let axioms ← verifyChecked base added
  IO.println (String.intercalate "," (axioms.toList.map toString))
