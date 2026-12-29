import Lean.CoreM
import Lean.Replay
/-! Module-aware local declaration replay. Adapted from Lean 4.36
LeanChecker.replayFromImports (Apache-2.0, Kim Morrison and Sebastian
Ullrich): preserve the module-system import level instead of loading
all transitive private data. This checks the target declarations against
the imported environment, not a fresh replay of all external dependencies. -/
open Lean
unsafe def replayModule (module : Name) : IO Unit := do
  let mFile ← findOLean module
  let mut fnames := #[mFile]
  let sFile := OLeanLevel.server.adjustFileName mFile
  if (← sFile.pathExists) then
    fnames := fnames.push sFile
    let pFile := OLeanLevel.private.adjustFileName mFile
    if (← pFile.pathExists) then fnames := fnames.push pFile
  let parts ← readModuleDataParts fnames
  if h : parts.size = 0 then throw <| IO.userError "failed to read module data" else
  let (mod, _) := parts[0]
  let (_, s) ← importModulesCore mod.imports (globalLevel := .exported) |>.run
  let env ← finalizeImport s mod.imports {} 0 false false (isModule := true) (level := .exported)
  let mut newConstants := {}
  for name in parts[parts.size-1].1.constNames, ci in parts[parts.size-1].1.constants do
    newConstants := newConstants.insert name ci
  discard <| env.toKernelEnv.replay newConstants
  IO.println s!"module-aware Lean kernel replay accepted {module} ({newConstants.size} declarations)"
  env.freeRegions
unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  for arg in args do replayModule arg.toName
