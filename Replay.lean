/-
Based on Lean's checker and Lean.Replay.
Copyright (c) 2023 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison, Sebastian Ullrich
-/
import Lean.CoreM
import Lean.Replay

open Lean

/-! Replay the local modules together, in an environment that imports only
the external dependencies. This checks the interfaces between the modules
as well as the internal declarations. No .olean from the selected family
may have reached the kernel as an external import. -/

unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let localDeps := args.contains "--local"
  let mut ids := ((args.filter (· != "--local")).map String.toName).toArray
  if ids.isEmpty then throw <| IO.userError "no modules requested"
  let mut imports := #[]
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut skipped := 0
  let mut cursor := 0
  while cursor < ids.size do
    let m := ids[cursor]!
    cursor := cursor + 1
    let path ← findOLean m
    let mut files := #[path]
    for l in [OLeanLevel.server, OLeanLevel.private] do
      let f := l.adjustFileName path
      if ← f.pathExists then files := files.push f
    let data ← readModuleDataParts files
    let some (first, _) := data[0]? | throw <| IO.userError s!"missing module data for {m}"
    let some (last, _) := data.back? | throw <| IO.userError s!"missing last module data for {m}"
    for i in first.imports do
      if !ids.contains i.module then
        if localDeps && [`OrdinalPTO,`TBMS,`OmegaY,`OneYTruth,`OneY,`ZeroY,`ZeroYConcrete].any (·.isPrefixOf i.module) then
          ids := ids.push i.module
        else if !imports.contains i then imports := imports.push i
    for ci in last.constants do
      if ci.isUnsafe || ci.isPartial then
        if !localDeps then IO.println s!"outside kernel replay (unsafe or partial): {ci.name}"
        skipped := skipped + 1
      if let .axiomInfo _ := ci then throw <| IO.userError s!"local axiom {ci.name}"
      if ci.getUsedConstantsAsSet.contains `sorryAx then
        throw <| IO.userError s!"placeholder in {ci.name}"
      if let some prev := decls[ci.name]? then
        if prev.type != ci.type || prev.value? != ci.value? then
          throw <| IO.userError s!"inconsistent definitions for {ci.name}"
      decls := decls.insert ci.name ci
  IO.println s!"{ids.size} modules, {decls.size} unique declarations, {skipped} unsafe or partial"
  (← IO.getStdout).flush
  let (_, s) ← importModulesCore imports |>.run
  let env ← finalizeImport s imports {} 0 false false (isModule := true)
  for m in ids do
    if (env.getModuleIdx? m).isSome then
      throw <| IO.userError s!"unexpected dependency on {m}"
  let env' ← env.replay decls
  for (n, ci) in decls do
    if !ci.isUnsafe && !ci.isPartial then
      let some checked := env'.toKernelEnv.find? n
        | throw <| IO.userError s!"declaration omitted: {n}"
      if checked.type != ci.type then throw <| IO.userError s!"type mismatch: {n}"
  IO.println "joint kernel replay complete"


