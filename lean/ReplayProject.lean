import Lean

/-! Replay all project declarations in one kernel environment.
Read only data from the three object-file parts of each project module.
Build the starting kernel environment by importing external modules only.
This file introduces no declaration in the mathematical library. -/

open Lean

set_option maxHeartbeats 0 in
#eval show IO Unit from do
  let mut todo : List Name := [`StanleyM3]
  let mut seen : NameSet := {}
  let mut constants : Std.HashMap Name ConstantInfo := {}
  let mut generated : NameSet := {}
  let mut imports : NameSet := {}
  let mut total := 0
  while let mod :: rest := todo do
    todo := rest
    if seen.contains mod then continue
    seen := seen.insert mod
    let f ← findOLean mod
    let files := #[f, OLeanLevel.server.adjustFileName f, OLeanLevel.private.adjustFileName f]
    let parts ← readModuleDataParts files
    if h : parts.size ≠ 3 then
      throw <| IO.userError s!"Incomplete object file for {mod}"
    else
      for imp in parts[0].1.imports do
        if (`StanleyM3).isPrefixOf imp.module then
          todo := imp.module :: todo
        else
          imports := imports.insert imp.module
      for ci in parts[2].1.constants do
        total := total + 1
        if ci.isUnsafe || ci.isPartial then
          let .defnInfo _ := ci | throw <| IO.userError s!"Unexpected non-definition {ci.name}"
          let generatedName := match ci.name with
            | .str _ "_unsafe_rec" => ci.isPartial
            | _ => ci.isUnsafe && ci.name == `StanleyM3.Polygon.Shape.ctorIdx._impl
          unless generatedName do
            throw <| IO.userError s!"Unexpected runtime declaration {ci.name}"
          generated := generated.insert ci.name
          continue
        if let .axiomInfo _ := ci then
          throw <| IO.userError s!"Local assumption: {ci.name}"
        if let some old := constants[ci.name]? then
          unless old.isTheorem && ci.isTheorem && old.type == ci.type &&
              old.levelParams == ci.levelParams do
            throw <| IO.userError s!"Conflicting declarations: {ci.name}"
        constants := constants.insert ci.name ci
  let modules := seen.toArray.size
  unless constants.contains `StanleyM3.main_theorem do
    throw <| IO.userError "Main theorem missing"
  for n in generated do
    unless constants.contains n.getPrefix do
      throw <| IO.userError s!"Missing logical definition for {n}"
  for (n, ci) in constants do
    for u in ci.getUsedConstantsAsSet do
      if generated.contains u then
        throw <| IO.userError s!"{n} uses runtime implementation {u}"
  IO.println s!"Collected {modules} modules, {total} entries, {constants.size} distinct safe names."
  IO.println s!"No local assumptions. {generated.toArray.size} runtime implementations unused by all logical declarations:"
  for n in generated do IO.println s!"  {n}"
  let external := imports.toArray.map fun n => ({module := n} : Import)
  let base ← importModules external {} 0
  for mod in base.header.moduleNames do
    if (`StanleyM3).isPrefixOf mod then
      throw <| IO.userError s!"Project module in base: {mod}"
  let initial := base.toKernelEnv
  for n in generated do
    if (initial.find? n).isSome then
      throw <| IO.userError s!"Runtime helper present in base: {n}"
  for (n, _) in constants do
    if (initial.find? n).isSome then
      throw <| IO.userError s!"Constant already in base: {n}"
  IO.println s!"External base: {external.size} immediate imports, {base.header.moduleNames.size} modules, no project constants."
  let checked ← initial.replay constants
  for (n, ci) in constants do
    let some info := checked.find? n | throw <| IO.userError s!"Missing after replay: {n}"
    unless info.type == ci.type && info.levelParams == ci.levelParams do
      throw <| IO.userError s!"Type mismatch after replay: {n}"
  IO.println s!"OK {constants.size} names replayed and checked against the input types."

