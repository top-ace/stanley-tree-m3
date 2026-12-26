import Lean
import StanleyM3

/-! Independent inventory of the imported library. Use a non-module file to
see private declarations as well. No declaration from this audit is imported
by the mathematical library. Run with `lake env lean AuditEnvironment.lean`. -/

open Lean

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let detail := (← IO.getEnv "STANLEY_AUDIT_DETAILS") == some "1"
  let mut rows : Array String := #[]
  let mut project : NameSet := {}
  let mut modules := 0
  let mut total := 0
  let mut theorems := 0
  let mut privateNames := 0
  let mut observed : NameSet := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if !(`StanleyM3).isPrefixOf mod then continue
    modules := modules+1
    for ci in data.constants do
      project := project.insert ci.name
  unless project.contains `StanleyM3.main_theorem do
    throwError "The main theorem is missing"
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if !(`StanleyM3).isPrefixOf mod then continue
    if detail then rows := rows.push s!"module\t{mod}\t{data.constants.size}"
    for ci in data.constants do
      if let .axiomInfo _ := ci then
        throwError "Local assumption {ci.name}"
      let isProof := match ci with | .thmInfo _ => true | _ => false
      if isProof then theorems := theorems+1
      if isPrivateName ci.name then privateNames := privateNames+1
      total := total+1
      let used ← collectAxioms ci.name
      for ax in used do
        unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError "Unexpected dependency {ax} of {ci.name}"
        observed := observed.insert ax
      if !detail then continue
      let refs := ci.getUsedConstantsAsSet.toArray.filter (fun n => project.contains n)
      let kind := if isProof then "theorem" else "decl"
      let deps := String.intercalate "\t" ((refs.qsort Name.lt).toList.map toString)
      let axs := String.intercalate "," (used.toList.map toString)
      rows := rows.push s!"{kind}\t{ci.name}\t{axs}\t{deps}"
  if detail then IO.println (String.intercalate "\n" rows.toList)
  IO.println s!"OK\t{modules}\t{total}\t{project.toArray.size}\t{theorems}\t{privateNames}\t{observed.toList}"
