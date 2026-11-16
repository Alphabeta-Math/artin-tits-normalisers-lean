import Helpers
import Lean
#print axioms positiveRadicalSupportHelpers
open Lean in
run_cmd do
  let env ← getEnv
  let mut todo := #[`positiveRadicalSupportHelpers]
  let mut seen : NameSet := {}
  let mut external : NameSet := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | throwError "missing {n}"
    let some v := ci.value? (allowOpaque := true) | continue
    for d in v.getUsedConstants do
      let modName := match env.getModuleIdxFor? d with
        | some i => env.header.moduleNames[i.toNat]!
        | none => `unknown
      if modName == `Helpers then
        todo := todo.push d
      else
        external := external.insert d
  for n in external.toList.mergeSort Name.quickLt do
    let modName := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `unknown
    logInfo m!"DECL {n} MODULE {modName}"
