import Lean.Elab.Command
import Lean.Util.FoldConsts
import FinalAssembly
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let localModules : Array Name := #[`ExactWedge, `Meridian, `WedgeHigher, `Assembly, `DiskTransfer, `FinalAssembly]
  let isLocal (n : Name) : Bool :=
    match env.getModuleIdxFor? n with
    | some i => localModules.contains env.header.moduleNames[i]!
    | none => false
  let mut todo : List Name := [`final_of_geometry]
  let mut visited : NameSet := {}
  let mut ext : NameSet := {}
  let mut users : NameMap (Array String) := {}
  while let n :: rest := todo do
    todo := rest
    if visited.contains n then continue
    visited := visited.insert n
    let some ci := env.find? n | throwError "missing {n}"
    let refs := ci.type.getUsedConstantsAsSet ++
      ((ci.value? (allowOpaque := true)).map Expr.getUsedConstantsAsSet).getD {}
    for a in refs do
      if isLocal a then
        todo := a :: todo
      else
        ext := ext.insert a
        users := users.insert a ((users.find? a).getD #[] |>.push n.toString)
  let mut rows : Array Json := #[]
  for a in ext do
    let m := match env.getModuleIdxFor? a with
      | some i => env.header.moduleNames[i]!.toString
      | none => "<builtin>"
    rows := rows.push (Json.mkObj [("declaration", toJson a.toString), ("module", toJson m),
      ("used_by", toJson ((users.find? a).getD #[]))])
  liftIO <| IO.FS.writeFile "direct-external.json" (toJson rows |>.pretty)
  logInfo m!"{visited.size} reachable local declarations; {rows.size} direct external constants"
