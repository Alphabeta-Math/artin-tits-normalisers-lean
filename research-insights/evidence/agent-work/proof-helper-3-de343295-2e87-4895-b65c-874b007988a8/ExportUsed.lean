import Lean.Elab.Command
import Lean.Util.FoldConsts
import CayleyWedge
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let mut roots : Array Name := #[]
  for (n, _) in env.constants.toList do
    if let some i := env.getModuleIdxFor? n then
      if env.header.moduleNames[i]! == `CayleyWedge then
        roots := roots.push n
  let mut ext : NameSet := {}
  for n in roots do
    let some ci := env.find? n | throwError "missing {n}"
    let refs := ci.type.getUsedConstantsAsSet ++
      ((ci.value? (allowOpaque := true)).map Expr.getUsedConstantsAsSet).getD {}
    for a in refs do
      if !(roots.contains a) then ext := ext.insert a
  let mut rows : Array Json := #[]
  for a in ext do
    let m := match env.getModuleIdxFor? a with
      | some i => env.header.moduleNames[i]!.toString
      | none => "<builtin>"
    let mut users : Array String := #[]
    for n in roots do
      let some ci := env.find? n | continue
      let refs := ci.type.getUsedConstantsAsSet ++
        ((ci.value? (allowOpaque := true)).map Expr.getUsedConstantsAsSet).getD {}
      if refs.contains a then users := users.push n.toString
    rows := rows.push (Json.mkObj [("declaration", toJson a.toString), ("module", toJson m),
      ("used_by", toJson users)])
  liftIO <| IO.FS.writeFile "direct-external.json" (toJson rows |>.pretty)
  logInfo m!"{roots.size} local declarations; {rows.size} direct external constants"
