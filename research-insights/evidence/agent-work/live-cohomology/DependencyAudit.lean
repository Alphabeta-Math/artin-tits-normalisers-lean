import IntegrationChecked
import Lean.Util.FoldConsts
open Lean Elab Command
partial def localDependencies (env : Environment) (todo : List Name) (seen : NameSet := {}) : NameSet :=
  match todo with
  | [] => seen
  | n :: ns =>
    if seen.contains n then localDependencies env ns seen
    else
      let seen := seen.insert n
      let modName := match env.getModuleIdxFor? n with
        | some i => env.header.moduleNames[i]!
        | none => .anonymous
      let extra := if modName == `IntegrationChecked then
        match env.find? n with
        | some ci => match ci.value? (allowOpaque := true) with
          | some v => v.getUsedConstants.toList
          | none => []
        | none => []
        else []
      localDependencies env (extra ++ ns) seen
run_cmd do
  let env ← getEnv
  let names := (localDependencies env [`integrationChecked]).toArray
  let entries := names.map fun n =>
    let modName := match env.getModuleIdxFor? n with
      | some i => toString env.header.moduleNames[i]!
      | none => "CURRENT"
    Json.mkObj [("declaration", toJson n.toString), ("module", toJson modName)]
  liftIO <| IO.FS.writeFile "/tmp/lean-agent-UqDWsx/direct-declarations.json" (Json.arr entries).pretty
