import Packed
import Lean
open Lean Meta Elab Command

private def ownModules : Array Name := #[`Planar, `Obligations, `Preparation, `Meridian,
  `TwoShear, `Endpoint, `DiskSpine, `CollapseTools, `SpineGeometry, `SpineExpansion,
  `SpineWedge, `SpineMeridians, `SpineCollapse, `RoundTransport, `Composition, `Integrated, `Packed]
private def own (env : Environment) (n : Name) : Bool :=
  (env.getModuleIdxFor? n).any fun i => ownModules.contains env.header.moduleNames[i.toNat]!
private def replacement (n : Name) : Option Name :=
  if #[`Meridian.Cylinder, `Meridian.Cylinder.mk, `Meridian.Cylinder.H,
    `Meridian.Cylinder.start, `Meridian.Cylinder.finish, `Meridian.Cylinder.seam,
    `Meridian.Anchored, `Meridian.Anchored.mk, `Meridian.Anchored.F,
    `Meridian.Anchored.center, `Meridian.Anchored.avoids, `Meridian.Anchored.finish].contains n
  then some (n.replacePrefix `Meridian `Packed) else none
private def clean (_env : Environment) (e : Expr) : Expr := e.replace fun e =>
  match e with
  | .const n ls => (replacement n).map fun n => .const n ls
  | .proj n i s =>
    if n == `Meridian.Cylinder || n == `Meridian.Anchored then
      let p := Expr.proj `Subtype 1 s
      some <| match i with
        | 0 => Expr.proj `Subtype 0 s
        | 1 => Expr.proj `And 0 p
        | 2 => Expr.proj `And 0 (Expr.proj `And 1 p)
        | _ => Expr.proj `And 1 (Expr.proj `And 1 p)
    else none
  | _ => none

private structure Binding where
  id : FVarId
  type : Expr
  value : Expr
  original : Name
private structure ExState where
  bindings : Array Binding := #[]
  cache : Std.HashMap Expr Expr := {}
  constants : Std.HashMap Expr Expr := {}
private abbrev ExM := StateT ExState MetaM
private partial def convert (env : Environment) (e : Expr) : ExM Expr := do
  if let some e' := (← get).cache[e]? then return e'
  let result ← match e with
  | .const n ls => do
    if own env n then
      if let some x := (← get).constants[e]? then pure x else do
        let ci ← getConstInfo n
        liftM <| IO.FS.writeFile "../progress.txt" n.toString
        unless ci.hasValue true do throwError "Uneliminated internal inductive/constructor: {n}"
        let t := clean env (ci.instantiateTypeLevelParams ls)
        let v := clean env (ci.instantiateValueLevelParams! ls true)
        let t' ← convert env t
        let v' ← convert env v
        let id := FVarId.mk (Name.mkSimple s!"h{(← get).bindings.size}_{n.getString!}")
        let x := mkFVar id
        modify fun s => { s with bindings := s.bindings.push ⟨id,t',v',n⟩, constants := s.constants.insert e x }
        pure x
    else pure e
  | .app f a => return .app (← convert env f) (← convert env a)
  | .lam n t b bi => return .lam n (← convert env t) (← convert env b) bi
  | .forallE n t b bi => return .forallE n (← convert env t) (← convert env b) bi
  | .letE n t v b nd => return .letE n (← convert env t) (← convert env v) (← convert env b) nd
  | .mdata _ b => convert env b
  | .proj n i s => return .proj n i (← convert env s)
  | _ => pure e
  modify fun s => { s with cache := s.cache.insert e result }
  return result

private structure DagState where
  nodes : Array Json := #[]
  cache : Std.HashMap Expr Nat := {}
private partial def dag (e : Expr) : StateM DagState Nat := do
  if let some i := (← get).cache[e]? then return i
  let j ← match e with
  | .const n ls => pure <| Json.arr #[toJson "c", toJson n.toString, toJson (ls.map toString)]
  | .bvar i => pure <| Json.arr #[toJson "b", toJson i]
  | .sort l => pure <| Json.arr #[toJson "s", toJson (toString l)]
  | .fvar i => pure <| Json.arr #[toJson "f", toJson i.name.toString]
  | .app f a => do let f ← dag f; let a ← dag a; pure <| Json.arr #[toJson "a", toJson f, toJson a]
  | .lam _ t b bi => do let t ← dag t; let b ← dag b; pure <| Json.arr #[toJson "l", toJson t, toJson b, toJson (match bi with | .default => "default" | .implicit => "implicit" | .strictImplicit => "strictImplicit" | .instImplicit => "instImplicit")]
  | .forallE _ t b bi => do let t ← dag t; let b ← dag b; pure <| Json.arr #[toJson "p", toJson t, toJson b, toJson (match bi with | .default => "default" | .implicit => "implicit" | .strictImplicit => "strictImplicit" | .instImplicit => "instImplicit")]
  | .letE _ t v b nd => do
    let t ← dag t; let v ← dag v; let b ← dag b
    pure <| Json.arr #[toJson "e", toJson t, toJson v, toJson b, toJson nd]
  | .proj _ i s => do let s ← dag s; pure <| Json.arr #[toJson "r", toJson i, toJson s]
  | .mdata _ b => return ← dag b
  | .lit (.natVal n) => pure <| Json.arr #[toJson "n", toJson n]
  | .lit (.strVal s) => pure <| Json.arr #[toJson "t", toJson s]
  | .mvar _ => panic! "metavariable"
  let i := (← get).nodes.size
  modify fun s => {s with nodes := s.nodes.push j, cache := s.cache.insert e i}
  return i

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
run_elab do
  let env ← getEnv
  let (e,s) ← (convert env (mkConst `finitePlanarRoundMeridianBouquetComparison)).run {}
  liftM <| IO.FS.writeFile "../progress.txt" s!"dag {s.bindings.size}"
  let action : StateM DagState (Array Json × Nat) := do
    let mut bs := #[]
    for b in s.bindings do
      let t ← dag b.type
      let v ← dag b.value
      let nd := match env.find? b.original with | some (.thmInfo _) => true | _ => false
      bs := bs.push <| Json.mkObj [("name",toJson b.id.name.toString),("original",toJson b.original.toString),
        ("type",toJson t),("value",toJson v),("theorem",toJson nd)]
    let root ← dag e
    return (bs,root)
  let ((bs,root),ds) := action.run {}
  let j := Json.mkObj [("nodes",Json.arr ds.nodes),("bindings",Json.arr bs),("root",toJson root)]
  liftM <| IO.FS.writeFile "../proof-dag.json" j.compress
  logInfo m!"Wrote DAG: {ds.nodes.size} nodes, {bs.size} bindings"
