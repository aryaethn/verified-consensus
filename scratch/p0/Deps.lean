import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Network.PSync
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Network.Transport
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Network.Service
import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.HealingRounds
import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.HealingLeaves
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Frontier.Accountable
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Frontier.Defs
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Frontier.Frontier
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Frontier.HealedCoverSupply
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Frontier.QueryCover
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Frontier.Rows
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Frontier.Seed
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Frontier.VoteFrame
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.BoundariesCover
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.Boundaries
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.Defs
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.HighCarry
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.HighCarryProofs
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.HighCarrySteps
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.HighInduction
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.HighOriginSources
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.HighVote
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.LockWriter
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.OriginCompare
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.OriginLabel
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.ProposalDelivery
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.ProposalLocks
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.ProposalPasses
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.ProposalService
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.ProposalSources
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.ResetFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.ResetSource
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.ResultPrefix
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.RowLabel
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.RowLate
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.RowSign
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.Seed
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.TargetCompare
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.VoteDomain
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.VoteParent
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.VoteReceipt
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.VoteRelay
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.VoteRoots
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.VoteWalk
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.Walk
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Window.ProposalViable
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Cut.Reset
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Cut.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Cut.Store
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Population
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Count
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Window
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.CommitteeFaults
import Lean
open Lean

/-! P0 measurement only (branch work/epbs-m4-p0, not for landing).

For every declaration of the targeted Goldilocks modules, report:
* the `LocalRun` fields (of `Growing.LocalRun` and `Node.LocalRun`) its proof uses, transitively;
* whether its type names a Goldilocks-only run or AC (`NodeAsChainShape`, `goldilocksAC`, `GoldilocksRun`);
* the premise structures its type takes (`Premises`, `ACHealing`, `ACRun`, `Requirements`, ...).

Bodies of constants whose type concludes in a `LocalRun` (prefix and constant-set transformers such as
`LocalRun.upTo`) are not walked: a weakened `LocalRun'` would carry the same transformers, and a field a
consumer needs from the transformed run is projected in the consumer's own body. -/

def runStructs : List Name :=
  [`Consensus.Goldilocks.Growing.LocalRun, `Consensus.Goldilocks.Node.LocalRun,
   `Consensus.Goldilocks.Generic.Service]

def gldOnly : List String := ["NodeAsChainShape", "goldilocksAC", "GoldilocksRun", "simTrace"]

def premiseNames : List Name :=
  [`Consensus.Goldilocks.Generic.Premises, `Consensus.Goldilocks.Generic.ACHealing,
   `Consensus.Goldilocks.Generic.ACRun, `Consensus.Goldilocks.NodeAC.Requirements,
   `Consensus.Goldilocks.Compose.NoCollRun, `Consensus.Goldilocks.Growing.LocalRun,
   `Consensus.Goldilocks.Node.LocalRun, `Consensus.Goldilocks.Generic.Service,
   `Consensus.Goldilocks.Generic.RunPointBinding]

partial def conclHead (e : Expr) : Option Name :=
  match e with
  | .forallE _ _ b _ => conclHead b
  | .mdata _ b => conclHead b
  | _ => e.getAppFn.constName?

partial def conclOf (e : Expr) : Expr :=
  match e with
  | .forallE _ _ b _ => conclOf b
  | .mdata _ b => conclOf b
  | _ => e

def isRunCarrier (env : Environment) (c : Name) : Bool :=
  runStructs.contains c ||
  (match env.find? c with
   | some (.inductInfo ii) => ii.ctors.any fun k => match env.find? k with
       | some kc => kc.type.getUsedConstants.any fun x => runStructs.contains x
       | none => false
   | _ => false)

def carriesRun (env : Environment) (e : Expr) : Bool :=
  e.getUsedConstants.any (isRunCarrier env)

structure St where
  memo : Std.HashMap Name (Array Name) := {}

def fieldOfProj (env : Environment) (s : Name) (i : Nat) : Option Name :=
  if runStructs.contains s then
    (getStructureFields env s)[i]?.map (fun f => s ++ f)
  else none

partial def fieldsOf (env : Environment) (n : Name) : StateM St (Array Name) := do
  if let some r := (← get).memo[n]? then return r
  modify fun s => { s with memo := s.memo.insert n #[] }
  let mut acc : Array Name := #[]
  -- a projection function of a run structure is itself a use
  if let some info := env.getProjectionFnInfo? n then
    if let some ctor := env.find? info.ctorName then
      let s := ctor.name.getPrefix
      if runStructs.contains s then acc := acc.push n
  if !(`Consensus).isPrefixOf n then
    modify fun s => { s with memo := s.memo.insert n acc }
    return acc
  let some ci := env.find? n | return acc
  let skipBody := carriesRun env (conclOf ci.type)
  let mut exprs := #[ci.type]
  if !skipBody then
    if let some v := ci.value? (allowOpaque := true) then exprs := exprs.push v
  for e in exprs do
    for c in e.getUsedConstants do
      if c != n then
        for f in ← fieldsOf env c do
          if !acc.contains f then acc := acc.push f
    let ps := collectProjs env e
    for f in ps do
      if !acc.contains f then acc := acc.push f
  modify fun s => { s with memo := s.memo.insert n acc }
  return acc
where
  collectProjs (env : Environment) (e : Expr) : Array Name := Id.run do
    let mut out := #[]
    let mut todo := #[e]
    let mut seen : Std.HashSet UInt64 := {}
    while h : todo.size > 0 do
      let x := todo.back
      todo := todo.pop
      if seen.contains x.hash then continue
      seen := seen.insert x.hash
      match x with
      | .proj s i b =>
        if let some f := fieldOfProj env s i then out := out.push f
        todo := todo.push b
      | .app f a => todo := (todo.push f).push a
      | .lam _ t b _ => todo := (todo.push t).push b
      | .forallE _ t b _ => todo := (todo.push t).push b
      | .letE _ t v b _ => todo := ((todo.push t).push v).push b
      | .mdata _ b => todo := todo.push b
      | _ => pure ()
    return out

def typeMentions (e : Expr) (keys : List String) : List String :=
  keys.filter fun k => e.getUsedConstants.any fun c => (c.toString.splitOn k).length > 1

def mainCore (mods : List Name) : CoreM Unit := do
  let env ← getEnv
  let modIdx : Std.HashSet Nat := mods.foldl (init := {}) fun s m =>
    match env.getModuleIdx? m with | some i => s.insert i.toNat | none => s
  let mut st : St := {}
  let mut out : Array String := #[]
  for (n, ci) in env.constants.toList do
    let some mi := env.getModuleIdxFor? n | continue
    if !modIdx.contains mi.toNat then continue
    if ((privateToUserName? n).getD n).isInternalDetail then continue
    if !(ci matches .thmInfo _ || ci matches .defnInfo _) then continue
    let (fs, st') := (fieldsOf env n).run st
    st := st'
    let mod := env.header.moduleNames[mi.toNat]!
    let lines := match (declRangeExt.find? (level := .server) env n) with
      | some r => r.range.endPos.line - r.range.pos.line + 1
      | none => 0
    let gl := typeMentions ci.type gldOnly
    let prem := premiseNames.filter fun p => ci.type.getUsedConstants.contains p
    let priv := isPrivateName n
    let acs := ci.type.getUsedConstants.filter fun c => (`Consensus.Goldilocks.AC).isPrefixOf c || (c.toString.splitOn "GoldilocksTrace").length > 1 || (c.toString.splitOn "GTrace").length > 1
    out := out.push s!"{",".intercalate (acs.toList.map toString)}\t{mod}\t{(privateToUserName? n).getD n}\t{if priv then "private" else "public"}\t{lines}\t{",".intercalate (fs.toList.map fun f => f.getPrefix.getString! ++ "." ++ f.getString!)}\t{",".intercalate gl}\t{",".intercalate (prem.map fun p => p.getString!)}"
  let why (d : Name) (fld : String) : StateM St (List Name) := do
    let mut path : List Name := [d]
    let mut cur := d
    for _ in [0:40] do
      let some ci := env.find? cur | break
      let skip := carriesRun env (conclOf ci.type)
      let v := if skip then ci.type else (ci.value? (allowOpaque := true)).getD ci.type
      let mut next : Option Name := none
      for c in v.getUsedConstants do
        if c.getString! == fld && (runStructs.contains c.getPrefix) then return (c :: path).reverse
        let fs ← fieldsOf env c
        if c != cur && fs.any (fun f => f.getString! == fld) && next.isNone then next := some c
      match next with
      | some c => path := c :: path; cur := c
      | none => return ((`PROJ) :: path).reverse
    return path.reverse
  for (d, f) in [(`Consensus.Goldilocks.Healing.Growing.cutZ_lt_reset_of_snapshot_at, "grouped"), (`Consensus.Goldilocks.Compose.Growing.OutageVoteInv.result_compatible_at, "grouped"), (`Consensus.Goldilocks.Healing.fg_step, "cutLaw")] do
    let (p, _) := (why d f).run st
    IO.println s!"WHY {d} {f}: {p}"
  let dbg := [`Consensus.Goldilocks.Healing.Growing.ResetPremisesUpTo.cutZ_lt_reset_at]
  for d in dbg do
    if let some ci := env.find? d then
      for c in ((ci.value? (allowOpaque := true)).getD ci.type).getUsedConstants do
        let (fs, _) := (fieldsOf env c).run st
        if fs.size > 0 then IO.println s!"{d} <- {c}: {fs.size}"
  IO.FS.writeFile "scratch/p0/deps.tsv" ("\n".intercalate out.toList ++ "\n")
#eval mainCore [`ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Network.PSync,`ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Network.Transport,`ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Network.Service,`ConsensusLean.Instances.Goldilocks.Lemmas.Generic.HealingRounds,`ConsensusLean.Instances.Goldilocks.Lemmas.Generic.HealingLeaves,`ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Frontier.Accountable,`ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Frontier.Defs,`ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Frontier.Frontier,`ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Frontier.HealedCoverSupply,`ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Frontier.QueryCover,`ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Frontier.Rows,`ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Frontier.Seed,`ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Frontier.VoteFrame,`ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.BoundariesCover,`ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.Boundaries,`ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.Defs,`ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.HighCarry,`ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.HighCarryProofs,`ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.HighCarrySteps,`ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.HighInduction,`ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.HighOriginSources,`ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.HighVote,`ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.LockWriter,`ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.OriginCompare,`ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.OriginLabel,`ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.ProposalDelivery,`ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.ProposalLocks,`ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.ProposalPasses,`ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.ProposalService,`ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.ProposalSources,`ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.ResetFacts,`ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.ResetSource,`ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.ResultPrefix,`ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.RowLabel,`ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.RowLate,`ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.RowSign,`ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.Seed,`ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.TargetCompare,`ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.VoteDomain,`ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.VoteParent,`ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.VoteReceipt,`ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.VoteRelay,`ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.VoteRoots,`ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.VoteWalk,`ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.Walk,`ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Window.ProposalViable,`ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Cut.Reset,`ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Cut.Run,`ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Cut.Store,`ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Population,`ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Count,`ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Window,`ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.CommitteeFaults]
