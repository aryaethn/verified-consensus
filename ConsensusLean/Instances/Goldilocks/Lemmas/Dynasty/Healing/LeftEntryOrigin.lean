module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.LeftHonestRow
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.Geometry
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedSourceCalls
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedRowOrder
public import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Handlers
public import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.SelectedEventLaws
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Retention.Defs

public section

namespace Consensus.Goldilocks.Dynasty
open Shape Goldilocks.AsChainShape

set_option backward.isDefEq.respectTransparency false in
/-- Native ancestor replay supplies an earlier high origin whose label precedes
the consuming vote, without assuming the existence of an honest held row. -/
theorem native_left_entry_vote_origin {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (P : ∀ n, PolicyConfig n)
    (run : (WSys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hn : 1 ≤ Fintype.card V) (hv : run.2.ExecutionValid) (hcol : ¬ run.2.HashCollision)
    (hb : Valset.HorizonBudget _ (AsChainShape.interface S P) run)
    (g : Time)
    (hz0 : 0 ≤ Healing.cutZ (S.params (Model.pubOf run.1) hn).toParams g)
    (hzb : Healing.cutZ (S.params (Model.pubOf run.1) hn).toParams g ≤ run.2.horizon)
    (law) (labels) (proposer) (dg) (ini) (ownOrigin)
    (hrun : Growing.LocalRunWith law labels proposer dg
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) (fun v : AC.Vote (Fintype.card V) => v.val)
      (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn) ini ownOrigin)
    (pairing : Compose.EventPairing labels)
    (events : Compose.SelectedEventLaws
      (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) labels)
    (calendar : Compose.TickCalendar labels)
    (acIni) (K)
    (hac : AC.Growing.ACRun proposer
      (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).projAC
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t})
      ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).HonestBlocksAt
        (fun t => {y | run.2.key y ∉ run.2.faultyAt t})) acIni)
    (hK : Compose.Growing.CommitteeFacts
      (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) K)
    (y : Fin (Fintype.card V)) (k c : Nat)
    (hy : run.2.key y ∉ run.2.faultyAt
      ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time k))
    (hkb : (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time k ≤ run.2.horizon)
    (hsnap : Healing.FirstCutAfter
      (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn) c
      (Healing.cutZ (S.params (Model.pubOf run.1) hn).toParams g))
    (hq : Healing.Growing.ResetPremisesUpTo.InQuarantine (S.params (Model.pubOf run.1) hn)
      g ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time k))
    {ell} {e} (hc : AC.CastAt
      (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).projAC y k ell e)
    {E C : AsChainShape.Blk (S.params (Model.pubOf run.1) hn)}
    (hC : C ∈ ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y k).fg.tree)
    (hE : E ∈ ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y k).fg.tree)
    (hET : (((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y k).fg.σ E.root).Th =
      E.root)
    (hEh : Healing.Growing.HZ (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) g + 1 ≤
      (((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y k).fg.σ E.root).h)
    (hEC : ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y k).fg.Anc E C)
    (hlt : (((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y k).fg.σ E.root).h <
      (((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y k).fg.σ C.root).h) :
    ∃ v r l O, Healing.Growing.HighOrigin
      (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) g v r l O ∧ r < k ∧
      l < e.msg.slot ∧ Anc
        ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).HonestBlocksAt
          (fun t => {y | run.2.key y ∉ run.2.faultyAt t})) E O := by
  have G := heldStoreGeometry S (fun n => (P n).toFGPolicy) run.2 hn run.2.horizon hv hcol
  have src := Simulation.projectedTrace_sourceCalls S (fun n => (P n).toFGPolicy) run.2 hn
    (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) run.2.horizon
  apply Generic.selected_left_entry_vote_origin_of_rows_geometry G src pairing hrun
    hac.localRun.coherent hac hK events calendar hy hkb hc hz0 hzb hsnap hq hE hET hEh
  obtain ⟨W, hW, att, ha, hav, hah, haT⟩ :=
    native_left_honest_row S P run hn hv hb y k _ (hrun.time_nonneg k)
      (fun q hq => by simpa only [projectedTrace_time] using
        hrun.time_mono hq.le) hy hC hEC hlt
  exact ⟨W, hW, att, ha,
    fun hf => hav (run.2.faultyAt_mono (max_le hzb hkb) hf), hah, haT⟩

end Consensus.Goldilocks.Dynasty

end
