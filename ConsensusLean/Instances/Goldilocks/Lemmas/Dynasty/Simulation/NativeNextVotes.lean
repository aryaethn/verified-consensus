module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativePrefix
public import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.SelectedQuorum
public import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.HeldStoreGeometry
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeProposalService
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeVoteLocks
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedRun
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.Geometry
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.UpTo
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.ReceivingWitness
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.WitnessFamily
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # The first native vote transfer after an early viable call

An actual early viable call at slot `s` and slot-`s` honest votes extending `X`
give slot-`s + 1` honest votes extending `X`. Native synchrony, catch-up, the
receiving vote batch and the fault bounds are derived; no next-slot proposer is
assumed honest. -/

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (P : ∀ n, Valset.FGPolicy n)
  (rho : Model.Run (compiled (AsChainShape.goldilocks S P)) E)
  (hn : 1 ≤ Fintype.card V)

/-- Slot-`s` honest votes extending `X`, together with an actual honest call
before `ts s + 2Δ` holding a viable descendant `Q` of `X`, make every honest
slot-`s + 1` vote up to `hi` extend `X`. Honesty, restart and committee premises
are scoped to the finite cutoff `hi`. -/
theorem projectedTrace_next_votes_of_early_call
    (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    {g hi : Time} (hnet : rho.log.PSync rho.point g) (hb : hi ≤ rho.horizon)
    (hboot : ∀ v t, max g 0 ≤ t → t ≤ rho.horizon →
      t ≤ max g 0 + E.ΔAC - 1 → v ∉ rho.faultyAt t → E.awake v t = true)
    (hawake : ∀ y t, rho.key y ∉ rho.faultyAt t → AC.gbar g ≤ t → t ≤ hi →
      (projectedTrace S P rho hn).awake y t)
    (hf : ∀ t, 0 ≤ t → t ≤ hi →
      3 * ({y | rho.key y ∉ rho.faultyAt t}ᶜ : Set (Fin (Fintype.card V))).ncard ≤
        Fintype.card V - 1)
    (hcs : ∀ t, 0 ≤ t → t ≤ hi → ∀ r : Nat,
      AC.gbar g ≤ (S.params (pubOf E) hn).ts r → (S.params (pubOf E) hn).ts r ≤ t →
      2 * ((voteK S P rho).committee r ∩ {y | rho.key y ∉ rho.faultyAt t}ᶜ).ncard <
        (S.params (pubOf E) hn).committeeSize)
    (hnr : ∀ y j, rho.key y ∉ rho.faultyAt ((projectedTrace S P rho hn).time j) →
      (projectedTrace S P rho hn).projAC.RestartAt y j →
      (projectedTrace S P rho hn).time j ≤ hi →
      (projectedTrace S P rho hn).time j ≤ AC.gbar g)
    {ι : Type} {K : QuorumFamily ι (Fintype.card V)}
    (facts : Generic.SelectedQuorumFacts K (projectedTrace S P rho hn)
      (fun t => {y | rho.key y ∉ rho.faultyAt t}))
    (crossing : Generic.SelectedCrossingFacts facts)
    {lo : Time} {M s : Nat} {top : Prop} {J : Blk (S.params (pubOf E) hn)}
    (hframe : Generic.FrameWindow (projectedTrace S P rho hn)
      (fun t => {y | rho.key y ∉ rho.faultyAt t}) lo hi M top J)
    (hhorizon : ∀ horizon ∈ (projectedTrace S P rho hn).observationHorizon, hi ≤ horizon)
    (hbudget : ∀ y j, rho.key y ∉ rho.faultyAt ((projectedTrace S P rho hn).time j) →
      lo ≤ (projectedTrace S P rho hn).time j → (projectedTrace S P rho hn).time j ≤ hi →
      ∀ cfg Q root k, facts.Counted y j cfg Q root k → facts.LiveBudget cfg hi)
    (hg : AC.gbar g + 4 * (S.params (pubOf E) hn).Δ ≤ (S.params (pubOf E) hn).ts s)
    (hs1 : (S.params (pubOf E) hn).ts (s + 1 : Nat) ≤ hi)
    (hlo : lo ≤ (S.params (pubOf E) hn).ts (s + 1 : Nat))
    {X Q : Blk (S.params (pubOf E) hn)}
    (hXQ : Anc ((projectedTrace S P rho hn).HonestBlocksAt
      (fun t => {y | rho.key y ∉ rho.faultyAt t})) X Q)
    {w : Fin (Fintype.card V)} {a : Nat}
    (hw : rho.key w ∉ rho.faultyAt ((projectedTrace S P rho hn).time a))
    (halo : lo ≤ (projectedTrace S P rho hn).time a)
    (hahi : (projectedTrace S P rho hn).time a ≤ hi)
    {ellw : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (ha : (projectedTrace S P rho hn).projAC.CallAt w a ellw)
    (hat : (projectedTrace S P rho hn).time a <
      (S.params (pubOf E) hn).ts s + 2 * (S.params (pubOf E) hn).Δ)
    (hvi : Q ∈ ellw.frame.viableHeads)
    (hprev : ∀ y i e, rho.key y ∉ rho.faultyAt ((projectedTrace S P rho hn).time i) →
      AC.VoteAt (projectedTrace S P rho hn).projAC y i e →
      (projectedTrace S P rho hn).time i ≤ hi → e.msg.slot = s →
      AC.VoteExtends ((projectedTrace S P rho hn).HonestBlocksAt
        (fun t => {y | rho.key y ∉ rho.faultyAt t})) e.msg X) :
    ∀ y i e, rho.key y ∉ rho.faultyAt ((projectedTrace S P rho hn).time i) →
      AC.VoteAt (projectedTrace S P rho hn).projAC y i e →
      (projectedTrace S P rho hn).time i ≤ hi → e.msg.slot = s + 1 →
      AC.VoteExtends ((projectedTrace S P rho hn).HonestBlocksAt
        (fun t => {y | rho.key y ∉ rho.faultyAt t})) e.msg X := by
  let sp := S.params (pubOf E) hn
  let tr := projectedTrace S P rho hn
  let H := fun t => {y | rho.key y ∉ rho.faultyAt t}
  have hrun := projectedTrace_goldilocksRun S P rho hn hv hcol
  have hac := projectedTrace_acRun S P rho hn hv rfl hcol
  have geometry := heldStoreGeometry S P rho hn hi hv hcol
  have hinput : ∀ v j src att, rho.key v ∉ rho.faultyAt (tr.time j) →
      tr.CallAt v j (.fg (.attest src (some att))) →
      let σ := (tr.state v j).fg.σ ((tr.state v j).fg.σ src.root).Th
      1 ≤ σ.h ∧ σ.hj < σ.h ∧ ∀ p ∈ σ.pending, p.1 < σ.h := by
    intro v j src att _ _
    have inv := store_chain_invariant (nativeTrace_store_reachable S P rho hn v j)
      (((tr.state v j).fg.σ src.root).Th)
    dsimp only [tr] at inv ⊢
    rw [projectedTrace_state, project_eq] at inv
    rw [projectedTrace_state, project_eq]
    exact ⟨inv.one_le_h, inv.hj_lt_h,
      fun p hp => (inv.mem_pending p hp).2.trans_lt inv.hj_lt_h⟩
  have hPK : AC.CommitteePAt (voteK S P rho) tr.projAC H := by
    rw [projectedTrace_projAC]
    refine ⟨fun _ y _ i _ r v hp => nativeACTrace_pool_member S P rho hn hv y i r v hp, ?_⟩
    intro y i ell A hy hp r v hvp
    have hr := hac.localRun
    rw [projectedTrace_projAC] at hr
    have hr' := hr.upTo (hr.time_nonneg i)
    have hp' := (AC.upTo_optimisticPoint hr.time_mono).mpr ⟨le_rfl, hp⟩
    have hpost := AC.optimisticPoint_pool_postU hr'.toU hy hp' r hvp
    rw [Trace.upTo_state _ y (i := i + 1)
      (fun k hk => hr.time_mono (Nat.le_of_lt_succ hk))] at hpost
    exact nativeACTrace_pool_member S P rho hn hv y (i + 1) r v hpost
  have hTK := projectedTrace_committeeT S P rho hn hv hcol
  have hsize := voteK_ncard S P rho hn hv
  have hΔ := sp.toParams.hΔ
  have hnext := AC.ts_succ s (sp := sp)
  have hlimit : sp.ts s + 2 * sp.Δ ≤ rho.horizon := by
    rw [AC.ts_succ] at hs1
    exact (by linarith : sp.ts s + 2 * sp.Δ ≤ hi).trans hb
  have hsn := nativeACTrace_syncACAt S P rho hn hv hcol hnet
  rw [← projectedTrace_projAC] at hsn
  have hsync : SyncACAt (goldilocksNode sp) H (tr.HonestBlocksAt H)
      g (sp.ts s + 2 * sp.Δ) tr.projAC := by
    constructor
    · intro x i v hx hi hgi hit y j ell hy hj hdl
      exact hsn.1 x i v hx hi hgi (hit.trans hlimit) y j ell hy hj hdl
    · intro x i B hx hi hgi hit y j ell hy hj hdl hF
      exact hsn.2 x i B hx hi hgi (hit.trans hlimit) y j ell hy hj hdl hF
  have hcatch : ∀ w kw B, w ∈ H (tr.time kw) → tr.projAC.AcceptAt w kw B →
      tr.time kw < AC.gbar g → ∀ y i ell, y ∈ H (tr.time i) →
      tr.projAC.CallAt y i ell → AC.gbar g + 2 * sp.Δ ≤ tr.time i →
      Anc (tr.HonestBlocksAt H) ell.frame.F B →
      ∃ k ≤ i, tr.projAC.AcceptAt y k B ∧ tr.time k < AC.gbar g + 2 * sp.Δ :=
    fun _ _ _ hw hacc ht _ _ _ hy hc hti hF =>
      projectedTrace_historical_ac_catch S P rho hn hv hcol hnet hboot
        hw hacc ht hy hc hti hF
  have hcast {y i ell} {e : AC.Em sp (List (FG.Att (Fintype.card V)))}
      (hy : y ∈ H (tr.time i)) (hc : AC.CastAt tr.projAC y i ell e)
      (he : e.msg.slot = s + 1) : sp.ts (s + 1 : Nat) ≤ tr.time i := by
    have ht0 : 0 ≤ tr.time i := hac.localRun.time_nonneg i
    have hr := hac.upTo ht0
    have hslot := (AC.castAt_specU hr.localRun.toU hy
      (AC.upTo_castAt.mpr ⟨le_rfl, hc⟩)).2.1.symm.trans he
    change sp.slot (tr.time i) = s + 1 at hslot
    exact (AC.ts_le_iff_le_slot sp ht0 (s + 1 : Nat)).mpr
      (by omega)
  apply Healing.Growing.unanimous_next_votes_of_windowWitness_atWith (b := hi) hac hsync
    hcatch (by linarith) hPK hTK hsize hXQ
  · intro y i ell e hy hc he hib
    exact Healing.viableHead_receives_atWith facts crossing hrun hac hinput
      hac.localRun.coherent hframe geometry hhorizon
      (fun y j hy hl hh cfg Q root k hk => hbudget y j hy hl hh cfg Q root k hk)
      hsync hcatch (by linarith) hw hy halo hahi (hlo.trans (hcast hy hc he)) hib ha hat hvi hc he
  · exact hprev
  · intro y i ell e hy hc he hib
    have ht0 : 0 ≤ tr.time i := hac.localRun.time_nonneg i
    have hstart := hcast hy hc he
    have hprev' : AC.gbar g ≤ sp.ts ((sp.slot (tr.time i) : Int) - 1) := by
      have hr := hac.upTo ht0
      have hslot := (AC.castAt_specU hr.localRun.toU hy
        (AC.upTo_castAt.mpr ⟨le_rfl, hc⟩)).2.1.symm.trans he
      change sp.slot (tr.time i) = s + 1 at hslot
      rw [hslot, show ((s + 1 : Nat) : Int) - 1 = s by omega]
      linarith
    refine ⟨projectedTrace_warm_vote_batch S P rho hn hv hcol hnet hb hboot hawake hf hcs
        hnr hg (by linarith) hib,
      projectedTrace_warm_faultBoundK S P rho hn hv hcol hawake hnr hib hprev'
        (by linarith) (hcs _ ht0 hib s (by linarith) (by linarith)),
      hcs _ ht0 hib (s + 1) (by linarith) hstart⟩

end Consensus.Goldilocks.Dynasty.Simulation

end
