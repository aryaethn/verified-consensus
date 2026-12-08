module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalProposalPasses
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.VoteWalk
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedSeed
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Weighted.SelectedLowFinal
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedSources
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.ACRun
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalHealedVotes
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalHighOriginVotes
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.Geometry
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.ChainAccountability
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedRun
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedSourceCalls
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedEventLabels
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # Old live voter locks below a later proposal parent, natively

A noncurrent live lock in an honest voter's read point descends from a clean raw
write of the voter. That write is a healed lock source written before the proposal;
it is compared with the reset seed, and either lies below the seed or passes the
shared batch and walk, in quarantine and under the high-source cover alike. -/

public section
namespace Consensus.Goldilocks.Dynasty.FinalProgress
open Shape Goldilocks.AsChainShape
variable {S : Setup} {A : ContractAssumptions S} {V : Type} [Fintype V] [DecidableEq V]
  {cfg : AsChainShape.AdapterConfig V} {M : Valset.Policy (Valset.Slot V)} {cap : Capability}

set_option backward.isDefEq.respectTransparency false in
/-- A clean raw lock write of a label before `u` is written before the time of
slot `u`. -/
private theorem clean_write_before (Q : HealthyQueryAt S A V cfg M cap)
    {x : Fin (Fintype.card V)} {r s u : Nat} {B : Blk Q.params}
    (hsource : (∃ CV, AC.FastLockAt Q.trace.projAC x r s B CV) ∨
      AC.SlowLockAt Q.trace.projAC x r s B)
    (hsu : s < u) (hgap : s + 2 ≤ u ∨ ∃ CV, AC.OptimisticLockAt Q.trace.projAC x r s B CV) :
    Q.trace.time r < Q.params.ts u := by
  have hΔ := Q.params.toParams.hΔ
  have hac := projectedTrace_acRun S (fun n => (cfg.policies M n).toFGPolicy) Q.run.2 Q.hn
    Q.valid rfl Q.noCollision
  have hnn : 0 ≤ Q.trace.time r := hac.localRun.time_nonneg r
  have hupd : ∀ {ell' : ACLabel (goldilocksNode Q.params)},
      AC.UpdateAt Q.trace.projAC x r s ell' → Q.trace.time r < Q.params.ts u := by
    intro ell' hu
    have ht : Q.trace.time r = Q.params.ts s + 6 * Q.params.Δ := hu.2.2.1
    rcases hgap with h2 | ⟨CV, ⟨_, _, _, hsl, _⟩⟩
    · have hle := (AC.ts_le_iff Q.params).mpr (show ((s + 2 : Nat) : Int) ≤ u by omega)
      have h2s : Q.params.ts ((s + 2 : Nat) : Int) = Q.params.ts s + 8 * Q.params.Δ := by
        simp only [AC.ACParams.ts]; push_cast; ring
      linarith
    · have hts : Q.params.ts s ≤ Q.trace.time r := by rw [ht]; linarith
      change Q.params.slot (Q.trace.time r) = s at hsl
      refine lt_of_not_ge fun hge => ?_
      have := (AC.ts_le_iff_le_slot Q.params hnn (u : Int)).mp hge
      omega
  rcases hsource with ⟨CV, ⟨ell', C, hu, _⟩ | ⟨_, _, _, hsl, _⟩⟩ | ⟨ell', C, hu, _⟩
  · exact hupd hu
  · change Q.params.slot (Q.trace.time r) = s at hsl
    refine lt_of_not_ge fun hge => ?_
    have := (AC.ts_le_iff_le_slot Q.params hnn (u : Int)).mp hge
    omega
  · exact hupd hu

set_option backward.isDefEq.respectTransparency false in
/-- A clean raw lock write by the deadline, of a label at least the healed lock floor
and before a bounded honest proposal of slot `u` after the drain, is below the
proposal head. The write is a healed source compatible with the reset seed: below the
seed it passes with the seed; above it, it passes the shared batch and walk with the
deadline-scoped healed votes and, at the adjacent label, its own optimistic write. -/
private theorem clean_lock_below_head (Q : HealthyQueryAt S A V cfg M cap) {a : Time}
    (ha : Healing.Growing.IsReset Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a)
    (hqa : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst a)
    (hcover : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst Q.deadline ∨
      Healing.Growing.HighSourceCover Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline)
    {p : Fin (Fintype.card V)} {i u : Nat}
    (hpH : Q.run.2.key p ∉ Q.run.2.faultyAt (Q.trace.time i))
    (hR : Healing.drainTime Q.params a ≤ Q.params.ts u)
    {ellp : ACLabel (goldilocksNode Q.params)}
    {d : DutyHead (Fintype.card V) (List (FG.Att (Fintype.card V))) (AC.Payload (Fintype.card V))}
    {pay : AC.Payload (Fintype.card V)}
    (hci : Q.trace.projAC.CallAt p i ellp) (hcall : ellp.call = .proposal)
    (hd : (AC.acProposal Q.params (Q.trace.projAC.state p i) ellp.frame
      (Q.trace.time i)).2 = some (d, pay))
    (hti : Q.trace.time i = Q.params.ts u) (hib : Q.trace.time i ≤ Q.deadline)
    {x : Fin (Fintype.card V)} {r s : Nat} {B : Blk Q.params}
    (hx : Q.run.2.key x ∉ Q.run.2.faultyAt (Q.trace.time r))
    (hsource : (∃ CV, AC.FastLockAt Q.trace.projAC x r s B CV) ∨
      AC.SlowLockAt Q.trace.projAC x r s B)
    (hs : Healing.cleanLabel Q.params a + Q.params.k + 2 ≤ s) (hsu : s < u)
    (hgap : s + 2 ≤ u ∨ ∃ CV, AC.OptimisticLockAt Q.trace.projAC x r s B CV)
    (hrb : Q.trace.time r ≤ Q.deadline) :
    Anc (Q.trace.HonestBlocksAt (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}))
      B d.head := by
  have hbh := Q.deadline_bounded
  have hrun := (Simulation.projectedTrace_goldilocksRun S _ Q.run.2 Q.hn Q.valid
    Q.noCollision).toLocalRun
  have hm := hrun.time_mono
  have ht0 := hrun.time_nonneg i
  have hac := projectedTrace_acRun S _ Q.run.2 Q.hn Q.valid rfl Q.noCollision
  obtain ⟨hpos, hz0, hzd, c, hsnap⟩ := final_cutZ_snapshot Q
  have Gall : Generic.HeldStoreGeometry Q.run.2.horizon Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) :=
    heldStoreGeometry S _ Q.run.2 Q.hn Q.run.2.horizon Q.valid Q.noCollision
  have srcAll := Simulation.projectedTrace_sourceCalls S _ Q.run.2 Q.hn
    (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.run.2.horizon
  have pairing := Simulation.nativeEventLabels_eventPairing S _ Q.run.2 Q.hn Q.trace
    (NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn)
    (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot)
  -- the reset seed, written before the proposal
  have ha0 : 0 ≤ a := by
    obtain ⟨⟨_, k, _, _, _, _, hk⟩, _⟩ := ha
    exact hk ▸ hrun.time_nonneg k
  have haT : a < Q.params.ts u := (Healing.lt_drainTime (sp := Q.params) ha0).trans_le hR
  have had : a ≤ Q.deadline := haT.le.trans (hti ▸ hib)
  obtain ⟨x₀, r₀, m₀, S₀, hS, hr₀a, hm₀⟩ := Generic.selected_reset_seed_of_geometry Gall srcAll
    pairing hrun hac.localRun hac.vstart hz0 (hzd.trans hbh) hsnap ha (had.trans hbh) hqa
  have hS₀b : Q.trace.time r₀ ≤ Q.deadline := hr₀a.trans had
  have hcutS := Generic.selected_origin_cutZ_le_label_geometry Gall srcAll hrun hac hpos hS
    (hS₀b.trans hbh) hz0 (hzd.trans hbh) hsnap
  have hm₀' : m₀ ≤ Q.params.slot a := hm₀
  have hcl : Healing.cleanLabel Q.params a = Q.params.slot a + 3 :=
    Healing.cleanLabel_eq a
  have hcut : Healing.cutZ Q.params.toParams Q.gst ≤ Q.params.ts s :=
    hcutS.trans ((AC.ts_le_iff Q.params).mpr (by omega))
  -- the write is a healed source written before the proposal
  have hri : r < i := by
    by_contra hn
    have := hm (Nat.le_of_not_gt hn)
    change Q.trace.time i ≤ Q.trace.time r at this
    have := clean_write_before Q hsource hsu hgap
    rw [hti] at *
    linarith
  have hB : Compose.Growing.HealedOrigin Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst
      (Healing.Growing.healedLockFloor Q.params a)
      (Healing.Growing.healedOriginFloor Q.params a) B s Q.deadline :=
    Compose.Growing.HealedOrigin.of_lock hs
      (Compose.Growing.lockWithin_iff.2 ⟨x, r, hx, hrb, hsource⟩)
  have hfloor := final_reset_slot_floor Q ha had hqa
  have cmp := fun {C C' : Blk Q.params} {l l' : Nat} =>
    final_healed_compatible_of_cover (B := C) (C := C') (s := l) (u := l') Q hz0 hzd hsnap ha had
      hqa hfloor hcover
  rcases cmp hB (Compose.Growing.HealedOrigin.of_high hS₀b hS) with hBS | hSB
  · exact hBS.trans (final_high_origin_below_proposal_head_of_cover Q hcover hpH hci hcall hd
      hti hib S₀ ⟨x₀, r₀, m₀, hS, hr₀a.trans_lt haT⟩)
  have hO1 : ∀ z r l O', Healing.Growing.HighOrigin Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst z r l O' →
      Q.trace.time r ≤ Q.deadline → Compatible (Q.trace.HonestBlocksAt
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) O' B :=
    fun _ _ _ _ hO' hr' => cmp (Compose.Growing.HealedOrigin.of_high hr' hO') hB
  have hO2 : Healing.Growing.HighSourceCover Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline → ∀ C s,
      Compose.Growing.HealedOrigin Q.trace (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst
        (Healing.Growing.healedLockFloor Q.params a)
        (Healing.Growing.healedOriginFloor Q.params a) C s Q.deadline →
      Compatible (Q.trace.HonestBlocksAt (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) C B :=
    fun _ _ _ hC => cmp hC hB
  apply final_proposal_passes_core Q hpH hci hcall hd hti hib hsu hcut
  · exact final_finalized_compatible Q hcover hpH hib
        (fun z r l O' ho hr => hO1 z r l O' ho (hr.trans hib))
        (fun hc C s hC _ => hO2 hc C s hC) fun hlow =>
      (Generic.selected_low_finalized_below_origin_geometry Gall srcAll hrun
        (nativeChainAccountabilityFacts S (cfg.policies M) Q.run Q.hn Q.valid Q.noCollision
          Q.observationBudget _) ht0 (hib.trans hbh) (fun _ hq => hm hq.le) hpH hlow hS
          (hS₀b.trans hbh)).trans hSB
  · exact final_held_origin_viable Q hcover hpH hci hib hO1 hO2 fun hBs =>
      Generic.selected_high_of_ancestor_geometry Gall srcAll hrun hS (hS₀b.trans hbh) ht0
        (hib.trans hbh) (fun _ hq => hm hq.le) hpH hBs hSB
  · intro z j e hz hv hjb hl
    exact final_healed_votes_of_cover Q hz0 hzd hsnap ha had hqa hfloor hcover hB z j e
      (Compose.Growing.hVoteAt_iff.2 ⟨hz, hv⟩) hjb hl
  · intro h
    rcases hgap with h2 | ⟨CV, hop⟩
    · omega
    · exact ⟨x, r, B, CV, hx, hri, hop, .refl⟩

set_option backward.isDefEq.respectTransparency false in
/-- **Old live voter locks are below the proposal parent.** For an honest proposal
call of slot `u` after the drain and an honest slot-`u` cast, both by
`Q.deadline`, every noncurrent live lock in the cast's read point has its viable
ancestor below the proposal's duty head. Under the high-source cover the
voter's clean source is a healed lock source written before the proposal, in
quarantine and under the high-source cover alike. -/
theorem final_vote_old_live_lock_below_parent (Q : HealthyQueryAt S A V cfg M cap) {a : Time}
    (ha : Healing.Growing.IsReset Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a)
    (hqa : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst a)
    (hcover : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst Q.deadline ∨
      Healing.Growing.HighSourceCover Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline)
    {p : Fin (Fintype.card V)} {i u : Nat}
    (hpH : Q.run.2.key p ∉ Q.run.2.faultyAt (Q.trace.time i))
    (hR : Healing.drainTime Q.params a ≤ Q.params.ts u)
    {ellp : ACLabel (goldilocksNode Q.params)}
    {d : DutyHead (Fintype.card V) (List (FG.Att (Fintype.card V))) (AC.Payload (Fintype.card V))}
    {pay : AC.Payload (Fintype.card V)}
    (hci : Q.trace.projAC.CallAt p i ellp) (hcall : ellp.call = .proposal)
    (hd : (AC.acProposal Q.params (Q.trace.projAC.state p i) ellp.frame
      (Q.trace.time i)).2 = some (d, pay))
    (hti : Q.trace.time i = Q.params.ts u) (hib : Q.trace.time i ≤ Q.deadline)
    {y : Fin (Fintype.card V)} {j : Nat}
    (hy : Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time j))
    {elly : ACLabel (goldilocksNode Q.params)} {e : AC.Em Q.params (List (FG.Att Q.params.n))}
    (hcy : AC.CastAt Q.trace.projAC y j elly e) (hes : e.msg.slot = u)
    (hjb : Q.trace.time j ≤ Q.deadline) :
    ∀ l ∈ e.readPoint.locks, l.slot ≠ u → Q.params.slot (Q.trace.time j) ≤ l.slot + Q.params.k →
      ∀ L ∈ elly.frame.tree, L.root = l.block →
      Anc (Q.trace.HonestBlocksAt (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}))
        (elly.frame.viableAncestor L) d.head := by
  intro l hl hne hlive L hL hLr
  have hac := projectedTrace_acRun S (fun n => (cfg.policies M n).toFGPolicy) Q.run.2 Q.hn
    Q.valid rfl Q.noCollision
  have hsrc := fun {x r s B} => clean_lock_below_head (x := x) (r := r) (s := s) (B := B) Q ha
    hqa hcover hpH hR hci hcall hd hti hib
  exact Healing.Growing.ProposalImpl.vote_old_live_lock_below_parent_of_sources_atWith hac hR
    (fun hx hsource hs hsu hrb => hsrc hx hsource hs (by omega) (Or.inl hsu) hrb)
    (fun hx hop hs hrb he => hsrc hx (Or.inl ⟨_, Or.inr hop⟩) hs (by omega) (Or.inr ⟨_, hop⟩)
      hrb)
    hy hcy hes hjb hl hne hlive hL hLr

end Consensus.Goldilocks.Dynasty.FinalProgress
end
