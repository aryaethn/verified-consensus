module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalProposalPasses
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.VoteWalk
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.ACRun
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # Old live voter locks below a later proposal parent, natively

A noncurrent live lock in an honest voter's read point descends from a clean raw
write of the voter; under the high-source cover that write is a healed member
written before the proposal, which the proposal head passes. -/

public section
namespace Consensus.Goldilocks.Dynasty.FinalProgress
open Shape Goldilocks.AsChainShape
variable {S : Setup} {A : ContractAssumptions S} {V : Type} [Fintype V] [DecidableEq V]
  {cfg : AsChainShape.AdapterConfig V} {M : Valset.Policy (Valset.Slot V)}

set_option backward.isDefEq.respectTransparency false in
/-- A clean raw lock write of a label before `u` is written before the time of
slot `u`. -/
private theorem clean_write_before (Q : FinalQueryAt S A V cfg M)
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
/-- **Old live voter locks are below the proposal parent.** For an honest proposal
call of slot `u` after the drain and an honest slot-`u` cast, both by
`Q.deadline`, every noncurrent live lock in the cast's read point has its viable
ancestor below the proposal's duty head. Under the high-source cover the
voter's clean source is a healed member written before the proposal; inside the
deep quarantine the clean sources are an explicit input. -/
theorem final_vote_old_live_lock_below_parent (Q : FinalQueryAt S A V cfg M) {a : Time}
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
    (hquar : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst Q.deadline →
      ∀ {x : Fin (Fintype.card V)} {r s : Nat} {B : Blk Q.params},
      Q.run.2.key x ∉ Q.run.2.faultyAt (Q.trace.time r) →
      ((∃ CV, AC.FastLockAt Q.trace.projAC x r s B CV) ∨
        AC.SlowLockAt Q.trace.projAC x r s B) →
      Healing.cleanLabel Q.params a + Q.params.k + 2 ≤ s → s < u →
      Q.trace.time r ≤ Q.deadline →
      Anc (Q.trace.HonestBlocksAt (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}))
        B d.head)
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
  have hm := hac.localRun.time_mono
  -- one clean source below the head, from either arm
  have hsrc : ∀ {x : Fin (Fintype.card V)} {r s : Nat} {B : Blk Q.params},
      Q.run.2.key x ∉ Q.run.2.faultyAt (Q.trace.time r) →
      ((∃ CV, AC.FastLockAt Q.trace.projAC x r s B CV) ∨
        AC.SlowLockAt Q.trace.projAC x r s B) →
      Healing.cleanLabel Q.params a + Q.params.k + 2 ≤ s → s < u →
      (s + 2 ≤ u ∨ ∃ CV, AC.OptimisticLockAt Q.trace.projAC x r s B CV) →
      Q.trace.time r ≤ Q.deadline →
      Anc (Q.trace.HonestBlocksAt (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}))
        B d.head := by
    intro x r s B hx hsource hs hsu hgap hrb
    rcases hcover with hq | hc
    · exact hquar hq hx hsource hs hsu hrb
    have hrt := clean_write_before Q hsource hsu hgap
    have hri : r < i := by
      by_contra hn
      have := hm (Nat.le_of_not_gt hn)
      change Q.trace.time i ≤ Q.trace.time r at this
      rw [hti] at this
      linarith
    exact final_healed_member_below_proposal_head Q hc ha hqa hpH hR hci hcall hd hti hib
      (Healing.Growing.healedMemberBefore_iff.mpr
        (Or.inr (Or.inl ⟨hs, x, r, hri, hx, hrb, hsource⟩))) hsu
  exact Healing.Growing.ProposalImpl.vote_old_live_lock_below_parent_of_sources_atWith hac hR
    (fun hx hsource hs hsu hrb => hsrc hx hsource hs (by omega) (Or.inl hsu) hrb)
    (fun hx hop hs hrb he => hsrc hx (Or.inl ⟨_, Or.inr hop⟩) hs (by omega) (Or.inr ⟨_, hop⟩)
      hrb)
    hy hcy hes hjb hl hne hlive hL hLr

end Consensus.Goldilocks.Dynasty.FinalProgress
end
