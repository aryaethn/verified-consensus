module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.SelectedPremises
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Carry
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Honest
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Restart
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.Trivial
import ConsensusLean.Lemmas.Tactic.Linarith

public section

namespace Consensus.Goldilocks.Compose.Growing

open AC (ACParams Payload)

variable {sp : ACParams} {ι : Type} {Kfg : QuorumFamily ι sp.n}
  {law : OnBlockLaw sp.toParams (Payload sp.n)}
  {labels : RunTrace.EventLabels (goldilocksNode sp)} {horizon : Time}
  {tr : GoldilocksTrace sp} {H : Time → Set (Fin sp.n)} {proposer : Nat → Fin sp.n}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {ini : Fin sp.n → (goldilocksNode sp).State}
  (D : OutageLockPremisesWith Kfg law labels horizon tr H proposer dg ini)

include D

/-- Early acceptance above the current floor supplies a frozen voter-tree
block, using only the retained AC run. -/
theorem accepted_voter_tree_at_with {s : Nat}
    {y : Fin sp.n} {i : Nat} {ℓ : ACLabel (goldilocksNode sp)}
    {e : AC.Em sp (List (FG.Att sp.n))} (hy : y ∈ H (tr.time i))
    (hc : AC.CastAt tr.projAC y i ℓ e) (hs : e.msg.slot = s + 1)
    {B : AC.Blk sp.n (List (FG.Att sp.n))} (hBU : B ∈ tr.HonestBlocksAt H)
    (hacc : AC.AcceptedBefore tr.projAC y B (sp.ts s + 3 * sp.Δ))
    (hFB : Anc (tr.HonestBlocksAt H) ℓ.frame.F B) :
    B ∈ AC.voterBlockTree sp e.readPoint ℓ.frame (s + 1) := by
  have hr := D.acRun.upTo (D.hrun.time_nonneg i)
  have hc' := AC.upTo_castAt.mpr (And.intro le_rfl hc)
  obtain ⟨hΦ, hΦU⟩ := AC.frameIn_of_callAt hr.localRun hy hc'.1
  obtain ⟨_, hslot, hjoin, _⟩ := AC.castAt_specU hr.localRun.toU hy hc'
  have hti : sp.slot (tr.time i) = s + 1 := hslot ▸ hs
  have ht : sp.ts (s + 1 : Nat) ≤ tr.time i := by
    exact (AC.ts_le_iff_le_slot sp (D.hrun.time_nonneg i) _).mpr
      (by change (s + 1 : Int) ≤ _; exact_mod_cast hti.ge)
  have hts := AC.ts_succ (sp := sp) s
  have hT : sp.ts s + 3 * sp.Δ < tr.time i := by linarith [sp.toParams.hΔ]
  have hacc' : AC.AcceptedBefore (tr.projAC.upTo (tr.time i)) y B
      (sp.ts s + 3 * sp.Δ) :=
    hacc.imp_right fun ⟨k, hk, hkt⟩ =>
      ⟨k, ACTrace.upTo_acceptAt.mpr ⟨hkt.le.trans hT.le, hk⟩, hkt⟩
  have hBt : B ∈ ℓ.frame.tree := by
    rcases hacc' with hg | ⟨k, hk, hkt⟩
    · obtain ⟨G, hGU, hGr, hGp⟩ :=
        AC.genesis_mem_of_callU sp hr.localRun.toU hy _ _ hc'.1
      obtain rfl : B = G := D.coherent.1 hBU hGU (hg.trans hGr.symm)
      obtain h | ⟨c, _, hcp⟩ := (Relation.ReflTransGen.cases_tail_iff _ _ _).mp hFB
      · exact h ▸ hΦ.rooted.1
      · exact absurd (hcp.2.2.symm.trans hGp) (Option.some_ne_none _)
    · have hki : k ≤ i := by
        by_contra h
        have := hr.localRun.time_mono (le_of_not_ge h)
        exact lt_irrefl _ (hT.trans (this.trans_lt hkt))
      exact AC.mem_tree_of_acceptAtU sp hr.localRun.toU hy hk hki hc'.1 hFB
  have hjp : AC.joined sp ((tr.projAC.upTo (tr.time i)).post i) (tr.time i) := by
    unfold AC.joined
    rw [AC.restartTime_of_castAtU hr.localRun.toU hy hc']
    exact hjoin
  have hrs : ∀ k ≤ i, ACTrace.RestartAt (A := AC.goldilocksAC sp _)
      (tr.projAC.upTo (tr.time i)) y k →
      tr.time k < AC.freeze sp e.msg.slot := by
    intro k hk hrc
    have h := (AC.joined_awakeU sp _ (H (tr.time i)) _ _ hr.localRun.toU
      y hy i ℓ hc'.1 hjp).2 k hk hrc
    change tr.time k ≤ sp.ts ((sp.slot (tr.time i) : Int) - 1) at h
    rw [hti] at h
    have he : (((s + 1 : Nat) : Int) - 1) = (s : Int) := by push_cast; ring
    rw [he] at h
    simp only [hs, AC.freeze, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    linarith [sp.toParams.hΔ]
  have hfz : AC.freeze sp e.msg.slot = sp.ts s + 3 * sp.Δ := by
    simp only [hs, AC.freeze, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  have hb := AC.readPoint_blockStamp_lt_of_acceptedBefore hr.localRun hr.vstart hy hc'
    hBt (by rwa [hfz]) hrs (by rw [hfz]; exact hT.le)
  exact ⟨hBt, Or.inl (by simpa only [hs] using hb)⟩

end Consensus.Goldilocks.Compose.Growing

end
