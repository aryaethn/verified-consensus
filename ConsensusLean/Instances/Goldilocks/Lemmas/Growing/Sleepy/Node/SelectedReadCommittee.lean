module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.SelectedReadTiming
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Actions
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Restart
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.HandlerFields
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Provenance
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Carry
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Selected committee votes

Vote existence uses the selected calendar's actual AC tick, not its offset.
-/

namespace Consensus.Goldilocks.Generic

open AC (ACParams Payload)

/-- Joinedness at a time bounds every preceding honest AC prestate's restart time. -/
theorem selected_joined_prestate {sp : ACParams} {FGP : Type}
    {T : AC.GTrace sp FGP} {H : Set (Fin sp.n)} {U : Set (AC.Blk sp.n FGP)}
    {proposer : Nat → Fin sp.n} {ini} (hrun : AC.ACRun proposer T H U ini)
    {y : Fin sp.n} (hy : y ∈ H) {t : Time} (hj : AC.JoinedAt T y t)
    (i : Nat) (hi : T.time i ≤ t) : AC.joined sp (T.state y i) t := by
  have hr := hrun.localRun
  unfold AC.joined
  induction i with
  | zero =>
    change (T.init y).restartTime ≤ _
    rw [hr.init y hy]
    obtain ⟨m, hm⟩ := hrun.vstart y
    rw [hm]
    exact bot_le
  | succ i ih =>
    have hi' : T.time i ≤ t := (hr.time_mono (Nat.le_succ i)).trans hi
    have ih := ih hi'
    by_cases hn : ∃ ell, T.CallAt y i ell
    · obtain ⟨ell, hc⟩ := hn
      rw [T.state_succ_of_call hc]
      have he := hr.exec i ell hc.2 (hc.1 ▸ hy)
      rw [hc.1] at he
      by_cases hR : ell.call = .restart
      · have hs := AC.restart_state sp FGP y (T.state y i) ell.frame (T.time i)
          (AC.frameIn_of_callAt hr hy hc).1 (hr.time_nonneg i)
        rw [hR] at he
        change AC.acRestart sp y _ _ _ = _ at he
        have hs := hs.2.2.2.2.2.1
        rw [he] at hs
        rw [hs]
        exact WithBot.coe_le_coe.mpr (hj i ⟨ell, hc, hR⟩ hi')
      · have hs := AC.step_restartTime y (T.state y i) ell.frame (T.time i) ell.call hR
        rw [he] at hs
        rwa [hs]
    · rwa [T.state_succ_of_not fun ell hc => hn ⟨ell, hc⟩]

private theorem tick_votes {sp : ACParams} {FGP : Type} (self : Fin sp.n)
    (A : AC.ACState sp.n) (Phi : AC.Frm sp.n FGP) {t : Time}
    (hj : AC.joined sp A t) (ht : t = sp.ts (sp.slot t) + sp.Δ)
    (hm : A.mayVote (sp.slot t) = true) :
    A.votedSlot = sp.slot t ∨ ∃ e ∈ (AC.acOnTick sp self A Phi t).2,
      e.msg.slot = sp.slot t := by
  rw [AC.acOnTick_emissions_eq, ite_eq_left ⟨hj, ht⟩]
  unfold AC.tryVote
  have hlate : ¬ t < sp.ts (sp.slot t) + sp.Δ := not_lt.mpr ht.ge
  simp only [hlate, false_and, hm, ↓reduceIte]
  split_ifs with h
  · rcases h with h | h | h
    · exact absurd hj h
    · exact Or.inl h
    · exact absurd ht h.ne'
  all_goals exact Or.inr ⟨_, List.mem_singleton_self _, rfl⟩

/-- An awake joined selected-calendar participant actually votes by the slot's
vote deadline. No outage result or read support is assumed. -/
theorem selected_vote_of_awake_joined
    {sp : ACParams} {tr : GoldilocksTrace sp} {H : Time → Set (Fin sp.n)}
    {law : OnBlockLaw sp.toParams (Payload sp.n)}
    {labels : RunTrace.EventLabels (goldilocksNode sp)} {proposer : Nat → Fin sp.n}
    {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
    {ini : Fin sp.n → (goldilocksNode sp).State}
    {ownOrigin : Fin sp.n → Nat → AC.Blk sp.n (List (FG.Att sp.n)) → Prop}
    (hrun : Growing.LocalRunWith law labels proposer dg H (fun v => v.val) tr ini ownOrigin)
    (hcal : Compose.TickCalendar labels)
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    {y : Fin sp.n} {s : Nat} (hy : y ∈ H (sp.ts s + sp.Δ))
    (hmay : ∀ i, (∀ q < i, tr.time q ≤ sp.ts s + sp.Δ) →
      (tr.state y i).ac.mayVote s = true)
    (hw : tr.awake y (sp.ts s + sp.Δ))
    (hj : AC.JoinedAt tr.projAC y (sp.ts s + sp.Δ)) :
    ∃ k e, y ∈ H (tr.time k) ∧ AC.VoteAt tr.projAC y k e ∧
      e.msg.slot = s ∧ tr.time k ≤ sp.ts s + sp.Δ := by
  have hΔ := sp.toParams.hΔ
  have hd : (0 : Time) ≤ sp.ts s + sp.Δ := by simp only [ACParams.ts]; positivity
  have hr := hac.upTo hd
  have hslot : sp.slot (sp.ts s + sp.Δ) = s :=
    AC.slot_of_mem sp s (by linarith) (by simp only [ACParams.ts]; push_cast; linarith)
  obtain ⟨j, hg⟩ := hrun.tick_of_awake y _ hy hd
    (Dvd.intro (4 * (s : Int) + 1) (by simp only [ACParams.ts]; ring)) hw
  obtain ⟨k, _, ell, hc, he, ht⟩ := selected_tick_ac_call hcal hg
  have hcp := (Trace.upTo_callAt_of_le tr.projAC ht.le).mpr hc
  have hb : ∀ q < k, tr.time q ≤ sp.ts s + sp.Δ :=
    fun q hq => (hrun.time_mono hq.le).trans ht.le
  have hs := selected_read_ac_state hrun hd hb hy
  have hmv : ((tr.projAC.upTo (sp.ts s + sp.Δ)).state y k).mayVote s = true := by
    rw [hs]
    exact hmay k hb
  have hjp : AC.JoinedAt (tr.projAC.upTo (sp.ts s + sp.Δ)) y (sp.ts s + sp.Δ) :=
    fun r hr hrt => hj r (ACTrace.upTo_restartAt.mp hr).2 hrt
  have hjo := selected_joined_prestate hr hy hjp k ht.le
  have hex := hr.localRun.exec k ell hcp.2 (hcp.1 ▸ hy)
  rw [hcp.1, he] at hex
  have hem := congrArg Prod.snd hex
  change (AC.acOnTick sp y _ ell.frame (tr.time k)).2 = ell.emits at hem
  rw [ht] at hem
  rcases tick_votes y _ ell.frame hjo (by rw [hslot]) (by rwa [hslot]) with hv | ⟨e, hev, hes⟩
  · rw [hslot] at hv
    rcases AC.cast_of_votedSlotU hr.localRun.toU hr.vstart hy k s hv with
      ⟨q, _, e, hv, hes⟩ | hfalse
    · obtain ⟨hqt, hv⟩ := AC.upTo_voteAt.mp hv
      exact ⟨q, e, hrun.antitone hqt hy, hv, hes, hqt⟩
    · exact absurd (hmv.symm.trans hfalse) (by decide)
  · have hv : AC.VoteAt (tr.projAC.upTo (sp.ts s + sp.Δ)) y k e :=
      ⟨ell, hcp, hem ▸ hev⟩
    obtain ⟨hkt, hv⟩ := AC.upTo_voteAt.mp hv
    exact ⟨k, e, hrun.antitone hkt hy, hv, by rwa [hslot] at hes, hkt⟩

end Consensus.Goldilocks.Generic

end
