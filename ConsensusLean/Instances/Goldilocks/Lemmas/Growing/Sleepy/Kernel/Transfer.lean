module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Lift
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Transfer
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Persist.Vote
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Emission
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Schedule
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Honest
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.Trivial
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Vote transfer in the retained historical block universe -/

namespace Consensus.Goldilocks.Compose.Growing.SleepyKernel

open AC (ACParams Vote Payload)

variable {sp : ACParams} {proposer : Nat → Fin sp.n}
  {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp}
  {law : OnBlockLaw sp.toParams (Payload sp.n)}
  {labels : RunTrace.EventLabels (goldilocksNode sp)}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {ini}

theorem vote_cut_lt
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    {x : Fin sp.n} {j : Nat} {e : AC.Em sp (List (FG.Att sp.n))}
    (hv : HVoteAt tr H x j e) {s : Nat} (hes : e.msg.slot = s)
    {i : Nat} (hi : sp.ts ((s + 1 : Nat) : Int) ≤ tr.time i) :
    tr.time j < sp.ts ((s + 1 : Nat) : Int) ∧ j < i := by
  obtain ⟨hx, ℓ, hc⟩ := hVoteAt_iff.mp hv
  have hr := hac.upTo (hac.localRun.time_nonneg j)
  have h := (AC.castAt_specU hr.localRun.toU hx
    (AC.upTo_castAt.mpr ⟨le_rfl, hc⟩)).2.1
  rw [hes] at h
  change s = sp.slot (tr.time j) at h
  have hlt : tr.time j < sp.ts ((s + 1 : Nat) : Int) := lt_of_not_ge fun hge => by
    have hge' := (AC.ts_le_iff_le_slot sp (hac.localRun.time_nonneg j) _).mp hge
    change ((s + 1 : Nat) : Int) ≤ (sp.slot (tr.time j) : Int) at hge'
    omega
  exact ⟨hlt, lt_of_not_ge fun hij =>
    absurd (hac.localRun.time_mono hij) (not_le.mpr (hlt.trans_le hi))⟩

theorem vote_extends_of_counted_batch_at
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    {K : AC.CommitteeDict sp.n} (hTK : AC.CommitteeTAt K tr.projAC H)
    {s : Nat} {y : Fin sp.n} {i : Nat} {ℓ : ACLabel (goldilocksNode sp)}
    {e : AC.Em sp (List (FG.Att sp.n))} (hy : y ∈ H (tr.time i))
    (hc : AC.CastAt tr.projAC y i ℓ e) (hs : e.msg.slot = s + 1)
    {B : AC.Blk sp.n (List (FG.Att sp.n))} (hviab : AC.ViableAtVote ℓ e (s + 1) B)
    {SX W : Set (Fin sp.n)} (hSXH : SX ⊆ H (tr.time i))
    (hSXv : ∀ x ∈ SX, ∃ j e', HVoteAt tr H x j e' ∧ e'.msg.slot = s)
    (hall : ∀ x ∈ SX, ∀ j e', HVoteAt tr H x j e' → e'.msg.slot = s →
      AC.VoteExtends (tr.HonestBlocksAt H) e'.msg B)
    (hW : ∀ x j e', HVoteAt tr H x j e' → x ∈ H (tr.time i) → e'.msg.slot = s → x ∈ W)
    (hWc : K.committee s ∩ (H (tr.time i))ᶜ ⊆ W) (hcount : W.ncard < 2 * SX.ncard)
    (hcarry : AC.CarryAt tr.projAC (tr.HonestBlocksAt H) y i e s
      {v | ∃ x ∈ SX, ∃ j e', HVoteAt tr H x j e' ∧ e'.msg = v ∧ v.slot = s})
    (hlocks : ∀ L ∈ AC.liveLockBlocks sp e.readPoint.locks ℓ.frame (tr.time i),
      Compatible (tr.HonestBlocksAt H) L B) :
    AC.VoteExtends (tr.HonestBlocksAt H) e.msg B := by
  have hd := hac.localRun.time_nonneg i
  have hr := hac.upTo hd
  have hc' := AC.upTo_castAt.mpr (And.intro le_rfl hc)
  have hsl := (AC.castAt_specU hr.localRun.toU hy hc').2.1
  have hti : sp.ts ((s + 1 : Nat) : Int) ≤ tr.time i := by
    rw [hs] at hsl
    change s + 1 = sp.slot (tr.time i) at hsl
    exact (AC.ts_le_iff_le_slot sp hd _).mpr (by exact_mod_cast hsl.le)
  have hT : sp.ts s + 3 * sp.Δ ≤ tr.time i := by
    have := AC.ts_succ (sp := sp) s
    linarith [sp.toParams.hΔ]
  have hvote : ∀ x j e', x ∈ H (tr.time i) →
      AC.VoteAt (tr.projAC.upTo (tr.time i)) x j e' → HVoteAt tr H x j e' := by
    intro x j e' hx hv
    obtain ⟨hjd, hv⟩ := AC.upTo_voteAt.mp hv
    exact hVoteAt_iff.mpr ⟨hac.localRun.antitone hjd hx, hv⟩
  apply Compose.vote_extends_of_counted_batch hr hy hc' hs hviab hSXH
    (fun x hx => by
      obtain ⟨j, e', hv, hes⟩ := hSXv x hx
      exact ⟨j, e', AC.upTo_voteAt.mpr
        ⟨(vote_cut_lt hac hv hes hti).1.le.trans hti, (hVoteAt_iff.mp hv).2⟩, hes⟩)
    (fun x hx j e' hv hes => hall x hx j e' (hvote x j e' (hSXH hx) hv) hes)
    ?_ hcount ?_ hlocks
  · rintro w ⟨v, hv, rfl⟩
    have hvs := AC.merged_vote_slotU hr.localRun.toU hr.vstart hy hc' v hv
    by_cases hw : v.val ∈ H (tr.time i)
    · obtain ⟨j, _, e', hv', he'⟩ := AC.honest_merged_voteU hr.toU hy hc' hv hw
      exact hW _ j e' (hvote _ j e' hw hv') hw (he' ▸ hvs)
    · exact hWc ⟨hvs ▸ hTK y i ℓ e hy hc s v hv, hw⟩
  · refine ⟨⟨hcarry.awake, le_rfl⟩, hcarry.joined, ?_, ?_⟩
    · rintro v ⟨x, hx, j, e', hv, hev, hvs⟩
      obtain ⟨Hv, hHv, hHvr, hacc⟩ :=
        hcarry.heads v ⟨x, hx, j, e', hvote x j e' (hSXH hx) hv, hev, hvs⟩
      refine ⟨Hv, hHv, hHvr, fun X hX => ?_⟩
      exact (hacc X hX).imp_right fun ⟨k, hk, hkT⟩ =>
        ⟨k, ACTrace.upTo_acceptAt.mpr ⟨hkT.le.trans hT, hk⟩, hkT⟩
    · rintro v ⟨x, hx, j, e', hv, hev, hvs⟩
      exact hcarry.holds v ⟨x, hx, j, e', hvote x j e' (hSXH hx) hv, hev, hvs⟩

theorem faults_lt_voters
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (calendar : TickCalendar labels)
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    {K : AC.CommitteeDict sp.n} (hKB : CommitteeFacts tr H K)
    {b : Time} {σ₀ : Nat} (hBK : CommitteeBoundsFrom tr H K σ₀ b) {s : Nat} {d : Time}
    (hs : σ₀ ≤ s) (h1 : sp.ts s + sp.Δ ≤ d) (hdb : d ≤ b) (h6 : d ≤ sp.ts s + 6 * sp.Δ) :
    (K.committee s ∩ (H d)ᶜ).ncard < (VotersAt tr H s d).ncard := by
  refine (hBK.slotK s d hs h1 hdb h6).trans_le
    (Set.ncard_le_ncard (fun y ⟨hyK, hyH, hw, hj⟩ => ?_) (Set.toFinite _))
  have h0 : 0 ≤ sp.ts s + sp.Δ := by
    have := sp.toParams.hΔ
    simp only [ACParams.ts]
    positivity
  have hy := run.antitone h1 hyH
  obtain ⟨k, e, hv, hes, _⟩ := vote_of_awake_joined_at run calendar hac hy
    (fun i hi => (hKB.hGate _ h0 y hy i hi s).mpr hyK) hw
    ((projAC_joinedAt_iff run.time_nonneg y _).mpr hj)
  exact votersAt_iff.mpr ⟨hyH, k, e, hv, hes⟩

theorem vote_extends_of_batch_at
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (calendar : TickCalendar labels)
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    {K : AC.CommitteeDict sp.n} (hKB : CommitteeFacts tr H K)
    {b : Time} {σ₀ : Nat} (hBK : CommitteeBoundsFrom tr H K σ₀ b) {s : Nat}
    (hs₀ : σ₀ ≤ s) {y : Fin sp.n} {i : Nat} {ℓ : ACLabel (goldilocksNode sp)}
    {e : AC.Em sp (List (FG.Att sp.n))}
    (hy : y ∈ H (tr.time i)) (hc : AC.CastAt tr.projAC y i ℓ e) (hs : e.msg.slot = s + 1)
    (hib : tr.time i ≤ b) {B : AC.Blk sp.n (List (FG.Att sp.n))}
    (hviab : AC.ViableAtVote ℓ e (s + 1) B)
    (hall : ∀ x j e', j < i → HVoteAt tr H x j e' → e'.msg.slot = s →
      AC.VoteExtends (tr.HonestBlocksAt H) e'.msg B)
    (hcarry : AC.CarryAt tr.projAC (tr.HonestBlocksAt H) y i e s
      {v | ∃ x j e', HVoteAt tr H x j e' ∧ e'.msg = v ∧ v.slot = s})
    (hlocks : ∀ L ∈ AC.liveLockBlocks sp e.readPoint.locks ℓ.frame (tr.time i),
      Compatible (tr.HonestBlocksAt H) L B) :
    AC.VoteExtends (tr.HonestBlocksAt H) e.msg B := by
  have hr := hac.upTo (run.time_nonneg i)
  have hc' := AC.upTo_castAt.mpr (And.intro le_rfl hc)
  have hsl := (AC.castAt_specU hr.localRun.toU hy hc').2.1
  have hti : sp.ts ((s + 1 : Nat) : Int) ≤ tr.time i := by
    rw [hs] at hsl
    change s + 1 = sp.slot (tr.time i) at hsl
    exact (AC.ts_le_iff_le_slot sp (run.time_nonneg i) _).mpr (by exact_mod_cast hsl.le)
  have hti' : tr.time i ≤ sp.ts ((s + 1 : Nat) : Int) + sp.Δ :=
    hs ▸ (Compose.cast_head_fcRoot hr.localRun hr.vstart hy hc').2
  refine vote_extends_of_counted_batch_at hac (committeeTAt hKB run hac) hy hc hs hviab
    (SX := VotersAt tr H s (tr.time i))
    (W := VotersAt tr H s (tr.time i) ∪ (K.committee s ∩ (H (tr.time i))ᶜ))
    (fun x hx => (votersAt_iff.mp hx).1)
    (fun _ hx => (votersAt_iff.mp hx).2)
    (fun x _ j e' hv hes => hall x j e' (vote_cut_lt hac hv hes hti).2 hv hes)
    (fun _ j e' hv hx hes => Or.inl (votersAt_iff.mpr ⟨hx, j, e', hv, hes⟩))
    (fun _ hx => Or.inr hx) ?_ ?_ hlocks
  · have hts := AC.ts_succ (sp := sp) s
    have hcount := faults_lt_voters run calendar hac hKB hBK hs₀
      (by linarith [sp.toParams.hΔ]) hib (by linarith [sp.toParams.hΔ])
    have := Set.ncard_union_le (VotersAt tr H s (tr.time i))
      (K.committee s ∩ (H (tr.time i))ᶜ)
    omega
  · exact ⟨hcarry.awake, hcarry.joined,
      fun v ⟨x, _, j, e', hv, hev, hvs⟩ => hcarry.heads v ⟨x, j, e', hv, hev, hvs⟩,
      fun v ⟨x, _, j, e', hv, hev, hvs⟩ => hcarry.holds v ⟨x, j, e', hv, hev, hvs⟩⟩

end Consensus.Goldilocks.Compose.Growing.SleepyKernel
end
