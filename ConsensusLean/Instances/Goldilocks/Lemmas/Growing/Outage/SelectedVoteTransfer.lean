module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.SelectedVoteOrder
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Transfer
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Persist.Vote
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Provenance
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Committee
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Honest
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Schedule
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.ReadPoint
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.DeclaredVoteTransfer
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.Trivial
import ConsensusLean.Lemmas.Tactic.Linarith

public section

namespace Consensus.Goldilocks.Compose.Growing

open AC (ACParams Payload Vote)

variable {sp : ACParams} {ι : Type} {Kfg : QuorumFamily ι sp.n}
  {law : OnBlockLaw sp.toParams (Payload sp.n)}
  {labels : RunTrace.EventLabels (goldilocksNode sp)} {horizon : Time}
  {tr : GoldilocksTrace sp} {H : Time → Set (Fin sp.n)} {proposer : Nat → Fin sp.n}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {ini : Fin sp.n → (goldilocksNode sp).State}
  (D : OutageLockPremisesWith Kfg law labels horizon tr H proposer dg ini)

include D

/-- Transport a counted batch to the receiving cut, retaining the ambient
honest-block universe and charging all merged voters at that cut. -/
theorem vote_extends_of_counted_batch_at_with
    {s : Nat} {y : Fin sp.n} {i : Nat} {ℓ : ACLabel (goldilocksNode sp)}
    {e : AC.Em sp (List (FG.Att sp.n))} (hy : y ∈ H (tr.time i))
    (hc : AC.CastAt tr.projAC y i ℓ e) (hs : e.msg.slot = s + 1)
    {B : AC.Blk sp.n (List (FG.Att sp.n))} (hviab : AC.ViableAtVote ℓ e (s + 1) B)
    {SX W : Set (Fin sp.n)} (hSXH : SX ⊆ H (tr.time i))
    (hSXv : ∀ x ∈ SX, ∃ j e', HVoteAt tr H x j e' ∧ e'.msg.slot = s)
    (hall : ∀ x ∈ SX, ∀ j e', HVoteAt tr H x j e' → e'.msg.slot = s →
      AC.VoteExtends (tr.HonestBlocksAt H) e'.msg B)
    (hW : ∀ x j e', HVoteAt tr H x j e' → x ∈ H (tr.time i) → e'.msg.slot = s → x ∈ W)
    (hWc : D.K.committee s ∩ (H (tr.time i))ᶜ ⊆ W) (hcount : W.ncard < 2 * SX.ncard)
    (hcarry : AC.CarryAt tr.projAC (tr.HonestBlocksAt H) y i e s
      {v | ∃ x ∈ SX, ∃ j e', HVoteAt tr H x j e' ∧ e'.msg = v ∧ v.slot = s})
    (hlocks : ∀ L ∈ AC.liveLockBlocks sp e.readPoint.locks ℓ.frame (tr.time i),
      Compatible (tr.HonestBlocksAt H) L B) :
    AC.VoteExtends (tr.HonestBlocksAt H) e.msg B := by
  have hd := D.hrun.time_nonneg i
  have hr := D.acRun.upTo hd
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
    exact hVoteAt_iff.mpr ⟨D.hrun.antitone hjd hx, hv⟩
  have hTK : AC.CommitteeTAt D.K tr.projAC H := by
    intro x k ell em hx hcast q v hv
    have hacr := D.acRun.upTo (D.hrun.time_nonneg k)
    have hb : ∀ j < k + 1, tr.time j ≤ tr.time k := fun j hj =>
      D.hrun.time_mono (Nat.lt_succ_iff.mp hj)
    have hcast' := AC.upTo_castAt.mpr (And.intro le_rfl hcast)
    have hpool : ∀ a, ∀ w ∈ em.readPoint.pool a, w.slot = a := fun a w hw =>
      AC.state_pool_slotU _ hacr.localRun.toU hacr.vstart hx (k + 1) a w
        (AC.readPoint_poolU hacr.localRun.toU hx hcast' hw).1
    have hmem : ∀ w ∈ em.readPoint.pool v.slot, w.val = v.val →
        v.val ∈ D.K.committee v.slot := by
      intro w hw hwv
      have hp := (AC.readPoint_poolU hacr.localRun.toU hx hcast' hw).1
      rw [Trace.upTo_state tr.projAC x hb] at hp
      exact hwv ▸ D.facts.hP.1 (tr.time k) x hx (k + 1) hb _ w hp
    rcases AC.merged_declared_backing_at_vote_slot hpool hv with h | ⟨w, hw, _, _, _, hwv, _⟩
    · exact hmem v h rfl
    · exact hmem w hw hwv
  apply Compose.vote_extends_of_counted_batch hr hy hc' hs hviab hSXH
    (fun x hx => by
      obtain ⟨j, e', hv, hes⟩ := hSXv x hx
      exact ⟨j, e', AC.upTo_voteAt.mpr
        ⟨(vote_cut_lt_with D hv hes hti).1.le.trans hti, (hVoteAt_iff.mp hv).2⟩, hes⟩)
    (fun x hx j e' hv hes => hall x hx j e' (hvote x j e' (hSXH hx) hv) hes)
    ?_ hcount ?_ hlocks
  · rintro w ⟨v, hv, rfl⟩
    have hvs := AC.merged_vote_slotU hr.localRun.toU hr.vstart hy hc' v hv
    by_cases hw : v.val ∈ H (tr.time i)
    · obtain ⟨j, _, e', hv', he'⟩ := AC.honest_merged_voteU hr.toU hy hc' hv hw
      exact hW _ j e' (hvote _ j e' hw hv') hw (he' ▸ hvs)
    · exact hWc ⟨hvs ▸ hTK y i ℓ e hy hc s v hv, hw⟩
  · refine ⟨⟨hcarry.awake, le_rfl⟩, hcarry.joined, ?_, ?_⟩
    · intro v hv
      obtain ⟨x, hx, j, e', hv, hev, hvs⟩ := hv
      obtain ⟨Hv, hHv, hHvr, hacc⟩ :=
        hcarry.heads v ⟨x, hx, j, e', hvote x j e' (hSXH hx) hv, hev, hvs⟩
      refine ⟨Hv, hHv, hHvr, fun X hX => ?_⟩
      exact (hacc X hX).imp_right fun ⟨k, hk, hkT⟩ =>
        ⟨k, ACTrace.upTo_acceptAt.mpr ⟨hkT.le.trans hT, hk⟩, hkT⟩
    · rintro v ⟨x, hx, j, e', hv, hev, hvs⟩
      exact hcarry.holds v ⟨x, hx, j, e', hvote x j e' (hSXH hx) hv, hev, hvs⟩

/-- Later-slot voters form a counted batch at the receiving vote's cut. -/
theorem vote_extends_of_batch_at_with
    {b : Time} {σ₀ : Nat} (hBK : CommitteeBoundsFrom tr H D.K σ₀ b)
    {s : Nat} (hs₀ : σ₀ ≤ s) {y : Fin sp.n}
    {i : Nat} {ℓ : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hy : y ∈ H (tr.time i)) (hc : AC.CastAt tr.projAC y i ℓ e)
    (hs : e.msg.slot = s + 1) (hib : tr.time i ≤ b)
    {B : AC.Blk sp.n (List (FG.Att sp.n))} (hviab : AC.ViableAtVote ℓ e (s + 1) B)
    (hall : ∀ x j e', j < i → HVoteAt tr H x j e' → e'.msg.slot = s →
      AC.VoteExtends (tr.HonestBlocksAt H) e'.msg B)
    (hcarry : AC.CarryAt tr.projAC (tr.HonestBlocksAt H) y i e s
      {v | ∃ x j e', HVoteAt tr H x j e' ∧ e'.msg = v ∧ v.slot = s})
    (hlocks : ∀ L ∈ AC.liveLockBlocks sp e.readPoint.locks ℓ.frame (tr.time i),
      Compatible (tr.HonestBlocksAt H) L B) :
    AC.VoteExtends (tr.HonestBlocksAt H) e.msg B := by
  have hr := D.acRun.upTo (D.hrun.time_nonneg i)
  have hc' := AC.upTo_castAt.mpr (And.intro le_rfl hc)
  have hsl := (AC.castAt_specU hr.localRun.toU hy hc').2.1
  have hti : sp.ts ((s + 1 : Nat) : Int) ≤ tr.time i := by
    rw [hs] at hsl
    change s + 1 = sp.slot (tr.time i) at hsl
    exact (AC.ts_le_iff_le_slot sp (D.hrun.time_nonneg i) _).mpr
      (by exact_mod_cast hsl.le)
  have hti' : tr.time i ≤ sp.ts ((s + 1 : Nat) : Int) + sp.Δ :=
    hs ▸ (Compose.cast_head_fcRoot hr.localRun hr.vstart hy hc').2
  refine vote_extends_of_counted_batch_at_with D hy hc hs hviab
    (SX := VotersAt tr H s (tr.time i))
    (W := VotersAt tr H s (tr.time i) ∪ (D.K.committee s ∩ (H (tr.time i))ᶜ))
    (fun x hx => (votersAt_iff.mp hx).1)
    (fun _ hx => (votersAt_iff.mp hx).2)
    (fun x _ j e' hv hes => hall x j e' (vote_cut_lt_with D hv hes hti).2 hv hes)
    (fun _ j e' hv hx hes => Or.inl (votersAt_iff.mpr ⟨hx, j, e', hv, hes⟩))
    (fun _ hx => Or.inr hx) ?_ ?_ hlocks
  · have hts := AC.ts_succ (sp := sp) s
    have hcount := faults_lt_voters_with D hBK hs₀
      (by linarith [sp.toParams.hΔ]) hib (by linarith [sp.toParams.hΔ])
    have := Set.ncard_union_le (VotersAt tr H s (tr.time i))
      (D.K.committee s ∩ (H (tr.time i))ᶜ)
    omega
  · exact ⟨hcarry.awake, hcarry.joined,
      fun v ⟨x, _, j, e', hv, hev, hvs⟩ => hcarry.heads v ⟨x, j, e', hv, hev, hvs⟩,
      fun v ⟨x, _, j, e', hv, hev, hvs⟩ => hcarry.holds v ⟨x, j, e', hv, hev, hvs⟩⟩

end Consensus.Goldilocks.Compose.Growing

end
