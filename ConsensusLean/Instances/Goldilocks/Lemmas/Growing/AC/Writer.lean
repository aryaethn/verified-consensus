module
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.OnTick.Specific
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Vote.Specific
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Relay
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.DeclaredVoteTransfer
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Writer
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Agree.Opponents
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.PoolFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Service.Restarts
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Writer-pool transport between separately honest nodes -/

namespace Consensus.Goldilocks.AC.Growing

variable {FGP : Type} {sp : ACParams}
  {tr : GTrace sp FGP} {H : Time → Set (Fin sp.n)}
  {U : Set (Blk sp.n FGP)} {proposer : Nat → Fin sp.n}
  {ini : Fin sp.n → ACState sp.n}

private theorem cast_time_le {K : Set (Fin sp.n)}
    (hr : ACLocalRun (goldilocksAC sp FGP) K U tr ini) {y : Fin sp.n}
    (hy : y ∈ K) {i : Nat} {ℓ : ACLabel (goldilocksAC sp FGP)} {e : Em sp FGP}
    (hc : CastAt tr y i ℓ e) : tr.time i ≤ sp.ts (sp.slot (tr.time i)) + sp.Δ := by
  have hv : ∀ (A : ACState sp.n) (t : Time), (tryVote sp y A ℓ.frame t).2 ≠ [] →
      t ≤ sp.ts (sp.slot t) + sp.Δ := by
    intro A t h
    by_contra ht
    have hguard : ¬ joined sp A t ∨ A.votedSlot = sp.slot t ∨
        sp.ts (sp.slot t) + sp.Δ < t := Or.inr (Or.inr (lt_of_not_ge ht))
    simp only [AC.tryVote_emissions_eq, hguard, ite_true] at h
    exact h rfl
  have hΦ := (frameIn_of_callU hr.toU hy hc.1).1
  obtain ⟨hc, he⟩ := hc
  have hx := hr.exec i ℓ hc.2 (hc.1 ▸ hy)
  rw [hc.1] at hx
  have hne : ((goldilocksAC sp FGP).step y (tr.state y i) ℓ.frame (tr.time i)
      ℓ.call).2 ≠ [] := by rw [hx]; exact List.ne_nil_of_mem he
  generalize tr.state y i = A at hne
  generalize ℓ.call = c at hne
  cases c with
  | tick =>
    change (acOnTick sp y A ℓ.frame (tr.time i)).2 ≠ [] at hne
    exact (AC.acOnTick_vote_phase hne).2.le
  | proposal => exact absurd rfl hne
  | toFG => exact absurd rfl hne
  | message m => exact hv _ _ hne
  | block B => exact hv _ _ hne
  | restart =>
    change (acRestart sp y A ℓ.frame (tr.time i)).2 ≠ [] at hne
    exact absurd ((restart_state sp) FGP y A ℓ.frame (tr.time i) hΦ (hr.time_nonneg i)).1 hne

theorem writer_pool (hrun : ACRun proposer tr H U ini) {X : Fin sp.n} {i₀ s : Nat}
    (hX : X ∈ H (tr.time i₀)) {ℓX : ACLabel (goldilocksAC sp FGP)}
    (hupd : UpdateAt tr X i₀ s ℓX) {y : Fin sp.n} {i : Nat}
    (hy : y ∈ H (tr.time i)) {ℓ : ACLabel (goldilocksAC sp FGP)} {e : Em sp FGP}
    (hc : CastAt tr y i ℓ e) (hs : e.msg.slot = s + 1)
    (hsync : SyncACAt (goldilocksAC sp FGP) H U (sp.ts s) (tr.time i) tr)
    {k : Nat} (hk : k ≤ i) :
    ∀ v ∈ (tr.state y (k + 1)).pool s, v ∈ (tr.state X i₀).pool s ∨
      v.val ∈ equivocators {w | w ∈ (tr.state X i₀).pool s} := by
  have hr := hrun.localRun
  have hm := hr.time_mono
  have hry := hrun.upTo (hr.time_nonneg i)
  have hrX := hrun.upTo (hr.time_nonneg i₀)
  have hc' := upTo_castAt.mpr ⟨le_rfl, hc⟩
  have hup' := (upTo_updateAt hm).mpr ⟨le_rfl, hupd⟩
  have hΔ := sp.toParams.hΔ
  have hts : ∀ m : Nat, sp.ts (m + 1 : Nat) = sp.ts m + 4 * sp.Δ := fun m => by
    simp only [ACParams.ts]; push_cast; ring
  have hts₂ : sp.ts (s + 2 : Nat) = sp.ts s + 8 * sp.Δ := by
    simp only [ACParams.ts]; push_cast; ring
  obtain ⟨_, hys, hyj, _⟩ := castAt_specU hry.localRun.toU hy hc'
  have hsi : sp.slot (tr.time i) = s + 1 := hys.symm.trans hs
  have hrsy : ∀ j ≤ i, tr.RestartAt y j → tr.time j ≤ sp.ts s := by
    have hj' : joined sp ((tr.upTo (tr.time i)).post i) (tr.time i) := by
      unfold joined
      rw [restartTime_of_castAtU hry.localRun.toU hy hc']
      exact hyj
    intro j hj hjr
    have h := (AC.joined_awakeU sp FGP _ U _ hry.localRun.toU y hy i ℓ hc'.1 hj').2 j hj
      ((ACTrace.upTo_restartAt (A := goldilocksAC sp FGP)).mpr ⟨hm hj, hjr⟩)
    rwa [Trace.upTo_time, hsi, show ((s + 1 : Nat) : Int) - 1 = s by push_cast; ring] at h
  have hrsX : ∀ j ≤ i₀, tr.RestartAt X j → tr.time j ≤ sp.ts s := by
    intro j hj hjr
    exact Compose.update_restarts hrX.localRun hX hup' j hj
      ((ACTrace.upTo_restartAt (A := goldilocksAC sp FGP)).mpr ⟨hm hj, hjr⟩)
  intro v hv
  have hstate : (tr.upTo (tr.time i)).state y (k + 1) = tr.state y (k + 1) :=
    Trace.upTo_state tr y fun j hj => hm ((Nat.le_of_lt_succ hj).trans hk)
  have hv' := hstate.symm ▸ hv
  have hvs := state_pool_slotU sp hry.localRun.toU hrun.vstart hy (k + 1) s v hv'
  rcases pool_origin hry.localRun hrun.vstart hy (k + 1) v (hvs ▸ hv') with
    ⟨j, hj, hsend, _, hsl⟩ | ⟨j, hj, ℓj, hcj, hrj, _, B, hB, hvB⟩
  · obtain ⟨hjt, hsend⟩ := (ACTrace.upTo_sendOrAdmit hm).mp hsend
    have hsk : sp.ts s ≤ tr.time j :=
      (ts_le_iff_le_slot sp (hr.time_nonneg j) s).mpr (by rw [← hvs]; exact_mod_cast hsl)
    have hti : tr.time i ≤ sp.ts s + 5 * sp.Δ := by
      have h := cast_time_le hry.localRun hy hc'
      change tr.time i ≤ sp.ts (sp.slot (tr.time i)) + sp.Δ at h
      rw [hsi, hts] at h
      linarith
    have hrs : ∀ j' ≤ i₀, tr.RestartAt X j' → tr.time j' ≤ tr.time j :=
      fun j' hj' hrj' => (hrsX j' hj' hrj').trans hsk
    have hdl : tr.time j + sp.Δ ≤ tr.time i₀ := by rw [hupd.2.2.1]; linarith
    have hslot : ∀ t, tr.time j ≤ t → t < tr.time j + sp.Δ →
        (sp.slot t : Int) - 1 ≤ v.slot ∧ v.slot ≤ sp.slot t := by
      intro t h₁ h₂
      have ht : 0 ≤ t := (hr.time_nonneg j).trans h₁
      have ha := (ts_le_iff_le_slot sp ht s).mp (hsk.trans h₁)
      have hb : ¬ ((s + 2 : Nat) : Int) ≤ sp.slot t := fun h => by
        have h' := (ts_le_iff_le_slot sp ht _).mpr h
        rw [hts₂] at h'
        linarith
      omega
    have h := sync_forward hr hsync (hr.antitone hjt hy) hsend hsk hjt hX hupd.1 hrs hdl hslot
    rwa [hvs] at h
  · obtain ⟨hjt, hcj⟩ := (Trace.upTo_callAt tr).mp hcj
    have hcj' := (Trace.upTo_callAt tr).mpr ⟨hjt, hcj⟩
    have hBv := (frame_validPayloadU sp hry.localRun.toU hy hcj' B hB).1 v hvB
    have hBs := frame_slot_leU sp hry.localRun.toU hy hcj' B hB
    have htk := hrsy j ((Nat.le_of_lt_succ hj).trans hk) ⟨ℓj, hcj, hrj⟩
    have hnot : ¬ ((s + 1 : Nat) : Int) ≤ sp.slot (tr.time j) := fun h => by
      have h' := (ts_le_iff_le_slot sp (hr.time_nonneg j) _).mpr h
      rw [hts] at h'
      linarith
    change B.slot ≤ sp.slot (tr.time j) at hBs
    omega

theorem writer_merged (hrun : ACRun proposer tr H U ini) {X : Fin sp.n} {i₀ s : Nat}
    (hX : X ∈ H (tr.time i₀)) {ℓX : ACLabel (goldilocksAC sp FGP)}
    (hupd : UpdateAt tr X i₀ s ℓX) {y : Fin sp.n} {i : Nat}
    (hy : y ∈ H (tr.time i)) {ℓ : ACLabel (goldilocksAC sp FGP)} {e : Em sp FGP}
    (hc : CastAt tr y i ℓ e) (hs : e.msg.slot = s + 1)
    (hsync : SyncACAt (goldilocksAC sp FGP) H U (sp.ts s) (tr.time i) tr) :
    ∀ v ∈ (mergedVoteView sp e.readPoint ℓ.frame (s + 1)).votes, v.slot = s →
      v ∈ (tr.state X i₀).pool s ∨ v.val ∈ equivocators {w | w ∈ (tr.state X i₀).pool s} := by
  have hr := hrun.localRun
  have hm := hr.time_mono
  have hry := hrun.upTo (hr.time_nonneg i)
  have hc' := upTo_castAt.mpr ⟨le_rfl, hc⟩
  intro v hv hvs
  apply merged_declared_at_writer _ hvs hv
  intro w hw
  have hp := (readPoint_poolU hry.localRun.toU hy hc' hw).1
  have hstate : (tr.upTo (tr.time i)).state y (i + 1) = tr.state y (i + 1) :=
    Trace.upTo_state tr y fun j hj => hm (Nat.le_of_lt_succ hj)
  rw [hstate] at hp
  exact writer_pool hrun hX hupd hy hc hs hsync le_rfl w hp

end Consensus.Goldilocks.AC.Growing

end
