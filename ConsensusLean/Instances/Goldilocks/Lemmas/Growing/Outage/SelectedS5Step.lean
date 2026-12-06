module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.SelectedLo
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.SelectedVoteTransfer
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.SelectedMono
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.SelectedS5Walk
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.Projection
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Persist.Vote
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Basic
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Trace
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

private theorem holder_ready {x : Fin sp.n} (hx : x ∈ D.A₀)
    (hcall : ∃ y i, y ∈ H (tr.time i) ∧ tr.IsCall y i ∧
      sp.ts D.r + sp.Δ ≤ tr.time i) :
    tr.awake x (sp.ts D.r + sp.Δ) ∧ AC.JoinedAt tr.projAC x (sp.ts D.r + sp.Δ) := by
  have hΔ : 0 < sp.Δ := sp.toParams.hΔ
  have hrk := D.hrk
  have hj := ts_le_ts (sp := sp) (show D.j₀ ≤ D.r - 1 by omega)
  have hmK := ts_le_ts (sp := sp) hrk.2
  have hm1 : sp.ts (D.r - 1 : Nat) + 4 * sp.Δ = sp.ts D.r := by
    simp only [ACParams.ts]; rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hz := D.hzc (sp.ts D.r + sp.Δ) (by linarith) hcall
  refine ⟨D.hA₀awake x hx _ (by linarith [D.ha]) hz, ?_⟩
  apply (Compose.projAC_joinedAt_iff D.hrun.time_nonneg x _).mp
  intro k hk hkt
  have hslot : sp.slot (sp.ts D.r + sp.Δ) = D.r :=
    AC.slot_of_mem sp D.r (by linarith) (by simp only [ACParams.ts]; push_cast; linarith)
  change 0 < sp.slot (sp.ts D.r + sp.Δ) ∧
    tr.time k ≤ sp.toParams.slotTime (sp.slot (sp.ts D.r + sp.Δ) - 1)
  rw [hslot, sp.slotTime_eq]
  refine ⟨by omega, ?_⟩
  have := (D.hA₀join x hx k hk (hkt.trans hz)).trans D.ha
  have h' : sp.ts (D.r - 1 : Nat) = 4 * sp.Δ * ((D.r - 1 : Nat) : Int) := rfl
  rw [← h']
  linarith

/-- The selected inner cut induction: every restored honest vote extends the
protected prefix, using the earlier slot's carried batch in the Lo case. -/
theorem outage_s5_inner_at_with
    (hS : ∀ y, ReceiverServiceAfterAt H (tr.HonestBlocksAt H) D.b₁ y tr.projAC)
    (i : Nat) (hinv : OutageLockInvWith D i) :
    ∀ k ≤ i, ∀ y e, HVoteAt tr H y k e → D.r < e.msg.slot →
      AC.VoteExtends (tr.HonestBlocksAt H) e.msg D.P := by
  have hrun := D.hrun
  have hΔ : 0 < sp.Δ := sp.toParams.hΔ
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro hki y e hv hrs
  obtain ⟨q, hs⟩ : ∃ q, e.msg.slot = q + 1 := ⟨e.msg.slot - 1, by omega⟩
  have hrq : D.r ≤ q := by omega
  have hinvk := hinv.mono hki
  obtain ⟨hy, ℓ, hc⟩ := hVoteAt_iff.mp hv
  have hcast : AC.CastAt tr.projAC y k ℓ e := hc
  have hd := hrun.time_nonneg k
  have hr := D.acRun.upTo hd
  have hc' := AC.upTo_castAt.mpr (And.intro le_rfl hcast)
  have hcallk : tr.IsCall y k := ⟨_, projAC_callAt.mp hcast.1⟩
  have hsl := (AC.castAt_specU hr.localRun.toU hy hc').2.1
  change e.msg.slot = sp.slot (tr.time k) at hsl
  obtain ⟨hΦ, hΦU⟩ := AC.frameIn_of_callAt hr.localRun hy hc'.1
  have hfr := (hrun.cutLaw y k _ (projAC_callAt.mp hcast.1) hy).1
  have hFℓ : ℓ.frame.F = (tr.state y k).fg.F := by rw [hfr]; rfl
  have hL := readPoint_liveLockBlocks_compatible_at_with D hinvk hy hcast
    (show 0 < sp.slot (tr.time k) by rw [← hsl]; omega) .refl
  have htk1 : sp.ts e.msg.slot ≤ tr.time k := by
    rw [hsl]; exact (AC.ts_le_iff_le_slot sp hd _).mpr le_rfl
  have htk' := (cast_head_fcRoot_at_with D hy hcast).2
  rw [hs] at htk1 htk'
  have hts : sp.ts (q + 1 : Nat) = sp.ts q + 4 * sp.Δ := by
    simp only [ACParams.ts]; push_cast; ring
  have hg : D.b₁ ≤ sp.ts q + sp.Δ := by
    have := ts_le_ts (sp := sp) hrq
    linarith [D.hr.1]
  by_cases hPF : Anc (tr.HonestBlocksAt H) D.P (tr.state y k).fg.F
  · obtain ⟨⟨Hd, hHd, hHdr, _⟩, _⟩ := cast_head_fcRoot_at_with D hy hcast
    exact ⟨Hd, hΦU hHd, hHdr, hPF.trans (hFℓ ▸ Anc.mono hΦU (hΦ.rooted.2 Hd hHd))⟩
  have hFP := (hinvk.caches_at_call le_rfl hy hcallk).1.resolve_right hPF
  by_cases hHi : HiAt tr H D.P y k
  · exact vote_extends_of_hi_at_with D hinvk hy hcast hHi hL
  have hcarry : ∀ SX : Set (Fin sp.n), (∀ x ∈ SX, ∀ j e', HVoteAt tr H x j e' →
      e'.msg.slot = q → AC.VoteExtends (tr.HonestBlocksAt H) e'.msg D.P) →
      AC.CarryAt tr.projAC (tr.HonestBlocksAt H) y k e q
        {v | ∃ x ∈ SX, ∃ j e', HVoteAt tr H x j e' ∧ e'.msg = v ∧ v.slot = q} := by
    intro SX hall
    refine carryAt_after_at_with D (hS y) hg hy hcast hs fun v hv' => ?_
    obtain ⟨x, hx, j, e', hve, rfl, hvs⟩ := hv'
    obtain ⟨Hd, hHd, hHdr, hPHd⟩ := hall x hx j e' hve hvs
    exact ⟨x, j, e', hve, rfl, hvs, Hd, hHd, hHdr, hFℓ ▸ hFP.trans hPHd⟩
  have hviab : (∃ x j e', HVoteAt tr H x j e' ∧ e'.msg.slot = q ∧
      AC.VoteExtends (tr.HonestBlocksAt H) e'.msg D.P) → AC.ViableAtVote ℓ e (q + 1) D.P :=
    viable_at_vote_of_lo_at_with D hinvk hy (hS y) hcast hs hrq hHi hFP
  rcases hrq.lt_or_eq with hrq' | rfl
  · have hall : ∀ x j e', j < k → HVoteAt tr H x j e' → e'.msg.slot = q →
        AC.VoteExtends (tr.HonestBlocksAt H) e'.msg D.P := fun x j e' hjk hve hvs =>
      ih j hjk (by omega) x e' hve (by omega)
    have hBK := D.hBK (tr.time k) ⟨y, k, hy, hcallk, le_rfl⟩
    have hcount := faults_lt_voters_with D hBK (s := q) (d := tr.time k)
      (Nat.zero_le _) (by linarith) le_rfl (by linarith)
    obtain ⟨x, hx⟩ := Set.nonempty_of_ncard_ne_zero (Nat.zero_lt_of_lt hcount).ne'
    obtain ⟨_, j, e', hve, hvs⟩ := votersAt_iff.mp hx
    have hjk := (vote_cut_lt_with D hve hvs htk1).2
    exact vote_extends_of_batch_at_with D hBK (Nat.zero_le _) hy hcast hs le_rfl
      (hviab ⟨x, j, e', hve, hvs, hall x j e' hjk hve hvs⟩) hall
      (by
        have h := hcarry Set.univ fun x _ j e' hve hvs =>
          hall x j e' (vote_cut_lt_with D hve hvs htk1).2 hve hvs
        simpa only [Set.mem_univ, true_and] using h) hL
  · have hσ := D.hσ
    have hrk := D.hrk
    have hrK := ts_le_ts (sp := sp) hrk.2
    have hkz : tr.time k ≤ D.z := D.hzc _ (by linarith) ⟨y, k, hy, hcallk, le_rfl⟩
    have hA₀k : D.K.committee D.r ∩ D.A₀ ⊆ H (tr.time k) := fun x hx =>
      hrun.antitone hkz (D.hA₀ hx.2)
    have hall : ∀ x ∈ D.K.committee D.r ∩ D.A₀, ∀ j e', HVoteAt tr H x j e' →
        e'.msg.slot = D.r → AC.VoteExtends (tr.HonestBlocksAt H) e'.msg D.P :=
      fun x hx j e' hve hvs =>
        hinvk.votes x j (vote_cut_lt_with D hve hvs htk1).2 e' hve (by omega) (by omega)
          (Or.inr hx.2)
    have hcallr : ∃ x i, x ∈ H (tr.time i) ∧ tr.IsCall x i ∧
        sp.ts D.r + sp.Δ ≤ tr.time i := ⟨y, k, hy, hcallk, by linarith⟩
    have hco := D.hopponentsK D.r (by omega) hrk.2
      (by obtain ⟨x, i, hx, hc, ht⟩ := hcallr; exact ⟨x, i, hx, hc, by linarith⟩)
    have hSXv : ∀ x ∈ D.K.committee D.r ∩ D.A₀, ∃ j e', HVoteAt tr H x j e' ∧
        e'.msg.slot = D.r := by
      intro x hx
      obtain ⟨haw, hjn⟩ := holder_ready D hx.2 hcallr
      have hxr := hrun.antitone
        (D.hzc (sp.ts D.r + sp.Δ) (by linarith) hcallr) (D.hA₀ hx.2)
      obtain ⟨j, e', hve, hvs, _⟩ := vote_of_awake_joined_at_with D hxr hx.1 haw hjn
      exact ⟨j, e', hve, hvs⟩
    have hW : ∀ x j e', HVoteAt tr H x j e' → x ∈ H (tr.time k) → e'.msg.slot = D.r →
        x ∈ D.K.committee D.r ∩ (D.A₀ ∪ ((H D.z)ᶜ ∪ D.W)) := by
      intro x j e' hve _ hvs
      obtain ⟨hxj, ℓ', hcj⟩ := hVoteAt_iff.mp hve
      have hrj := D.acRun.upTo (hrun.time_nonneg j)
      have hcj' := AC.upTo_castAt.mpr (And.intro le_rfl hcj)
      have hsp := AC.castAt_specU hrj.localRun.toU hxj hcj'
      have hmay := AC.mayVote_of_castAt hrj.localRun hxj hcj'
      have hstate := projAC_stateWith (hrun.upTo (hrun.time_nonneg j)).toLocalRun hxj j
      have ht : ∀ a < j, tr.time a ≤ tr.time j := fun _ ha => hrun.time_mono ha.le
      rw [RunTrace.upTo_projAC, Trace.upTo_state tr.projAC x ht,
        Trace.upTo_state tr x ht] at hstate
      rw [Trace.upTo_state tr.projAC x ht, hstate] at hmay
      have hxK := (D.facts.hGate (tr.time j) (hrun.time_nonneg j) x hxj j
        (fun _ hk => hrun.time_mono hk.le) e'.msg.slot).1 hmay
      refine ⟨hvs ▸ hxK, ?_⟩
      have hslot : e'.msg.slot = sp.slot (tr.time j) := hsp.2.1
      have htj : sp.ts D.r ≤ tr.time j := by
        rw [← hvs, hslot]
        exact (AC.ts_le_iff_le_slot sp (hrun.time_nonneg j) _).mpr le_rfl
      have hjr := ts_le_ts (sp := sp) (show D.j₀ ≤ D.r by omega)
      by_cases hxz : x ∈ H D.z
      · rcases D.hawake x (tr.time j) (by linarith [D.ha])
          ((hrun.time_mono (vote_cut_lt_with D hve hvs htk1).2.le).trans hkz) hxz
          (hrun.awake_of_call x j hxj ⟨_, projAC_callAt.mp hcj.1⟩) with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl hxz)
    have hWc : D.K.committee D.r ∩ (H (tr.time k))ᶜ ⊆
        D.K.committee D.r ∩ (D.A₀ ∪ ((H D.z)ᶜ ∪ D.W)) := fun x hx =>
      ⟨hx.1, Or.inr (Or.inl fun hxz => hx.2 (hrun.antitone hkz hxz))⟩
    have hcount : (D.K.committee D.r ∩ (D.A₀ ∪ ((H D.z)ᶜ ∪ D.W))).ncard <
        2 * (D.K.committee D.r ∩ D.A₀).ncard := by
      rw [Set.inter_union_distrib_left]
      have := Set.ncard_union_le (D.K.committee D.r ∩ D.A₀)
        (D.K.committee D.r ∩ ((H D.z)ᶜ ∪ D.W))
      omega
    obtain ⟨x, hx⟩ := Set.nonempty_of_ncard_ne_zero (Nat.zero_lt_of_lt hco).ne'
    obtain ⟨j, e', hve, hvs⟩ := hSXv x hx
    exact vote_extends_of_counted_batch_at_with D hy hcast hs
      (hviab ⟨x, j, e', hve, hvs, hall x hx j e' hve hvs⟩) hA₀k hSXv hall hW hWc hcount
      (hcarry (D.K.committee D.r ∩ D.A₀) hall) hL

/-- Compatibility after the lock lifetime follows from the restored vote walk. -/
theorem outage_s5_step_at_with
    (hS : ∀ y, ReceiverServiceAfterAt H (tr.HonestBlocksAt H) D.b₁ y tr.projAC)
    (i : Nat) (hinv : OutageLockInvWith D i) {y : Fin sp.n}
    {e : AC.Em sp (List (FG.Att sp.n))} (hv : HVoteAt tr H y i e)
    (hs : D.j₀ + sp.k < e.msg.slot) : VoteCompat (tr.HonestBlocksAt H) e.msg D.P := by
  have hrk := D.hrk
  exact (outage_s5_inner_at_with D hS i hinv i le_rfl y e hv (by omega)).voteCompat

/-- All restored honest votes extend the protected prefix. -/
theorem restored_votes_extend_at_with
    (hS : ∀ y, ReceiverServiceAfterAt H (tr.HonestBlocksAt H) D.b₁ y tr.projAC)
    (hinv : ∀ i, OutageLockInvWith D i) :
    ∀ y k e, HVoteAt tr H y k e → D.r < e.msg.slot →
      AC.VoteExtends (tr.HonestBlocksAt H) e.msg D.P :=
  fun y k e hv hs => outage_s5_inner_at_with D hS k (hinv k) k le_rfl y e hv hs

end Consensus.Goldilocks.Compose.Growing

end
