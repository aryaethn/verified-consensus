module
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.LockVeto
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.AC.Events
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.AC.CommitteeRun
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Provenance
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.SlowLock
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.Trivial
import ConsensusLean.Lemmas.Tactic.Linarith

public section

namespace Consensus.Goldilocks.AC

set_option backward.isDefEq.respectTransparency false in
/-- At an actual update, old locks use the preceding unlock, slow locks use
earlier confirmations, and fast locks use honest votes in the two possible
slots. A containing block universe permits reuse by a truncated trace. -/
theorem lock_roots_compatible_at_update
    {sp : ACParams} {FGP : Type} {proposer : Nat → Fin sp.n}
    {tr : GTrace sp FGP} {H : Set (Fin sp.n)} {U W : Set (Blk sp.n FGP)} {ini}
    (hr : ACRun proposer tr H U ini) (hW : Coherent W) (hsub : U ⊆ W)
    {y : Fin sp.n} {k u : Nat} (hy : y ∈ H)
    {ell : ACLabel (goldilocksAC sp FGP)} (hu : UpdateAt tr y k u ell)
    {P : Blk sp.n FGP} (hP : P ∈ W)
    (K : CommitteeDict sp.n) (hK : CommitteeP K tr H)
    (hf : ∀ s, u ≤ s → s ≤ u + 1 → 2 * (K.committee s ∩ Hᶜ).ncard < sp.committeeSize)
    (hselect : ∀ r ≤ k, ∀ lr, UpdateAt tr y r u lr →
      getConfirmation sp (tr.state y r) lr.frame u = some P)
    (hun : ∀ x ∈ H, ∀ j e, VoteAt tr x j e → e.msg.slot = u → e.msg.head = P.root)
    (hnext : ∀ x ∈ H, ∀ j e, VoteAt tr x j e → e.msg.slot = u + 1 → VoteExtends W e.msg P)
    (hold : ∀ l ∈ (tr.state y k).locks, l.slot < u →
      ∀ L ∈ W, L.root = l.block → Compatible W L P) :
    ∀ l ∈ (tr.state y k).locks,
      ∀ L ∈ W, L.root = l.block → Compatible W L P := by
  have hkt : tr.time k = sp.ts u + 6 * sp.Δ := hu.2.2.1
  have hslot : sp.slot (tr.time k) = u + 1 := by
    rw [hkt]
    apply slot_of_mem sp (u + 1)
    all_goals simp only [ACParams.ts]; push_cast; linarith [sp.toParams.hΔ]
  have down : ∀ {X Y}, Anc W X Y → Compatible W Y P → Compatible W X P := by
    rintro X Y hXY (h | h)
    · exact Or.inl (hXY.trans h)
    · exact anc_total hW hXY h
  intro l hl L hL hLr
  by_cases hlt : l.slot < u
  · exact hold l hl hlt L hL hLr
  have hle : l.slot ≤ u + 1 := by
    obtain ⟨r, hrk, D, horig, _⟩ :=
      lock_provenanceU hr.localRun.toU hr.vstart hy k l hl
    have hm := slot_mono sp (hr.localRun.time_nonneg r) (hr.localRun.time_mono hrk.le)
    rw [hslot] at hm
    rcases horig with ⟨CV, lr, A, _, hsl, _⟩ | ⟨lr, _, _, hrt, _⟩
    · omega
    · have hls := (ts_le_iff_le_slot sp (hr.localRun.time_nonneg r) (l.slot : Int)).1
        (show sp.ts l.slot ≤ tr.time r by rw [hrt]; linarith [sp.toParams.hΔ])
      omega
  cases hfast : l.fast
  · obtain ⟨r, hrk, D, ⟨lr, C, hup, hC, hD⟩, L₁, hL₁, hL₁r, hLD⟩ :=
      slow_lock_provenance hr.localRun hr.vstart hy k l hl hfast
    have hm := hr.localRun.time_mono hrk.le
    have hrt : tr.time r = sp.ts l.slot + 6 * sp.Δ := hup.2.2.1
    have hls : l.slot = u := by
      have := (ts_le_iff sp).1 (show sp.ts l.slot ≤ sp.ts u by linarith)
      omega
    rw [hls] at hup hC
    have hCP : C = P := Option.some.inj (hC.symm.trans (hselect r hrk.le lr hup))
    have hDP := (deepest_mem hD).1.1.2.2
    rw [hCP] at hDP
    have heq : L = L₁ := hW.1 hL (hsub hL₁) (hLr.trans hL₁r.symm)
    rw [← heq] at hLD
    exact Or.inl ((hLD.mono hsub).trans
      (hDP.mono (fun Q hQ => hsub ((frameIn_of_callAt hr.localRun hy hup.1).2 hQ))))
  · obtain ⟨r, hrk, D, CV, hfl, L₁, hL₁, hL₁r, hLD⟩ :=
      fast_lock_provenance hr.localRun hr.vstart hy k l hl hfast
    have heq : L = L₁ := hW.1 hL (hsub hL₁) (hLr.trans hL₁r.symm)
    rw [← heq] at hLD
    obtain ⟨x, hx, q, e, hv, hes, Q, hQ, hQr, hDQ⟩ :=
      fastLock_honest_vote hr K hK hy hfl (hf l.slot (by omega) hle)
    apply down (hLD.mono hsub)
    rcases (show l.slot = u ∨ l.slot = u + 1 by omega) with hls | hls
    · have hQP : Q = P := hW.1 (hsub hQ) hP
        (hQr.trans (hun x hx q e hv (hes.trans hls)))
      rw [hQP] at hDQ
      exact Or.inl (hDQ.mono hsub)
    · obtain ⟨Q', hQ', hQ'r, hPQ⟩ := hnext x hx q e hv (hes.trans hls)
      have hQQ' : Q = Q' := hW.1 (hsub hQ) hQ' (hQr.trans hQ'r.symm)
      rw [← hQQ'] at hPQ
      exact anc_total hW (hDQ.mono hsub) hPQ

end Consensus.Goldilocks.AC

end
