module
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Origin
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.ExpiryFloor
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Locks
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Actions
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Committee
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Proposal-start lock provenance from AC execution and proposal causality -/

namespace Consensus.Goldilocks.Healing

open AC (ACParams Payload)

variable {FGP : Type} {sp : ACParams} {proposer : Nat → Fin sp.n}
  {H : Set (Fin sp.n)} {tr : AC.GTrace sp FGP}
  {U : Set (AC.Blk sp.n FGP)} {ini : Fin sp.n → AC.ACState sp.n}

/-- Proposal causality excludes same-slot optimistic locks; later update
timing excludes regular locks at or above the proposal slot. -/
theorem stored_lock_lt_of_proposal_cut (hac : AC.ACRun proposer tr H U ini)
    {K : AC.CommitteeDict sp.n} (hPK : AC.CommitteeP K tr H)
    {s i : Nat} (hcs2 : 2 * (K.committee s ∩ Hᶜ).ncard < sp.committeeSize)
    (hz : proposer s ∈ H) (hti : tr.time i = sp.ts s)
    {l : AC.Lock} (hl : l ∈ (tr.state (proposer s) i).locks)
    (hcut : ∀ {y k ell e}, y ∈ H → AC.CastAt tr y k ell e → e.msg.slot = s → i < k) :
    l.slot < s := by
  have hr := hac.localRun
  have hΔ : 0 < sp.Δ := sp.toParams.hΔ
  by_contra hls
  have hreg : ∀ {r : Nat} {ellX : ACLabel (AC.goldilocksAC sp FGP)}, r < i →
      ¬ AC.UpdateAt tr (proposer s) r l.slot ellX := by
    intro r ellX hri hu
    have h1 := hr.time_mono hri.le
    have h2 : tr.time r = sp.ts l.slot + 6 * sp.Δ := hu.2.2.1
    have h3 : sp.ts s ≤ sp.ts l.slot := (AC.ts_le_iff sp).2
      (by exact_mod_cast not_lt.1 hls)
    linarith only [hti, hΔ, h1, h2, h3]
  obtain ⟨r, hri, D, horigin, -⟩ := AC.lock_provenanceU (hr := hr.toU) hac.vstart hz i l hl
  rcases horigin with ⟨CV, ello, A, hpt, hsl, hsel, -⟩ | ⟨ellX, hu⟩
  swap
  · exact hreg hri hu
  have h34 := AC.optimisticSelect_pass hsel
  change sp.slot (tr.time r) = _ at hsl
  have hrs : sp.slot (tr.time r) ≤ s := by
    have ht := AC.slot_mono sp (hr.time_nonneg r) ((hr.time_mono hri.le).trans hti.le)
    rwa [AC.slot_of_mem sp s le_rfl (by
      simp only [ACParams.ts]; push_cast; linarith only [hΔ])] at ht
  have hrs' : sp.slot (tr.time r) = s := by omega
  replace h34 : 3 * sp.committeeSize ≤ 4 * (AC.optimisticVoters sp A ello.frame s D).ncard := by
    rw [← hrs']; exact h34
  obtain ⟨x, ⟨v, hv, rfl, -⟩, hxH⟩ :
      ∃ x ∈ AC.optimisticVoters sp A ello.frame s D, x ∈ H := by
    obtain ⟨x, hx, hxK⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard
      (s := K.committee s ∩ Hᶜ) (t := AC.optimisticVoters sp A ello.frame s D) (by omega)
    refine ⟨x, hx, not_not.1 fun h => hxK ⟨?_, h⟩⟩
    obtain ⟨v, hv, rfl, -⟩ := hx
    exact hPK.2 _ hz r ello A hpt s v hv
  obtain ⟨hvs, j, hj, e, hvote, rfl⟩ := AC.optimisticPoint_pool_voteU hac.toU hz hpt hv hxH
  obtain ⟨ellv, hcv, hev⟩ := hvote
  have hafter := hcut hxH ⟨hcv, hev⟩ hvs
  clear * - hri hj hafter; omega

private theorem unlocked_live_preimage {Phi : AC.Frm sp.n FGP}
    (hPhi : FrameOK Phi) {L : Set AC.Lock} (hwf : AC.LocksWF sp L) {t : Time} {s : Int}
    {V : AC.View sp.n} {X : AC.Blk sp.n FGP}
    (hX : X ∈ AC.liveLockBlocks sp (AC.unlock sp L Phi t s V) Phi t) :
    ∃ l ∈ AC.liveLocks sp L Phi t, ∃ B ∈ Phi.tree, B.root = l.block ∧
      sp.slot t ≤ l.slot + sp.k ∧ Phi.Anc X B := by
  obtain ⟨l', ⟨l, hl, B, hB, hBr, heq⟩, E, hE, hEr, hlive, rfl⟩ :=
    AC.mem_liveLockBlocks_of_wf hPhi (hwf.unlock Phi t s V) hX
  have hs : l'.slot = l.slot := by
    rw [heq]; split_ifs <;> rfl
  refine ⟨l, hl, B, hB, hBr, hs ▸ hlive, ?_⟩
  have hEB : Phi.Anc E B := by
    rw [heq] at hEr
    split_ifs at hEr with hlt
    · have he : E = AC.unlockTarget sp Phi V s B :=
        hPhi.coherent.1 hE (AC.unlockTarget_anc sp hPhi V s hB).1 hEr
      rw [he]
      exact (AC.unlockTarget_anc sp hPhi V s hB).2
    · have he : E = B := hPhi.coherent.1 hE hB (hEr.trans hBr.symm)
      rw [he]
      exact .refl
  exact (AC.viableAncestor_anc hPhi hE).2.trans hEB

/-- An AC proposal start is the root or comes from an older pre-unlock
live lock. The geometric unlock preimage is independent of execution. -/
theorem actual_proposal_start_live_origin_of_cut (hac : AC.ACRun proposer tr H U ini)
    {K : AC.CommitteeDict sp.n} (hPK : AC.CommitteeP K tr H)
    {s₀ p i : Nat} (hcs2 : 2 * (K.committee p ∩ Hᶜ).ncard < sp.committeeSize)
    (hmargin : s₀ + sp.k ≤ p)
    {ell : ACLabel (AC.goldilocksAC sp FGP)} (hz : proposer p ∈ H)
    (hc : tr.CallAt (proposer p) i ell) (hti : tr.time i = sp.ts p)
    {d : DutyHead sp.n FGP (Payload sp.n)} {pay : Payload sp.n}
    (hd : (AC.acProposal sp (tr.state (proposer p) i) ell.frame (tr.time i)).2 = some (d, pay))
    (hcut : ∀ {y k ell e}, y ∈ H → AC.CastAt tr y k ell e → e.msg.slot = p → i < k) :
    d.start = ell.frame.F ∨
      ∃ l ∈ AC.liveLocks sp (tr.state (proposer p) i).locks ell.frame (tr.time i),
        s₀ ≤ l.slot ∧ l.slot < p ∧ ∃ B ∈ ell.frame.tree,
          B.root = l.block ∧ ell.frame.Anc d.start B := by
  have hr := hac.localRun
  have hPhi := (AC.frameIn_of_callAt hr hz hc).1
  obtain ⟨rfl, -⟩ := AC.acProposal_data hd
  apply Or.imp_right ?_ (AC.getAnchor_mem_union _ _).symm
  intro hlock
  obtain ⟨l, hl, B, hB, hBr, hlive, hstart⟩ :=
    unlocked_live_preimage hPhi (AC.locksWF_state hr hac.vstart hz i) hlock
  have hslot : sp.slot (tr.time i) = p := by
    rw [hti]
    exact AC.slot_of_mem sp p le_rfl (by
      simp only [ACParams.ts]; push_cast; linarith only [sp.toParams.hΔ])
  rw [hslot] at hlive
  obtain ⟨l₀, hl₀, hs, -⟩ := (AC.liveLocks_movesBack sp hPhi _ _ ) l hl
  have hold := stored_lock_lt_of_proposal_cut hac hPK hcs2 hz hti hl₀ hcut
  exact ⟨l, hl, by clear * - hmargin hlive; omega, by clear * - hs hold; omega, B, hB,
    hBr, hstart⟩

end Consensus.Goldilocks.Healing

end
