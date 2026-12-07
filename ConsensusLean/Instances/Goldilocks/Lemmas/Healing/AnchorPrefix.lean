module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AnchorPrefixKernel
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Locks
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Actions
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.RegularBase
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.DrainProposal
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.ExpiryFloor
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Committee

public section

/-! # Finite proposal-anchor prefix suppliers

The actual proposal cut precedes honest votes of its slot. Its stored locks
therefore have older labels, without a settled-phase premise. -/

namespace Consensus.Goldilocks.Healing

open AC (ACParams Payload gbar)

variable {sp : ACParams}
  {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {H : Set (Fin sp.n)} {tr : GoldilocksTrace sp} {ini : Fin sp.n → (goldilocksNode sp).State}

/-- At the actual proposal start, expiry and proposal causality put every
non-root anchor in the warm older-label range. The returned lock is the
pre-unlock live lock. -/
theorem actual_proposal_start_live_origin (hrun : GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr) {K : AC.CommitteeDict sp.n}
    (hPK : AC.CommitteeP K tr.projAC H)
    {s₀ p i : Nat} (hp : 1 ≤ p) (hcs2 : 2 * (K.committee p ∩ Hᶜ).ncard < sp.committeeSize)
    (hmargin : s₀ + sp.k ≤ p)
    {ell : ACLabel (goldilocksNode sp)} (hz : proposer p ∈ H)
    (hc : tr.projAC.CallAt (proposer p) i ell) (hcall : ell.call = .proposal)
    (hti : tr.time i = sp.ts p)
    {d : DutyHead sp.n (List (FG.Att sp.n)) (Payload sp.n)} {pay : Payload sp.n}
    (hd : (AC.acProposal sp (tr.projAC.state (proposer p) i) ell.frame (tr.time i)).2 =
      some (d, pay)) :
    d.start = ell.frame.F ∨
      ∃ l ∈ AC.liveLocks sp (tr.projAC.state (proposer p) i).locks ell.frame (tr.time i),
        s₀ ≤ l.slot ∧ l.slot < p ∧ ∃ B ∈ ell.frame.tree,
          B.root = l.block ∧ ell.frame.Anc d.start B :=
  actual_proposal_start_live_origin_of_cut (Compose.goldilocks_ac_projection_from hrun hnc)
    hPK hcs2 hmargin hz hc hti hd
    (fun hy hv hs => proposal_cut_lt hrun hnc hz hc hcall hti hp hy hv hs)

/-- Actual pre-unlock live locks have genuine selection origins. Retain
the selected candidate, rather than an update-call-only residue. -/
theorem live_lock_selection_origin (hrun : GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr) {x : Fin sp.n} (hx : x ∈ H) {i : Nat}
    {ell : ACLabel (goldilocksNode sp)} (hc : tr.projAC.CallAt x i ell)
    {l : AC.Lock}
    (hl : l ∈ AC.liveLocks sp (tr.projAC.state x i).locks ell.frame (tr.time i))
    {B : AC.Blk sp.n (List (FG.Att sp.n))} (hB : B ∈ ell.frame.tree)
    (hBr : B.root = l.block) :
    ∃ a < i, ∃ ellw D, tr.projAC.CallAt x a ellw ∧ D ∈ ellw.frame.tree ∧
      Anc (tr.HonestBlocks H) B (ellw.frame.viableAncestor D) ∧
      ((∃ CV, AC.FastUpdateAt tr.projAC x a l.slot D CV) ∨
        AC.SlowLockAt tr.projAC x a l.slot D ∨
        ∃ CV, AC.OptimisticLockAt tr.projAC x a l.slot D CV) := by
  have hr := (Compose.goldilocks_ac_projection_from hrun hnc).localRun
  have hPhi := AC.frameIn_of_callAt hr hx hc
  obtain ⟨l₀, hl₀, E, hE, hEr, -, heq⟩ := hl
  have hs : l.slot = l₀.slot := by rw [heq]
  have hBE : ell.frame.Anc B E := by
    have he : B = ell.frame.viableAncestor E := hPhi.1.coherent.1 hB
      (AC.viableAncestor_anc hPhi.1 hE).1 (hBr.trans (congrArg AC.Lock.block heq))
    rw [he]
    exact (AC.viableAncestor_anc hPhi.1 hE).2
  obtain ⟨a, hai, ellw, D, ha, hD, ho, M, hM, hMr, hMA⟩ :=
    AC.lock_selection_candidate_provenance hr hrun.vstart hx i l₀ hl₀
  have he : M = E := hr.coherent.1 hM (hPhi.2 hE) (hMr.trans hEr.symm)
  rw [← hs] at ho
  refine ⟨a, hai, ellw, D, ha, hD, (Anc.mono hPhi.2 hBE).trans (he ▸ hMA), ?_⟩
  rcases ho with ⟨_, CV, hf | hop⟩ | ⟨_, hslow⟩
  · exact Or.inl ⟨CV, hf⟩
  · exact Or.inr (Or.inr ⟨CV, hop⟩)
  · exact Or.inr (Or.inl hslow)

/-- At an actual honest call, every ToFG candidate is compatible with any
other candidate of that same read. Candidacy itself is not inferred here. -/
theorem toFG_candidates_compatible_at_call (hrun : GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr) {y : Fin sp.n} (hy : y ∈ H) {i : Nat}
    {ell : ACLabel (goldilocksNode sp)} (hc : tr.projAC.CallAt y i ell)
    {P : AC.Blk sp.n (List (FG.Att sp.n))}
    (hP : P ∈ AC.toFGCandidates sp (tr.projAC.state y i) ell.frame (tr.time i)) :
    ∀ C ∈ AC.toFGCandidates sp (tr.projAC.state y i) ell.frame (tr.time i),
      Compatible (tr.HonestBlocks H) C P := by
  have hr := (Compose.goldilocks_ac_projection_from hrun hnc).localRun
  have hPhi := AC.frameIn_of_callAt hr hy hc
  obtain ⟨Phi, t, hreach, _, hok⟩ := Compose.pre_reachable hr hy hc
  obtain ⟨hin, _, hinv⟩ := AC.lockInv_of_reachable hr.coherent (hrun.vstart y) hreach
  have hinv' := hinv.callOK hr.coherent hin hok
  have hlock {B : AC.Blk sp.n (List (FG.Att sp.n))}
      (hB : B ∈ AC.toFGCandidates sp (tr.projAC.state y i) ell.frame (tr.time i)) :
      B ∈ AC.liveLockBlocks sp (tr.projAC.state y i).locks ell.frame (tr.time i) := by
    obtain ⟨hv, l, hl, hr, _⟩ := hB
    exact ⟨hv.1, l, hl, hr⟩
  intro C hC
  exact (hinv'.liveBlocks_chain hr.coherent hPhi.1 hPhi.2 C (hlock hC) P (hlock hP)).elim
    (fun h => Or.inl (Anc.mono hPhi.2 h)) (fun h => Or.inr (Anc.mono hPhi.2 h))

/-- The raw fast selection's block is no newer than its lock label. An
honest counted head supplies the bound even when the selection is optimistic. The counted voters
are members of the slot-`j` committee (P), fewer than half of whose members are faulty. -/
theorem fast_selection_slot_le (hrun : GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr) {K : AC.CommitteeDict sp.n}
    (hPK : AC.CommitteeP K tr.projAC H)
    {x : Fin sp.n} (hx : x ∈ H) {a j : Nat}
    {D : AC.Blk sp.n (List (FG.Att sp.n))} {CV : Set (AC.Vote sp.n)}
    (ho : AC.FastLockAt tr.projAC x a j D CV)
    (hcs2 : 2 * (K.committee j ∩ Hᶜ).ncard < sp.committeeSize) : D.slot ≤ j := by
  have hac := Compose.goldilocks_ac_projection_from hrun hnc
  obtain ⟨y, hy, i, e, hv, hs, W, hW, hWr, hDW⟩ :=
    AC.fastLock_honest_vote hac K hPK hx ho hcs2
  obtain ⟨W', hW', hW'r, hWs⟩ := AC.honest_headU hac.toU hy hv
  obtain rfl : W' = W := hac.localRun.coherent.1 hW' hW (hW'r.trans hWr.symm)
  exact (Anc.slot_le hac.localRun.coherent hDW).1.trans (hWs.trans_eq hs)

/-- The fresh lock remains a ToFG candidate at the adjacent read once its
full-frame viability and unchanged viable ancestor have been transported. -/
theorem fresh_lock_toFG_candidate {A : AC.ACState sp.n}
    {Phi : AC.Frm sp.n (List (FG.Att sp.n))} {P : AC.Blk sp.n (List (FG.Att sp.n))}
    {u : Nat} {t : Time} (hv : P ∈ Phi.viableTree Phi.tree)
    (hva : Phi.viableAncestor P = P)
    {e : Nat} (hl : (⟨P.root, u, true, e⟩ : AC.Lock) ∈ A.locks) (he : u + 2 ≤ e)
    (ht : t = sp.ts (u + 1 : Nat) + 2 * sp.Δ) :
    P ∈ AC.toFGCandidates sp A Phi t := by
  have hslot : sp.slot t = u + 1 := by
    rw [ht]
    apply AC.slot_of_mem sp (u + 1)
    all_goals simp only [ACParams.ts]; push_cast; linarith [sp.toParams.hΔ]
  refine ⟨hv, ⟨P.root, u, true, e⟩, ?_, rfl, rfl, ?_⟩
  · refine ⟨⟨P.root, u, true, e⟩, hl, P, hv.1, rfl, ?_, ?_⟩
    · change sp.slot t ≤ e
      rw [hslot]
      omega
    · simp only [hva]
  · change sp.slot t ≤ u + 2
    rw [hslot]
    omega

end Consensus.Goldilocks.Healing

end
