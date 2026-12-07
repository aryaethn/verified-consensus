module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.UpTo
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Trace

public section

/-! # AC service windows on a read prefix

Only time order, growing honesty and the global AC service are used.
The block universe is narrowed to the blocks held on the retained prefix.
-/

namespace Consensus.Goldilocks

variable {P : Params} {A : NodeAC P} {tr : RunTrace A}
  {H : Time → Set (Fin P.n)} {a d κ : Time}

/-- Restrict growing AC synchrony to the honest block universe of a read prefix. -/
theorem syncACAt_window_before (hm : Monotone tr.time) (ha : Antitone H)
    (hs : SyncACAt A H (tr.HonestBlocksAt H) a d tr.projAC) (hd0 : 0 ≤ d) :
    SyncACWindowBefore (H d) ((tr.upTo d).HonestBlocks (H d)) a d
      (tr.projAC.upTo d) := by
  constructor
  · intro x hx i m hsend hi y hy j ell hj ht hd
    obtain ⟨hid, hsend⟩ := (ACTrace.upTo_sendOrAdmit hm).mp hsend
    obtain ⟨hjd, hj⟩ := (Trace.upTo_callAt _).mp hj
    rw [ACTrace.upTo_deadline hm hjd] at ht hd
    obtain ⟨k, hkj, hik, hproc, hkt⟩ := hs.1 x i m (ha hid hx) hsend
      hi hid y j ell (ha hjd hy) hj hd
    have hkd : tr.time k ≤ d := (hm hkj).trans hjd
    exact ⟨k, hkj, hik, ACTrace.upTo_processAt.mpr ⟨hkd, hproc⟩,
      by rwa [ACTrace.upTo_deadline hm hkd]⟩
  · intro x hx i B hacc hi y hy j ell hj ht hd hF
    obtain ⟨hid, hacc⟩ := ACTrace.upTo_acceptAt.mp hacc
    obtain ⟨hjd, hj⟩ := (Trace.upTo_callAt _).mp hj
    rw [ACTrace.upTo_deadline hm hjd] at ht hd
    obtain ⟨k, hkj, hak, hkt⟩ := hs.2 x i B (ha hid hx) hacc hi hid y j ell
      (ha hjd hy) hj hd (hF.mono (RunTrace.honestBlocks_upTo_subset hm hd0))
    have hkd : tr.time k ≤ d := (hm hkj).trans hjd
    exact ⟨k, hkj, ACTrace.upTo_acceptAt.mpr ⟨hkd, hak⟩,
      by rwa [ACTrace.upTo_deadline hm hkd]⟩

/-- Restrict a global AC catch-up supplier without changing its strict snapshot bound. -/
theorem catchAC_window_before (hm : Monotone tr.time) (ha : Antitone H)
    (hc : ∀ x i B, x ∈ H (tr.time i) → tr.projAC.AcceptAt x i B → tr.time i < a →
      ∀ y j ℓ, y ∈ H (tr.time j) → tr.projAC.CallAt y j ℓ → a + κ ≤ tr.time j →
        Anc (tr.HonestBlocksAt H) ℓ.frame.F B →
        ∃ k ≤ j, tr.projAC.AcceptAt y k B ∧ tr.time k < a + κ)
    (hd0 : 0 ≤ d) :
    CatchACWindowBefore (tr.projAC.upTo d) (H d)
      ((tr.upTo d).HonestBlocks (H d)) a κ d := by
  constructor
  intro x hx i B hi hia y hy j ℓ hj ht hjd hF
  obtain ⟨hid, hi⟩ := ACTrace.upTo_acceptAt.mp hi
  obtain ⟨_, hj⟩ := (Trace.upTo_callAt _).mp hj
  obtain ⟨k, hkj, hk, hkt⟩ := hc x i B (ha hid hx) hi hia y j ℓ (ha hjd hy) hj ht
    (hF.mono (RunTrace.honestBlocks_upTo_subset hm hd0))
  exact ⟨k, hkj, ACTrace.upTo_acceptAt.mpr ⟨(hm hkj).trans hjd, hk⟩, hkt⟩

end Consensus.Goldilocks

end
