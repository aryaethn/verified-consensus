module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.UpTo

public section

/-! # Finite AC service retained in its historical universe -/

namespace Consensus.Goldilocks.AC.Growing

/-- Service retention uses time order and honesty, independently of initial state. -/
theorem ServiceWindowBefore.retain {FGP : Type} {sp : ACParams}
    {H : Time → Set (Fin sp.n)} {U : Set (Blk sp.n FGP)} {tr : GTrace sp FGP}
    {ini} (hr : Goldilocks.Growing.ACLocalRun (goldilocksAC sp FGP) H U tr ini)
    {a b d : Time} (h : ServiceWindowBefore H U a b tr) :
    AC.ServiceWindowBefore (H d) U a b (tr.upTo d) := by
  have hm := hr.time_mono
  refine ⟨?_, ?_⟩
  · intro x hx i v hsend hai y hy j ℓ hc hdb hdj
    obtain ⟨hid, hsend⟩ := (ACTrace.upTo_sendOrAdmit hm).mp hsend
    obtain ⟨hjd, hc⟩ := (Trace.upTo_callAt tr).mp hc
    rw [ACTrace.upTo_deadline hm hjd] at hdb hdj
    exact (upTo_messageServedBefore hm hjd).mpr
      (h.message x i v (hr.antitone hid hx) hsend hai y j ℓ
        (hr.antitone hjd hy) hc hdb hdj)
  · intro x hx i B hi hai y hy j ℓ hc hdb hdj hanc
    obtain ⟨hid, hi⟩ := (ACTrace.upTo_acceptAt (A := goldilocksAC sp FGP)).mp hi
    obtain ⟨hjd, hc⟩ := (Trace.upTo_callAt tr).mp hc
    rw [ACTrace.upTo_deadline hm hjd] at hdb hdj
    obtain ⟨k, hk, hacc, ht⟩ := h.relay x i B (hr.antitone hid hx) hi hai y j ℓ
      (hr.antitone hjd hy) hc hdb hdj hanc
    have hkd := (hm hk).trans hjd
    exact ⟨k, hk, (ACTrace.upTo_acceptAt (A := goldilocksAC sp FGP)).mpr ⟨hkd, hacc⟩,
      by rwa [ACTrace.upTo_deadline hm hkd]⟩

end Consensus.Goldilocks.AC.Growing

end
