module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Prefix
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Healed
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Service.Restarts
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Trace
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.UpTo

public section

/-! # Finite service transported to a selected prefix -/

namespace Consensus.Goldilocks.Compose.Growing.SleepyKernel

open AC (ACParams Payload)

variable {sp : ACParams}
  {law : OnBlockLaw sp.toParams (Payload sp.n)}
  {labels : RunTrace.EventLabels (goldilocksNode sp)}
  {proposer : Nat → Fin sp.n}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp}
  {ini : Fin sp.n → (goldilocksNode sp).State} {d : Time}

theorem service_upTo
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    {ΔF b : Time} (h : SleepyServiceBefore tr H ΔF b) (hd : 0 ≤ d) :
    Compose.SleepyServiceBefore (tr.upTo d) (H d) ΔF (min b d) := by
  have hm := run.time_mono
  have anti : ∀ {t}, t ≤ d → H d ⊆ H t := fun ht => run.antitone ht
  have hsub := upTo_subset run hd
  refine ⟨h.deltaF, ?_⟩
  rw [RunTrace.upTo_projAC]
  refine ⟨fun x hx i v hv h0 y hy j ℓ hc hdb hdj => ?_,
    fun x hx i B hB h0 y hy j ℓ hc hdb hdj ha => ?_⟩
  · obtain ⟨hid, hv⟩ := (ACTrace.upTo_sendOrAdmit hm).mp hv
    obtain ⟨hjd, hc⟩ := (Trace.upTo_callAt _).mp hc
    rw [ACTrace.upTo_deadline hm hjd] at hdb hdj
    exact (AC.upTo_messageServedBefore hm hjd).2
      (h.message x i v (anti hid hx) hv h0 y j ℓ (anti hjd hy) hc (hdb.trans (min_le_left _ _))
        hdj)
  · obtain ⟨hid, hB⟩ := (ACTrace.upTo_acceptAt (tr := _)).mp hB
    obtain ⟨hjd, hc⟩ := (Trace.upTo_callAt _).mp hc
    rw [ACTrace.upTo_deadline hm hjd] at hdb hdj
    obtain ⟨k, hkj, hk, hkt⟩ := h.acRelay x i B (anti hid hx) hB h0 y j ℓ (anti hjd hy) hc
      (hdb.trans (min_le_left _ _)) hdj (ha.mono hsub)
    have hkd : tr.time k ≤ d := (hm hkj).trans hjd
    exact ⟨k, hkj, (ACTrace.upTo_acceptAt (tr := _)).mpr ⟨hkd, hk⟩,
      by rw [ACTrace.upTo_deadline hm hkd]; exact hkt⟩

theorem serviceFrom_acWindow_upTo
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    {ΔF a κ b : Time} (h : SleepyServiceFrom tr H ΔF a κ b) (hd : 0 ≤ d) :
    AC.ServiceWindowBefore (H d) ((tr.upTo d).HonestBlocks (H d)) a (min b d)
      (tr.upTo d).projAC := by
  have hm := run.time_mono
  have anti : ∀ {t}, t ≤ d → H d ⊆ H t := fun ht => run.antitone ht
  have hsub := upTo_subset run hd
  rw [RunTrace.upTo_projAC]
  refine ⟨fun x hx i v hv hai y hy j ℓ hc hdb hdj => ?_,
    fun x hx i B hB hai y hy j ℓ hc hdb hdj ha => ?_⟩
  · obtain ⟨hid, hv⟩ := (ACTrace.upTo_sendOrAdmit hm).mp hv
    obtain ⟨hjd, hc⟩ := (Trace.upTo_callAt _).mp hc
    rw [ACTrace.upTo_deadline hm hjd] at hdb hdj
    exact (AC.upTo_messageServedBefore hm hjd).2
      (h.message x i v (anti hid hx) hv hai y j ℓ (anti hjd hy) hc (hdb.trans (min_le_left _ _))
        hdj)
  · obtain ⟨hid, hB⟩ := (ACTrace.upTo_acceptAt (tr := _)).mp hB
    obtain ⟨hjd, hc⟩ := (Trace.upTo_callAt _).mp hc
    rw [ACTrace.upTo_deadline hm hjd] at hdb hdj
    obtain ⟨k, hkj, hk, hkt⟩ := h.acRelay x i B (anti hid hx) hB hai y j ℓ (anti hjd hy) hc
      (hdb.trans (min_le_left _ _)) hdj (ha.mono hsub)
    have hkd : tr.time k ≤ d := (hm hkj).trans hjd
    exact ⟨k, hkj, (ACTrace.upTo_acceptAt (tr := _)).mpr ⟨hkd, hk⟩,
      by rw [ACTrace.upTo_deadline hm hkd]; exact hkt⟩

theorem originBefore_of_upTo
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    {C : (goldilocksNode sp).Blk} {s i : Nat}
    (h : Compose.OriginBefore (tr.upTo d) (H d) C s i) : OriginBefore tr H C s i := by
  obtain ⟨x, hx, k, hk, CV, hO⟩ := Compose.originBefore_iff.1 h
  rw [RunTrace.upTo_projAC] at hO
  rcases hO with hO | hO
  · obtain ⟨hkd, hO⟩ := (AC.upTo_resultAt run.time_mono).mp hO
    exact originBefore_iff.2 ⟨x, k, CV, hk, run.antitone hkd hx, Or.inl hO⟩
  · obtain ⟨hkd, hO⟩ := (AC.upTo_optimisticLockAt run.time_mono).mp hO
    exact originBefore_iff.2 ⟨x, k, CV, hk, run.antitone hkd hx, Or.inr hO⟩

end Consensus.Goldilocks.Compose.Growing.SleepyKernel

end
