module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Defs
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.UpTo
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Prefix
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Healed
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Service.Restarts
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Trace
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.UpTo
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.CatchProjection
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Handlers
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.Projection
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.Deadline

public section

/-! # Finite sleepy service over selected event pairing -/

namespace Consensus.Goldilocks.Compose.Growing.SleepyKernel
open AC (ACParams Payload)

variable {sp : ACParams} {law : OnBlockLaw sp.toParams (Payload sp.n)}
  {labels : RunTrace.EventLabels (goldilocksNode sp)} {proposer : Nat → Fin sp.n}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {ini : Fin sp.n → (goldilocksNode sp).State}

theorem accept_next_at (hp : EventPairing labels)
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    {y : Fin sp.n} {i : Nat} {B : (goldilocksNode sp).Blk}
    (hy : y ∈ H (tr.time i)) (hc : tr.AcceptAt y i B) :
    ∃ ℓ : ACLabel (goldilocksNode sp), tr.CallAt y (i + 1) (.ac ℓ) ∧
      ℓ.call = .block B ∧ tr.time (i + 1) = tr.time i := by
  obtain ⟨ℓ, hc', hb, ht⟩ := accept_nextWith hp
    (run.upTo (run.time_nonneg i)).toLocalRun hy
    ((Trace.upTo_callAt_of_le _ le_rfl).mpr hc)
  exact ⟨ℓ, ((Trace.upTo_callAt _).mp hc').2, hb, ht⟩

theorem acBlock_prev_at (hp : EventPairing labels)
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    {y : Fin sp.n} {i : Nat} {ℓ : ACLabel (goldilocksNode sp)} {B : (goldilocksNode sp).Blk}
    (hy : y ∈ H (tr.time i)) (hc : tr.CallAt y i (.ac ℓ)) (hb : ℓ.call = .block B) :
    ∃ q, i = q + 1 ∧ tr.AcceptAt y q B ∧ tr.time q = tr.time i := by
  obtain ⟨q, hq, hc', ht⟩ := acBlock_prevWith hp
    (run.upTo (run.time_nonneg i)).toLocalRun hy
    ((Trace.upTo_callAt_of_le _ le_rfl).mpr hc) hb
  exact ⟨q, hq, ((Trace.upTo_callAt _).mp hc').2, ht⟩

theorem acRelayBefore (hp : EventPairing labels)
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini) {b : Time}
    (relay : ∀ x i B, x ∈ H (tr.time i) → tr.AcceptAt x i B → 0 ≤ tr.time i →
      ∀ y j, y ∈ H (tr.time j) → tr.IsCall y j → tr.deadline y j (tr.time i) sp.Δ ≤ b →
        tr.deadline y j (tr.time i) sp.Δ ≤ tr.time j →
        Anc (tr.HonestBlocksAt H) (tr.state y j).fg.F B →
        tr.BlockAcceptedBy y j (tr.time i) B)
    {x : Fin sp.n} {i : Nat} {B : (goldilocksNode sp).Blk} (hx : x ∈ H (tr.time i))
    (hacc : tr.projAC.AcceptAt x i B) (hai : 0 ≤ tr.time i)
    {y : Fin sp.n} {j : Nat} {ℓ : ACLabel (goldilocksNode sp)} (hy : y ∈ H (tr.time j))
    (hc : tr.projAC.CallAt y j ℓ) (hdb : tr.projAC.deadline y j (tr.time i) ≤ b)
    (hdl : tr.projAC.deadline y j (tr.time i) ≤ tr.time j)
    (hanc : Anc (tr.HonestBlocksAt H) ℓ.frame.F B) :
    ∃ k ≤ j, tr.projAC.AcceptAt y k B ∧ tr.time k < tr.projAC.deadline y k (tr.time i) := by
  apply acRelayAt_of_trace run.antitone run.time_mono
    (fun hy hc hb => acBlock_prev_at hp run hy hc hb)
    (fun hy hc => accept_next_at hp run hy hc)
    (fun hy hc => by rw [(run.cutLaw _ _ _ (projAC_callAt.mp hc) hy).1]; rfl)
    hx hacc hy hc hanc
  intro k hki hx' hk hj hF
  rw [← hki]
  exact relay x k B hx' hk (hki ▸ hai) y j hy hj
    (by rw [hki, ← projAC_deadline]; exact hdb)
    (by rw [hki, ← projAC_deadline]; exact hdl) hF

theorem sleepyServiceBefore_of_message_relay_at (hp : EventPairing labels)
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini) {b : Time}
    (message : ∀ x i v, x ∈ H (tr.time i) → tr.projAC.SendOrAdmit x i v → 0 ≤ tr.time i →
      ∀ y j ℓ, y ∈ H (tr.time j) → tr.projAC.CallAt y j ℓ →
        tr.projAC.deadline y j (tr.time i) ≤ b → tr.projAC.deadline y j (tr.time i) ≤ tr.time j →
        AC.MessageServedBefore tr.projAC y j (tr.time i) v)
    (relay : ∀ x i B, x ∈ H (tr.time i) → tr.AcceptAt x i B → 0 ≤ tr.time i →
      ∀ y j, y ∈ H (tr.time j) → tr.IsCall y j → tr.deadline y j (tr.time i) sp.Δ ≤ b →
        tr.deadline y j (tr.time i) sp.Δ ≤ tr.time j →
        Anc (tr.HonestBlocksAt H) (tr.state y j).fg.F B →
        tr.BlockAcceptedBy y j (tr.time i) B) : SleepyServiceBefore tr H sp.Δ b := by
  refine ⟨sp.toParams.hΔ, message, ?_, relay⟩
  intro x i B hx hacc hai y j ℓ hy hc hdb hdl hanc
  exact acRelayBefore hp run relay hx hacc hai hy hc hdb hdl hanc

variable {d : Time}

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
