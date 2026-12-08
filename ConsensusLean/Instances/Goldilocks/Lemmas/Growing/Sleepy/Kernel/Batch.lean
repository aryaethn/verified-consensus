module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Lift
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Service
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.UpTo
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Service.BatchWindow
import ConsensusLean.Lemmas.Tactic.Linarith

public section

namespace Consensus.Goldilocks.Compose.Growing.SleepyKernel
open AC (ACParams Payload)

/-- Selected and stock executions transport an honest vote to an update through
the same AC window theorem, retaining the original historical block universe. The update itself
may be after the service bound `b`; only the slot's vote delivery `t_s + 2Δ` must be within it. -/
theorem honest_vote_at_update_by
    {sp : ACParams} {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp}
    {law : OnBlockLaw sp.toParams (Payload sp.n)}
    {labels : RunTrace.EventLabels (goldilocksNode sp)} {proposer : Nat → Fin sp.n}
    {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
    {ini : Fin sp.n → (goldilocksNode sp).State} {ΔF a κ b : Time}
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (acRun : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    (hsync : SleepyServiceFrom tr H ΔF a κ b)
    {y : Fin sp.n} {i s : Nat} {ℓ : ACLabel (goldilocksNode sp)}
    (hy : y ∈ H (tr.time i)) (hu : AC.UpdateAt tr.projAC y i s ℓ)
    (hsb : sp.ts s + 2 * sp.Δ ≤ b) (ha : a ≤ sp.ts s) (hκ : a + κ ≤ sp.ts s + 2 * sp.Δ)
    {Q : AC.Blk sp.n (List (FG.Att sp.n))} (hQU : Q ∈ tr.HonestBlocksAt H)
    (hFQ : Anc (tr.HonestBlocksAt H) ℓ.frame.F Q) {x : Fin sp.n} {j : Nat}
    {e : AC.Em sp (List (FG.Att sp.n))} (hv : HVoteAt tr H x j e)
    (hxd : x ∈ H (tr.time i)) (hes : e.msg.slot = s) (hhead : e.msg.head = Q.root) :
    Q ∈ ℓ.frame.tree ∧ e.msg ∈ (tr.projAC.state y i).pool s ∧
      AC.resolutionTime (tr.projAC.state y i) ℓ.frame e.msg <
        AC.ETime.of (sp.ts s + 2 * sp.Δ) := by
  have hΔ := sp.toParams.hΔ
  have hd := run.time_nonneg i
  have ht : tr.time i = sp.ts s + 6 * sp.Δ := hu.2.2.1
  obtain ⟨hx, ℓx, hcx, hex⟩ := hVoteAt_iff.1 hv
  have htj := (cast_head_fcRoot_at run acRun hx ⟨hcx, hex⟩).2
  have hjt : tr.time j ≤ tr.time i := by rw [hes] at htj; linarith
  have hsvc : AC.ServiceWindowBefore (H (tr.time i)) (tr.HonestBlocksAt H) a
      (min b (tr.time i)) (tr.projAC.upTo (tr.time i)) := by
    constructor
    · intro z hz k v hv hka w hw m l hc hdb hdm
      obtain ⟨hkd, hv⟩ := (ACTrace.upTo_sendOrAdmit run.time_mono).mp hv
      obtain ⟨hmd, hc⟩ := (Trace.upTo_callAt _).mp hc
      rw [ACTrace.upTo_deadline run.time_mono hmd] at hdb hdm
      exact (AC.upTo_messageServedBefore run.time_mono hmd).mpr
        (hsync.message z k v (run.antitone hkd hz) hv hka w m l (run.antitone hmd hw)
          hc (hdb.trans (min_le_left _ _)) hdm)
    · intro z hz k B hk hka w hw m l hc hdb hdm hF
      obtain ⟨hkd, hk⟩ := (ACTrace.upTo_acceptAt (tr := _)).mp hk
      obtain ⟨hmd, hc⟩ := (Trace.upTo_callAt _).mp hc
      rw [ACTrace.upTo_deadline run.time_mono hmd] at hdb hdm
      obtain ⟨q, hqm, hq, hqt⟩ := hsync.acRelay z k B (run.antitone hkd hz) hk hka w m l
        (run.antitone hmd hw) hc (hdb.trans (min_le_left _ _)) hdm hF
      have hqd := (run.time_mono hqm).trans hmd
      exact ⟨q, hqm, (ACTrace.upTo_acceptAt (tr := _)).mpr ⟨hqd, hq⟩,
        by rw [ACTrace.upTo_deadline run.time_mono hqd]; exact hqt⟩
  have hcatch : CatchACWindowBefore (tr.projAC.upTo (tr.time i)) (H (tr.time i))
      (tr.HonestBlocksAt H) a κ (tr.time i) := by
    constructor
    intro z hz k B hk hka w hw m l hc hma hmd hF
    obtain ⟨hkd, hk⟩ := (ACTrace.upTo_acceptAt (tr := _)).mp hk
    obtain ⟨hmd', hc⟩ := (Trace.upTo_callAt _).mp hc
    obtain ⟨q, hqm, hq, hqt⟩ := hsync.acOld z k B (run.antitone hkd hz) hk hka w m l
      (run.antitone hmd' hw) hc hma hF
    exact ⟨q, hqm.le, (ACTrace.upTo_acceptAt (tr := _)).mpr
      ⟨(run.time_mono hqm.le).trans hmd', hq⟩, hqt⟩
  have h := Compose.honest_vote_at_update_window (acRun.upTo hd) hsvc hcatch ha hκ
    (le_min (by linarith) (by linarith)) le_rfl hy
    ((AC.upTo_updateAt run.time_mono).mpr ⟨le_rfl, hu⟩) hQU hFQ hxd
    (AC.upTo_voteAt.mpr ⟨hjt, ℓx, hcx, hex⟩) hes hhead
  rwa [Trace.upTo_state tr.projAC y (fun k hk => run.time_mono hk.le)] at h

/-- `honest_vote_at_update_by` for an update within the service bound. -/
theorem honest_vote_at_update_from
    {sp : ACParams} {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp}
    {law : OnBlockLaw sp.toParams (Payload sp.n)}
    {labels : RunTrace.EventLabels (goldilocksNode sp)} {proposer : Nat → Fin sp.n}
    {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
    {ini : Fin sp.n → (goldilocksNode sp).State} {ΔF a κ b : Time}
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (acRun : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    (hsync : SleepyServiceFrom tr H ΔF a κ b)
    {y : Fin sp.n} {i s : Nat} {ℓ : ACLabel (goldilocksNode sp)}
    (hy : y ∈ H (tr.time i)) (hu : AC.UpdateAt tr.projAC y i s ℓ)
    (hb : tr.time i ≤ b) (ha : a ≤ sp.ts s) (hκ : a + κ ≤ sp.ts s + 2 * sp.Δ)
    {Q : AC.Blk sp.n (List (FG.Att sp.n))} (hQU : Q ∈ tr.HonestBlocksAt H)
    (hFQ : Anc (tr.HonestBlocksAt H) ℓ.frame.F Q) {x : Fin sp.n} {j : Nat}
    {e : AC.Em sp (List (FG.Att sp.n))} (hv : HVoteAt tr H x j e)
    (hxd : x ∈ H (tr.time i)) (hes : e.msg.slot = s) (hhead : e.msg.head = Q.root) :
    Q ∈ ℓ.frame.tree ∧ e.msg ∈ (tr.projAC.state y i).pool s ∧
      AC.resolutionTime (tr.projAC.state y i) ℓ.frame e.msg <
        AC.ETime.of (sp.ts s + 2 * sp.Δ) := by
  have hΔ := sp.toParams.hΔ
  have ht : tr.time i = sp.ts s + 6 * sp.Δ := hu.2.2.1
  exact honest_vote_at_update_by run acRun hsync hy hu (by linarith) ha hκ hQU hFQ hv hxd hes
    hhead

end Consensus.Goldilocks.Compose.Growing.SleepyKernel
end
