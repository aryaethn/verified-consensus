module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.HandoverCore
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Run.Growing.Goldilocks
public import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Handlers
public import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.HeldStoreGeometry
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Arith
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # The selected reader's seed-time call -/

namespace Consensus.Goldilocks.Compose.Growing.SleepyKernel

open AC (ACParams Payload)

variable {sp : ACParams} {law : OnBlockLaw sp.toParams (Payload sp.n)}
  {labels : RunTrace.EventLabels (goldilocksNode sp)} {proposer : Nat → Fin sp.n}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {ini : Fin sp.n → (goldilocksNode sp).State}
  {g T : Time} {r σ : Nat}

/-- Awake seed-time ticks supply an actual AC call, without a stock label offset. -/
theorem seed_time_call
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (calendar : TickCalendar labels) (seed : HandoverCore tr H g T r σ) {y : Fin sp.n}
    (hy : y ∈ H (sp.ts (r - sp.k - 3 : Nat))) :
    ∃ c, ∃ ell : ACLabel (goldilocksNode sp), tr.projAC.CallAt y c ell ∧
      tr.time c = sp.ts (r - sp.k - 3 : Nat) := by
  obtain ⟨a, hca, hr⟩ := seed.reset
  obtain ⟨_, hqa, hga, hqd, hdT, _⟩ := handover_reset_timing hca hr seed.timing.1 seed.timing.2.1
  have hΔ := sp.toParams.hΔ
  set q := sp.ts (r - sp.k - 3 : Nat) with hq
  have hq0 : 0 ≤ q := by simp only [hq, ACParams.ts]; positivity
  have hpub : sp.toParams.IsPublic q :=
    ⟨4 * ((r - sp.k - 3 : Nat) : Int), by rw [hq]; simp only [ACParams.ts]; ring⟩
  have hawake := seed.awake y q hy (by linarith) (by linarith)
  obtain ⟨j, x, due, hg⟩ := run.tick_of_awake y q hy hq0 hpub hawake
  have hm : false ∈ calendarCalls (labels y j q (.tick x due)) := by
    rw [(tickCalendar_iff labels).mp calendar y j q x due]
    simp
  obtain ⟨ell, hm, _⟩ := (calendarCalls_mem _ false).mp hm
  obtain ⟨k, hk, he⟩ := List.getElem_of_mem hm
  obtain ⟨hc, ht⟩ := group_cutWith hg (List.getElem?_eq_some_iff.mpr ⟨hk, he⟩)
  exact ⟨j + k, ell, projAC_callAt.mpr hc, ht⟩

/-- The seed-time call precedes any reader at or after the drain slot. -/
theorem seeded_reader_called_at
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (calendar : TickCalendar labels) (seed : HandoverCore tr H g T r σ)
    {y : Fin sp.n} {i : Nat} {t : Time} (hy : y ∈ H t)
    (ht : sp.ts (r + sp.k : Nat) ≤ t) (hti : t ≤ tr.time i) :
    ∃ c < i, ∃ ell : ACLabel (goldilocksNode sp), tr.projAC.CallAt y c ell ∧
      sp.ts (r - sp.k - 3 : Nat) ≤ tr.time c := by
  obtain ⟨a, hca, hr⟩ := seed.reset
  obtain ⟨_, _, _, hqd, _⟩ := handover_reset_timing hca hr seed.timing.1 seed.timing.2.1
  obtain ⟨c, ell, hc, hct⟩ := seed_time_call run calendar seed
    (run.antitone (hqd.le.trans ht) hy)
  refine ⟨c, ?_, ell, hc, hct.ge⟩
  by_contra h
  have := run.time_mono (not_lt.mp h)
  linarith

/-- A fixed seed held at guarded calls is held at the read and at its earlier
seed-time call. The caller derives finalized ancestry independently. -/
theorem held_seed_at_read
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (calendar : TickCalendar labels) (seed : HandoverCore tr H g T r σ)
    {b : Time} (geometry : Generic.HeldStoreGeometry b tr H)
    (frame : ∀ y c ell, y ∈ H (tr.time c) → tr.time c ≤ b →
      tr.projAC.CallAt y c ell → ell.frame = Node.frame (tr.state y c))
    {B : (goldilocksNode sp).Blk}
    (held : ∀ y c (ell : ACLabel (goldilocksNode sp)), y ∈ H (tr.time c) →
      tr.projAC.CallAt y c ell → sp.ts (r - sp.k - 3 : Nat) ≤ tr.time c →
      tr.time c ≤ T → Anc (tr.HonestBlocksAt H) ell.frame.F B → B ∈ ell.frame.tree)
    {y : Fin sp.n} {i : Nat} {t : Time} (ht0 : 0 ≤ t) (htb : t ≤ b)
    (hi : ∀ k < i, tr.time k ≤ t) (hy : y ∈ H t)
    (hcall : ∃ c < i, ∃ ell : ACLabel (goldilocksNode sp), tr.projAC.CallAt y c ell ∧
      sp.ts (r - sp.k - 3 : Nat) ≤ tr.time c)
    (hFB : Anc (tr.HonestBlocksAt H) (tr.state y i).fg.F B) :
    B ∈ (tr.state y i).fg.tree ∧ ∃ c < i,
      tr.time c = sp.ts (r - sp.k - 3 : Nat) ∧ B ∈ (tr.state y c).fg.tree := by
  obtain ⟨a, hca, hr⟩ := seed.reset
  obtain ⟨_, _, _, hqd, hdT, _⟩ := handover_reset_timing hca hr seed.timing.1 seed.timing.2.1
  obtain ⟨c₀, hc₀i, ell₀, hc₀, hc₀t⟩ := hcall
  obtain ⟨c, hci, ell, hc, hct⟩ : ∃ c < i, ∃ ell : ACLabel (goldilocksNode sp),
      tr.projAC.CallAt y c ell ∧ tr.time c = sp.ts (r - sp.k - 3 : Nat) := by
    rcases hc₀t.eq_or_lt with h | h
    · exact ⟨c₀, hc₀i, ell₀, hc₀, h.symm⟩
    · obtain ⟨c, ell, hc, hct⟩ := seed_time_call run calendar seed
        (run.antitone (h.le.trans (hi c₀ hc₀i)) hy)
      refine ⟨c, ?_, ell, hc, hct⟩
      by_contra hge
      have := run.time_mono (show c₀ ≤ c by omega)
      linarith
  have hct' : tr.time c ≤ t := hi c hci
  have hyc : y ∈ H (tr.time c) := run.antitone hct' hy
  have hfr := frame y c ell hyc (hct'.trans htb) hc
  have hFc : Anc (tr.HonestBlocksAt H) ell.frame.F B := by
    rw [hfr]
    exact (geometry.F_mono y i t ht0 htb hi hy c hci.le).trans hFB
  have hSc := held y c ell hyc hc (by rw [hct])
    (by rw [hct]; exact hqd.le.trans hdT) hFc
  rw [hfr] at hSc
  exact ⟨geometry.tree_mono y i t ht0 htb hi hy c hci.le hSc.1, c, hci, hct, hSc.1⟩

end Consensus.Goldilocks.Compose.Growing.SleepyKernel
end
