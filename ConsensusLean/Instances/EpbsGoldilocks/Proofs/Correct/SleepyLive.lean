module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Inclusion
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Proposal
import ConsensusLean.Lemmas.Blocks.Facts
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadReceipt

/-! # Sleepy transaction liveness

The single-slot recurrence is applied after the transaction's ingress delay.
The beacon input, unlike its builder payload, is read even at PENDING or EMPTY. -/

public section

namespace Consensus.EpbsGoldilocks.Correct

open Blocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]
  {r : (epbsSystem ep V).Run}

/-- Choose the proposer only after the transaction's ingress window has started.
The deadline still allows six delays after its slot starts. -/
private theorem ready_slot_before_deadline {cap : Capability}
    (hcap : cap = .available ∨ cap = .stable)
    {i : ℕ+}
    (hprog : (system ep V).prog (progress ep V) (epbsContract ep) cap i 0 r.2.horizon r)
    {t u : Time} (ht : 0 ≤ t)
    (hu : max t 0 + r.1.ΔAC + (system ep V).lat (epbsContract ep) cap i r ≤ u)
    (hh : u ≤ r.2.horizon) :
    ∃ s k, k ∈ r.2.sel (.proposer s) ∧
      let a : Time := 4 * r.1.ΔAC * s
      t + r.1.ΔAC < a ∧ a + 6 * r.1.ΔAC ≤ u ∧
      ReadyRead ep r (r.2.key k) a ∧ r.2.point.HonestAt (r.2.key k) (a + r.1.ΔAC) := by
  let Δ := r.1.ΔAC
  let G : TimeGrid := ⟨4 * Δ, Int.mul_pos (by decide) r.1.ΔAC_pos⟩
  let ρ : Recurrence := ⟨Pattern.single, i, 1⟩
  have hr : PatternRecurrence r.2.point r.2.key (fun s => r.2.sel (.proposer s)) G ρ
      ((system ep V).cDur (epbsContract ep) r) 0 r.2.horizon := by
    rcases hcap with rfl | rfl <;> exact hprog
  have hlat : (system ep V).lat (epbsContract ep) cap i r = (4 * (i : Nat) + 6 : Nat) * Δ := by
    rcases hcap with rfl | rfl <;> rfl
  rw [max_eq_left ht, hlat] at hu
  push_cast at hu
  have hgap : t + Δ + (ρ.len : Time) * G.slotLen + 6 * Δ ≤ u := by
    change t + Δ + ((i : Nat) : Time) * (4 * Δ) + 6 * Δ ≤ u
    linarith only [hu]
  have hΔ : 0 < Δ := r.1.ΔAC_pos
  have hb : t + Δ + (ρ.len : Time) * G.slotLen ≤ r.2.horizon := by linarith only [hgap, hh, hΔ]
  obtain ⟨s, hslo, hshi, hs⟩ := hr (t + Δ) (by
    rw [max_self]; linarith only [ht, hΔ]) hb hb
  obtain ⟨⟨k, hk⟩, hready⟩ := hs 0 (by simp [ρ, Pattern.single])
  simp only [Nat.add_zero] at hk hready
  obtain ⟨hkready, hkhold⟩ := hready k hk
  have heq : G.slotTime s = 4 * Δ * s := by simp only [TimeGrid.slotTime, G]; ac_rfl
  have hdeadline : G.slotTime s + 6 * Δ ≤ u := by
    change G.slotTime s ≤ t + Δ + ((i : Nat) : Time) * (4 * Δ) at hshi
    change t + Δ + ((i : Nat) : Time) * (4 * Δ) + 6 * Δ ≤ u at hgap
    linarith only [hshi, hgap]
  have ha0 : 0 ≤ G.slotTime s := by linarith only [hslo, ht, hΔ]
  have hah : G.slotTime s + Δ ≤ r.2.horizon := by linarith only [hdeadline, hh, hΔ]
  change r.2.point.HonestAt (r.2.key k) (min (G.slotTime s + 1 * Δ) r.2.horizon) at hkhold
  rw [one_mul, min_eq_left hah] at hkhold
  refine ⟨s, k, hk, ?_⟩
  change t + Δ < 4 * Δ * s ∧ _
  rw [← heq]
  exact ⟨hslo, hdeadline, ⟨ha0, by linarith only [hah, hΔ], hkready⟩, hkhold⟩

private theorem mem_mempool_of_ingress {x : Tx} {v : V} {t : Time}
    (hx : r.2.log.TxHeld v x t) : x ∈ Model.mempool r.2.inbox v t := by
  obtain ⟨u, hu, hut, hm⟩ := hx
  change x ∈ r.2.inbox v u at hm
  simp only [Model.mempool, not_lt.mpr (hu.trans hut), ↓reduceIte, List.mem_flatMap]
  refine ⟨u, ?_, hm⟩
  change u ∈ (List.range (t.toNat + 1)).flatMap (fun n : Nat => [(n : Time)])
  exact List.mem_flatMap.mpr ⟨u.toNat, List.mem_range.mpr
    (Nat.lt_succ_of_le (Int.toNat_le_toNat hut)),
    List.mem_singleton.mpr (Int.toNat_of_nonneg hu).symm⟩

/-- Synchrony's strict transaction deadline lies inside the proposer's ready window. -/
private theorem submitted_mem_mempool {x : Tx} {v : V} {t a : Time}
    (hs : (epbsSystem ep V).Sleepy (epbsProgress ep V).toExternal (epbsContract ep) r)
    (hx : r.2.point.SubmittedToSome x t) (ha : t + r.1.ΔAC < a)
    (hr : ReadyRead ep r v a) : x ∈ Model.mempool r.2.inbox v a := by
  obtain ⟨w, τ, hτ, hτt, hw, hwa, hsub⟩ := hx
  have hsync := hs.1
  let b := a - r.1.ΔAC
  have hΔ := r.1.ΔAC_pos
  have hb : 0 ≤ b := by dsimp only [b]; linarith only [hτ, hτt, ha]
  have hd : max b 0 + r.2.point.env.ΔAC - 1 = a - 1 := by
    rw [max_eq_left hb]; change b + r.1.ΔAC - 1 = _; dsimp only [b]; linarith
  have hh : a - 1 ≤ r.2.horizon := by linarith only [hr.2.1]
  have hhonest : r.2.point.HonestAt v (a - 1) :=
    fun hf => hr.2.2.1 (r.2.faultyAt_mono (by linarith) hf)
  have hAwake : r.2.point.AwakeOnClosed v b (a - 1) := by
    intro z hzb hza
    have hc : (epbsSystem ep V).cDur (epbsContract ep) r = 19 * r.1.ΔAC := rfl
    apply hr.2.2.2 z _ (by linarith only [hza])
    rw [hc]
    exact max_le hb (by dsimp only [b]; linarith only [hΔ]) |>.trans hzb
  have hh' := hsync.txs w x τ hτ hw hwa hsub v b (by dsimp only [b]; linarith only [hτt, ha])
  let d := max b 0 + r.2.point.env.ΔAC - 1
  change d ≤ r.2.horizon → d ≤ r.2.horizon → r.2.point.HonestAt v d →
    r.2.point.AwakeOnClosed v b d → r.2.log.TxHeld v x d at hh'
  change d = a - 1 at hd
  rw [hd] at hh'
  obtain ⟨z, hz, hza, hm⟩ := hh' hh hh hhonest hAwake
  exact mem_mempool_of_ingress ⟨z, hz, by linarith only [hza], hm⟩

/-- **Sleepy transaction liveness** (`sleepyLive`), from the inputs of the other lanes. -/
theorem sleepyLive_of (h : SleepyRowInputs ep V) (hr : SleepyReadInputs ep V) :
    SleepyLive ep V := by
  intro cap g hcap hg i r hvalid hA
  have hv := hvalid
  have hadm := relayed_of_valid hvalid
  obtain ⟨hsl, hprog⟩ := hA
  by_cases hexc : (epbsSystem ep V).Excuse r
  · exact Or.inr hexc
  refine Or.inl ?_
  have hgc : g = .confirmed := by
    rcases hcap with rfl | rfl <;> exact (Option.some.inj hg).symm
  subst hgc
  have hrun : SleepyRun r := ⟨⟨hv, hexc⟩, ⟨_, hadm⟩, hsl⟩
  have hsvc := h.service r hv hexc ⟨_, hadm⟩ hsl
  have hfr := h.frames r hrun
  intro x t u hsub hu huh v hready
  have ht : 0 ≤ t := by
    obtain ⟨_, τ, hτ, hτt, _⟩ := hsub
    exact hτ.trans hτt
  have hΔ := r.1.ΔAC_pos
  obtain ⟨s, k, hk, hts, hdl, hrd, hhold⟩ := ready_slot_before_deadline hcap hprog ht hu huh
  have hpos : 0 < s := by
    rcases Nat.eq_zero_or_pos s with rfl | h
    · simp only [Nat.cast_zero, mul_zero] at hts; linarith
    · exact h
  have hmem := submitted_mem_mempool hsl hsub hts hrd
  obtain ⟨j, B, hB, hBk, hBs, hBin⟩ := ready_proposer_proposes hv hpos hk hrd
  have hte : evtTime r j = 4 * r.1.ΔAC * s := by rw [hB.evtTime_eq, hBs]
  have hvu : ReadyRead ep r v u := ⟨by linarith, huh, hready⟩
  have hinc := heldProposalCoverage h.EventSafety hr r hrun hsvc hfr hB
    (by rw [hte, hBk]; exact hrd)
    (by rw [hte, hBk]; exact hhold) (by rw [hte]; exact hdl) hvu
  obtain ⟨status, hon⟩ := onChain_of_runExtends ⟨hv, hexc⟩ hB hvu hinc
  exact mem_readAt_of_onChain (hBs ▸ hpos) hon (by rw [hBin, Blocks.decode_encodeTxs]; exact hmem)

end Consensus.EpbsGoldilocks.Correct

end
