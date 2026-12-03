module
public import ConsensusLeanWitness.EpbsGoldilocks.Healthy.Cuts

@[expose] public section

/-! # Healthy kit: the service clause

The service clause of `Admissible` needs every held envelope to be held, with a sample of its
payload, at the end of every later time (`ServOk`, part of the kernel check). The availability
itself and the other clauses are in `Avail.lean`. -/

namespace Consensus.EpbsGoldilocks.Healthy

open Goldilocks Model

/-- The sample key of an envelope. -/
def envKey (P : Envelope N) : PayloadId := ⟨P.slot, P.root, P.payload⟩

/-- Every envelope a node holds at the end is held from its receipt, with a sample of its payload,
at the end of every time. -/
def ServOk : Prop := ∀ z ∈ List.range 19, ∀ v : VH, ∀ x ∈ (worldH 18 v).S.ac.envelopes,
  x.2 ≤ (z : Time) → x ∈ (worldH z v).S.ac.envelopes ∧
    ∃ y ∈ (worldH z v).S.ac.observations, y.1 = envKey x.1 ∧ y.2 ≤ (z : Time)

noncomputable instance : Decidable ServOk := by unfold ServOk; infer_instance

/-- The end cut of each time is at that time. -/
def CutTimeOk : Prop := ∀ z ∈ List.range 19, (runH esH).cutTime (cutH z) = (z : Time)

noncomputable instance : Decidable CutTimeOk := by unfold CutTimeOk; infer_instance

theorem cutH_18 : cutH 18 = esH.length := by unfold cutH esH timesTo; rfl

theorem events_RH : RH.2.events = esH := rfl

theorem atCut_cutH (h : HKOk) {z : Nat} (hz : z < 19) (v : VH) :
    Reads.atCut RH v (cutH z) = (worldH z v).S.loc (worldH z v).rc := by
  change ((runH esH).stateBefore (cutH z) v).st = _
  rw [stateBefore_cutH h hz]; rfl

theorem payloadId_of_binds {P : Envelope N} {B : Beacon N} (h : P.Binds B id) :
    payloadId B = envKey P := by
  obtain ⟨-, h1, h2, h3⟩ := h
  unfold payloadId envKey
  rw [← h1, ← h2]
  exact congrArg _ h3.symm

theorem cutH_le {z : Nat} (hz : z < 19) : cutH z ≤ esH.length := by
  obtain ⟨rest, he⟩ := esH_split hz
  unfold cutH
  rw [he, List.length_append]
  exact Nat.le_add_right _ _

theorem loc_ac (S : Sym) (rc : List (Family.ReleaseCheck N)) : (S.loc rc).node.ac = S.ac := rfl

/-- The service clause of any run with horizon `18` and `Δ = 1` whose held envelopes are held,
with a sample, at a cut at the end of every later time, for an availability that holds at every
honest release and persists. -/
theorem serviceR_of (r : (epbsSystem epH VH).Run) (avail : PayloadId → Time → Prop)
    (h1 : ∀ v B (P : Envelope N) o t, r.2.point.HonestAt v t → r.2.key P.signer = v →
      P.Binds B id → r.2.releases v o t → o.msg = .data (.ac (.envelope P)) →
      Wire.authentic o (.envelope P) → avail (payloadId B) t)
    (h2 : ∀ b t u, avail b t → t ≤ u → u ≤ r.2.point.horizon → avail b u)
    (hH : r.2.horizon = 18) (hΔ : r.1.ΔAC = 1)
    (hz : ∀ z : Nat, z < 19 → ∀ v, ∀ x ∈ (Reads.atCut r v r.2.events.length).node.ac.envelopes,
      x.2 ≤ (z : Time) → ∃ i ≤ r.2.events.length, r.2.cutTime i = (z : Time) ∧
        x ∈ (Reads.atCut r v i).node.ac.envelopes ∧
        ∃ y ∈ (Reads.atCut r v i).node.ac.observations, y.1 = envKey x.1 ∧ y.2 ≤ (z : Time)) :
    ServiceR r avail := by
  refine ⟨h1, h2, ?_⟩
  intro B P e₀ t v w hb _ hw b env hP _ a d hd _ _
  have hd' : (if e₀ < max t w + 1 then max t w + 1 else e₀ + 1) ≤ 18 := by
    have := hd; simp only [d, a, hH, hΔ] at this; exact this
  have ha : 0 ≤ max t w := le_trans hw (le_max_right _ _)
  obtain ⟨z, hzd, hmax, hzz⟩ : ∃ z : Nat, (z : Time) + 1 =
      (if e₀ < max t w + 1 then max t w + 1 else e₀ + 1) ∧ max (max t w) e₀ ≤ (z : Time) ∧
      e₀ ≤ (z : Time) := by
    generalize max t w = m at ha ⊢
    by_cases hc : e₀ < m + 1
    · rw [ite_eq_left hc]
      have hle : e₀ ≤ m := by simp only [Time] at *; omega
      refine ⟨m.toNat, by rw [Int.toNat_of_nonneg ha], ?_, ?_⟩ <;> rw [Int.toNat_of_nonneg ha]
      · exact max_le le_rfl hle
      · exact hle
    · rw [ite_eq_right hc]
      have he : 0 ≤ e₀ := by simp only [Time] at *; omega
      have hle : m ≤ e₀ := by simp only [Time] at *; omega
      refine ⟨e₀.toNat, by rw [Int.toNat_of_nonneg he], ?_, ?_⟩ <;> rw [Int.toNat_of_nonneg he]
      · exact max_le hle le_rfl
  have hz19 : z < 19 := by rw [← hzd] at hd'; simp only [Time] at *; omega
  obtain ⟨i, hi, hct, hP', y, hy, hyk, hyt⟩ := hz z hz19 v (P, e₀) hP hzz
  refine ⟨i, hi, ?_⟩
  simp only [hct]
  refine ⟨hmax, ?_, hP', y.2, hyt, ?_⟩
  · have hdz : d = (z : Time) + 1 := by simp only [d, a, hΔ]; exact hzd.symm
    rw [hdz]; simp only [Time] at *; omega
  · change (payloadId B, y.2) ∈ Reads.samples _
    rw [payloadId_of_binds hb, ← hyk]; exact hy

theorem atCut_final (h : HKOk) (v : VH) :
    Reads.atCut RH v RH.2.events.length = (worldH 18 v).S.loc (worldH 18 v).rc := by
  rw [events_RH, ← cutH_18, atCut_cutH h (show 18 < 19 by decide)]

end Consensus.EpbsGoldilocks.Healthy

end
