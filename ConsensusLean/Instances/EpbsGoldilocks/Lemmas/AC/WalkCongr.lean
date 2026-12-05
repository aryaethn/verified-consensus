module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.ForkChoice

/-! # The refined head walk ignores the FULL child of a current-slot beacon

A head walk at slot `s` consults the walk domain and the held envelopes of a beacon only when it
chooses that beacon's status, and it chooses no status for a beacon of slot `s` or later. So two
domains that differ only at the FULL node of such a beacon, with envelope sets that differ only
for it, give the same walk. -/

public section

namespace Consensus.EpbsGoldilocks

variable {n : Nat}

/-- **The status choice ignores a beacon's FULL child before its split slot.** -/
theorem chooseStatus_congr {Φ : Frame n} {a : Node} {slot : Nat} {B : Beacon n}
    {heads votes : Declaration n Node} {ptc : PtcCount n} {d₁ d₂ : Node → Prop}
    {s₁ s₂ : Envelope n → Prop} {digest : Nat → Nat} {Xr : Nat}
    (hd : ∀ x : Node, x ≠ ⟨Xr, .full⟩ → (d₁ x ↔ d₂ x))
    (hs : B.root ≠ Xr → (FullHeld s₁ digest B ↔ FullHeld s₂ digest B))
    (hX : B.root = Xr → slot ≤ B.slot) :
    chooseStatus Φ a slot B heads ptc d₁ s₁ digest votes =
      chooseStatus Φ a slot B heads ptc d₂ s₂ digest votes := by
  by_cases hr : B.root = Xr
  · unfold chooseStatus
    simp only [hX hr, ↓reduceIte]
  · have hF : d₁ ⟨B.root, .full⟩ = d₂ ⟨B.root, .full⟩ :=
      propext (hd _ fun h => hr (Node.mk.inj h).1)
    have hE : d₁ ⟨B.root, .empty⟩ = d₂ ⟨B.root, .empty⟩ :=
      propext (hd _ fun h => by cases h)
    have hH : FullHeld s₁ digest B = FullHeld s₂ digest B := propext (hs hr)
    unfold chooseStatus ForkChoice.olderStatus
    dsimp only
    rw [hF, hE, hH]

/-- **The head walk ignores the FULL child of a beacon of slot at least the walk slot.** Domains
may differ only at `⟨Xr, FULL⟩` and envelope sets only for beacons with root `Xr`, provided every
beacon the walk can visit with root `Xr` has slot at least `slot`. -/
theorem headWalk_congr {Φ : Frame n} {a : Node} {slot : Nat}
    {heads beaconVotes : Declaration n Node}
    {ptc : Beacon n → PtcCount n} {d₁ d₂ : Node → Prop} {s₁ s₂ : Envelope n → Prop}
    {digest : Nat → Nat} {Xr : Nat}
    (hd : ∀ x : Node, x ≠ ⟨Xr, .full⟩ → (d₁ x ↔ d₂ x))
    (hs : ∀ B : Beacon n, B.root ≠ Xr → (FullHeld s₁ digest B ↔ FullHeld s₂ digest B))
    (hX : ∀ B ∈ Φ.tree, B.root = Xr → slot ≤ B.slot) :
    ∀ (fuel : Nat) (B : Beacon n) (init : Status), (B.root = Xr → slot ≤ B.slot) →
      headWalk Φ a slot heads ptc beaconVotes d₁ s₁ digest fuel B init =
        headWalk Φ a slot heads ptc beaconVotes d₂ s₂ digest fuel B init := by
  classical
  intro fuel
  induction fuel with
  | zero =>
    intro B init hB
    simp only [headWalk]
    rw [chooseStatus_congr hd (hs B) hB]
  | succ k ih =>
    intro B init hB
    have hst : (if init = .pending then chooseStatus Φ a slot B heads (ptc B) d₁ s₁ digest
        beaconVotes else init) = (if init = .pending then chooseStatus Φ a slot B heads (ptc B)
        d₂ s₂ digest beaconVotes else init) := by
      rw [chooseStatus_congr hd (hs B) hB]
    have hel : ∀ r : Nat, d₁ ⟨r, .pending⟩ = d₂ ⟨r, .pending⟩ :=
      fun r => propext (hd _ fun h => by cases h)
    rw [headWalk, headWalk]
    rw [hst]
    simp only [hel]
    exact dite_congr rfl (fun h => ih _ _ fun hr => hX _ h.choose_spec.1.1 hr) (fun _ => rfl)

end Consensus.EpbsGoldilocks

end
