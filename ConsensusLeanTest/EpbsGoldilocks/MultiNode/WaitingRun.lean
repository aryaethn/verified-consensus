module
public import ConsensusLeanTest.EpbsGoldilocks.G5Rejection.Run
public import ConsensusLean.Lemmas.Model.Objects

@[expose] public section

/-! # The waiting-builder run: definition and validity

Two validators, `Δ = 1`, horizon `2`, default economics (every builder waits, collateral `1`).
Key `k1` is honest, asleep before `2`, and holds the C1 and PTC seats of every slot; key `k0` is
faulty from time `0` and proposes every slot. Validator `1` wakes at `2` (restart), ticks (its
offer duty releases the bid `bidW` for slot `1`), and then receives the faulty proposer's signed
item `itW`, which builds on `bidW` but does not carry it. The hash is an injection. -/

namespace Consensus.EpbsGoldilocks.MultiNode.Waiting

open Model

def epW : EpbsParams where
  k := 2
  two_le_k := le_rfl
  fgSlots := 2
  two_le_fgSlots := le_rfl
  timeout := 6
  genesisRoot := 0
  headSeats := 1
  ptcSeats := 1
  headSeats_pos := one_pos
  ptcSeats_pos := one_pos

abbrev VW := Fin 2

/-- Validator `1` is awake from `2`; validator `0` (faulty) is never awake. -/
def envW : Env VW := ⟨1, one_pos, 1, one_pos, fun v t => v = 1 && decide (2 ≤ t)⟩

noncomputable abbrev FW := epbsFamily epW
noncomputable abbrev PW := protoOf FW envW
abbrev pubW : Model.Public := Model.pubOf envW
abbrev NW := pubW.n

def k0 : Fin NW := ⟨0, by decide⟩
def k1 : Fin NW := ⟨1, by decide⟩

/-- The C1 and PTC seats are `k1`'s, the proposer is `k0`. -/
def selW : Role → Finset (Fin NW)
  | .c1 _ | .ptc _ => {k1}
  | .proposer _ => {k0}
  | _ => Finset.univ

noncomputable def hashW : Wire.Item NW → Nat :=
  (Countable.exists_injective_nat (Wire.Item NW)).choose

theorem hashW_injective : Function.Injective hashW :=
  (Countable.exists_injective_nat (Wire.Item NW)).choose_spec

/-- The bid of `k1` for slot `1`: its input is the encoding of its empty mempool. -/
def bidW : Bid NW := ⟨1, k1, Blocks.encodeTxs [], 1⟩

abbrev Obj := Wire.Object NW

def oBid : Obj := .mk (.signed k1 .builder) (.data (.ac (.bid bidW))) []

/-- The faulty proposer's item on `bidW`, carrying nothing. -/
def itW : Wire.Item NW := ⟨none, 1, 0, [], ⟨none, bidW, ⟨∅, ∅⟩, ⟨∅, ∅⟩, []⟩⟩

def oItem : Obj := .mk (.signed k0 (.proposer 1)) (.item itW) []

noncomputable abbrev oItemP : PW.Object := oItem

noncomputable def evsW : List (Event VW PW.Object) :=
  [.restart 1 2, .tick 1 2, .deliver 1 oItemP 2]

noncomputable def runW : Run FW envW where
  faultyAt _ := {0}
  faultyAt_mono _ _ _ := le_rfl
  horizon := 2
  events := evsW
  key := Equiv.refl _
  sel := selW
  submit _ _ := []
  relay _ _ := []
  hash := hashW
  issue q := q.2.2.elim
  verify _ _ := false

noncomputable abbrev RW : (epbsSystem epW VW).Run := ⟨envW, runW⟩

/-- The proposed beacon. -/
noncomputable def BW : Beacon NW := itW.beacon epW.genesisRoot (hashW itW) k0

theorem mem_evsW {e : Event VW PW.Object} :
    e ∈ runW.events ↔ e = .restart 1 2 ∨ e = .tick 1 2 ∨ e = .deliver 1 oItemP 2 := by
  simp [runW, evsW]

theorem honest_one {v : VW} {t : Time} (h : v ∉ runW.faultyAt t) : v = 1 := by
  revert v; change ∀ v : Fin 2, v ∉ ({0} : Finset (Fin 2)) → v = 1; decide

theorem oItem_parts : oItem.parts = [oItem] := rfl

theorem runW_valid : runW.ExecutionValid where
  horizon_nonneg := by decide
  sorted := by
    simp only [runW, evsW, List.pairwise_cons, List.mem_cons, forall_eq_or_imp,
      List.not_mem_nil, IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_true]
    refine ⟨⟨Or.inr ⟨rfl, by decide⟩, Or.inr ⟨rfl, by decide⟩⟩, Or.inr ⟨rfl, by decide⟩⟩
  nodup := by simp [runW, evsW]
  in_horizon e he := by
    rcases mem_evsW.1 he with rfl | rfl | rfl <;> exact ⟨by decide, le_rfl⟩
  honest_only e he := by
    rcases mem_evsW.1 he with rfl | rfl | rfl <;> decide
  tick_total v t h0 h2 hv ha := by
    obtain rfl := honest_one hv
    have : (2 : Time) ≤ t := by simpa [envW] using ha
    obtain rfl : t = 2 := le_antisymm h2 this
    exact mem_evsW.2 (Or.inr (Or.inl rfl))
  tick_awake v t h := by
    rcases mem_evsW.1 h with h | h | h <;> cases h; rfl
  deliver_awake v o t h := by
    rcases mem_evsW.1 h with h | h | h <;> cases h; rfl
  restart_at_wake v t h := by
    rcases mem_evsW.1 h with h | h | h <;> cases h
    exact ⟨by decide, rfl, rfl⟩
  wake_restart v t h0 h2 hv hw := by
    obtain rfl := honest_one hv
    have h1 : (2 : Time) ≤ t := by simpa [envW] using hw.1
    have h3 : ¬ (2 : Time) ≤ t - 1 := by simpa [envW] using hw.2
    obtain rfl : t = 2 := le_antisymm h2 h1
    exact mem_evsW.2 (Or.inl rfl)
  unforgeable i w o t h o' ho' u hu hf := by
    have hi : i < 3 := by
      have := (List.getElem?_eq_some_iff.1 h).1; simpa [runW, evsW] using this
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · cases h
    · cases h
    · simp only [runW, evsW, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq, Event.deliver.injEq] at h
      obtain ⟨-, rfl, rfl⟩ := h
      have : o' = oItem := by
        have h' : o' ∈ oItem.parts := ho'
        rw [oItem_parts] at h'; exact List.mem_singleton.1 h'
      subst this
      change some (runW.key k0) = some u at hu
      cases hu
      exact absurd (Finset.mem_singleton_self _) hf
  selValid r := by
    change (selection epW 2 r).Admits (selW r)
    cases r <;> simp only [Model.SelSpec.Admits, selection, epW, selW] <;> rfl
  credentials := by
    refine ⟨⟨fun q => q.2.2.elim, fun _ _ d => d.elim⟩, ?_⟩
    intro i w o t h o' ho' k r hs _
    have hi : i < 3 := by
      have := (List.getElem?_eq_some_iff.1 h).1; simpa [runW, evsW] using this
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · cases h
    · cases h
    · simp only [runW, evsW, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq, Event.deliver.injEq] at h
      obtain ⟨-, rfl, rfl⟩ := h
      have : o' = oItem := by
        have h' : o' ∈ oItem.parts := ho'
        rw [oItem_parts] at h'; exact List.mem_singleton.1 h'
      subst this
      simp only [oItem] at hs
      obtain ⟨rfl, rfl⟩ := hs
      exact Finset.mem_singleton_self _

theorem runW_noExcuse : ¬ (epbsSystem epW VW).Excuse RW := by
  rintro ⟨x, y, hxy, -, -, h⟩
  exact hxy (hashW_injective h)

end Consensus.EpbsGoldilocks.MultiNode.Waiting

end
