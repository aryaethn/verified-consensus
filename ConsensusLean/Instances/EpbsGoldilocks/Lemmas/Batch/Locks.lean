module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.AC
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AvailablePrefix

/-! # Locks comparable with a batch candidate

State-level steps of the G4(b) lock argument (plan item 3, group B2), in one frame: `live`
only moves a lock target down to an ancestor, `unlock` moves every older lock off a branch
that a committee half opposes, an optimistic lock needs three quarters of actual signers,
and a regular confirmation of an honest supermajority records and fast-locks its target. -/

public section

namespace Consensus.EpbsGoldilocks

variable {n : Nat} {Φ : Frame n}

/-- Comparability with `b` passes to every ancestor of a comparable node. -/
theorem comparable_of_extends (hRoot : Set.InjOn (fun B : Beacon n => B.root) Φ.tree)
    {b x y : Node} (hc : Extends Φ b y ∨ Extends Φ y b) (hxy : Extends Φ x y) :
    Extends Φ b x ∨ Extends Φ x b := by
  rcases hc with hc | hc
  · exact extends_total hRoot hc hxy
  · exact Or.inr (hxy.trans hc)

/-- Mutual extension is equality. -/
theorem extends_antisymm (hTree : Φ.tree.Finite)
    (hRoot : Set.InjOn (fun B : Beacon n => B.root) Φ.tree) {x y : Node}
    (hxy : Extends Φ x y) (hyx : Extends Φ y x) : x = y := by
  by_contra hne
  exact (rank_lt_of_extends hTree hRoot hxy hne).asymm
    (rank_lt_of_extends hTree hRoot hyx (Ne.symm hne))

/-- A node incomparable with `b` is incomparable with every descendant of `b`. -/
theorem incomparable_of_extends (hRoot : Set.InjOn (fun B : Beacon n => B.root) Φ.tree)
    {b x w : Node} (hx : ¬ Extends Φ b x ∧ ¬ Extends Φ x b) (hbw : Extends Φ b w) :
    ¬ Extends Φ x w ∧ ¬ Extends Φ w x :=
  ⟨fun h => hx.elim fun h₁ h₂ => (extends_total hRoot hbw h).elim h₁ h₂,
    fun h => hx.1 (hbw.trans h)⟩

namespace AC

open Goldilocks.AC (ACParams ETime)

variable {sp : ACParams} {A : State sp.n} {Φ : Frame sp.n} {t : Time}

/-- A live lock is a stored unexpired lock moved down to an ancestor in the domain. -/
theorem mem_live {l : Lock} (hl : l ∈ live sp A Φ t) :
    ∃ l₀ ∈ A.locks, sp.slot t ≤ l₀.expiry ∧ (∃ B ∈ Φ.tree, B.root = l₀.target.root) ∧
      l.slot = l₀.slot ∧ l.fast = l₀.fast ∧
      l.expiry = l₀.expiry ∧ domain sp A Φ Φ.tree l.target ∧ Extends Φ l.target l₀.target := by
  classical
  unfold live at hl
  obtain ⟨l₀, h₀, he⟩ := List.mem_filterMap.mp hl
  split at he
  · rename_i hc
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp he
    have hp := (Confirmation.deepest_spec hx).1
    exact ⟨l₀, h₀, hc.1, hc.2, rfl, rfl, rfl, hp.1, hp.2⟩
  · contradiction

/-- A stored unexpired lock with a domain ancestor stays live, at or above that ancestor. -/
theorem exists_live (hTree : Φ.tree.Finite)
    (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree) {l₀ : Lock}
    (h₀ : l₀ ∈ A.locks) (he : sp.slot t ≤ l₀.expiry) (hr : ∃ B ∈ Φ.tree, B.root = l₀.target.root)
    {x : Node} (hx : domain sp A Φ Φ.tree x) (hxl : Extends Φ x l₀.target) :
    ∃ l ∈ live sp A Φ t, l.slot = l₀.slot ∧ l.fast = l₀.fast ∧ l.expiry = l₀.expiry ∧
      Extends Φ x l.target := by
  classical
  let p := fun y => domain sp A Φ Φ.tree y ∧ Extends Φ y l₀.target
  have hroots : ∀ y, p y → ∃ B ∈ Φ.tree, B.root = y.root := by
    rintro y ⟨⟨B, hB, hr, _⟩, _⟩
    exact ⟨B, hB.1, hr⟩
  obtain ⟨m, hm⟩ := Confirmation.deepest_exists hTree (p := p) ⟨hx, hxl⟩ hroots
  have hmp := (Confirmation.deepest_spec hm).1
  refine ⟨{l₀ with target := m}, ?_, rfl, rfl, rfl, ?_⟩
  · unfold live
    refine List.mem_filterMap.mpr ⟨l₀, h₀, ?_⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨he, hr⟩)]
    exact Option.map_eq_some_iff.mpr ⟨m, hm, rfl⟩
  · exact Confirmation.extends_deepest hTree hRoot hm ⟨hx, hxl⟩
      (extends_total hRoot hxl hmp.2)

/-- Live targets have roots in the frame. -/
theorem live_root {l : Lock} (hl : l ∈ live sp A Φ t) : ∃ B ∈ Φ.tree, B.root = l.target.root := by
  obtain ⟨_, _, _, _, _, _, _, ⟨B, hB, hr, _⟩, _⟩ := mem_live hl
  exact ⟨B, hB.1, hr⟩

/-- Comparability of stored lock targets with `b` survives the move to live targets. -/
theorem live_comparable (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree) {b : Node}
    (h : ∀ l ∈ A.locks, sp.slot t ≤ l.expiry → (∃ B ∈ Φ.tree, B.root = l.target.root) →
      Extends Φ b l.target ∨ Extends Φ l.target b)
    {l : Lock} (hl : l ∈ live sp A Φ t) : Extends Φ b l.target ∨ Extends Φ l.target b := by
  obtain ⟨l₀, h₀, he, hr, -, -, -, -, hx⟩ := mem_live hl
  exact comparable_of_extends hRoot (h l₀ h₀ he hr) hx

/-- The anchor is the finalized root or a live target. -/
theorem anchor_cases :
    anchor sp A Φ t = ⟨Φ.F.root, .pending⟩ ∨ ∃ l ∈ live sp A Φ t, l.target = anchor sp A Φ t := by
  classical
  unfold anchor
  cases hd : Confirmation.deepest Φ (fun x => ∃ l ∈ live sp A Φ t, l.target = x) with
  | none => exact Or.inl rfl
  | some x => exact Or.inr ((Confirmation.deepest_spec hd).1)

/-- With every live target comparable with `b`, so is the anchor. -/
theorem anchor_comparable {b : Node} (hFb : Extends Φ ⟨Φ.F.root, .pending⟩ b)
    (h : ∀ l ∈ live sp A Φ t, Extends Φ b l.target ∨ Extends Φ l.target b) :
    Extends Φ b (anchor sp A Φ t) ∨ Extends Φ (anchor sp A Φ t) b := by
  rcases anchor_cases (sp := sp) (A := A) (Φ := Φ) (t := t) with ha | ⟨l, hl, ha⟩
  · rw [ha]; exact Or.inr hFb
  · rw [← ha]; exact h l hl

/-- With every live target comparable with `b` and one of them above it, the anchor is
above `b`. -/
theorem extends_anchor (hTree : Φ.tree.Finite)
    (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree) {b : Node}
    (h : ∀ l ∈ live sp A Φ t, Extends Φ b l.target ∨ Extends Φ l.target b)
    {l : Lock} (hl : l ∈ live sp A Φ t) (hbl : Extends Φ b l.target) :
    Extends Φ b (anchor sp A Φ t) := by
  classical
  let p := fun x => ∃ l ∈ live sp A Φ t, l.target = x
  have hroots : ∀ y, p y → ∃ B ∈ Φ.tree, B.root = y.root := by
    rintro y ⟨l, hl, rfl⟩
    exact live_root hl
  obtain ⟨m, hm⟩ := Confirmation.deepest_exists hTree (p := p) ⟨l, hl, rfl⟩ hroots
  have ha : anchor sp A Φ t = m := by
    change (Confirmation.deepest Φ p).getD _ = m
    rw [hm]; rfl
  rw [ha]
  obtain ⟨hmp, hmax⟩ := Confirmation.deepest_spec hm
  obtain ⟨l', hl', rfl⟩ := hmp
  rcases h l' hl' with hb | hb
  · exact hb
  · have hle := hmax l.target ⟨l, hl, rfl⟩
    by_cases eq : l'.target = l.target
    · rw [eq]; exact hbl
    · exact ((rank_lt_of_extends hTree hRoot (hb.trans hbl) eq).not_ge hle).elim

open Classical in
/-- The locks after `unlock` are the live locks, the older ones moved down. -/
theorem unlock_locks {V : Declaration sp.n Node} {batch : Nat} {l : Lock}
    (hl : l ∈ (unlock sp A Φ t V batch).locks) :
    ∃ l₀ ∈ live sp A Φ t, l.slot = l₀.slot ∧ l.fast = l₀.fast ∧ l.expiry = l₀.expiry ∧
      (batch ≤ l₀.slot → l = l₀) ∧
      (l₀.slot < batch → l.target = ⟨Φ.F.root, .pending⟩ ∨
        ∃ x, l.target = x ∧ Extends Φ ⟨Φ.F.root, .pending⟩ x ∧ Extends Φ x l₀.target ∧
          2 * (V.participants.filter fun i =>
            1 < (V.held.filter fun (v : HeadVote sp.n) => v.signer = i).card ∨
              ∃ v ∈ V.support, v.signer = i ∧
              ¬Extends Φ x v.target ∧ ¬Extends Φ v.target x).card < sp.committeeSize) := by
  classical
  unfold unlock at hl
  obtain ⟨l₀, h₀, rfl⟩ := List.mem_map.mp hl
  refine ⟨l₀, h₀, ?_⟩
  by_cases hs : l₀.slot < batch
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hs)]
    refine ⟨rfl, rfl, rfl, fun h => absurd h (not_le.mpr hs), fun _ => ?_⟩
    dsimp only
    cases hd : Confirmation.deepest Φ _ with
    | none => exact Or.inl rfl
    | some x =>
      have hp := (Confirmation.deepest_spec hd).1
      exact Or.inr ⟨x, rfl, hp⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hs)]
    exact ⟨rfl, rfl, rfl, fun _ => rfl, fun h => absurd h hs⟩

open Classical in
/-- **Unlock against a supported candidate.** When signers of at least half the committee each
have a held, resolved vote above `b`, every older lock is moved onto `b`'s line. -/
theorem unlock_comparable (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree)
    {V : Declaration sp.n Node} {batch : Nat} {b : Node}
    (hFb : Extends Φ ⟨Φ.F.root, .pending⟩ b) (H : Finset (Fin sp.n))
    (hH : sp.committeeSize ≤ 2 * H.card)
    (hVotes : ∀ k ∈ H, ∃ v ∈ V.support, v ∈ V.held ∧ v.signer = k ∧ Extends Φ b v.target)
    {l : Lock} (hl : l ∈ (unlock sp A Φ t V batch).locks) (hs : l.slot < batch) :
    Extends Φ b l.target ∨ Extends Φ l.target b := by
  classical
  obtain ⟨l₀, -, hslot, -, -, -, hmove⟩ := unlock_locks hl
  rcases hmove (hslot ▸ hs) with h | ⟨x, hxe, -, -, hcount⟩
  · rw [h]; exact Or.inr hFb
  rw [hxe]
  by_contra hx
  push Not at hx
  have hsub : H ⊆ V.participants.filter fun i =>
      1 < (V.held.filter fun (v : HeadVote sp.n) => v.signer = i).card ∨
        ∃ v ∈ V.support, v.signer = i ∧
        ¬Extends Φ x v.target ∧ ¬Extends Φ v.target x := by
    intro k hk
    obtain ⟨v, hv, hvh, rfl, hbv⟩ := hVotes k hk
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨v, hvh, rfl⟩, Or.inr ⟨v, hv, rfl, ?_⟩⟩
    exact incomparable_of_extends hRoot ⟨hx.1, hx.2⟩ hbv
  have := Finset.card_le_card hsub
  omega

/-- New locks of an optimistic step are its own selection, at the current slot. -/
theorem optimistic_locks {l : Lock} (hl : l ∈ (optimistic sp A Φ t).locks) :
    l ∈ A.locks ∨ l ∈ live sp A Φ t ∨ (l.slot = sp.slot t ∧ Confirmation.optimisticSelect sp Φ t
      (joined sp A t) (veto sp A Φ t) (A.headView Φ (sp.slot t) ⊤) = some l.target) := by
  classical
  unfold optimistic at hl
  dsimp only at hl
  by_cases hc : joined sp A t ∧ 0 < sp.slot t ∧ t < sp.ts (sp.slot t) + 2 * sp.Δ
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)] at hl
    split at hl
    · exact Or.inl hl
    · rename_i x hx
      rcases List.mem_cons.mp hl with rfl | hl
      · exact Or.inr (Or.inr ⟨rfl, hx⟩)
      · exact Or.inr (Or.inl hl)
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)] at hl
    split at hl
    · exact Or.inl hl
    · rename_i x hx
      rcases List.mem_cons.mp hl with rfl | hl
      · exact Or.inr (Or.inr ⟨rfl, hx⟩)
      · exact Or.inr (Or.inl hl)

/-- **Optimistic locks stay on `b`'s line.** Three quarters of the committee cannot be found
off the line when every nonfaulty held vote is on it and fewer than three quarters of the
seats are faulty. -/
theorem optimisticSelect_comparable (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree)
    {joined : Prop} {veto : Node → Prop} {V : Declaration sp.n Node} {b x : Node}
    (seats F : Finset (Fin sp.n)) (hseats : seats.card = sp.committeeSize)
    (hFault : 4 * (seats ∩ F).card < 3 * seats.card)
    (hAssigned : ∀ a ∈ V.support, a.signer ∈ seats)
    (hHonest : ∀ a ∈ V.support, a.signer ∉ F → (∃ B ∈ Φ.tree, B.root = a.target.root) →
      Extends Φ b a.target ∨ Extends Φ a.target b)
    (h : Confirmation.optimisticSelect sp Φ t joined veto V = some x) :
    Extends Φ b x ∨ Extends Φ x b := by
  classical
  have hq := Confirmation.actual_quorum_of_optimisticSelect h (Relation.ReflTransGen.refl)
  by_contra hx
  have hsub : Confirmation.actual Φ { V with held := V.support } x ⊆ seats ∩ F := by
    intro k hk
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨ha, hxa, hr⟩ := Finset.mem_filter.mp ha
    refine Finset.mem_inter.mpr ⟨hAssigned a ha, ?_⟩
    by_contra hF
    exact hx (comparable_of_extends hRoot (hHonest a ha hF hr) hxa)
  have := Finset.card_le_card hsub
  omega

open Classical in
/-- Honest signers whose only held vote is `b` are counted for every ancestor of `b`, and
only for those. -/
theorem score_bounds {D : Declaration sp.n Node} {b x : Node} (seats H : Finset (Fin sp.n))
    (hPart : D.participants ⊆ seats)
    (hVotes : ∀ k ∈ H, ∃ a ∈ D.held, a.signer = k ∧ a ∈ D.support ∧ a.target = b ∧
      ∀ a' ∈ D.held, a'.signer = k → a' = a) (w : Bool := false) :
    (Extends Φ x b → H.card ≤ D.score (Extends Φ x) w) ∧
      (¬ Extends Φ x b → D.score (Extends Φ x) w ≤ (seats \ H).card) := by
  classical
  let _ : DecidableEq Node := Classical.decEq _
  have hown {k} (hk : k ∈ H) : ∃ a ∈ D.held, a.signer = k ∧ a ∈ D.support ∧ a.target = b ∧
      D.held.filter (fun v => v.signer = k) = {a} := by
    obtain ⟨a, ha, hka, hs, hb, hu⟩ := hVotes k hk
    refine ⟨a, ha, hka, hs, hb, ?_⟩
    ext v
    simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun h => hu v h.1 h.2, fun h => h ▸ ⟨ha, hka⟩⟩
  constructor
  · intro hxb
    apply Finset.card_le_card
    intro k hk
    obtain ⟨a, ha, rfl, hs, hb, he⟩ := hown hk
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨a, ha, rfl⟩, ?_⟩
    rw [he]
    simp only [Finset.card_singleton, lt_irrefl, ite_false, Finset.mem_singleton,
      exists_eq_left]
    exact ⟨hs, hb ▸ hxb⟩
  · intro hxb
    apply Finset.card_le_card
    intro k hk
    obtain ⟨hp, hk⟩ := Finset.mem_filter.mp hk
    refine Finset.mem_sdiff.mpr ⟨hPart hp, fun hkH => ?_⟩
    obtain ⟨a, -, -, -, hb, he⟩ := hown hkH
    rw [he] at hk
    simp only [Finset.card_singleton, lt_irrefl, ite_false, Finset.mem_singleton,
      exists_eq_left] at hk
    exact hxb (hb ▸ hk.2)

/-- **The regular confirmation of an honest supermajority is its target.** More than two thirds
of the seats are honest signers whose only held vote is an early resolved vote for the
candidate `b` at PENDING. -/
theorem getConfirmation_eq (hTree : Φ.tree.Finite)
    (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree) {s : Nat} {b : Node}
    {D : Declaration sp.n Node} (hb : Confirmation.Candidate Φ s b)
    (seats H : Finset (Fin sp.n)) (hHs : H ⊆ seats) (hFault : 3 * (seats \ H).card < seats.card)
    (hPart : D.participants ⊆ seats)
    (hVotes : ∀ k ∈ H, ∃ a ∈ D.held, a.signer = k ∧ a ∈ D.support ∧ a.target = b ∧
      ∀ a' ∈ D.held, a'.signer = k → a' = a) :
    Confirmation.getConfirmation Φ s D = some b := by
  classical
  have hsd := Finset.card_sdiff_add_card_inter seats H
  rw [Finset.inter_eq_right.mpr hHs] at hsd
  have hpH : H.card ≤ D.participants.card := by
    apply Finset.card_le_card
    intro k hk
    obtain ⟨a, ha, rfl, -⟩ := hVotes k hk
    exact Finset.mem_image.mpr ⟨a, ha, rfl⟩
  have hpS := Finset.card_le_card hPart
  let p := fun x => Confirmation.Candidate Φ s x ∧ D.participants.card < 2 * D.score (Extends Φ x)
  have hbp : p b := ⟨hb, by
    have := (score_bounds (Φ := Φ) (x := b) seats H hPart hVotes).1 .refl
    omega⟩
  have hbelow : ∀ y, p y → Extends Φ y b := by
    intro y hy
    by_contra hyb
    have := (score_bounds (Φ := Φ) (x := y) seats H hPart hVotes).2 hyb
    omega
  have hroots : ∀ y, p y → ∃ B ∈ Φ.tree, B.root = y.root := by
    rintro y ⟨⟨B, hB, -, hr, -⟩, -⟩
    exact ⟨B, hB, hr⟩
  obtain ⟨m, hm⟩ := Confirmation.deepest_exists hTree hbp hroots
  have hmb := hbelow m (Confirmation.deepest_spec hm).1
  have hbm := Confirmation.extends_deepest hTree hRoot hm hbp (Or.inr hmb)
  change Confirmation.deepest Φ p = some b
  rw [hm, extends_antisymm hTree hRoot hmb hbm]

open Classical in
/-- **Regular confirmation records and fast-locks the batch candidate.** With the anchor on
the candidate's line, `regular` records `b`, writes a fast lock at `b`, and adds no lock off
the line below `b`. -/
theorem regular_confirms (hTree : Φ.tree.Finite)
    (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree) {s : Nat} {b : Node}
    (hb : Confirmation.Candidate Φ s b) (hgen : b.root ≠ sp.genesisRoot)
    (seats H : Finset (Fin sp.n)) (hHs : H ⊆ seats) (hseats : seats.card = sp.committeeSize)
    (hFault : 3 * (seats \ H).card < seats.card)
    (hPart : (A.headView Φ s ⊤).participants ⊆ seats)
    (hVotes : ∀ k ∈ H, ∃ a ∈ (A.headView Φ s ⊤).held, a.signer = k ∧
      a ∈ (A.headView Φ s (ETime.of (sp.ts s + 2 * sp.Δ))).support ∧ a.target = b ∧
      ∀ a' ∈ (A.headView Φ s ⊤).held, a'.signer = k → a' = a)
    (hAnchor : Extends Φ b (anchor sp A Φ t) ∨ Extends Φ (anchor sp A Φ t) b) :
    Extends Φ b (regular sp A Φ t s).latestConfirmed ∧
      (⟨b, s, true, fastExpiry sp A Φ t s⟩ : Lock) ∈ (regular sp A Φ t s).locks ∧
      ∀ l ∈ (regular sp A Φ t s).locks,
        l ∈ live sp A Φ t ∨ (l.slot = s ∧ Extends Φ l.target b) := by
  classical
  let D : Declaration sp.n Node := {A.headView Φ s ⊤ with
    support := (A.headView Φ s (ETime.of (sp.ts s + 2 * sp.Δ))).support}
  have hc : Confirmation.getConfirmation Φ s D = some b :=
    getConfirmation_eq hTree hRoot hb seats H hHs hFault hPart hVotes
  have hveto : ¬ veto sp A Φ t b := fun h => hAnchor.elim h.1 h.2
  have hD : D.participants ⊆ seats := hPart
  have hsd := Finset.card_sdiff_add_card_inter seats H
  rw [Finset.inter_eq_right.mpr hHs] at hsd
  have hscore := (score_bounds (Φ := Φ) (x := b) (D := D) seats H hD hVotes).1 .refl
  have hroot : ∀ {p : Node → Prop}, (∀ y, p y → Confirmation.Candidate Φ s y) →
      ∀ y, p y → ∃ B ∈ Φ.tree, B.root = y.root := by
    intro p hp y hy
    obtain ⟨B, hB, -, hr, -⟩ := hp y hy
    exact ⟨B, hB, hr⟩
  unfold regular
  dsimp only
  rw [hc]
  dsimp only
  simp only [hveto, ↓reduceIte]
  refine ⟨?_, ?_, ?_⟩
  · unfold record
    split
    · assumption
    · exact .refl
  · apply List.mem_append_left
    apply List.mem_append_left
    rw [Confirmation.deepest_eq_of_top hTree hRoot
      ⟨⟨hb, fun h => hgen (congrArg Node.root h), .refl, hveto⟩, by
      rw [← hseats]; change seats.card ≤ 2 * D.score (Extends Φ b); omega⟩
      (fun y hy => hy.1.2.2.1) (hroot fun y hy => hy.1.1)]
    exact List.mem_singleton_self _
  · intro l hl
    rcases List.mem_append.mp hl with hl | hl
    · rcases List.mem_append.mp hl with hl | hl
      · cases hf : Confirmation.deepest Φ _ with
        | none => rw [hf] at hl; simp at hl
        | some y =>
          rw [hf] at hl
          obtain rfl := List.mem_singleton.mp hl
          exact Or.inr ⟨rfl, (Confirmation.deepest_spec hf).1.1.2.2.1⟩
      · cases hz : Confirmation.deepest Φ _ with
        | none => rw [hz] at hl; simp at hl
        | some y =>
          rw [hz] at hl
          obtain rfl := List.mem_singleton.mp hl
          exact Or.inr ⟨rfl, (Confirmation.deepest_spec hz).1.1.2.2.1⟩
    · exact Or.inl hl

open Classical in
/-- **Regular confirmation above an honest supermajority's common ancestor.** More than two
thirds of the seats are signers with a unique held vote, early-resolved, at or above `x`. The
anchor is on the line of every honest target. Then `regular` confirms and records a node at or
above `x`, fast-locks a node at or above `x`, and every lock it writes is on `x`'s line. -/
theorem regular_confirms_above (hTree : Φ.tree.Finite)
    (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree) {s : Nat} {x : Node}
    (hx : Confirmation.Candidate Φ s x) (hgen : x.root ≠ sp.genesisRoot)
    (seats H : Finset (Fin sp.n)) (hHs : H ⊆ seats) (hseats : seats.card = sp.committeeSize)
    (hFault : 3 * (seats \ H).card < seats.card)
    (hPart : (A.headView Φ s ⊤).participants ⊆ seats)
    (hVotes : ∀ k ∈ H, ∃ a ∈ (A.headView Φ s ⊤).held, a.signer = k ∧
      a ∈ (A.headView Φ s (ETime.of (sp.ts s + 2 * sp.Δ))).support ∧ Extends Φ x a.target ∧
      ∀ a' ∈ (A.headView Φ s ⊤).held, a'.signer = k → a' = a)
    (hAnchor : ∀ k ∈ H, ∀ a ∈ (A.headView Φ s ⊤).held, a.signer = k →
      Extends Φ a.target (anchor sp A Φ t) ∨ Extends Φ (anchor sp A Φ t) a.target) :
    Extends Φ x (regular sp A Φ t s).latestConfirmed ∧
      (∃ y, Extends Φ x y ∧ (⟨y, s, true, fastExpiry sp A Φ t s⟩ : Lock) ∈
        (regular sp A Φ t s).locks) ∧
      ∀ l ∈ (regular sp A Φ t s).locks,
        l ∈ live sp A Φ t ∨ (l.slot = s ∧ (Extends Φ x l.target ∨ Extends Φ l.target x)) := by
  classical
  let _ : DecidableEq Node := Classical.decEq _
  let D : Declaration sp.n Node := {A.headView Φ s ⊤ with
    support := (A.headView Φ s (ETime.of (sp.ts s + 2 * sp.Δ))).support}
  have hD : D.participants ⊆ seats := hPart
  have hsd := Finset.card_sdiff_add_card_inter seats H
  rw [Finset.inter_eq_right.mpr hHs] at hsd
  have hpS := Finset.card_le_card hD
  -- honest positives for every ancestor of `x`
  have hown {k} (hk : k ∈ H) : ∃ a ∈ D.held, a.signer = k ∧ a ∈ D.support ∧ Extends Φ x a.target ∧
      D.held.filter (fun v => v.signer = k) = {a} := by
    obtain ⟨a, ha, hka, hs, hb, hu⟩ := hVotes k hk
    refine ⟨a, ha, hka, hs, hb, ?_⟩
    ext v
    simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun h => hu v h.1 h.2, fun h => h ▸ ⟨ha, hka⟩⟩
  have up : ∀ y, Extends Φ y x → H.card ≤ D.score (Extends Φ y) := by
    intro y hy
    apply Finset.card_le_card
    intro k hk
    obtain ⟨a, ha, rfl, hs, hb, he⟩ := hown hk
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨a, ha, rfl⟩, ?_⟩
    rw [he]
    simp only [Finset.card_singleton, lt_irrefl, ite_false, Finset.mem_singleton, exists_eq_left]
    exact ⟨hs, hy.trans hb⟩
  -- a node with more than the faulty share of positives is below some honest target
  have pos : ∀ y, (seats \ H).card < D.score (Extends Φ y) →
      ∃ k ∈ H, ∃ a ∈ D.held, a.signer = k ∧ Extends Φ y a.target := by
    intro y hy
    by_contra hno
    push Not at hno
    unfold Declaration.score at hy
    refine absurd hy (not_lt.mpr (Finset.card_le_card ?_))
    intro k hk
    obtain ⟨hp, hk⟩ := Finset.mem_filter.mp hk
    refine Finset.mem_sdiff.mpr ⟨hD hp, fun hkH => ?_⟩
    obtain ⟨a, ha, rfl, -, -, he⟩ := hown hkH
    rw [he] at hk
    simp only [Finset.card_singleton, lt_irrefl, ite_false, Finset.mem_singleton,
      exists_eq_left] at hk
    exact hno _ hkH a ha rfl hk.2
  have line : ∀ y, (seats \ H).card < D.score (Extends Φ y) →
      (Extends Φ x y ∨ Extends Φ y x) ∧ ¬ veto sp A Φ t y := by
    intro y hy
    obtain ⟨k, hk, a, ha, rfl, hya⟩ := pos y hy
    obtain ⟨a', ha', ha'k, -, hxa', he⟩ := hown hk
    have : a = a' := by
      have : a ∈ D.held.filter (fun v => v.signer = a.signer) := Finset.mem_filter.mpr ⟨ha, rfl⟩
      rw [he] at this
      exact Finset.mem_singleton.mp this
    subst this
    refine ⟨extends_total hRoot hxa' hya, fun hv => ?_⟩
    rcases hAnchor _ hk a ha ha'k with h | h
    · exact hv.1 (hya.trans h)
    · rcases extends_total hRoot hya h with h' | h'
      · exact hv.1 h'
      · exact hv.2 h'
  have hpH : H.card ≤ D.participants.card := by
    apply Finset.card_le_card
    intro k hk
    obtain ⟨a, ha, rfl, -⟩ := hown hk
    exact Finset.mem_image.mpr ⟨a, ha, rfl⟩
  have hux : H.card ≤ D.score (Extends Φ x) := up x Relation.ReflTransGen.refl
  have hxs : (seats \ H).card < D.score (Extends Φ x) := by omega
  have hroot : ∀ {p : Node → Prop}, (∀ y, p y → Confirmation.Candidate Φ s y) →
      ∀ y, p y → ∃ B ∈ Φ.tree, B.root = y.root := by
    intro p hp y hy
    obtain ⟨B, hB, -, hr, -⟩ := hp y hy
    exact ⟨B, hB, hr⟩
  let pc := fun y => Confirmation.Candidate Φ s y ∧ D.participants.card < 2 * D.score (Extends Φ y)
  have hxc : pc x := ⟨hx, by omega⟩
  obtain ⟨c, hc⟩ := Confirmation.deepest_exists hTree hxc (hroot fun y hy => hy.1)
  have hcs := (Confirmation.deepest_spec hc).1
  have hcl := line c (by have := hcs.2; omega)
  have hxc' : Extends Φ x c :=
    Confirmation.extends_deepest hTree hRoot hc hxc hcl.1
  have hget : Confirmation.getConfirmation Φ s D = some c := hc
  have hxv : ¬ veto sp A Φ t x := (line x hxs).2
  unfold regular
  dsimp only
  rw [hget]
  dsimp only
  simp only [hcl.2, ↓reduceIte]
  refine ⟨?_, ?_, ?_⟩
  · unfold record
    split
    · exact hxc'.trans (by assumption)
    · exact hxc'
  · let pf := fun y => (Confirmation.Candidate Φ s y ∧ y ≠ ⟨sp.genesisRoot, .pending⟩ ∧
      Extends Φ y c ∧ ¬veto sp A Φ t y) ∧ sp.committeeSize ≤ 2 * D.score (Extends Φ y)
    have hxf : pf x := ⟨⟨hx, fun h => hgen (congrArg Node.root h), hxc', hxv⟩, by omega⟩
    obtain ⟨f, hf⟩ := Confirmation.deepest_exists hTree hxf (hroot fun y hy => hy.1.1)
    have hfs := (Confirmation.deepest_spec hf).1
    refine ⟨f, Confirmation.extends_deepest hTree hRoot hf hxf
      (extends_total hRoot hxc' hfs.1.2.2.1), ?_⟩
    apply List.mem_append_left
    apply List.mem_append_left
    rw [hf]
    exact List.mem_singleton_self _
  · intro l hl
    rcases List.mem_append.mp hl with hl | hl
    · rcases List.mem_append.mp hl with hl | hl
      · cases hf : Confirmation.deepest Φ _ with
        | none => rw [hf] at hl; simp at hl
        | some y =>
          rw [hf] at hl
          obtain rfl := List.mem_singleton.mp hl
          exact Or.inr ⟨rfl, extends_total hRoot hxc' (Confirmation.deepest_spec hf).1.1.2.2.1⟩
      · cases hz : Confirmation.deepest Φ _ with
        | none => rw [hz] at hl; simp at hl
        | some y =>
          rw [hz] at hl
          obtain rfl := List.mem_singleton.mp hl
          exact Or.inr ⟨rfl, extends_total hRoot hxc' (Confirmation.deepest_spec hz).1.1.2.2.1⟩
    · exact Or.inl hl

/-- A fast lock written at most two slots back is unexpired at the current slot. -/
theorem slot_le_fastExpiry {s : Nat} (hs : sp.slot t ≤ s + 2) :
    sp.slot t ≤ fastExpiry sp A Φ t s := by
  unfold fastExpiry
  dsimp only
  have hk := sp.two_le_k
  apply le_min (by omega)
  cases hm : (((live sp A Φ t).filter fun l => l.fast && l.slot < s).map Lock.expiry).max? with
  | none => exact hs.trans (Nat.add_le_add_left sp.two_le_c s)
  | some m =>
    simp only [Option.elim_some]
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp (List.max?_mem hm)
    obtain ⟨l₀, -, he, -, -, -, hx, -⟩ := mem_live (List.mem_filter.mp hl).1
    rw [hx]
    omega

theorem receive_locks (m : Message sp.n) :
    (receive sp A t m).locks = A.locks ∧
      (receive sp A t m).latestConfirmed = A.latestConfirmed := by
  cases m <;> dsimp only [receive] <;> (try split_ifs) <;> exact ⟨rfl, rfl⟩

theorem walk_locks (proposer atPtc : Bool) :
    (walk sp A Φ t proposer atPtc).1.locks = (unlock sp A Φ t
      (if atPtc then A.headView Φ (sp.slot t) ⊤ else (views sp A Φ t proposer))
      (if atPtc then sp.slot t else sp.slot t - 1)).locks := rfl

/-- The locks after a HEAD attempt: unchanged, or the slot's unlock followed by an
optimistic step on the state with the new ballot. -/
theorem tryHead_locks (self : Fin sp.n) {l : Lock} (hl : l ∈ (tryHead sp A Φ t self).1.locks) :
    l ∈ A.locks ∨ ∃ U : State sp.n,
      U.locks = (unlock sp A Φ t (views sp A Φ t false) (sp.slot t - 1)).locks ∧
      (l ∈ U.locks ∨ l ∈ live sp U Φ t ∨ (l.slot = sp.slot t ∧
        Confirmation.optimisticSelect sp Φ t (joined sp U t) (veto sp U Φ t)
          (U.headView Φ (sp.slot t) ⊤) = some l.target)) := by
  unfold tryHead at hl
  dsimp only at hl
  split at hl
  · exact Or.inl hl
  have hw := walk_locks (sp := sp) (A := A) (Φ := Φ) (t := t) false false
  generalize walk sp A Φ t false = w at hl hw
  obtain ⟨U, H, d⟩ := w
  simp only [Bool.false_eq_true, ↓reduceIte] at hw
  dsimp only at hl
  split at hl
  · exact Or.inl hl
  split at hl
  · exact Or.inr ⟨_, hw, Or.inl hl⟩
  rcases optimistic_locks hl with h | h | h
  · refine Or.inr ⟨_, ?_, Or.inl h⟩
    exact (receive_locks _).1.trans hw
  · refine Or.inr ⟨_, ?_, Or.inr (Or.inl h)⟩
    exact (receive_locks _).1.trans hw
  · refine Or.inr ⟨_, ?_, Or.inr (Or.inr h)⟩
    exact (receive_locks _).1.trans hw

/-- The locks after a tick: unchanged, a HEAD attempt, or the regular confirmation of the
previous slot. The PTC walk keeps only its tallies. -/
theorem tick_locks (self : Fin sp.n) {l : Lock} (hl : l ∈ (tick sp A Φ t self).1.locks) :
    l ∈ A.locks ∨ l ∈ (tryHead sp A Φ t self).1.locks ∨
      (t = sp.ts (sp.slot t) + 2 * sp.Δ ∧ 0 < sp.slot t ∧
        l ∈ (regular sp A Φ t (sp.slot t - 1)).locks) := by
  classical
  unfold tick at hl
  dsimp only at hl
  split at hl
  · exact Or.inl hl
  split at hl
  · exact Or.inr (Or.inl hl)
  split at hl
  · rename_i ht
    generalize hU : (if sp.slot t = 0 then A else regular sp A Φ t (sp.slot t - 1)) = U at hl
    have hlU : l ∈ U.locks := by
      split at hl
      · simpa only [receive_locks] using hl
      · exact hl
    subst hU
    split at hlU
    · exact Or.inl hlU
    · exact Or.inr (Or.inr ⟨ht, Nat.pos_of_ne_zero (by assumption), hlU⟩)
  · exact Or.inl hl

open Classical in
/-- **Optimistic selection of a three-quarter honest batch.** More than three quarters of the
seats are signers whose held votes all lie at or above `b`, each with one such vote resolved in
the frame; with `b` itself permitted, the selection is at or above `b`. -/
theorem optimisticSelect_extends (hTree : Φ.tree.Finite)
    (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree)
    {joined : Prop} {veto : Node → Prop} {V : Declaration sp.n Node} {b : Node}
    (hgate : joined ∧ 0 < sp.slot t ∧ t < sp.ts (sp.slot t) + 2 * sp.Δ)
    (hb : Confirmation.Candidate Φ (sp.slot t) b) (hveto : ¬ veto b)
    (seats Hn : Finset (Fin sp.n)) (hHs : Hn ⊆ seats) (hseats : seats.card = sp.committeeSize)
    (hFault : 4 * (seats \ Hn).card < seats.card)
    (hAssigned : ∀ a ∈ V.support, a.signer ∈ seats)
    (hHonest : ∀ a ∈ V.support, a.signer ∈ Hn → Extends Φ b a.target)
    (hCast : ∀ k ∈ Hn, ∃ a ∈ V.support, a.signer = k ∧ ∃ B ∈ Φ.tree, B.root = a.target.root) :
    ∃ y, Confirmation.optimisticSelect sp Φ t joined veto V = some y ∧ Extends Φ b y := by
  classical
  have hsd := Finset.card_sdiff_add_card_inter seats Hn
  rw [Finset.inter_eq_right.mpr hHs] at hsd
  let p := fun x => Confirmation.Candidate Φ (sp.slot t) x ∧ ¬ veto x ∧
    3 * sp.committeeSize ≤ 4 * (Confirmation.actual Φ { V with held := V.support } x).card
  have hHa : Hn ⊆ Confirmation.actual Φ { V with held := V.support } b := by
    intro k hk
    obtain ⟨a, ha, rfl, hr⟩ := hCast k hk
    exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hHonest a ha hk, hr⟩, rfl⟩
  have hbp : p b := ⟨hb, hveto, by have := Finset.card_le_card hHa; omega⟩
  have hcomp : ∀ y, p y → Extends Φ b y ∨ Extends Φ y b := by
    intro y hy
    by_contra hy'
    push Not at hy'
    have hsub : Confirmation.actual Φ { V with held := V.support } y ⊆ seats \ Hn := by
      intro k hk
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hk
      obtain ⟨ha, hya, -⟩ := Finset.mem_filter.mp ha
      refine Finset.mem_sdiff.mpr ⟨hAssigned a ha, fun hH => ?_⟩
      rcases extends_total hRoot hya (hHonest a ha hH) with h | h
      · exact hy'.2 h
      · exact hy'.1 h
    have := Finset.card_le_card hsub
    have := hy.2.2
    omega
  have hroots : ∀ y, p y → ∃ B ∈ Φ.tree, B.root = y.root := by
    rintro y ⟨⟨B, hB, -, hr, -⟩, -⟩
    exact ⟨B, hB, hr⟩
  obtain ⟨m, hm⟩ := Confirmation.deepest_exists hTree hbp hroots
  refine ⟨m, ?_, ?_⟩
  · unfold Confirmation.optimisticSelect
    rw [ite_eq_left_of_eq_true _ _ (eq_true hgate)]
    exact hm
  · rcases hcomp m (Confirmation.deepest_spec hm).1 with h | h
    · exact h
    · have := Confirmation.extends_deepest hTree hRoot hm hbp (Or.inr h)
      rw [extends_antisymm hTree hRoot h this]

/-- **The anchor is above a supported lock.** An anchor on `b`'s line, with a live lock at or
above `b`, is itself at or above `b`: it is the deepest live target. -/
theorem extends_anchor_of_comparable (hTree : Φ.tree.Finite)
    (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree) {b : Node}
    (hc : Extends Φ b (anchor sp A Φ t) ∨ Extends Φ (anchor sp A Φ t) b)
    {l : Lock} (hl : l ∈ live sp A Φ t) (hbl : Extends Φ b l.target) :
    Extends Φ b (anchor sp A Φ t) := by
  classical
  rcases hc with hc | hc
  · exact hc
  let p := fun x => ∃ l ∈ live sp A Φ t, l.target = x
  have hroots : ∀ y, p y → ∃ B ∈ Φ.tree, B.root = y.root := by
    rintro y ⟨l, hl, rfl⟩
    exact live_root hl
  obtain ⟨m, hm⟩ := Confirmation.deepest_exists hTree (p := p) ⟨l, hl, rfl⟩ hroots
  have ha : anchor sp A Φ t = m := by
    change (Confirmation.deepest Φ p).getD _ = m
    rw [hm]; rfl
  rw [ha] at hc ⊢
  have hle := (Confirmation.deepest_spec hm).2 l.target ⟨l, hl, rfl⟩
  have hml := hc.trans hbl
  by_cases e : m = l.target
  · rw [e]; exact hbl
  · exact ((rank_lt_of_extends hTree hRoot hml e).not_ge hle).elim

open Classical in
/-- **An optimistic confirmation records its selection and fast-locks it.** -/
theorem optimistic_confirms {y : Node}
    (hgate : joined sp A t ∧ 0 < sp.slot t ∧ t < sp.ts (sp.slot t) + 2 * sp.Δ)
    (hy : Confirmation.optimisticSelect sp Φ t (joined sp A t) (veto sp A Φ t)
      (A.headView Φ (sp.slot t) ⊤) = some y) :
    (Extends Φ y (optimistic sp A Φ t).latestConfirmed) ∧
      (⟨y, sp.slot t, true, fastExpiry sp A Φ t (sp.slot t)⟩ : Lock) ∈
        (optimistic sp A Φ t).locks := by
  unfold optimistic
  dsimp only
  rw [ite_eq_left_of_eq_true _ _ (eq_true hgate)]
  split
  · rename_i hn
    exact absurd (hn.symm.trans hy) (by simp)
  · rename_i x hx
    obtain rfl : x = y := Option.some.inj (hx.symm.trans hy)
    refine ⟨?_, List.mem_cons_self⟩
    unfold record
    split
    · assumption
    · exact .refl

end AC

end Consensus.EpbsGoldilocks

end
