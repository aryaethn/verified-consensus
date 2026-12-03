module
public import ConsensusLeanTest.EpbsGoldilocks.G4bRejection.Kit

@[expose] public section

/-! # G1 after `t+10Δ`: a posited status-blind FG frame evicts `(B, FULL)`

AC-level regression of a posited FG frame; unreachable on Healthy runs: honest FG height pairs
come from the source chain (`createAtt` on `σ (σ src).Th`; `validAtt`), the honest source stays
on `B` (renewed fast lock on `(B, FULL)`), so the `D`-chain stalls at `h_B + 1` and `B` stays
viable via `Anc J B`. Not a G1 counterexample.

The frame: `B` (root 1, slot 1, digest 7) was confirmed FULL: the reader holds a fast lock and the
record on `(B, FULL)`, and `B`'s envelope and sample. No beacon binds `B` FULL. A faulty
proposer's `D` (root 2, slot 2) binds `B` EMPTY, and the frame posits `D` as the only viable head,
with `B` not one.

* `full_not_in_domain`: `(B, FULL)` leaves the walk domain although the reader holds `B`'s
  payload: FULL at a non-head beacon needs a FULL-binding child in the viable tree.
* `read_drops_full`: at a read of any slot after `B.slot + 1`, `live` retargets the lock to
  `(B, PENDING)`, the raw head is `D` (through `(B, EMPTY)`), and `(B, FULL)` is not on the
  confirmed chain, although the record still names it. -/

namespace Consensus.EpbsGoldilocks.Test.G4bRejection.G1Persistence

open Goldilocks

variable (sp : Goldilocks.AC.ACParams)

/-- Keys: `0` the faulty `f` (`D`'s proposer and builder), `1` `B`'s proposer, `2` `B`'s honest
waiting builder; distinct when `sp.n ≥ 3`. -/
def key (i : Nat) : Fin sp.n := ⟨i % sp.n, Nat.mod_lt _ sp.toParams.hn⟩

def f : Fin sp.n := key sp 0

def hdr (s : Nat) (k : Fin sp.n) (pp : Option Nat) (digest : Nat) : Header sp.n :=
  ⟨pp, ⟨s, k, digest, 0⟩, ⟨∅, ∅⟩, []⟩

/-- `B`, confirmed FULL. -/
def B : Beacon sp.n := ⟨1, some 0, 1, key sp 1, 0, [], hdr sp 1 (key sp 2) none 7⟩

/-- The faulty descendant `D`, binding `B` EMPTY. -/
def D : Beacon sp.n := ⟨2, some 1, 2, f sp, 0, [], hdr sp 2 (f sp) none 8⟩

/-- `B`'s envelope, signed by its honest waiting builder (key 2). -/
def env : Envelope sp.n := ⟨key sp 2, 1, 1, 7⟩

def lock (e : Nat) : Lock := ⟨⟨1, .full⟩, 1, true, e⟩

/-- `D` is the only viable head. -/
def Ψ : Frame sp.n := ⟨{B sp, D sp}, B sp, {D sp}⟩

/-- The reader: the lock and record on `(B, FULL)`, `B`'s envelope and sample. -/
def A (e : Nat) : State sp.n :=
  { latestConfirmed := ⟨1, .full⟩, proposerKey := f sp, blocks := [(D sp, 0), (B sp, 0)],
    locks := [lock e], envelopes := [(env sp, 0)], observations := [(⟨1, 1, 7⟩, 0)] }

theorem fin : (Ψ sp).tree.Finite := (Set.finite_singleton _).insert _

theorem inj : Set.InjOn Goldilocks.Block.root (Ψ sp).tree := by
  rintro X (rfl | rfl) Y (rfl | rfl) h <;> first | rfl | cases h

theorem parent {X C : Beacon sp.n} (hX : X ∈ (Ψ sp).tree) (hC : C ∈ (Ψ sp).tree)
    (h : C.parent = some X.root) : X = B sp ∧ C = D sp := by
  rcases hX with rfl | rfl <;> rcases hC with rfl | rfl <;> first | exact ⟨rfl, rfl⟩ | cases h

theorem B_not_head : B sp ∉ (Ψ sp).viableHeads := fun h => by cases congrArg Block.root h

theorem B_viable : B sp ∈ (Ψ sp).viableTree (Ψ sp).tree :=
  ⟨Or.inl rfl, Relation.ReflTransGen.refl, D sp, Or.inr rfl, rfl,
    Relation.ReflTransGen.single ⟨Or.inl rfl, Or.inr rfl, rfl⟩⟩

theorem D_viable : D sp ∈ (Ψ sp).viableTree (Ψ sp).tree :=
  ⟨Or.inr rfl, Relation.ReflTransGen.single ⟨Or.inl rfl, Or.inr rfl, rfl⟩, D sp, Or.inr rfl, rfl,
    Relation.ReflTransGen.refl⟩

/-- **The eviction.** `(B, FULL)` is outside the domain although the reader holds the payload. -/
theorem full_not_in_domain (e : Nat) :
    ReadyPayload (B sp) (A sp e).holds (A sp e).sampled id ∧
    ¬ AC.domain sp (A sp e) (Ψ sp) (Ψ sp).tree ⟨1, .full⟩ := by
  refine ⟨⟨env sp, ⟨0, List.mem_singleton_self _⟩, ⟨rfl, rfl, rfl, rfl⟩,
    ⟨0, List.mem_singleton_self _⟩⟩, ?_⟩
  rintro ⟨X, hX, hr, hs | ⟨-, hh | ⟨C, hC, hb⟩⟩⟩
  · cases hs
  · obtain rfl := inj sp hX.1 (Or.inl rfl) hr
    exact B_not_head sp hh
  · obtain ⟨rfl, rfl⟩ := parent sp hX.1 hC.1 hb.1
    exact absurd hb.2.2 (by simp [D, B, hdr])

/-- The ancestors of `(B, FULL)` are itself and `(B, PENDING)`. -/
theorem anc_full {x : Node} (h : Extends (Ψ sp) x ⟨1, .full⟩) :
    x = ⟨1, .full⟩ ∨ x = ⟨1, .pending⟩ := by
  refine of_extends_closed (Q := fun x : Node => x = ⟨1, .full⟩ ∨ x = ⟨1, .pending⟩)
    (fun a b he hb => ?_) h (Or.inl rfl)
  obtain ⟨X, hX, hXa, he | ⟨hbp, C, hC, hCb, hXC⟩⟩ := he
  · rcases hb with rfl | rfl
    · obtain rfl := inj sp hX (Or.inl rfl) he.2.1.symm
      exact Or.inr (node_eq hXa.symm he.1)
    · exact absurd he.2.2 (by simp)
  · obtain ⟨rfl, rfl⟩ := parent sp hX hC hXC.1
    rcases hb with rfl | rfl
    · cases hbp
    · cases hCb

theorem live_A (e : Nat) (u : Time) (hu : sp.slot u ≤ e) :
    AC.live sp (A sp e) (Ψ sp) u = [⟨⟨1, .pending⟩, 1, true, e⟩] := by
  have hd : Confirmation.deepest (Ψ sp) (fun x => AC.domain sp (A sp e) (Ψ sp) (Ψ sp).tree x ∧
      Extends (Ψ sp) x ⟨1, .full⟩) = some ⟨1, .pending⟩ := by
    refine deepest_eq_top (fin sp) (inj sp) ⟨⟨B sp, B_viable sp, rfl, Or.inl rfl⟩,
      Relation.ReflTransGen.single ⟨B sp, Or.inl rfl, rfl, Or.inl ⟨rfl, rfl, by decide⟩⟩⟩
      fun y hy => ?_
    rcases anc_full sp hy.2 with rfl | rfl
    · exact ((full_not_in_domain sp e).2 hy.1).elim
    · exact Relation.ReflTransGen.refl
  unfold AC.live
  rw [show (A sp e).locks = [lock e] from rfl, List.filterMap_cons, List.filterMap_nil,
    ite_eq_left ⟨by simpa [lock] using hu, B sp, Or.inl rfl, rfl⟩]
  simp only [lock, hd, Option.map_some]

theorem anchor_A (e : Nat) (u : Time) (hu : sp.slot u ≤ e) :
    AC.anchor sp (A sp e) (Ψ sp) u = ⟨1, .pending⟩ := by
  unfold AC.anchor
  rw [live_A sp e u hu, deepest_eq_single ⟨_, List.mem_singleton_self _, rfl⟩
    (fun y ⟨l, hl, hy⟩ => by rw [List.mem_singleton.1 hl] at hy; exact hy.symm)]
  rfl

theorem beacon_B : AC.beacon sp (Ψ sp) ⟨1, .pending⟩ = B sp := by
  unfold AC.beacon
  rw [dite_eq_left ⟨B sp, Or.inl rfl, rfl⟩]
  generalize_proofs h
  exact inj sp h.choose_spec.1 (Or.inl rfl) h.choose_spec.2

/-- The walk from `(B, PENDING)` after `B`'s next slot takes EMPTY and enters `D`. -/
theorem headWalk_D (a : Node) (s : Nat) (hs : 2 < s) (heads votes : Declaration sp.n Node)
    (ptc : Beacon sp.n → PtcCount sp.n) (dom : Node → Prop) (signed : Envelope sp.n → Prop)
    (hF : ¬ dom ⟨1, .full⟩) (hE : dom ⟨1, .empty⟩) (hD : dom ⟨2, .pending⟩) (k : Nat) :
    (headWalk (Ψ sp) a s heads ptc votes dom signed id (k + 1) (B sp) .pending).root = 2 := by
  have hst : chooseStatus (Ψ sp) a s (B sp) heads (ptc (B sp)) dom signed id votes = .empty := by
    unfold chooseStatus
    rw [ite_eq_right (show ¬ s ≤ (B sp).slot by simp [B]; omega),
      ite_eq_right (show ¬ s = (B sp).slot + 1 by simp [B]; omega)]
    unfold ForkChoice.olderStatus
    dsimp only
    rw [ite_eq_right (fun h => hF h.1.1), ite_eq_left (show dom ⟨(B sp).root, .empty⟩ from hE)]
  rw [headWalk]
  dsimp only
  generalize hg : @ite _ (Status.pending = Status.pending) _
    (chooseStatus (Ψ sp) a s (B sp) heads (ptc (B sp)) dom signed id votes) Status.pending = st
  rw [ite_eq_left rfl, hst] at hg
  subst hg
  split
  · rename_i h
    obtain ⟨⟨hC, -, hb, -⟩, -⟩ := h.choose_spec
    rw [(parent sp (Or.inl rfl) hC hb.1).2]
    exact headWalk_leaf (fun C hC hp => by rcases hC with rfl | rfl <;> cases hp) _ _ _ _ _ _ _ _ _
  · rename_i h
    refine (h ⟨D sp, ⟨Or.inr rfl, hD, ⟨rfl, by simp [B, D], rfl⟩, Or.inl (B_not_head sp)⟩,
      fun X hX => ?_⟩).elim
    rw [(parent sp (Or.inl rfl) hX.1 hX.2.2.1.1).2]
    exact Or.inr ⟨rfl, le_rfl⟩

/-- **The read.** At any read of a slot after `B.slot + 1` while the lock lives, the reader's
lock is retargeted to `(B, PENDING)`, its raw head is `D`, and `B` is on its confirmed chain only
at PENDING, never FULL, although its record is `(B, FULL)`. -/
theorem read_drops_full (e : Nat) (u : Time) (hs : 2 < sp.slot u) (hu : sp.slot u ≤ e) :
    AC.anchor sp (A sp e) (Ψ sp) u = ⟨1, .pending⟩ ∧
    (A sp e).latestConfirmed = ⟨1, .full⟩ ∧
    (AC.outputHead sp (A sp e) (Ψ sp) u).root = (D sp).root ∧
    (B sp, .full) ∉ refinedPath ((A sp e).blocks.map Prod.fst)
      (AC.refinedTip sp (A sp e) (Ψ sp) u) := by
  have hout : (AC.outputHead sp (A sp e) (Ψ sp) u).root = 2 := by
    unfold AC.outputHead
    dsimp only
    rw [anchor_A sp e u hu, beacon_B,
      show (Ψ sp).tree.ncard = 1 + 1 from Set.ncard_pair (by simp [B, D])]
    exact headWalk_D sp _ _ hs _ _ _ _ _ (full_not_in_domain sp e).2
      ⟨B sp, B_viable sp, rfl, Or.inr ⟨fun h => Status.noConfusion h,
        Or.inr ⟨D sp, D_viable sp, rfl, by simp [B, D], rfl⟩⟩⟩
      ⟨D sp, D_viable sp, rfl, Or.inl rfl⟩ _
  refine ⟨anchor_A sp e u hu, rfl, hout, ?_⟩
  have htip : AC.refinedTip sp (A sp e) (Ψ sp) u = ⟨1, .pending⟩ := by
    unfold AC.refinedTip
    dsimp only
    cases hd : Confirmation.deepest (Ψ sp) _ with
    | none => rfl
    | some x =>
      obtain ⟨-, hx, hxH⟩ := deepest_spec hd
      rcases anc_full sp hx with rfl | rfl
      · -- `(B, FULL)` has no strict descendant: no beacon binds `B` FULL.
        have := of_extended_closed (Q := (· = (⟨1, .full⟩ : Node))) (fun a b he ha => by
          subst ha
          obtain ⟨X, hX, hXa, he | ⟨-, C, hC, -, hXC⟩⟩ := he
          · cases he.1
          · obtain ⟨rfl, rfl⟩ := parent sp hX hC hXC.1
            exact absurd hXC.2.2 (by simp [B, D, hdr])) hxH rfl
        rw [this] at hout
        cases hout
      · rfl
  rw [htip]
  simp [refinedPath, refinedPath.collect, A, B, D]

end Consensus.EpbsGoldilocks.Test.G4bRejection.G1Persistence

end
