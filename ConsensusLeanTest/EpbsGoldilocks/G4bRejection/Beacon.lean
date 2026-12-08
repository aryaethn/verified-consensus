module
public import ConsensusLeanTest.EpbsGoldilocks.G4bRejection.Kit

@[expose] public section

/-! # G4(b) conjunct 2: a pre-GST fast lock vetoes the honest proposal

AC-level obstruction; full-run counterexample open. The AC-level regression of the M3 plan's
§2.1 mechanism, corrected for honest relay. Slots `9, 10, 11` stand for `s−2, s−1, s` (late
enough, at `Δ = 1` and catch-up 19, for a reader ready at the 2Δ cutoff and not at the batch
start). `P` (root 1, slot 9, digest 7) is the honest head; the faulty sole C1 seat `f` of slot 10
proposes `h′` (root 2) binding `P` EMPTY; the honest slot-11 proposal `b` (root 3, another key)
binds `P` FULL. `f` signs two slot-10 HEAD votes: `vA` on `(h′, PENDING)`, delivered first to the
late waker `L` only, and `vA'` on `(P, PENDING)`, delivered to the other honest nodes.

* `lock_written` (the lock): in slot 10 before its 2Δ cut, `L` holds `h′` and `vA` alone. The
  Spec's `AC.optimistic` writes the slot-10 fast lock `(h′, PENDING)` (expiry 12 when `c = 2`)
  and records `(h′, PENDING)`: the sole signer meets `3N ≤ 4·actual` for `N = 1`.
* `proposer_stops_at_P` (relay): `L` relays `h′` and `vA`, so every honest node holds both of
  `f`'s votes before the slot-11 proposal. The equivocator counts as a wildcard on both statuses
  of `P` (`score_pair`), the older split takes FULL, and `h′`, which binds EMPTY, is not a child
  of `(P, FULL)`. The proposer walk stops at `(P, FULL)`, so `b` binds `P` FULL and conflicts
  with `h′`.
* `proposer_follows_h'_without_equivocation` (control, the plan's original trace): with only the
  relayed `vA`, the split takes EMPTY and the walk descends into `h′`, so the honest proposal
  would extend `h′` and no veto arises. Relay closes the non-equivocating trace.
* `read_vetoes_b` (the read in slot 11): `L`'s unlock (batch 10) leaves its state unchanged, the
  anchor stays `(h′, PENDING)`, `(b, PENDING)` is vetoed, the raw head stays on `h′`, and the
  confirmed chain (`refinedPath` at `refinedTip`) contains `b` at no status.
* `unvetoed_roots`, `tip_excludes_b`: through the window, a record that `optimistic` can write
  is unvetoed, hence on root 1 or 2, and every such record keeps `b` off the confirmed chain.
* `b_qualifies`: `L` holds the honest slot-11 vote on `(b, PENDING)` and, but for the veto, `b`
  is an optimistic candidate with a 3/4 quorum, so the veto is the only gate. -/

namespace Consensus.EpbsGoldilocks.Test.G4bRejection.Beacon

open Goldilocks

variable (sp : Goldilocks.AC.ACParams)

/-- Keys: `0` the faulty `f`, `1` `b`'s honest proposer and builder, `2` the honest slot-11 C1
seat, `3` `P`'s honest proposer and builder; distinct when `sp.n ≥ 4`, as in the trace. -/
def key (i : Nat) : Fin sp.n := ⟨i % sp.n, Nat.mod_lt _ sp.toParams.hn⟩

def f : Fin sp.n := key sp 0

def hdr (s : Nat) (k : Fin sp.n) (pp : Option Nat) (digest : Nat) : Header sp.n :=
  ⟨pp, ⟨s, k, digest, 0⟩, ⟨∅, ∅⟩, []⟩

/-- The honest head `P`: root 1, slot 1, digest 7. -/
def P : Beacon sp.n := ⟨1, some 0, 9, key sp 3, 0, [], hdr sp 9 (key sp 3) none 7⟩

/-- The faulty slot-10 proposal `h′`, binding `P` EMPTY. -/
def H : Beacon sp.n := ⟨2, some 1, 10, f sp, 0, [], hdr sp 10 (f sp) none 8⟩

/-- The honest slot-11 proposal `b`, binding `P` FULL. -/
def Bb : Beacon sp.n := ⟨3, some 1, 11, key sp 1, 0, [], hdr sp 11 (key sp 1) (some 7) 9⟩

/-- `f`'s slot-10 vote for `h′`, sent to `L` only. -/
def vA : HeadVote sp.n := ⟨f sp, 10, ⟨2, .pending⟩⟩

/-- `f`'s second slot-10 vote, sent to the other honest nodes. -/
def vA' : HeadVote sp.n := ⟨f sp, 10, ⟨1, .pending⟩⟩

/-- The honest slot-11 vote for `b` (`PromptHeads`). -/
def vb : HeadVote sp.n := ⟨key sp 2, 11, ⟨3, .pending⟩⟩

/-- `P`'s envelope. -/
def env : Envelope sp.n := ⟨key sp 3, 9, 1, 7⟩

def lock : Lock := ⟨⟨2, .pending⟩, 10, true, 12⟩

/-- Before `b`: `P` finalized, `h′` its child; both viable. -/
def Φ0 : Frame sp.n := ⟨{P sp, H sp}, P sp, {P sp, H sp}⟩

/-- `L`'s frame in slot 11: `b` added. -/
def ΦL : Frame sp.n := ⟨{P sp, H sp, Bb sp}, P sp, {P sp, H sp, Bb sp}⟩

/-- `L` on receipt of `vA` in slot 10. -/
def L0 : State sp.n :=
  { latestConfirmed := ⟨1, .pending⟩, proposerKey := f sp, blocks := [(H sp, 0), (P sp, 0)],
    heads := [(vA sp, 0)] }

/-- The honest proposer at its slot-11 tick: both of `f`'s votes and `P`'s payload. -/
def Ap : State sp.n :=
  { latestConfirmed := ⟨1, .pending⟩, proposerKey := f sp, blocks := [(H sp, 0), (P sp, 0)],
    heads := [(vA' sp, 0), (vA sp, 0)], envelopes := [(env sp, 0)],
    observations := [(⟨9, 1, 7⟩, 0)] }

/-- The control proposer: only the relayed `vA`. -/
def Ap1 : State sp.n := {Ap sp with heads := [(vA sp, 0)]}

/-- `L` in slot 11: the lock, `b`, and the honest vote for `b`. -/
def AL : State sp.n :=
  { latestConfirmed := ⟨2, .pending⟩, proposerKey := f sp,
    blocks := [(Bb sp, 0), (H sp, 0), (P sp, 0)],
    heads := [(vb sp, 0), (vA' sp, 0), (vA sp, 0)], locks := [lock],
    envelopes := [(env sp, 0)], observations := [(⟨9, 1, 7⟩, 0)] }

/-! ## Frames -/

theorem mem_Φ0 {X : Beacon sp.n} : X ∈ (Φ0 sp).tree ↔ X = P sp ∨ X = H sp := Iff.rfl

theorem mem_ΦL {X : Beacon sp.n} : X ∈ (ΦL sp).tree ↔ X = P sp ∨ X = H sp ∨ X = Bb sp := Iff.rfl

theorem fin_Φ0 : (Φ0 sp).tree.Finite := (Set.finite_singleton _).insert _

theorem fin_ΦL : (ΦL sp).tree.Finite := ((Set.finite_singleton _).insert _).insert _

theorem inj_Φ0 : Set.InjOn Goldilocks.Block.root (Φ0 sp).tree := by
  rintro X (rfl | rfl) Y (rfl | rfl) h <;> first | rfl | cases h

theorem inj_ΦL : Set.InjOn Goldilocks.Block.root (ΦL sp).tree := by
  rintro X (rfl | rfl | rfl) Y (rfl | rfl | rfl) h <;> first | rfl | cases h

theorem parent_ΦL {B C : Beacon sp.n} (hB : B ∈ (ΦL sp).tree) (hC : C ∈ (ΦL sp).tree)
    (h : C.parent = some B.root) : B = P sp := by
  rcases hB with rfl | rfl | rfl <;> rcases hC with rfl | rfl | rfl <;>
    first | rfl | cases h

theorem parent_Φ0 {B C : Beacon sp.n} (hB : B ∈ (Φ0 sp).tree) (hC : C ∈ (Φ0 sp).tree)
    (h : C.parent = some B.root) : B = P sp ∧ C = H sp := by
  rcases hB with rfl | rfl <;> rcases hC with rfl | rfl <;>
    first | exact ⟨rfl, rfl⟩ | cases h

/-- In `ΦL`, an ancestor of a node on root 2 or 3 is on that root or on root 1. -/
theorem anc_root {x y : Node} (h : Extends (ΦL sp) x y) {R : Set Nat} (h1 : 1 ∈ R)
    (hy : y.root ∈ R) : x.root ∈ R :=
  root_of_extends (fun _ hB _ hC _ hp => (parent_ΦL sp hB hC hp) ▸ h1) h hy

/-- In `ΦL`, a descendant of a node off root 1 keeps its root. -/
theorem desc_root {x y : Node} (h : Extends (ΦL sp) x y) (hx : x.root ≠ 1) : y.root = x.root :=
  root_of_extended (R := {x.root}) (fun B hB C hC hBR hp => by
    rw [parent_ΦL sp hB hC hp] at hBR; exact (hx hBR.symm).elim) h rfl

theorem edge_PE (Φ : Frame sp.n) (hP : P sp ∈ Φ.tree) :
    RefinedEdge Φ ⟨1, .pending⟩ ⟨1, .empty⟩ := ⟨P sp, hP, rfl, Or.inl ⟨rfl, rfl, by decide⟩⟩

theorem edge_EH (Φ : Frame sp.n) (hP : P sp ∈ Φ.tree) (hH : H sp ∈ Φ.tree) :
    RefinedEdge Φ ⟨1, .empty⟩ ⟨2, .pending⟩ :=
  ⟨P sp, hP, rfl, Or.inr ⟨rfl, H sp, hH, rfl, rfl, by simp [P, H], rfl⟩⟩

theorem ext_PH (Φ : Frame sp.n) (hP : P sp ∈ Φ.tree) (hH : H sp ∈ Φ.tree) :
    Extends Φ ⟨1, .pending⟩ ⟨2, .pending⟩ :=
  (Relation.ReflTransGen.single (edge_PE sp Φ hP)).tail (edge_EH sp Φ hP hH)

theorem anchor_nil {A : State sp.n} (h : A.locks = []) (Φ : Frame sp.n) (t : Time) :
    AC.anchor sp A Φ t = ⟨Φ.F.root, .pending⟩ := by
  unfold AC.anchor AC.live Confirmation.deepest
  simp [h]

theorem unlock_nil {A : State sp.n} (h : A.locks = []) (Φ : Frame sp.n) (t : Time)
    (V : Declaration sp.n Node) (b : Nat) : (AC.unlock sp A Φ t V b).locks = [] := by
  unfold AC.unlock AC.live
  simp [h]

/-! ## The read in slot 11 -/

theorem live_AL (u : Time) (hs : sp.slot u = 11) : AC.live sp (AL sp) (ΦL sp) u = [lock] := by
  have hd : Confirmation.deepest (ΦL sp) (fun x => AC.domain sp (AL sp) (ΦL sp) (ΦL sp).tree x ∧
      Extends (ΦL sp) x ⟨2, .pending⟩) = some ⟨2, .pending⟩ := by
    refine deepest_eq_top (fin_ΦL sp) (inj_ΦL sp)
      ⟨⟨H sp, ⟨Or.inr (Or.inl rfl), ?_, H sp, Or.inr (Or.inl rfl), Or.inr (Or.inl rfl),
        Relation.ReflTransGen.refl⟩, rfl, Or.inl rfl⟩, Relation.ReflTransGen.refl⟩
      fun y hy => hy.2
    exact Relation.ReflTransGen.single ⟨Or.inl rfl, Or.inr (Or.inl rfl), rfl⟩
  unfold AC.live
  rw [show (AL sp).locks = [lock] from rfl, List.filterMap_cons, List.filterMap_nil,
    ite_eq_left ⟨by simp [hs, lock], H sp, Or.inr (Or.inl rfl), rfl⟩]
  simp only [lock, hd, Option.map_some]

/-- The slot-11 unlock (batch 10) moves only locks of slot `< 10`: `L`'s state is unchanged. -/
theorem unlock_AL (u : Time) (hs : sp.slot u = 11) (V : Declaration sp.n Node) :
    AC.unlock sp (AL sp) (ΦL sp) u V 10 = AL sp := by
  unfold AC.unlock
  rw [live_AL sp u hs]
  simp [lock]
  rfl

theorem anchor_AL (u : Time) (hs : sp.slot u = 11) :
    AC.anchor sp (AL sp) (ΦL sp) u = ⟨2, .pending⟩ := by
  unfold AC.anchor
  rw [live_AL sp u hs, deepest_eq_single ⟨lock, List.mem_singleton_self _, rfl⟩
    (fun y ⟨l, hl, hy⟩ => by rw [List.mem_singleton.1 hl] at hy; exact hy.symm)]
  rfl

theorem not_ext_HB : ¬ Extends (ΦL sp) ⟨2, .pending⟩ ⟨3, .pending⟩ := fun h =>
  absurd (anc_root sp h (R := {1, 3}) (by simp) (by simp)) (by simp)

theorem not_ext_BH : ¬ Extends (ΦL sp) ⟨3, .pending⟩ ⟨2, .pending⟩ := fun h =>
  absurd (anc_root sp h (R := {1, 2}) (by simp) (by simp)) (by simp)

theorem beacon_H : AC.beacon sp (ΦL sp) ⟨2, .pending⟩ = H sp := by
  unfold AC.beacon
  rw [dite_eq_left ⟨H sp, Or.inr (Or.inl rfl), rfl⟩]
  generalize_proofs h
  exact inj_ΦL sp h.choose_spec.1 (Or.inr (Or.inl rfl)) h.choose_spec.2

theorem tip_root {A : State sp.n} (u : Time) (hA : A.latestConfirmed.root = 1 ∨
    A.latestConfirmed.root = 2) :
    (AC.refinedTip sp A (ΦL sp) u).root = 1 ∨ (AC.refinedTip sp A (ΦL sp) u).root = 2 := by
  unfold AC.refinedTip
  dsimp only
  cases hd : Confirmation.deepest (ΦL sp) _ with
  | none => exact Or.inl rfl
  | some x =>
    have := anc_root sp (deepest_spec hd).2.1 (R := {1, 2}) (by simp) (by simpa using hA)
    simpa using this

theorem path_excludes_b (x : Node) (hx : x.root = 1 ∨ x.root = 2) (st : Status) :
    (Bb sp, st) ∉ refinedPath ((AL sp).blocks.map Prod.fst) x := by
  obtain ⟨r, s'⟩ := x
  rcases hx with h | h <;> (simp only at h; subst h) <;>
    simp [refinedPath, refinedPath.collect, AL, P, H, Bb]

/-- Any record on root 1 or 2 keeps `b` off `L`'s confirmed chain. -/
theorem tip_excludes_b {A : State sp.n} (u : Time) (hb : A.blocks = (AL sp).blocks)
    (hA : A.latestConfirmed.root = 1 ∨ A.latestConfirmed.root = 2) (st : Status) :
    (Bb sp, st) ∉ refinedPath (A.blocks.map Prod.fst) (AC.refinedTip sp A (ΦL sp) u) :=
  hb ▸ path_excludes_b sp _ (tip_root sp u hA) st

/-- **The read.** At every time `u` of slot 11 (in particular through `[t, t+2Δ)`), the
slot-11 unlock keeps `L`'s slot-10 fast lock, the anchor is `(h′, PENDING)`, `(b, PENDING)` is
vetoed, the raw head stays on `h′`, and `b` is on `L`'s confirmed chain at no status. -/
theorem read_vetoes_b (u : Time) (hs : sp.slot u = 11) (V : Declaration sp.n Node) :
    (AC.unlock sp (AL sp) (ΦL sp) u V (sp.slot u - 1)).locks = [lock] ∧
    AC.anchor sp (AC.unlock sp (AL sp) (ΦL sp) u V (sp.slot u - 1)) (ΦL sp) u =
      ⟨2, .pending⟩ ∧
    AC.veto sp (AC.unlock sp (AL sp) (ΦL sp) u V (sp.slot u - 1)) (ΦL sp) u
      ⟨(Bb sp).root, .pending⟩ ∧
    (AC.outputHead sp (AL sp) (ΦL sp) u).root = (H sp).root ∧
    ∀ st, (Bb sp, st) ∉ refinedPath ((AL sp).blocks.map Prod.fst)
      (AC.refinedTip sp (AL sp) (ΦL sp) u) := by
  rw [hs, show 11 - 1 = 10 from rfl, unlock_AL sp u hs, anchor_AL sp u hs]
  refine ⟨rfl, rfl, by unfold AC.veto; rw [anchor_AL sp u hs]; exact ⟨not_ext_BH sp, not_ext_HB sp⟩,
    ?_, tip_excludes_b sp u rfl (Or.inr rfl)⟩
  unfold AC.outputHead
  dsimp only
  rw [anchor_AL sp u hs, beacon_H]
  exact headWalk_leaf (fun C hC hp => by
    rcases hC with rfl | rfl | rfl <;> cases hp) _ _ _ _ _ _ _ _ _

/-- Every node `L` does not veto in slot 11 is on root 1 or 2, so an optimistic record in the
window keeps `b` off the chain (`tip_excludes_b`). -/
theorem unvetoed_roots (u : Time) (hs : sp.slot u = 11) (x : Node)
    (hx : ¬ AC.veto sp (AL sp) (ΦL sp) u x) : x.root = 1 ∨ x.root = 2 := by
  rw [AC.veto, anchor_AL sp u hs, not_and_or, not_not, not_not] at hx
  rcases hx with h | h
  · simpa using anc_root sp h (R := {1, 2}) (by simp) (by simp)
  · exact Or.inr ((desc_root sp h (by decide)).trans rfl)

/-- `b` is an optimistic candidate of slot 11 with the honest vote as a 3/4 quorum at `L`:
only the veto keeps `optimistic` from recording it. -/
theorem b_qualifies (u : Time) (hs : sp.slot u = 11) (hc : sp.committeeSize = 1) :
    Confirmation.Candidate (ΦL sp) (sp.slot u) ⟨(Bb sp).root, .pending⟩ ∧
    3 * sp.committeeSize ≤ 4 * (Confirmation.actual (ΦL sp)
      ((AL sp).headView (ΦL sp) (sp.slot u) ⊤) ⟨(Bb sp).root, .pending⟩).card := by
  classical
  refine ⟨⟨Bb sp, Or.inr (Or.inr rfl), Relation.ReflTransGen.single
    ⟨Or.inl rfl, Or.inr (Or.inr rfl), rfl⟩, rfl, Or.inl rfl⟩, ?_⟩
  have hheld : ((AL sp).headView (ΦL sp) (sp.slot u) ⊤).held = {vb sp} := by
    rw [State.headView, read_top_held, hs]
    ext v; simp [AL, vb, vA, vA']
  have hact : Confirmation.actual (ΦL sp) ((AL sp).headView (ΦL sp) (sp.slot u) ⊤)
      ⟨(Bb sp).root, .pending⟩ = {key sp 2} := by
    rw [Confirmation.actual, hheld, Finset.filter_singleton,
      ite_eq_left ⟨Relation.ReflTransGen.refl, Bb sp, Or.inr (Or.inr rfl), rfl⟩]
    rfl
  rw [hact, hc]; simp

/-! ## The lock -/

theorem live_nil {A : State sp.n} (h : A.locks = []) (Φ : Frame sp.n) (t : Time) :
    AC.live sp A Φ t = [] := by
  unfold AC.live; simp [h]

/-- **The lock.** In slot 10 before its 2Δ cut, `L` holds `h′` and `f`'s vote `vA` only. With
one C1 seat, `optimistic` writes the fast lock `(h′, PENDING)` with the capped first expiry
and records `(h′, PENDING)`. -/
theorem lock_written (t : Time) (hs : sp.slot t = 10) (hw : t < sp.ts 10 + 2 * sp.Δ)
    (hc : sp.committeeSize = 1) :
    (AC.optimistic sp (L0 sp) (Φ0 sp) t).locks =
      [{lock with expiry := min (10 + sp.k) (10 + sp.c)}] ∧
    (AC.optimistic sp (L0 sp) (Φ0 sp) t).latestConfirmed = ⟨2, .pending⟩ := by
  classical
  have hw' : t < sp.ts (sp.slot t) + 2 * sp.Δ := by rw [hs]; exact_mod_cast hw
  have hj : AC.joined sp (L0 sp) t := bot_le
  have hheld : ((L0 sp).headView (Φ0 sp) (sp.slot t) ⊤).support = {vA sp} := by
    apply singleton_support
    · rw [State.headView, read_top_held, hs]; ext v; simp [L0, vA]
    · unfold State.headStamp
      rw [ite_eq_left ⟨H sp, Or.inr rfl, rfl, le_rfl, fun _ => rfl⟩]
      simp [State.targetStamp, State.stamp, L0, vA, H, P, of_lt_top]
  have hext : Extends (Φ0 sp) ⟨1, .pending⟩ ⟨2, .pending⟩ :=
    ext_PH sp _ (Or.inl rfl) (Or.inr rfl)
  have hnot : ¬ Extends (Φ0 sp) ⟨2, .pending⟩ ⟨1, .pending⟩ := fun h => absurd
    (root_of_extends (R := {1}) (fun _ hB _ hC _ hp => by
      rw [(parent_Φ0 sp hB hC hp).1]; rfl) h rfl) (by simp)
  unfold AC.optimistic
  dsimp only
  rw [ite_eq_left ⟨hj, by omega, hw'⟩]
  set A1 : State sp.n := {L0 sp with tallies := _}
  have hsel : Confirmation.optimisticSelect sp (Φ0 sp) t (AC.joined sp A1 t)
      (AC.veto sp A1 (Φ0 sp) t)
      ((L0 sp).headView (Φ0 sp) (sp.slot t) ⊤) = some ⟨2, .pending⟩ := by
    unfold Confirmation.optimisticSelect
    rw [ite_eq_left ⟨hj, by omega, hw'⟩]
    have hanc : AC.anchor sp A1 (Φ0 sp) t = ⟨1, .pending⟩ := anchor_nil sp rfl _ _
    refine deepest_eq_top (fin_Φ0 sp) (inj_Φ0 sp) ⟨⟨H sp, Or.inr rfl,
      Relation.ReflTransGen.single ⟨Or.inl rfl, Or.inr rfl, rfl⟩, rfl, Or.inl rfl⟩,
      fun h => h.2 (hanc ▸ hext), ?_⟩ fun y hy => ?_
    · rw [Confirmation.actual, hheld, Finset.filter_singleton, ite_eq_left
        ⟨Relation.ReflTransGen.refl, H sp, Or.inr rfl, rfl⟩, hc]
      simp
    · obtain ⟨-, -, hq⟩ := hy
      rw [Confirmation.actual, hheld, Finset.filter_singleton] at hq
      split_ifs at hq with h
      · exact h.1
      · rw [hc] at hq; simp at hq
  rw [hsel]
  dsimp only
  rw [AC.record, ite_eq_right (show ¬ Extends _ _ A1.latestConfirmed from hnot), live_nil sp rfl]
  refine ⟨?_, rfl⟩
  simp only [List.cons.injEq, and_true]
  unfold AC.fastExpiry
  rw [live_nil sp rfl, hs]
  simp only [lock, List.filter_nil, List.map_nil, List.max?_nil, Option.elim_none]

/-! ## The honest proposer after relay -/

theorem not_parentViable : ¬ ForkChoice.parentViable (Φ0 sp) (P sp) := by
  rintro ⟨X, hX | hX, hr⟩ <;> (subst hX; cases hr)

theorem ready_P : ReadyPayload (P sp) (Ap sp).holds (Ap sp).sampled id :=
  ⟨env sp, ⟨0, List.mem_singleton_self _⟩, ⟨rfl, rfl, rfl, rfl⟩, ⟨0, List.mem_singleton_self _⟩⟩

theorem P_viable : P sp ∈ (Φ0 sp).viableTree (Φ0 sp).tree :=
  ⟨Or.inl rfl, Relation.ReflTransGen.refl, P sp, Or.inl rfl, Or.inl rfl,
    Relation.ReflTransGen.refl⟩

theorem H_viable : H sp ∈ (Φ0 sp).viableTree (Φ0 sp).tree :=
  ⟨Or.inr rfl, Relation.ReflTransGen.single ⟨Or.inl rfl, Or.inr rfl, rfl⟩, H sp, Or.inr rfl,
    Or.inr rfl, Relation.ReflTransGen.refl⟩

theorem beacon_P : AC.beacon sp (Φ0 sp) ⟨1, .pending⟩ = P sp := by
  unfold AC.beacon
  rw [dite_eq_left ⟨P sp, Or.inl rfl, rfl⟩]
  generalize_proofs h
  exact inj_Φ0 sp h.choose_spec.1 (Or.inl rfl) h.choose_spec.2

/-- With `f` equivocating, the older split of `P` takes FULL and `(P, FULL)` has no child. -/
theorem headWalk_P_full (a : Node) (heads votes : Declaration sp.n Node)
    (ptc : Beacon sp.n → PtcCount sp.n) (dom : Node → Prop) (signed : Envelope sp.n → Prop)
    (hv : votes.held = {vA' sp, vA sp}) (hF : dom ⟨1, .full⟩) (fuel : Nat) :
    headWalk (Φ0 sp) a 11 heads ptc votes dom signed id fuel (P sp) .pending = ⟨1, .full⟩ := by
  have hne : vA' sp ≠ vA sp := by simp [vA, vA']
  have hst : chooseStatus (Φ0 sp) a 11 (P sp) heads (ptc (P sp)) dom signed id votes = .full := by
    unfold chooseStatus
    rw [ite_eq_right (show ¬ 11 ≤ (P sp).slot by simp [P]),
      ite_eq_right (show ¬ 11 = (P sp).slot + 1 by simp [P])]
    unfold ForkChoice.olderStatus
    dsimp only
    have hcard : votes.participants.card = 1 := by
      simp [Declaration.participants, hv, vA, vA']
    rw [ite_eq_left ⟨⟨hF, Or.inr (by rw [hcard, score_pair hv hne rfl]; decide)⟩,
      Or.inr (by rw [score_pair hv hne rfl, score_pair hv hne rfl])⟩]
  cases fuel with
  | zero => rw [headWalk]; simp only [↓reduceIte, hst]; rfl
  | succ k =>
    rw [headWalk]
    dsimp only
    rw [dite_eq_right fun ⟨C, ⟨hC, _, hb, _⟩, _⟩ => by
      simp only [↓reduceIte, hst] at hb
      obtain ⟨-, rfl⟩ := parent_Φ0 sp (Or.inl rfl) hC hb.1
      exact absurd hb.2.2 (by simp [H, P, hdr])]
    simp only [↓reduceIte, hst]; rfl

/-- Without the equivocation the older split of `P` takes EMPTY and the walk enters `h′`. -/
theorem headWalk_P_H (a : Node) (heads votes : Declaration sp.n Node)
    (ptc : Beacon sp.n → PtcCount sp.n) (dom : Node → Prop) (signed : Envelope sp.n → Prop)
    (hv : votes.held = {vA sp}) (hs : vA sp ∈ votes.support) (hE : dom ⟨1, .empty⟩)
    (hH : dom ⟨2, .pending⟩) (k : Nat) :
    (headWalk (Φ0 sp) a 11 heads ptc votes dom signed id (k + 1) (P sp) .pending).root = 2 := by
  classical
  -- the only ancestors of `(h′, PENDING)` are `(P, PENDING)`, `(P, EMPTY)` and itself
  have hanc {x : Node} (h : Extends (Φ0 sp) x ⟨2, .pending⟩) :
      x = ⟨2, .pending⟩ ∨ x = ⟨1, .empty⟩ ∨ x = ⟨1, .pending⟩ := by
    refine of_extends_closed (Q := fun x : Node => x = ⟨2, .pending⟩ ∨ x = ⟨1, .empty⟩ ∨
      x = ⟨1, .pending⟩) (fun a' b' he hb => ?_) h (Or.inl rfl)
    obtain ⟨B, hB, hBa, he | ⟨hbp, C, hC, hCb, hBC⟩⟩ := he
    · rcases hb with rfl | rfl | rfl
      · exact absurd he.2.2 (by simp)
      · rcases hB with rfl | rfl
        · exact Or.inr (Or.inr (node_eq hBa.symm he.1))
        · cases he.2.1
      · exact absurd he.2.2 (by simp)
    · obtain ⟨rfl, rfl⟩ := parent_Φ0 sp hB hC hBC.1
      rcases hb with rfl | rfl | rfl
      · refine Or.inr (Or.inl (node_eq hBa.symm ?_))
        rcases hsa : a'.status with _ | _ | _ <;> rw [hsa] at hBC
        · exact hBC.2.2.elim
        · exact absurd hBC.2.2 (by simp [H, P, hdr])
      · cases hbp
      · cases hCb
  have hF0 : ¬ Extends (Φ0 sp) ⟨1, .full⟩ ⟨2, .pending⟩ := fun h => by
    rcases hanc h with h | h | h <;> cases h
  have hst : chooseStatus (Φ0 sp) a 11 (P sp) heads (ptc (P sp)) dom signed id votes = .empty := by
    unfold chooseStatus
    rw [ite_eq_right (show ¬ 11 ≤ (P sp).slot by simp [P]),
      ite_eq_right (show ¬ 11 = (P sp).slot + 1 by simp [P])]
    unfold ForkChoice.olderStatus
    dsimp only
    rw [score_single hv hs, score_single hv hs]
    simp only [vA, show (P sp).root = 1 from rfl]
    rw [ite_eq_right hF0,
      ite_eq_left (Relation.ReflTransGen.single (edge_EH sp (Φ0 sp) (Or.inl rfl) (Or.inr rfl))),
      ite_eq_right (fun h => by rcases h.2 with h | h; exacts [h hE, by omega]), ite_eq_left hE]
  have hmaj : votes.participants.card <
      2 * votes.score (Extends (Φ0 sp) ⟨(H sp).root, .pending⟩) true := by
    rw [score_single hv hs, ite_eq_left (show Extends (Φ0 sp) ⟨(H sp).root, .pending⟩ (vA sp).target
      from Relation.ReflTransGen.refl)]
    simp [Declaration.participants, hv]
  rw [headWalk]
  dsimp only
  split
  swap; · exact absurd rfl ‹_›
  rw [hst]
  split
  · rename_i h
    obtain ⟨⟨hC, -, hb, -⟩, -⟩ := h.choose_spec
    rw [(parent_Φ0 sp (Or.inl rfl) hC hb.1).2]
    exact headWalk_leaf (fun C hC hp => by rcases hC with rfl | rfl <;> cases hp) _ _ _ _ _ _ _ _ _
  · rename_i h
    refine (h ⟨H sp, ⟨Or.inr rfl, hH, ?_, Or.inr (Or.inr hmaj)⟩, fun D hD => ?_⟩).elim
    · exact ⟨rfl, by simp [P, H], rfl⟩
    · rw [(parent_Φ0 sp (Or.inl rfl) hD.1 hD.2.2.1.1).2]
      exact Or.inr ⟨rfl, le_rfl⟩

theorem views_heads (t : Time) (hs : sp.slot t = 11) (A : State sp.n) :
    AC.views sp A (Φ0 sp) t true = A.headView (Φ0 sp) 10 ⊤ := by
  unfold AC.views
  simp [hs]

theorem proposer_stops_at_P (t : Time) (hs : sp.slot t = 11) :
    (AC.walk sp (Ap sp) (Φ0 sp) t true).2.1 = ⟨1, .full⟩ := by
  unfold AC.walk
  dsimp only
  rw [anchor_nil sp (unlock_nil sp rfl _ _ _ _), hs]
  rw [show (⟨(Φ0 sp).F.root, .pending⟩ : Node) = ⟨1, .pending⟩ from rfl, beacon_P]
  refine headWalk_P_full sp _ _ _ _ _ _ ?_ ⟨Or.inl ⟨?_, Or.inl (Or.inl rfl)⟩, Or.inl rfl⟩ _
  · simp only [Bool.false_eq_true, ↓reduceIte, views_heads sp t hs]
    rw [State.headView, read_top_held]
    ext v; simp [Ap, vA, vA']
  · rw [ite_eq_left (Or.inl rfl)]
    exact ⟨P sp, P_viable sp, rfl, Or.inr ⟨fun _ => ready_P sp, Or.inl (Or.inl rfl)⟩⟩

/-- **Control: relay closes the plan's original trace.** Without the equivocating second vote,
the relayed `vA` alone reaches the proposer, the split of `P` takes EMPTY, and the walk enters
`h′`: the honest proposal would extend `h′`, compatible with `L`'s lock. -/
theorem proposer_follows_h'_without_equivocation (t : Time) (hs : sp.slot t = 11) :
    (AC.walk sp (Ap1 sp) (Φ0 sp) t true).2.1.root = (H sp).root := by
  classical
  have hheld : ((Ap1 sp).headView (Φ0 sp) 10 ⊤).held = {vA sp} := by
    rw [State.headView, read_top_held]
    ext v; simp [Ap1, Ap, vA]
  have hsupp : vA sp ∈ ((Ap1 sp).headView (Φ0 sp) 10 ⊤).support := by
    unfold State.headView Pool.read
    simp only [Finset.mem_filter]
    refine ⟨by simp [Ap1, Ap, vA, of_lt_top], ?_⟩
    unfold State.headStamp
    rw [ite_eq_left ⟨H sp, Or.inr rfl, rfl, le_rfl, fun _ => rfl⟩]
    simp [State.targetStamp, State.stamp, Ap1, Ap, H, P, vA, of_lt_top]
  unfold AC.walk
  dsimp only
  rw [anchor_nil sp (unlock_nil sp rfl _ _ _ _), hs]
  rw [show (⟨(Φ0 sp).F.root, .pending⟩ : Node) = ⟨1, .pending⟩ from rfl, beacon_P,
    show (Φ0 sp).tree.ncard = 1 + 1 from Set.ncard_pair (by simp [P, H])]
  refine headWalk_P_H sp _ _ _ _ _ _ ?_ ?_ ⟨Or.inl ⟨?_, Or.inl (Or.inl rfl)⟩, Or.inl rfl⟩
    ⟨Or.inl ⟨?_, Or.inl (Or.inl rfl)⟩, Or.inl rfl⟩ _
  · simpa only [Bool.false_eq_true, ↓reduceIte, views_heads sp t hs] using hheld
  · simpa only [Bool.false_eq_true, ↓reduceIte, views_heads sp t hs] using hsupp
  · rw [ite_eq_left (Or.inl rfl)]
    exact ⟨P sp, P_viable sp, rfl, Or.inr ⟨fun h => Status.noConfusion h, Or.inl (Or.inl rfl)⟩⟩
  · rw [ite_eq_left (Or.inl rfl)]
    exact ⟨H sp, H_viable sp, rfl, Or.inl rfl⟩

end Consensus.EpbsGoldilocks.Test.G4bRejection.Beacon

end
