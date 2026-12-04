module
public import ConsensusLeanTest.EpbsGoldilocks.G4bRejection.Kit
public import ConsensusLeanTest.EpbsGoldilocks.G4aRejection.FGWithhold
public import ConsensusLeanTest.EpbsGoldilocks.G4aRejection.StaleLock
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.Family
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Schedule
import ConsensusLean.Lemmas.Tactic.Linarith

@[expose] public section

/-! # X4 (ii): node-local states of the faulty-withholding prefix

The AC and FG calls of the repaired prefix of the G1/G3 persistence trace, node by node, on posited
frames (as in `G4bRejection`). Validators `0, 1, 2` are honest, `3` is faulty; one C1 seat per
slot (`committeeSize = 1`), `k = c = 2`. Roots: genesis `G` 0, `Y1` 21 (slot 3), `X0` 5 (slot 5),
`X1` 11 (slot 9); `Y1` and `X1` carry the four height-1 targets of `FGWithhold` (`h1Atts`,
`h1Atts_eq`). The slot-1 seat is the faulty `3` and casts nothing. FG chain states and
records are decided (`FGWithhold`, `sign_*`); the AC functions are noncomputable (classical choice,
sets of blocks), so their results are proved by rewriting.

* Slot 2, seat 0, genesis only: the voter walk returns `(G, EMPTY)` (`walk_slot2`); a stopped
  `(G, PENDING)` would be presented as EMPTY (`present_genesis`). On the vote, `optimistic` writes
  the fast lock `((G, EMPTY), 2, 4)` before `ts 2 + 2Δ` (`optimistic_slot2`).
* Slot 3, `Y1` held by nodes 0 and 1: from the anchor `(G, EMPTY)` the walk enters `Y1` by the
  current-slot clause and stops at its origin (`walk_slot3`, `headWalk_G_Y1`; `present_slot3`
  keeps PENDING). The singleton vote locks `((Y1, PENDING), 3, 5)` (`optimistic_slot3`) and the
  FG source is `Y1` at every slot-3 time after the lock (`toFG_slot3`), so a key signs at its first
  public tick after the lock (its own vote's tick for seat 0).
* Slot 4: a late slot-4 vote locks nothing (`late_slot4`). Slot 5: the `Y1` lock vetoes `X0`
  (`veto_slot5`). Slot 6: both locks expired (`live_expired`, `anchor_slot6`), the walk lands on
  `X0`, the majority child of the viable head `G` (`walk_slot6`, `headWalk_G_X0`).
* Slot 9: seat 0's early vote locks `((X1, PENDING), 9, 11)` at every node before `38Δ`
  (`optimistic_slot9`), and the FG source is `X1` at every slot-9 time after the lock
  (`toFG_slot9`). `public_at` gives the public ticks; `not_public_37` and `act_attest_private`
  show `37Δ + 1` signs nothing.
* Records (`sign_h1`, `sign_Y1`, `sign_X1_timeout`, `sign_X1_target`): each share is signed once,
  at the first tick with that source, and a second tick signs nothing; node 2 never signs on `Y1`.
* Variant (b) store: `updateFinality_hmax`, `updateFinality_J_keep` (`D`, `lex_D`) and
  `updateFinality_J_take` (`Y′`, `lex_Y'`), which with `FGWithhold.x_viable_before` and
  `x_not_viable` give the viability of the C line before and after `Y′`. -/

namespace Consensus.EpbsGoldilocks.Test.G4aRejection.WithholdPrefix

open Goldilocks G4bRejection

variable (sp : Goldilocks.AC.ACParams)

def key (i : Nat) : Fin sp.n := ⟨i % sp.n, Nat.mod_lt _ sp.toParams.hn⟩

def hdr (s : Nat) (k : Fin sp.n) : Header sp.n := ⟨none, ⟨s, k, 0, 0⟩, ⟨∅, ∅⟩, []⟩

def G : Beacon sp.n := ⟨0, none, 0, key sp 0, 0, [], hdr sp 0 (key sp 0)⟩

/-- The height-1 target on genesis of key `i`: `FGWithhold.a1 i` when `sp.n = 4`. -/
def a1 (i : Nat) : FG.Att sp.n := ⟨key sp i, 1, 0, false, none⟩

/-- The four height-1 targets carried by `Y1` and `X1`, as in `FGWithhold.σY1` and `σX1`. -/
def h1Atts : List (FG.Att sp.n) := [a1 sp 0, a1 sp 1, a1 sp 2, a1 sp 3]

/-- The faulty slot-3 block, binding genesis EMPTY and carrying the height-1 quorum. -/
def Y1 : Beacon sp.n := ⟨21, some 0, 3, key sp 3, 0, h1Atts sp, hdr sp 3 (key sp 3)⟩

/-- The faulty slot-5 block, binding genesis EMPTY, with no FG attestations. -/
def X0 : Beacon sp.n := ⟨5, some 0, 5, key sp 3, 0, [], hdr sp 5 (key sp 3)⟩

/-- The honest slot-9 block on `X0`, carrying the height-1 quorum. -/
def X1 : Beacon sp.n := ⟨11, some 5, 9, key sp 1, 0, h1Atts sp, hdr sp 9 (key sp 1)⟩

/-- With four validators the carried attestations are exactly those of `FGWithhold`. -/
theorem h1Atts_eq (h : sp.n = 4) :
    (h1Atts sp).map (fun a => (a.val.val, a.h, a.T, a.timeout, a.fin)) =
      [FGWithhold.a1 0, FGWithhold.a1 1, FGWithhold.a1 2, FGWithhold.a1 3].map
        (fun a => (a.val.val, a.h, a.T, a.timeout, a.fin)) := by
  simp [h1Atts, a1, key, FGWithhold.a1, h]

def gE : Node := ⟨0, .empty⟩
def gP : Node := ⟨0, .pending⟩
def y1P : Node := ⟨21, .pending⟩

/-- The slot-2 vote of seat 0 and the slot-3 vote of seat 0. -/
def v2 : HeadVote sp.n := ⟨key sp 0, 2, gE⟩
def v3 : HeadVote sp.n := ⟨key sp 0, 3, y1P⟩

/-- The fast locks: slot 2 on `(G, EMPTY)` and slot 3 on `(Y1, PENDING)`. -/
def lock2 : Lock := ⟨gE, 2, true, 4⟩
def lock3 : Lock := ⟨y1P, 3, true, 5⟩

/-! ## Frames -/

def Φg : Frame sp.n := ⟨{G sp}, G sp, {G sp}⟩
def ΦY : Frame sp.n := ⟨{G sp, Y1 sp}, G sp, {G sp, Y1 sp}⟩

theorem fin_Φg : (Φg sp).tree.Finite := Set.finite_singleton _
theorem fin_ΦY : (ΦY sp).tree.Finite := (Set.finite_singleton _).insert _

theorem inj_Φg : Set.InjOn Goldilocks.Block.root (Φg sp).tree := by
  rintro X rfl Y rfl _; rfl

theorem inj_ΦY : Set.InjOn Goldilocks.Block.root (ΦY sp).tree := by
  rintro X (rfl | rfl) Y (rfl | rfl) h <;> first | rfl | cases h

theorem parent_ΦY {B C : Beacon sp.n} (hB : B ∈ (ΦY sp).tree) (hC : C ∈ (ΦY sp).tree)
    (h : C.parent = some B.root) : B = G sp ∧ C = Y1 sp := by
  rcases hB with rfl | rfl <;> rcases hC with rfl | rfl <;> first | exact ⟨rfl, rfl⟩ | cases h

/-! ## Generic walk facts -/

/-- At a beacon without children the walk returns its root with the chosen status. -/
theorem headWalk_leaf_eq {n : Nat} {Φ : Frame n} {B : Beacon n}
    (hB : ∀ C ∈ Φ.tree, C.parent ≠ some B.root) (a : Node) (s : Nat)
    (heads votes : Declaration n Node) (ptc : Beacon n → PtcCount n) (dom : Node → Prop)
    (signed : Envelope n → Prop) (fuel : Nat) (st : Status) :
    headWalk Φ a s heads ptc votes dom signed id fuel B st =
      ⟨B.root, if st = .pending then chooseStatus Φ a s B heads (ptc B) dom signed id votes
        else st⟩ := by
  cases fuel with
  | zero => rw [headWalk]
  | succ k =>
    rw [headWalk]
    dsimp only
    rw [dite_eq_right fun ⟨C, ⟨hC, _, hb, _⟩, _⟩ => hB C hC hb.1]

theorem of_lt_of {a b : Time} (h : a < b) : Goldilocks.AC.ETime.of a < Goldilocks.AC.ETime.of b :=
  WithBot.coe_lt_coe.2 (WithTop.coe_lt_coe.2 h)

theorem stamp_single {α : Type} (x : α) (u : Time) (p : α → Prop) (hp : p x) :
    State.stamp [(x, u)] p = Goldilocks.AC.ETime.of u := by
  classical
  simp [State.stamp, hp]

theorem anchor_nil' {A : State sp.n} (h : A.locks = []) (Φ : Frame sp.n) (t : Time) :
    AC.anchor sp A Φ t = ⟨Φ.F.root, .pending⟩ := by
  unfold AC.anchor AC.live Confirmation.deepest
  simp [h]

theorem unlock_nil' {A : State sp.n} (h : A.locks = []) (Φ : Frame sp.n) (t : Time)
    (V : Declaration sp.n Node) (b : Nat) : (AC.unlock sp A Φ t V b).locks = [] := by
  unfold AC.unlock AC.live
  simp [h]

/-! ## Slot 2: the seat on genesis -/

/-- Seat 0 in slot 2: genesis only, no lock. -/
def A2 : State sp.n :=
  { latestConfirmed := gP, proposerKey := key sp 0, blocks := [(G sp, 0)] }

theorem G_viable (S : Set (Beacon sp.n)) (hS : G sp ∈ S) : G sp ∈ (Φg sp).viableTree S :=
  ⟨hS, Relation.ReflTransGen.refl, G sp, hS, rfl, Relation.ReflTransGen.refl⟩

theorem olderStatus_empty {n : Nat} {Φ : Frame n} {V : Declaration n Node} {B : Beacon n}
    {dom : Node → Prop} (hF : ¬ dom ⟨B.root, .full⟩) (hE : dom ⟨B.root, .empty⟩) :
    ForkChoice.olderStatus Φ V B dom = .empty := by
  unfold ForkChoice.olderStatus
  simp [hF, hE]

theorem noFull_g (S : Set (Beacon sp.n)) :
    ¬ AC.domain sp (A2 sp) (Φg sp) S ⟨(G sp).root, .full⟩ := by
  rintro ⟨B, -, -, h | ⟨h, -⟩⟩
  · cases h
  · obtain ⟨P, ⟨u, hu⟩, -⟩ := h rfl
    simp [A2] at hu

theorem domE_g (S : Set (Beacon sp.n)) (hS : G sp ∈ S) :
    AC.domain sp (A2 sp) (Φg sp) S ⟨(G sp).root, .empty⟩ := by
  refine ⟨G sp, G_viable sp S hS, rfl, Or.inr ⟨fun h => ?_, Or.inl rfl⟩⟩
  simp at h

theorem freshE {A : State sp.n} {Φ : Frame sp.n} (s r : Nat) :
    AC.freshFullReady sp A Φ s ⟨r, .empty⟩ := fun _ _ _ h => by cases congrArg Node.status h

/-- **Slot 2.** The voter walk of seat 0 returns `(G, EMPTY)`: FULL needs a payload, and the
older split of genesis takes EMPTY. -/
theorem walk_slot2 (t : Time) (hs : sp.slot t = 2) :
    (AC.walk sp (A2 sp) (Φg sp) t false).2.1 = gE := by
  classical
  have hfz : (0 : Time) < Goldilocks.AC.freeze sp 2 := by
    have := sp.toParams.hΔ
    simp only [Goldilocks.AC.freeze, Goldilocks.AC.ACParams.ts]
    push_cast; nlinarith
  have hGS : State.targetStamp (A2 sp) ⟨(G sp).root, .pending⟩ <
      Goldilocks.AC.ETime.of (Goldilocks.AC.freeze sp 2) := by
    simp only [State.targetStamp, A2]
    simp only [reduceCtorEq, ↓reduceIte]
    rw [stamp_single (G sp) 0 (fun B => B.root = (G sp).root) rfl]
    exact of_lt_of hfz
  unfold AC.walk
  dsimp only
  rw [anchor_nil' sp (unlock_nil' sp rfl _ _ _ _), hs]
  have hb : AC.beacon sp (Φg sp) ⟨(Φg sp).F.root, .pending⟩ = G sp := by
    unfold AC.beacon
    rw [dite_eq_left ⟨G sp, rfl, rfl⟩]
    generalize_proofs h
    exact h.choose_spec.1
  rw [hb, headWalk_leaf_eq (fun C hC => by rw [hC]; simp [G])]
  simp only [↓reduceIte]
  congr 1
  unfold chooseStatus
  rw [ite_eq_right (show ¬ 2 ≤ (G sp).slot by simp [G]),
    ite_eq_right (show ¬ 2 = (G sp).slot + 1 by simp [G])]
  have hGin : ∀ c : Prop, [Decidable c] → G sp ∈ (if c then (Φg sp).tree else
      {B | B ∈ (Φg sp).tree ∧ ((A2 sp).targetStamp ⟨B.root, .pending⟩ <
        Goldilocks.AC.ETime.of (Goldilocks.AC.freeze sp 2) ∨
        ∃ C ∈ (Φg sp).tree, C.slot = 2 ∧ (Φg sp).Anc B C)}) := by
    intro c _
    split_ifs
    · rfl
    · exact ⟨rfl, Or.inl hGS⟩
  exact olderStatus_empty (fun h => noFull_g sp _ h.1)
    ⟨domE_g sp _ (hGin _), Or.inr (Or.inl (by simp)), Or.inr (Or.inr (freshE sp _ _))⟩

/-- No HEAD vote can name a stopped `(G, PENDING)` after slot 0: `present` turns it into EMPTY. -/
theorem present_genesis : AC.present gP (((AC.beacon sp (Φg sp) gP).slot == 2)) = gE := by
  have hb : AC.beacon sp (Φg sp) gP = G sp := by
    unfold AC.beacon
    rw [dite_eq_left ⟨G sp, rfl, rfl⟩]
    generalize_proofs h
    exact h.choose_spec.1
  rw [hb]; rfl

/-- The slot-2 ballot keeps EMPTY. -/
theorem present_slot2 : AC.present gE false = gE := rfl


/-- Seat 0 (and node 1 on receipt) in slot 2 after the vote: no lock yet. -/
def A2v : State sp.n := {A2 sp with heads := [(v2 sp, sp.ts 2 + sp.Δ)]}

theorem not_gE_gP : ¬ Extends (Φg sp) gE gP := fun h => by
  have := of_extended_closed (Q := fun x : Node => x.status ≠ .pending) (fun a b he ha => by
    obtain ⟨B, hB, -, he | ⟨-, C, hC, -, hBC⟩⟩ := he
    · exact absurd he.1 ha
    · rw [hB, hC] at hBC; exact absurd hBC.1 (by simp [G])) h (by simp [gE])
  exact this rfl

/-- **The slot-2 lock.** Before `ts 2 + 2Δ` the singleton vote on `(G, EMPTY)` is recorded and
locked fast with expiry `min (2+k) (2+c) = 4` when `k = 2`; nothing is older. -/
theorem optimistic_slot2 (t : Time) (hs : sp.slot t = 2) (hw : t < sp.ts 2 + 2 * sp.Δ)
    (hc : sp.committeeSize = 1) (hk : sp.k = 2) :
    (AC.optimistic sp (A2v sp) (Φg sp) t).locks = [lock2] ∧
    (AC.optimistic sp (A2v sp) (Φg sp) t).latestConfirmed = gE := by
  classical
  have hw' : t < sp.ts (sp.slot t) + 2 * sp.Δ := by rw [hs]; exact_mod_cast hw
  have hj : AC.joined sp (A2v sp) t := bot_le
  have hheld : ((A2v sp).headView (Φg sp) (sp.slot t) ⊤).support = {v2 sp} := by
    apply singleton_support
    · rw [State.headView, read_top_held, hs]; ext v; simp [A2v, A2, v2]
    · unfold State.headStamp
      rw [ite_eq_left ⟨G sp, rfl, rfl, Nat.zero_le _, by simp [G, v2]⟩]
      simp [State.targetStamp, State.stamp, A2v, A2, v2, gE, G, of_lt_top]
  have hnil : ∀ (A : State sp.n), A.locks = [] → AC.live sp A (Φg sp) t = [] := fun A h => by
    unfold AC.live; simp [h]
  unfold AC.optimistic
  dsimp only
  rw [ite_eq_left ⟨hj, by omega, hw'⟩]
  set A1 : State sp.n := {A2v sp with tallies := _}
  have hsel : Confirmation.optimisticSelect sp (Φg sp) t (AC.joined sp A1 t)
      (AC.veto sp A1 (Φg sp) t)
      ((A2v sp).headView (Φg sp) (sp.slot t) ⊤) = some gE := by
    unfold Confirmation.optimisticSelect
    rw [ite_eq_left ⟨hj, by omega, hw'⟩]
    have hanc : AC.anchor sp A1 (Φg sp) t = gP := anchor_nil' sp rfl _ _
    refine deepest_eq_top (fin_Φg sp) (inj_Φg sp) ⟨⟨G sp, rfl, Relation.ReflTransGen.refl, rfl,
      Or.inr (by rw [hs]; simp [G])⟩, fun h => h.2 (hanc ▸ Relation.ReflTransGen.single
        ⟨G sp, rfl, rfl, Or.inl ⟨rfl, rfl, by simp [gE]⟩⟩), ?_⟩ fun y hy => ?_
    · rw [Confirmation.actual, hheld, Finset.filter_singleton, ite_eq_left
        ⟨Relation.ReflTransGen.refl, G sp, rfl, rfl⟩, hc]
      simp
    · obtain ⟨-, -, hq⟩ := hy
      rw [Confirmation.actual, hheld, Finset.filter_singleton] at hq
      split_ifs at hq with h
      · exact h.1
      · rw [hc] at hq; simp at hq
  rw [hsel]
  dsimp only
  rw [AC.record, ite_eq_right (show ¬ Extends _ gE A1.latestConfirmed from not_gE_gP sp),
    hnil _ rfl]
  refine ⟨?_, rfl⟩
  simp only [List.cons.injEq, and_true]
  unfold AC.fastExpiry
  rw [hnil _ rfl, hs, hk]
  simp [lock2, gE, min_eq_left (show 2 + 2 ≤ 2 + sp.c from Nat.add_le_add_left sp.two_le_c 2)]

/-! ## Slot 3: the singleton HEAD on `Y1` -/

/-- Node 0 (and, with its own key, node 1) in slot 3: genesis, `Y1` received at `ts 3`, the
slot-2 vote and its fast lock. -/
def A3 : State sp.n :=
  { latestConfirmed := gE, proposerKey := key sp 0,
    blocks := [(Y1 sp, sp.ts 3), (G sp, 0)], heads := [(v2 sp, sp.ts 2 + sp.Δ)],
    locks := [lock2] }

theorem G_viableY (S : Set (Beacon sp.n)) (hG : G sp ∈ S) (hY : Y1 sp ∈ S) :
    G sp ∈ (ΦY sp).viableTree S :=
  ⟨hG, Relation.ReflTransGen.refl, Y1 sp, hY, Or.inr rfl,
    Relation.ReflTransGen.single ⟨Or.inl rfl, Or.inr rfl, rfl⟩⟩

theorem Y1_viable (S : Set (Beacon sp.n)) (hY : Y1 sp ∈ S) : Y1 sp ∈ (ΦY sp).viableTree S :=
  ⟨hY, Relation.ReflTransGen.single ⟨Or.inl rfl, Or.inr rfl, rfl⟩, Y1 sp, hY, Or.inr rfl,
    Relation.ReflTransGen.refl⟩

theorem beacon_gY (st : Status) : AC.beacon sp (ΦY sp) ⟨0, st⟩ = G sp := by
  unfold AC.beacon
  rw [dite_eq_left ⟨G sp, Or.inl rfl, rfl⟩]
  generalize_proofs h
  exact inj_ΦY sp h.choose_spec.1 (Or.inl rfl) h.choose_spec.2

theorem live_lock2 {A : State sp.n} (hA : A.locks = [lock2]) (u : Time) (hs : sp.slot u ≤ 4) :
    AC.live sp A (ΦY sp) u = [lock2] := by
  have hd : Confirmation.deepest (ΦY sp) (fun x => AC.domain sp A (ΦY sp) (ΦY sp).tree x ∧
      Extends (ΦY sp) x gE) = some gE := by
    refine deepest_eq_top (fin_ΦY sp) (inj_ΦY sp)
      ⟨⟨G sp, G_viableY sp _ (Or.inl rfl) (Or.inr rfl), rfl,
        Or.inr ⟨fun h => by simp [gE] at h, Or.inl (Or.inl rfl)⟩⟩, Relation.ReflTransGen.refl⟩
      fun y hy => hy.2
  unfold AC.live
  rw [hA, List.filterMap_cons, List.filterMap_nil,
    ite_eq_left ⟨by simp [lock2]; omega, G sp, Or.inl rfl, rfl⟩]
  simp only [lock2, hd, Option.map_some]

theorem anchor_lock2 {A : State sp.n} (hA : A.locks = [lock2]) (u : Time) (hs : sp.slot u ≤ 4) :
    AC.anchor sp A (ΦY sp) u = gE := by
  unfold AC.anchor
  rw [live_lock2 sp hA u hs, deepest_eq_single ⟨lock2, List.mem_singleton_self _, rfl⟩
    (fun y ⟨l, hl, hy⟩ => by rw [List.mem_singleton.1 hl] at hy; exact hy.symm)]
  rfl

/-- The slot-3 unlock (batch 2) leaves the slot-2 lock. -/
theorem unlock_A3 (u : Time) (hs : sp.slot u = 3) (V : Declaration sp.n Node) :
    AC.unlock sp (A3 sp) (ΦY sp) u V 2 = A3 sp := by
  unfold AC.unlock
  rw [live_lock2 sp rfl u (by omega)]
  simp [lock2]
  rfl

/-- From `(G, EMPTY)` at slot 3 the walk enters `Y1` by the current-slot clause and stops at
its origin, whatever the votes. -/
theorem headWalk_G_Y1 (a : Node) (heads votes : Declaration sp.n Node)
    (ptc : Beacon sp.n → PtcCount sp.n) (dom : Node → Prop) (signed : Envelope sp.n → Prop)
    (hY : dom y1P) :
    headWalk (ΦY sp) a 3 heads ptc votes dom signed id (1 + 1) (G sp) .empty = y1P := by
  classical
  rw [headWalk]
  dsimp only
  simp only [reduceCtorEq, ↓reduceIte]
  split
  · rename_i h
    obtain ⟨⟨hC, -, hb, -⟩, -⟩ := h.choose_spec
    rw [(parent_ΦY sp (Or.inl rfl) hC hb.1).2,
      headWalk_leaf_eq (fun C hC hp => by rcases hC with rfl | rfl <;> cases hp)]
    simp only [↓reduceIte]
    unfold chooseStatus
    rw [ite_eq_left (show 3 ≤ (Y1 sp).slot from le_rfl)]
    rfl
  · rename_i h
    refine (h ⟨Y1 sp, ⟨Or.inr rfl, hY, ⟨rfl, by simp [G, Y1], rfl⟩, Or.inr (Or.inl rfl)⟩,
      fun D hD => ?_⟩).elim
    rw [(parent_ΦY sp (Or.inl rfl) hD.1 hD.2.2.1.1).2]
    exact Or.inr ⟨rfl, le_rfl⟩

/-- **Slot 3.** From the anchor `(G, EMPTY)` the voter walk of node 0 enters `Y1`, the only child,
by the current-slot clause (`G` is a viable head and no slot-2 HEAD names `Y1`), and stops at
the origin `(Y1, PENDING)`. -/
theorem walk_slot3 (t : Time) (hs : sp.slot t = 3) :
    (AC.walk sp (A3 sp) (ΦY sp) t false).2.1 = y1P := by
  classical
  unfold AC.walk
  dsimp only
  simp only [Bool.false_eq_true, ↓reduceIte, hs, show (3 : Nat) - 1 = 2 from rfl]
  rw [unlock_A3 sp t hs, anchor_lock2 sp rfl t (by omega)]
  rw [show gE = (⟨0, .empty⟩ : Node) from rfl, beacon_gY,
    show (ΦY sp).tree.ncard = 1 + 1 from Set.ncard_pair (by simp [G, Y1])]
  have hYin : ∀ c : Prop, [Decidable c] → Y1 sp ∈ (if c then (ΦY sp).tree else
      {B | B ∈ (ΦY sp).tree ∧ ((A3 sp).targetStamp ⟨B.root, .pending⟩ <
        Goldilocks.AC.ETime.of (Goldilocks.AC.freeze sp 3) ∨
        ∃ C ∈ (ΦY sp).tree, C.slot = 3 ∧ (ΦY sp).Anc B C)}) := by
    intro c _
    split_ifs
    · exact Or.inr rfl
    · exact ⟨Or.inr rfl, Or.inr ⟨Y1 sp, Or.inr rfl, rfl, Relation.ReflTransGen.refl⟩⟩
  exact headWalk_G_Y1 sp _ _ _ _ _ _ ⟨⟨Y1 sp, Y1_viable sp _ (hYin _), rfl, Or.inl rfl⟩,
    Or.inr (Or.inl (by simp [y1P])), Or.inr (Or.inr fun _ _ _ hx => by simp [y1P] at hx)⟩

/-- The origin vote keeps PENDING: `Y1` is of the current slot. -/
theorem present_slot3 : AC.present y1P true = y1P := rfl

/-- Node 1 on receipt of seat 0's slot-3 vote (node 0 holds the same pool after its own vote). -/
def A3v : State sp.n := {A3 sp with heads := [(v3 sp, sp.ts 3), (v2 sp, sp.ts 2 + sp.Δ)]}

theorem gE_y1P : Extends (ΦY sp) gE y1P :=
  Relation.ReflTransGen.single ⟨G sp, Or.inl rfl, rfl,
    Or.inr ⟨rfl, Y1 sp, Or.inr rfl, rfl, rfl, by simp [G, Y1], rfl⟩⟩

theorem not_y1P_gE : ¬ Extends (ΦY sp) y1P gE := fun h => by
  have := root_of_extended (R := {21}) (fun B hB C hC hBR hp => by
    obtain ⟨rfl, rfl⟩ := parent_ΦY sp hB hC hp; simp_all [G]) h rfl
  simp [gE] at this

/-- **The slot-3 lock.** Before `ts 3 + 2Δ`, the singleton vote of seat 0 is a 3/4 quorum of the
one-seat committee for `(Y1, PENDING)`, which the slot-2 anchor `(G, EMPTY)` does not veto:
`optimistic` records it and writes the fast lock of slot 3 with expiry `min (3+k) (4+c) = 5`
next to the slot-2 lock. -/
theorem optimistic_slot3 (t : Time) (hs : sp.slot t = 3) (hw : t < sp.ts 3 + 2 * sp.Δ)
    (hc : sp.committeeSize = 1) (hk : sp.k = 2) (hcc : sp.c = 2) :
    (AC.optimistic sp (A3v sp) (ΦY sp) t).locks = [lock3, lock2] ∧
    (AC.optimistic sp (A3v sp) (ΦY sp) t).latestConfirmed = y1P := by
  classical
  have hw' : t < sp.ts (sp.slot t) + 2 * sp.Δ := by rw [hs]; exact_mod_cast hw
  have hj : AC.joined sp (A3v sp) t := bot_le
  have hheld : ((A3v sp).headView (ΦY sp) (sp.slot t) ⊤).support = {v3 sp} := by
    apply singleton_support
    · rw [State.headView, read_top_held, hs]; ext v; simp [A3v, A3, v3, v2]
    · unfold State.headStamp
      rw [ite_eq_left ⟨Y1 sp, Or.inr rfl, rfl, le_rfl, fun _ => rfl⟩]
      simp [State.targetStamp, State.stamp, A3v, A3, v3, y1P, Y1, G, of_lt_top]
  unfold AC.optimistic
  dsimp only
  rw [ite_eq_left ⟨hj, by omega, hw'⟩]
  set A1 : State sp.n := {A3v sp with tallies := _}
  have hanc : AC.anchor sp A1 (ΦY sp) t = gE := anchor_lock2 sp rfl t (by omega)
  have hsel : Confirmation.optimisticSelect sp (ΦY sp) t (AC.joined sp A1 t)
      (AC.veto sp A1 (ΦY sp) t)
      ((A3v sp).headView (ΦY sp) (sp.slot t) ⊤) = some y1P := by
    unfold Confirmation.optimisticSelect
    rw [ite_eq_left ⟨hj, by omega, hw'⟩]
    refine deepest_eq_top (fin_ΦY sp) (inj_ΦY sp) ⟨⟨Y1 sp, Or.inr rfl,
      Relation.ReflTransGen.single ⟨Or.inl rfl, Or.inr rfl, rfl⟩, rfl, Or.inl rfl⟩,
      fun h => h.2 (hanc ▸ gE_y1P sp), ?_⟩ fun y hy => ?_
    · rw [Confirmation.actual, hheld, Finset.filter_singleton, ite_eq_left
        ⟨Relation.ReflTransGen.refl, Y1 sp, Or.inr rfl, rfl⟩, hc]
      simp
    · obtain ⟨-, -, hq⟩ := hy
      rw [Confirmation.actual, hheld, Finset.filter_singleton] at hq
      split_ifs at hq with h
      · exact h.1
      · rw [hc] at hq; simp at hq
  rw [hsel]
  dsimp only
  rw [AC.record, ite_eq_right (show ¬ Extends _ y1P A1.latestConfirmed from not_y1P_gE sp),
    live_lock2 sp rfl t (by omega)]
  refine ⟨?_, rfl⟩
  simp only [List.cons.injEq, and_true]
  unfold AC.fastExpiry
  rw [live_lock2 sp rfl t (by omega), hs, hk, hcc]
  simp [lock3, lock2, y1P]

/-! ## FG sources and signatures at slot 3 -/

theorem live_lock32 {A : State sp.n} (hA : A.locks = [lock3, lock2]) (u : Time)
    (hs : sp.slot u ≤ 4) : AC.live sp A (ΦY sp) u = [lock3, lock2] := by
  have hd3 : Confirmation.deepest (ΦY sp) (fun x => AC.domain sp A (ΦY sp) (ΦY sp).tree x ∧
      Extends (ΦY sp) x y1P) = some y1P :=
    deepest_eq_top (fin_ΦY sp) (inj_ΦY sp)
      ⟨⟨Y1 sp, Y1_viable sp _ (Or.inr rfl), rfl, Or.inl rfl⟩, Relation.ReflTransGen.refl⟩
      fun y hy => hy.2
  have hd2 : Confirmation.deepest (ΦY sp) (fun x => AC.domain sp A (ΦY sp) (ΦY sp).tree x ∧
      Extends (ΦY sp) x gE) = some gE :=
    deepest_eq_top (fin_ΦY sp) (inj_ΦY sp)
      ⟨⟨G sp, G_viableY sp _ (Or.inl rfl) (Or.inr rfl), rfl,
        Or.inr ⟨fun h => by simp [gE] at h, Or.inl (Or.inl rfl)⟩⟩, Relation.ReflTransGen.refl⟩
      fun y hy => hy.2
  unfold AC.live
  rw [hA, List.filterMap_cons, List.filterMap_cons, List.filterMap_nil,
    ite_eq_left ⟨by simp [lock3]; omega, Y1 sp, Or.inr rfl, rfl⟩,
    ite_eq_left ⟨by simp [lock2]; omega, G sp, Or.inl rfl, rfl⟩]
  simp only [lock3, lock2, hd3, hd2, Option.map_some]

theorem beacon_y1 : AC.beacon sp (ΦY sp) y1P = Y1 sp := by
  unfold AC.beacon
  rw [dite_eq_left ⟨Y1 sp, Or.inr rfl, rfl⟩]
  generalize_proofs h
  exact inj_ΦY sp h.choose_spec.1 (Or.inr rfl) h.choose_spec.2

/-- **The slot-3 FG source.** With the slot-3 lock, the FG source of nodes 0 and 1 in slot 3 is
`Y1` (the source read of `epbsAC.toFG`); the entry state of `Y1` is its own (`y1_state`:
`Th = Y1`), so the record signs the height pair `(2, Y1)` (`attest_Y1`). -/
theorem toFG_slot3 {A : State sp.n} (hA : A.locks = [lock3, lock2]) (t : Time)
    (hs : sp.slot t = 3) :
    (Confirmation.deepest (ΦY sp) fun x => AC.domain sp A (ΦY sp) (ΦY sp).tree x ∧
      ∃ l ∈ AC.live sp A (ΦY sp) t, l.fast ∧ sp.slot t ≤ l.slot + 2 ∧
        Extends (ΦY sp) x l.target).map (AC.beacon sp (ΦY sp)) = some (Y1 sp) := by
  rw [live_lock32 sp hA t (by omega), deepest_eq_top (fin_ΦY sp) (inj_ΦY sp)
    (x := y1P) ⟨⟨Y1 sp, Y1_viable sp _ (Or.inr rfl), rfl, Or.inl rfl⟩, lock3,
      List.mem_cons_self .., rfl, by simp [lock3, hs], Relation.ReflTransGen.refl⟩ ?_]
  · simp [beacon_y1]
  · rintro y ⟨-, l, hl, -, -, hy⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact hy
    · exact hy.trans (gE_y1P sp)

/-! ## Signing times -/

/-- Every slot start plus a multiple of `Δ` is a public time. -/
theorem public_at (s j : Nat) : sp.toParams.IsPublic (sp.ts s + j * sp.Δ) :=
  ⟨4 * s + j, by simp only [Goldilocks.AC.ACParams.ts]; ring⟩

/-- `37Δ + 1` is not a public time when `Δ ≥ 2`. -/
theorem not_public_37 (hΔ : 2 ≤ sp.Δ) : ¬ sp.toParams.IsPublic (37 * sp.Δ + 1) := by
  rintro ⟨m, hm⟩
  have h1 : sp.Δ ∣ 1 := ⟨m - 37, by change 37 * sp.Δ + 1 = sp.Δ * m at hm; linarith⟩
  have := Int.le_of_dvd one_pos h1
  linarith

/-- The `.attest` duty at a time that is not public is the identity with no emission. -/
theorem act_attest_private {ep : EpbsParams} {p : Model.Public} (L : Family.Local ep p)
    (h : ¬ (Family.params L).toParams.IsPublic L.time) : Family.act L .attest = (L, []) := by
  simp only [Family.act, h, not_false_eq_true, ↓reduceIte]

/-! ## Slot 5: the `Y1` lock vetoes `X0`; slot 6: everything expired -/

def ΦXY : Frame sp.n := ⟨{G sp, Y1 sp, X0 sp}, G sp, {G sp, Y1 sp, X0 sp}⟩

theorem fin_ΦXY : (ΦXY sp).tree.Finite := ((Set.finite_singleton _).insert _).insert _

theorem inj_ΦXY : Set.InjOn Goldilocks.Block.root (ΦXY sp).tree := by
  rintro X (rfl | rfl | rfl) Y (rfl | rfl | rfl) h <;> first | rfl | cases h

theorem parent_ΦXY {B C : Beacon sp.n} (hB : B ∈ (ΦXY sp).tree) (hC : C ∈ (ΦXY sp).tree)
    (h : C.parent = some B.root) : B = G sp := by
  rcases hB with rfl | rfl | rfl <;> rcases hC with rfl | rfl | rfl <;> first | rfl | cases h

/-- After slot 5 the slot-2 and slot-3 locks are not live (expiries 4 and 5). -/
theorem live_expired {A : State sp.n} (hA : A.locks = [lock3, lock2]) (Φ : Frame sp.n) (u : Time)
    (hs : 6 ≤ sp.slot u) : AC.live sp A Φ u = [] :=
  StaleLock.live_eq_nil sp A Φ u (by
    rw [hA]; intro l hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl <;> simp [lock3, lock2] <;> omega)

theorem anchor_slot6 {A : State sp.n} (hA : A.locks = [lock3, lock2]) (Φ : Frame sp.n) (u : Time)
    (hs : 6 ≤ sp.slot u) : AC.anchor sp A Φ u = ⟨Φ.F.root, .pending⟩ := by
  unfold AC.anchor
  rw [live_expired sp hA Φ u hs]
  simp [Confirmation.deepest]

theorem x0_not_y1 {x y : Node} (h : Extends (ΦXY sp) x y) (hx : x.root = 5 ∨ x.root = 21) :
    y.root = x.root :=
  root_of_extended (R := {x.root}) (fun B hB C hC hBR hp => by
    rw [parent_ΦXY sp hB hC hp] at hBR; simp [G] at hBR; omega) h rfl

/-- **Slot 5.** While the slot-3 lock lives, its target `(Y1, PENDING)` vetoes `(X0, PENDING)`. -/
theorem veto_slot5 : ¬ Extends (ΦXY sp) ⟨5, .pending⟩ y1P ∧
    ¬ Extends (ΦXY sp) y1P ⟨5, .pending⟩ :=
  ⟨fun h => by have := x0_not_y1 sp h (Or.inl rfl); simp [y1P] at this,
   fun h => by have := x0_not_y1 sp h (Or.inr rfl); simp [y1P] at this⟩

/-- **Slot 4.** Seat 2's slot-4 vote reaches nodes 0 and 1 at or after `ts 4 + 2Δ`: past the
optimistic cutoff nothing is selected, so it writes no lock that could live into slot 6. -/
theorem late_slot4 (Φ : Frame sp.n) (t : Time) (hs : sp.slot t = 4)
    (hw : sp.ts 4 + 2 * sp.Δ ≤ t) (j : Prop) (veto : Node → Prop) (V : Declaration sp.n Node) :
    Confirmation.optimisticSelect sp Φ t j veto V = none := by
  unfold Confirmation.optimisticSelect
  rw [ite_eq_right fun h => by
    have := h.2.2; rw [hs] at this; push_cast at this; linarith]

/-- Seat 2's votes: slot 4 on `(G, EMPTY)` (delivered to nodes 0, 1 after the slot-4 cutoff, so
it locks nothing there) and slot 5 on the origin `(X0, PENDING)`. -/
def v4 : HeadVote sp.n := ⟨key sp 2, 4, gE⟩
def v5 : HeadVote sp.n := ⟨key sp 2, 5, ⟨5, .pending⟩⟩

/-- Node 0 in slot 6 (node 1 differs only in its key): the expired slot-2 and slot-3 locks. -/
def A6 : State sp.n :=
  { latestConfirmed := y1P, proposerKey := key sp 0,
    blocks := [(X0 sp, sp.ts 5), (Y1 sp, sp.ts 3), (G sp, 0)],
    heads := [(v5 sp, sp.ts 5 + sp.Δ), (v4 sp, sp.ts 4 + 2 * sp.Δ), (v3 sp, sp.ts 3),
      (v2 sp, sp.ts 2 + sp.Δ)],
    locks := [lock3, lock2] }

theorem freeze6 : Goldilocks.AC.freeze sp 6 = sp.ts 5 + 3 * sp.Δ := by
  simp only [Goldilocks.AC.freeze, Goldilocks.AC.ACParams.ts]; push_cast; ring

theorem views6 (t : Time) (hs : sp.slot t = 6) :
    AC.views sp (A6 sp) (ΦXY sp) t false =
      (A6 sp).headView (ΦXY sp) 5 (Goldilocks.AC.ETime.of (Goldilocks.AC.freeze sp 6)) := by
  unfold AC.views
  simp [hs, AC.uniqueProposal, A6, G, Y1, X0, Declaration.merge]

theorem stamp_X0 : (A6 sp).targetStamp ⟨5, .pending⟩ = Goldilocks.AC.ETime.of (sp.ts 5) := by
  classical
  simp [State.targetStamp, State.stamp, A6, G, Y1, X0]

theorem v5_resolved :
    (A6 sp).headStamp (ΦXY sp) (v5 sp) = Goldilocks.AC.ETime.of (sp.ts 5) := by
  unfold State.headStamp
  rw [ite_eq_left ⟨X0 sp, Or.inr (Or.inr rfl), rfl, le_rfl, fun _ => rfl⟩]
  exact stamp_X0 sp

theorem view5 :
    ((A6 sp).headView (ΦXY sp) 5 (Goldilocks.AC.ETime.of (Goldilocks.AC.freeze sp 6))).held =
      {v5 sp} ∧
    v5 sp ∈ ((A6 sp).headView (ΦXY sp) 5
      (Goldilocks.AC.ETime.of (Goldilocks.AC.freeze sp 6))).support := by
  classical
  have hΔ := sp.toParams.hΔ
  have h1 : Goldilocks.AC.ETime.of (sp.ts 5 + sp.Δ) <
      Goldilocks.AC.ETime.of (Goldilocks.AC.freeze sp 6) := of_lt_of (by rw [freeze6]; linarith)
  have h2 : Goldilocks.AC.ETime.of (sp.ts 5) <
      Goldilocks.AC.ETime.of (Goldilocks.AC.freeze sp 6) := of_lt_of (by rw [freeze6]; linarith)
  refine ⟨?_, ?_⟩
  · unfold State.headView Pool.read
    ext v; simp [A6, v5, v4, v3, v2, h1]
  · unfold State.headView Pool.read
    simp only [Finset.mem_filter]
    refine ⟨by simp [A6, v5, h1], ?_⟩
    rw [v5_resolved]; exact h2

theorem X0_viable (S : Set (Beacon sp.n)) (hX : X0 sp ∈ S) : X0 sp ∈ (ΦXY sp).viableTree S :=
  ⟨hX, Relation.ReflTransGen.single ⟨Or.inl rfl, Or.inr (Or.inr rfl), rfl⟩, X0 sp, hX,
    Or.inr (Or.inr rfl), Relation.ReflTransGen.refl⟩

theorem beacon_g6 : AC.beacon sp (ΦXY sp) ⟨(ΦXY sp).F.root, .pending⟩ = G sp := by
  unfold AC.beacon
  rw [dite_eq_left ⟨G sp, Or.inl rfl, rfl⟩]
  generalize_proofs h
  exact inj_ΦXY sp h.choose_spec.1 (Or.inl rfl) h.choose_spec.2

/-- From `(G, PENDING)` at slot 6, with seat 2's slot-5 origin vote on `X0` as the whole batch,
genesis takes EMPTY and the walk descends into `X0`, the strict-majority child of the viable head
`G`; `Y1` has no vote and is not of the current slot. -/
theorem headWalk_G_X0 (a : Node) (heads votes : Declaration sp.n Node)
    (ptc : Beacon sp.n → PtcCount sp.n) (dom : Node → Prop) (signed : Envelope sp.n → Prop)
    (hv : votes.held = {v5 sp}) (hs : v5 sp ∈ votes.support) (hF : ¬ dom ⟨0, .full⟩)
    (hE : dom ⟨0, .empty⟩) (hX : dom ⟨5, .pending⟩) (k : Nat) :
    (headWalk (ΦXY sp) a 6 heads ptc votes dom signed id (k + 1) (G sp) .pending).root = 5 := by
  classical
  have hst : chooseStatus (ΦXY sp) a 6 (G sp) heads (ptc (G sp)) dom signed id votes = .empty := by
    unfold chooseStatus
    rw [ite_eq_right (show ¬ 6 ≤ (G sp).slot by simp [G]),
      ite_eq_right (show ¬ 6 = (G sp).slot + 1 by simp [G])]
    exact olderStatus_empty hF hE
  have hpart : votes.participants.card = 1 := by simp [Declaration.participants, hv]
  have hscore (r : Nat) : votes.score (Extends (ΦXY sp) ⟨r, .pending⟩) true =
      if Extends (ΦXY sp) ⟨r, .pending⟩ (v5 sp).target then 1 else 0 := score_single hv hs _ _
  have hXY : ¬ Extends (ΦXY sp) ⟨(Y1 sp).root, .pending⟩ (v5 sp).target := fun h => by
    have := x0_not_y1 sp h (Or.inr rfl); simp [v5, Y1] at this
  have hXX : Extends (ΦXY sp) ⟨(X0 sp).root, .pending⟩ (v5 sp).target := Relation.ReflTransGen.refl
  have hsY : votes.score (Extends (ΦXY sp) ⟨(Y1 sp).root, .pending⟩) true = 0 := by
    rw [hscore, ite_eq_right hXY]
  have hsX : votes.score (Extends (ΦXY sp) ⟨(X0 sp).root, .pending⟩) true = 1 := by
    rw [hscore, ite_eq_left hXX]
  have hleaf : ∀ C ∈ (ΦXY sp).tree, C.parent ≠ some (X0 sp).root := fun C hC hp => by
    rcases hC with rfl | rfl | rfl <;> cases hp
  rw [headWalk]
  dsimp only
  simp only [↓reduceIte, hst]
  split
  · rename_i h
    obtain ⟨⟨hC, -, hb, hmaj⟩, -⟩ := h.choose_spec
    have hX0 : h.choose = X0 sp := by
      rcases hC with h1 | h1 | h1
      · rw [h1] at hb; cases hb.1
      · rw [h1] at hmaj
        rcases hmaj with hm | hm | hm
        · exact absurd (Or.inl rfl) hm
        · cases hm
        · rw [hsY, hpart] at hm; omega
      · exact h1
    rw [hX0]
    exact headWalk_leaf hleaf _ _ _ _ _ _ _ _ _
  · rename_i h
    refine (h ⟨X0 sp, ⟨Or.inr (Or.inr rfl), hX, ⟨rfl, by simp [G, X0], rfl⟩, Or.inr (Or.inr ?_)⟩,
      fun D hD => ?_⟩).elim
    · rw [hsX, hpart]; omega
    · rcases hD.1 with h1 | h1 | h1
      · rw [h1] at hD; cases hD.2.2.1.1
      · rw [h1, hsY, hsX]; omega
      · rw [h1]; exact Or.inr ⟨rfl, le_rfl⟩

/-- **Slot 6.** With both locks expired the anchor is `(G, PENDING)` and the voter walk of node 0
(and node 1) lands on `X0`. -/
theorem walk_slot6 (t : Time) (hs : sp.slot t = 6) :
    (AC.walk sp (A6 sp) (ΦXY sp) t false).2.1.root = 5 := by
  classical
  have hΔ := sp.toParams.hΔ
  have hX0S : (A6 sp).targetStamp ⟨(X0 sp).root, .pending⟩ <
      Goldilocks.AC.ETime.of (Goldilocks.AC.freeze sp 6) := by
    rw [show (X0 sp).root = 5 from rfl, stamp_X0]; exact of_lt_of (by rw [freeze6]; linarith)
  have hG0 : (A6 sp).targetStamp ⟨(G sp).root, .pending⟩ <
      Goldilocks.AC.ETime.of (Goldilocks.AC.freeze sp 6) := by
    have : (A6 sp).targetStamp ⟨(G sp).root, .pending⟩ = Goldilocks.AC.ETime.of 0 := by
      classical
      simp [State.targetStamp, State.stamp, A6, G, Y1, X0]
    rw [this]; exact of_lt_of (by
      rw [freeze6]; simp only [Goldilocks.AC.ACParams.ts]; nlinarith)
  have hin : ∀ c : Prop, [Decidable c] → ∀ B, B = G sp ∨ B = X0 sp → B ∈ (if c then (ΦXY sp).tree
      else {B | B ∈ (ΦXY sp).tree ∧ ((A6 sp).targetStamp ⟨B.root, .pending⟩ <
        Goldilocks.AC.ETime.of (Goldilocks.AC.freeze sp 6) ∨
        ∃ C ∈ (ΦXY sp).tree, C.slot = 6 ∧ (ΦXY sp).Anc B C)}) := by
    intro c _ B hB
    split_ifs
    · rcases hB with rfl | rfl
      exacts [Or.inl rfl, Or.inr (Or.inr rfl)]
    · rcases hB with rfl | rfl
      exacts [⟨Or.inl rfl, Or.inl hG0⟩, ⟨Or.inr (Or.inr rfl), Or.inl hX0S⟩]
  have hlocks : ∀ V b, (AC.unlock sp (A6 sp) (ΦXY sp) t V b).locks = [] := by
    intro V b
    unfold AC.unlock
    rw [live_expired sp rfl _ t (by omega)]
    rfl
  unfold AC.walk
  dsimp only
  simp only [Bool.false_eq_true, ↓reduceIte, hs]
  rw [anchor_nil' sp (hlocks _ _), beacon_g6,
    show (ΦXY sp).tree.ncard = 2 + 1 by
      rw [show (ΦXY sp).tree = {G sp, Y1 sp, X0 sp} from rfl,
        Set.ncard_insert_of_notMem (by simp [G, Y1, X0]), Set.ncard_pair (by simp [Y1, X0])]]
  obtain ⟨hv, hsu⟩ := view5 sp
  refine headWalk_G_X0 sp _ _ _ _ _ _ (by rw [views6 sp t hs]; exact hv)
    (by rw [views6 sp t hs]; exact hsu) (fun h => ?_)
    ⟨⟨G sp, ?_, rfl, Or.inr ⟨fun h => by simp at h, Or.inl (Or.inl rfl)⟩⟩,
      Or.inr (Or.inl (by simp)), Or.inr (Or.inr (freshE sp _ _))⟩
    ⟨⟨X0 sp, X0_viable sp _ (hin _ _ (Or.inr rfl)), rfl, Or.inl rfl⟩,
      Or.inr (Or.inl (by simp)), Or.inr (Or.inr fun _ _ _ hx => by simp at hx)⟩ _
  · obtain ⟨B, -, -, h | ⟨h, -⟩⟩ := h.1
    · cases h
    · obtain ⟨P, ⟨u, hu⟩, -⟩ := h rfl
      simp [A6] at hu
  · exact ⟨hin _ _ (Or.inl rfl), Relation.ReflTransGen.refl, X0 sp, hin _ _ (Or.inr rfl),
      Or.inr (Or.inr rfl), Relation.ReflTransGen.single ⟨Or.inl rfl, Or.inr (Or.inr rfl), rfl⟩⟩

/-! ## Slot 9: every node locks `X1` before `38Δ` -/

def Φ9 : Frame sp.n := ⟨{G sp, Y1 sp, X0 sp, X1 sp}, G sp, {G sp, Y1 sp, X0 sp, X1 sp}⟩

theorem fin_Φ9 : (Φ9 sp).tree.Finite :=
  (((Set.finite_singleton _).insert _).insert _).insert _

theorem inj_Φ9 : Set.InjOn Goldilocks.Block.root (Φ9 sp).tree := by
  rintro X (rfl | rfl | rfl | rfl) Y (rfl | rfl | rfl | rfl) h <;> first | rfl | cases h

def x0E : Node := ⟨5, .empty⟩
def x1P : Node := ⟨11, .pending⟩

/-- The fast locks of slots 7 and 8 on `(X0, EMPTY)` (expiries 9 and 10, from the chain
`min (s+k) (older+c)` started at slot 6 with expiry 8). -/
def lock7 : Lock := ⟨x0E, 7, true, 9⟩
def lock8 : Lock := ⟨x0E, 8, true, 10⟩
def lock9 : Lock := ⟨x1P, 9, true, 11⟩

/-- Seat 0's early slot-9 vote on the origin `(X1, PENDING)`. -/
def v9 : HeadVote sp.n := ⟨key sp 0, 9, x1P⟩

/-- Any node on receipt of seat 0's slot-9 vote, with the slot-7 and slot-8 locks. -/
def A9 : State sp.n :=
  { latestConfirmed := x0E, proposerKey := key sp 2,
    blocks := [(X1 sp, sp.ts 9), (X0 sp, sp.ts 5), (Y1 sp, sp.ts 3), (G sp, 0)],
    heads := [(v9 sp, sp.ts 9)], locks := [lock8, lock7] }

theorem x0E_x1P : Extends (Φ9 sp) x0E x1P :=
  Relation.ReflTransGen.single ⟨X0 sp, Or.inr (Or.inr (Or.inl rfl)), rfl,
    Or.inr ⟨rfl, X1 sp, Or.inr (Or.inr (Or.inr rfl)), rfl, rfl, by simp [X0, X1], rfl⟩⟩

theorem parent_Φ9 {B C : Beacon sp.n} (hB : B ∈ (Φ9 sp).tree) (hC : C ∈ (Φ9 sp).tree)
    (h : C.parent = some B.root) :
    (B = G sp ∧ (C = Y1 sp ∨ C = X0 sp)) ∨ (B = X0 sp ∧ C = X1 sp) := by
  rcases hB with rfl | rfl | rfl | rfl <;> rcases hC with rfl | rfl | rfl | rfl <;>
    first | (left; exact ⟨rfl, Or.inl rfl⟩) | (left; exact ⟨rfl, Or.inr rfl⟩) |
      (right; exact ⟨rfl, rfl⟩) | cases h

theorem not_x1P_x0E : ¬ Extends (Φ9 sp) x1P x0E := fun h => by
  have := root_of_extended (R := {11}) (fun B hB C hC hBR hp => by
    rcases parent_Φ9 sp hB hC hp with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp_all [G, X0]) h rfl
  simp [x0E] at this

theorem X0_viable9 : X0 sp ∈ (Φ9 sp).viableTree (Φ9 sp).tree :=
  ⟨Or.inr (Or.inr (Or.inl rfl)), Relation.ReflTransGen.single ⟨Or.inl rfl,
    Or.inr (Or.inr (Or.inl rfl)), rfl⟩, X0 sp, Or.inr (Or.inr (Or.inl rfl)),
    Or.inr (Or.inr (Or.inl rfl)), Relation.ReflTransGen.refl⟩

theorem X1_viable9 : X1 sp ∈ (Φ9 sp).viableTree (Φ9 sp).tree :=
  ⟨Or.inr (Or.inr (Or.inr rfl)), (Relation.ReflTransGen.single ⟨Or.inl rfl,
    Or.inr (Or.inr (Or.inl rfl)), rfl⟩).tail ⟨Or.inr (Or.inr (Or.inl rfl)),
    Or.inr (Or.inr (Or.inr rfl)), rfl⟩, X1 sp, Or.inr (Or.inr (Or.inr rfl)),
    Or.inr (Or.inr (Or.inr rfl)), Relation.ReflTransGen.refl⟩

theorem dom_x0E {A : State sp.n} : AC.domain sp A (Φ9 sp) (Φ9 sp).tree x0E :=
  ⟨X0 sp, X0_viable9 sp, rfl, Or.inr ⟨fun h => by simp [x0E] at h,
    Or.inl (Or.inr (Or.inr (Or.inl rfl)))⟩⟩

theorem dom_x1P {A : State sp.n} : AC.domain sp A (Φ9 sp) (Φ9 sp).tree x1P :=
  ⟨X1 sp, X1_viable9 sp, rfl, Or.inl rfl⟩

theorem live_slot9 {A : State sp.n} (hA : A.locks = [lock8, lock7]) (u : Time)
    (hs : sp.slot u = 9) : AC.live sp A (Φ9 sp) u = [lock8, lock7] := by
  have hd : Confirmation.deepest (Φ9 sp) (fun x => AC.domain sp A (Φ9 sp) (Φ9 sp).tree x ∧
      Extends (Φ9 sp) x x0E) = some x0E :=
    deepest_eq_top (fin_Φ9 sp) (inj_Φ9 sp) ⟨dom_x0E sp, Relation.ReflTransGen.refl⟩
      fun y hy => hy.2
  unfold AC.live
  rw [hA, List.filterMap_cons, List.filterMap_cons, List.filterMap_nil,
    ite_eq_left ⟨by simp [lock8, hs], X0 sp, Or.inr (Or.inr (Or.inl rfl)), rfl⟩,
    ite_eq_left ⟨by simp [lock7, hs], X0 sp, Or.inr (Or.inr (Or.inl rfl)), rfl⟩]
  simp only [lock8, lock7, hd, Option.map_some]

theorem anchor_slot9 {A : State sp.n} (hA : A.locks = [lock8, lock7]) (u : Time)
    (hs : sp.slot u = 9) : AC.anchor sp A (Φ9 sp) u = x0E := by
  unfold AC.anchor
  rw [live_slot9 sp hA u hs]
  rw [deepest_eq_single (x := x0E) (p := fun x => ∃ l ∈ [lock8, lock7], l.target = x)
    ⟨lock8, List.mem_cons_self .., rfl⟩ fun y ⟨l, hl, hy⟩ => ?_]
  · rfl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl <;> exact hy.symm

/-- **The slot-9 lock.** On receipt of seat 0's vote before `ts 9 + 2Δ = 38Δ`, `optimistic`
records `(X1, PENDING)` and writes the fast lock of slot 9 with expiry `min (9+k) (10+c) = 11`. -/
theorem optimistic_slot9 (t : Time) (hs : sp.slot t = 9) (hw : t < sp.ts 9 + 2 * sp.Δ)
    (hc : sp.committeeSize = 1) (hk : sp.k = 2) (hcc : sp.c = 2) :
    (AC.optimistic sp (A9 sp) (Φ9 sp) t).locks = [lock9, lock8, lock7] ∧
    (AC.optimistic sp (A9 sp) (Φ9 sp) t).latestConfirmed = x1P := by
  classical
  have hw' : t < sp.ts (sp.slot t) + 2 * sp.Δ := by rw [hs]; exact_mod_cast hw
  have hj : AC.joined sp (A9 sp) t := bot_le
  have hheld : ((A9 sp).headView (Φ9 sp) (sp.slot t) ⊤).support = {v9 sp} := by
    apply singleton_support
    · rw [State.headView, read_top_held, hs]; ext v; simp [A9, v9]
    · unfold State.headStamp
      rw [ite_eq_left ⟨X1 sp, Or.inr (Or.inr (Or.inr rfl)), rfl, le_rfl, fun _ => rfl⟩]
      simp [State.targetStamp, State.stamp, A9, v9, x1P, X1, X0, Y1, G, of_lt_top]
  unfold AC.optimistic
  dsimp only
  rw [ite_eq_left ⟨hj, by omega, hw'⟩]
  set A1 : State sp.n := {A9 sp with tallies := _}
  have hanc : AC.anchor sp A1 (Φ9 sp) t = x0E := anchor_slot9 sp rfl t hs
  have hsel : Confirmation.optimisticSelect sp (Φ9 sp) t (AC.joined sp A1 t)
      (AC.veto sp A1 (Φ9 sp) t)
      ((A9 sp).headView (Φ9 sp) (sp.slot t) ⊤) = some x1P := by
    unfold Confirmation.optimisticSelect
    rw [ite_eq_left ⟨hj, by omega, hw'⟩]
    refine deepest_eq_top (fin_Φ9 sp) (inj_Φ9 sp) ⟨⟨X1 sp, Or.inr (Or.inr (Or.inr rfl)),
      (Relation.ReflTransGen.single ⟨Or.inl rfl, Or.inr (Or.inr (Or.inl rfl)), rfl⟩).tail
        ⟨Or.inr (Or.inr (Or.inl rfl)), Or.inr (Or.inr (Or.inr rfl)), rfl⟩, rfl, Or.inl rfl⟩,
      fun h => h.2 (hanc ▸ x0E_x1P sp), ?_⟩ fun y hy => ?_
    · rw [Confirmation.actual, hheld, Finset.filter_singleton, ite_eq_left
        ⟨Relation.ReflTransGen.refl, X1 sp, Or.inr (Or.inr (Or.inr rfl)), rfl⟩, hc]
      simp
    · obtain ⟨-, -, hq⟩ := hy
      rw [Confirmation.actual, hheld, Finset.filter_singleton] at hq
      split_ifs at hq with h
      · exact h.1
      · rw [hc] at hq; simp at hq
  rw [hsel]
  dsimp only
  rw [AC.record, ite_eq_right (show ¬ Extends _ x1P A1.latestConfirmed from not_x1P_x0E sp),
    live_slot9 sp rfl t hs]
  refine ⟨?_, rfl⟩
  simp only [List.cons.injEq, and_true]
  unfold AC.fastExpiry
  rw [live_slot9 sp rfl t hs, hs, hk, hcc]
  simp [lock9, lock8, lock7, x1P]

theorem beacon_x1 : AC.beacon sp (Φ9 sp) x1P = X1 sp := by
  unfold AC.beacon
  rw [dite_eq_left ⟨X1 sp, Or.inr (Or.inr (Or.inr rfl)), rfl⟩]
  generalize_proofs h
  exact inj_Φ9 sp h.choose_spec.1 (Or.inr (Or.inr (Or.inr rfl))) h.choose_spec.2

/-- **The slot-9 FG source.** From the lock on, at every time of slot 9 (in particular its first
public tick after the lock and `38Δ`) the FG source is `X1`. -/
theorem toFG_slot9 {A : State sp.n} (hA : A.locks = [lock9, lock8, lock7]) (t : Time)
    (hs : sp.slot t = 9) :
    (Confirmation.deepest (Φ9 sp) fun x => AC.domain sp A (Φ9 sp) (Φ9 sp).tree x ∧
      ∃ l ∈ AC.live sp A (Φ9 sp) t, l.fast ∧ sp.slot t ≤ l.slot + 2 ∧
        Extends (Φ9 sp) x l.target).map (AC.beacon sp (Φ9 sp)) = some (X1 sp) := by
  have hd1 : Confirmation.deepest (Φ9 sp) (fun x => AC.domain sp A (Φ9 sp) (Φ9 sp).tree x ∧
      Extends (Φ9 sp) x x1P) = some x1P :=
    deepest_eq_top (fin_Φ9 sp) (inj_Φ9 sp) ⟨dom_x1P sp, Relation.ReflTransGen.refl⟩
      fun y hy => hy.2
  have hd0 : Confirmation.deepest (Φ9 sp) (fun x => AC.domain sp A (Φ9 sp) (Φ9 sp).tree x ∧
      Extends (Φ9 sp) x x0E) = some x0E :=
    deepest_eq_top (fin_Φ9 sp) (inj_Φ9 sp) ⟨dom_x0E sp, Relation.ReflTransGen.refl⟩
      fun y hy => hy.2
  have hlive : AC.live sp A (Φ9 sp) t = [lock9, lock8, lock7] := by
    unfold AC.live
    rw [hA, List.filterMap_cons, List.filterMap_cons, List.filterMap_cons, List.filterMap_nil,
      ite_eq_left ⟨by simp [lock9, hs], X1 sp, Or.inr (Or.inr (Or.inr rfl)), rfl⟩,
      ite_eq_left ⟨by simp [lock8, hs], X0 sp, Or.inr (Or.inr (Or.inl rfl)), rfl⟩,
      ite_eq_left ⟨by simp [lock7, hs], X0 sp, Or.inr (Or.inr (Or.inl rfl)), rfl⟩]
    simp only [lock9, lock8, lock7, hd1, hd0, Option.map_some]
  rw [hlive, deepest_eq_top (fin_Φ9 sp) (inj_Φ9 sp) (x := x1P) ⟨dom_x1P sp, lock9,
      List.mem_cons_self .., rfl, by simp [lock9, hs], Relation.ReflTransGen.refl⟩ ?_]
  · simp [beacon_x1]
  · rintro y ⟨-, l, hl, -, -, hy⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl
    · exact hy
    · exact hy.trans (x0E_x1P sp)
    · exact hy.trans (x0E_x1P sp)

/-! ## Records: each share once, at the first eligible tick -/

section Records

open FG FGWithhold

/-- The entry state of genesis (`init`) and of `Y1` and `X1` (`Th` is the block itself). -/
def σG : ChainState 4 := ChainState.init gp

/-- The signed content of a validator's first attestation from a source, then its second. -/
def first (Λ : Record) (v : Fin 4) (σ : ChainState 4) :
    Option (Nat × Nat × Bool × Option (Nat × Nat)) :=
  (Λ.createAtt v σ).map fun r => r.1.content

def again (Λ : Record) (v : Fin 4) (σ : ChainState 4) : Bool :=
  ((Λ.createAtt v σ).bind fun r => r.2.createAtt v σ).isNone

/-- The record after the height-1 target on genesis. -/
def rec1 : Record := ⟨fun h => if h = 1 then some 0 else none, fun _ => ∅, fun _ => none⟩

/-- Height 1: the first source `G` signs `(1, G)`; a second tick with the same source signs
nothing, so nobody repeats it at a later public tick. -/
theorem sign_h1 : first Record.empty 0 σG = some (1, 0, false, none) ∧
    again Record.empty 0 σG = true ∧ first rec1 2 σG = none := by decide

/-- Slot 3: nodes 0 and 1 (record `rec1`, source `Y1`) sign the target `(2, Y1)` with the
finality pair `(1, G)`, once. -/
theorem sign_Y1 : (σY1.bind fun σ => first rec1 0 σ) = some (2, 21, false, some (1, 0)) ∧
    (σY1.bind fun σ => some (again rec1 0 σ)) = some true := by decide

/-- The record of nodes 0 and 1 after the `Y1` target. -/
def recY' : Record := ⟨fun h => if h = 1 then some 0 else if h = 2 then some 21 else none,
  fun _ => ∅, fun h => if h = 1 then some 0 else none⟩

/-- Slot 9: nodes 0 and 1 may only time out on `X1`; node 2 targets it; each once. -/
theorem sign_X1_timeout :
    (σX1.bind fun σ => first recY' 0 σ) = some (2, 11, true, some (1, 0)) ∧
    (σX1.bind fun σ => some (again recY' 0 σ)) = some true := by decide

theorem sign_X1_target :
    (σX1.bind fun σ => first rec1 2 σ) = some (2, 11, false, some (1, 0)) ∧
    (σX1.bind fun σ => some (again rec1 2 σ)) = some true := by decide

end Records

/-! ## Variant (b): the store before and after `D` and `Y′` -/

section Store

variable {P : Goldilocks.Params} {ACP : Type} (st : Store P ACP) (σ : FG.ChainState P.n)

/-- `update_finality` raises `hmax` to the block's height. -/
theorem updateFinality_hmax : (st.updateFinality σ).hmax = max st.hmax σ.h := by
  unfold Store.updateFinality
  dsimp only
  split <;> (try split_ifs) <;> split <;> (try split_ifs) <;> rfl

/-- A block whose justification is not lex-greater leaves `J` and `hj` (`D`: `(1, G)`). -/
theorem updateFinality_J_keep (h : ¬ Store.LexLt (st.hj, st.J.root) (σ.hj, σ.J)) :
    (st.updateFinality σ).J = st.J ∧ (st.updateFinality σ).hj = st.hj := by
  unfold Store.updateFinality
  cases hb : st.blocks σ.J with
  | none => simp only [hb]; split <;> (try split_ifs) <;> exact ⟨rfl, rfl⟩
  | some X =>
    simp only [hb]
    split_ifs with h1
    · exact absurd h1.2 h
    · split <;> (try split_ifs) <;> exact ⟨rfl, rfl⟩

/-- A held, lex-greater justification extending `F` becomes `J` (`Y′`: `(2, Y1)`). -/
theorem updateFinality_J_take (X : NodeBlock P ACP) (hX : st.blocks σ.J = some X)
    (hF : st.Anc st.F X) (h : Store.LexLt (st.hj, st.J.root) (σ.hj, σ.J)) :
    (st.updateFinality σ).J = X ∧ (st.updateFinality σ).hj = σ.hj := by
  unfold Store.updateFinality
  simp only [hX]
  split_ifs with h1
  · split <;> (try split_ifs) <;> exact ⟨rfl, rfl⟩
  · exact absurd ⟨hF, h⟩ h1

theorem lex_D : ¬ Store.LexLt (1, 0) (1, 0) := by simp [Store.LexLt]
theorem lex_Y' : Store.LexLt (1, 0) (2, 21) := by simp [Store.LexLt]

end Store

end Consensus.EpbsGoldilocks.Test.G4aRejection.WithholdPrefix

end
