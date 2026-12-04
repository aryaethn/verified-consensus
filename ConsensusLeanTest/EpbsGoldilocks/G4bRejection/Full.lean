module
public import ConsensusLeanTest.EpbsGoldilocks.G4bRejection.Kit

@[expose] public section

/-! # G4(b) conjunct 3 (`OptimisticFullRead`): a pre-GST fast lock vetoes `(b, FULL)`

AC-level obstruction; full-run counterexample open. The AC-level regression of the M3 plan's
§2.1 FULL variant, with an older conflicting target instead of a second slot-`s` proposal. Slots
`10, 11, 12` stand for `s−1, s, s+1`. `P` (root 1, slot 10, digest 7) is the honest head; the
honest proposal `b` (root 3, slot 11, another key) binds `P` FULL, and `L` holds `P`'s envelope
and sample, as admitting `b` requires. The faulty sole C1 seat `f` of slot 11, selected before
GST, signs two slot-11 HEAD votes: `w1` on `(P, EMPTY)`, delivered first to the late waker `L`
only, and `w2` on `(b, PENDING)`, delivered to the ready nodes. `(P, EMPTY)` is a slot-11
candidate (C3 admits a status child of an older beacon).

* `lock_written`: in slot 11 before its 2Δ cut `L` holds `b` and `w1` alone; `optimistic` writes
  the fast lock `(P, EMPTY)` of slot 11 (expiry 13 when `c = 2`) and records `(P, EMPTY)`.
* `read_vetoes_full`: at every time of slot 12 (so through `[t+4Δ, t+6Δ)`) the slot-12 unlock
  (batch 11) leaves `L` unchanged, the anchor stays `(P, EMPTY)`, `(b, FULL)` is vetoed, the raw
  head is `(P, EMPTY)`, and `b` is on `L`'s confirmed chain at no status.
* `unvetoed_root`: every node `L` does not veto in slot 12 is on root 1, so no record in the
  window brings `b` onto the chain (`tip_excludes_b`).
* `successor_views` (relay): the relayed `w1` misses the successor voters' strict freeze, but the
  slot-12 proposer holds it and its declaration merges it back, so every successor view holds
  both of `f`'s votes.
* `successor_walk_full`: with `f` a wildcard on both sides and a strict PTC YES majority for `b`
  (which `PromptHeads` with `full = some b` supplies), the slot-12 walk from `(P, PENDING)` takes
  `P` FULL, enters `b` and takes `b` FULL: the honest successors build and vote on `(b, FULL)`
  while `L` vetoes it. -/

namespace Consensus.EpbsGoldilocks.Test.G4bRejection.Full

open Goldilocks

variable (sp : Goldilocks.AC.ACParams)

/-- Keys: `0` the faulty `f`, `1` `b`'s honest proposer and builder, `3` `P`'s honest proposer
and builder; distinct when `sp.n ≥ 4`. -/
def key (i : Nat) : Fin sp.n := ⟨i % sp.n, Nat.mod_lt _ sp.toParams.hn⟩

def f : Fin sp.n := key sp 0

def hdr (s : Nat) (k : Fin sp.n) (pp : Option Nat) (digest : Nat) : Header sp.n :=
  ⟨pp, ⟨s, k, digest, 0⟩, ⟨∅, ∅⟩, []⟩

/-- The honest head `P`: root 1, slot 10, digest 7. -/
def P : Beacon sp.n := ⟨1, some 0, 10, key sp 3, 0, [], hdr sp 10 (key sp 3) none 7⟩

/-- The honest proposal `b`: root 3, slot 11, binding `P` FULL. -/
def Bb : Beacon sp.n :=
  ⟨3, some 1, 11, key sp 1, 0, [], hdr sp 11 (key sp 1) (some 7) 9⟩

/-- `f`'s slot-11 vote on `(P, EMPTY)`, sent to `L` only. -/
def w1 : HeadVote sp.n := ⟨f sp, 11, ⟨1, .empty⟩⟩

/-- `f`'s slot-11 vote on `(b, PENDING)`, sent to the ready nodes. -/
def w2 : HeadVote sp.n := ⟨f sp, 11, ⟨3, .pending⟩⟩

def lock : Lock := ⟨⟨1, .empty⟩, 11, true, 13⟩

/-- `P`'s envelope; admitting `b`, which binds `P` FULL, needs it and a sample. -/
def envP : Envelope sp.n := ⟨key sp 3, 10, 1, 7⟩

def Φ : Frame sp.n := ⟨{P sp, Bb sp}, P sp, {P sp, Bb sp}⟩

/-- `L` on receipt of `w1` in slot 11. -/
def L0 : State sp.n :=
  { latestConfirmed := ⟨1, .pending⟩, proposerKey := f sp, blocks := [(Bb sp, 0), (P sp, 0)],
    heads := [(w1 sp, 0)], envelopes := [(envP sp, 0)], observations := [(⟨10, 1, 7⟩, 0)] }

/-- `L` in slot 12: the lock, both of `f`'s votes. -/
def AL : State sp.n :=
  { latestConfirmed := ⟨1, .empty⟩, proposerKey := f sp, blocks := [(Bb sp, 0), (P sp, 0)],
    heads := [(w2 sp, 0), (w1 sp, 0)], locks := [lock], envelopes := [(envP sp, 0)],
    observations := [(⟨10, 1, 7⟩, 0)] }

theorem fin : (Φ sp).tree.Finite := (Set.finite_singleton _).insert _

theorem inj : Set.InjOn Goldilocks.Block.root (Φ sp).tree := by
  rintro X (rfl | rfl) Y (rfl | rfl) h <;> first | rfl | cases h

theorem parent {B C : Beacon sp.n} (hB : B ∈ (Φ sp).tree) (hC : C ∈ (Φ sp).tree)
    (h : C.parent = some B.root) : B = P sp ∧ C = Bb sp := by
  rcases hB with rfl | rfl <;> rcases hC with rfl | rfl <;> first | exact ⟨rfl, rfl⟩ | cases h

/-- Ancestors of a node on root 1 are on root 1. -/
theorem anc_root {x y : Node} (h : Extends (Φ sp) x y) (hy : y.root = 1) : x.root = 1 :=
  root_of_extends (R := {1}) (fun _ hB _ hC _ hp => by rw [(parent sp hB hC hp).1]; rfl) h hy

theorem not_binds_empty (C : Beacon sp.n) (hC : C ∈ (Φ sp).tree) :
    ¬ ChildBinds (P sp) C .empty := fun hb => by
  obtain ⟨-, rfl⟩ := parent sp (Or.inl rfl) hC hb.1
  exact absurd hb.2.2 (by simp [Bb, hdr])

/-- `(P, EMPTY)` has no strict descendant: no beacon binds `P` EMPTY. -/
theorem desc_E {y : Node} (h : Extends (Φ sp) ⟨1, .empty⟩ y) : y = ⟨1, .empty⟩ :=
  of_extended_closed (Q := (· = ⟨1, .empty⟩)) (fun a b he ha => by
    subst ha
    obtain ⟨B, hB, hBa, he | ⟨-, C, hC, -, hBC⟩⟩ := he
    · cases he.1
    · obtain ⟨rfl, -⟩ := parent sp hB hC hBC.1
      exact (not_binds_empty sp C hC hBC).elim) h rfl

theorem edge_PE : RefinedEdge (Φ sp) ⟨1, .pending⟩ ⟨1, .empty⟩ :=
  ⟨P sp, Or.inl rfl, rfl, Or.inl ⟨rfl, rfl, by decide⟩⟩

theorem anchor_nil {A : State sp.n} (h : A.locks = []) (t : Time) :
    AC.anchor sp A (Φ sp) t = ⟨1, .pending⟩ := by
  unfold AC.anchor AC.live Confirmation.deepest
  simp [h]; rfl

theorem live_nil {A : State sp.n} (h : A.locks = []) (t : Time) : AC.live sp A (Φ sp) t = [] := by
  unfold AC.live; simp [h]

theorem P_viable : P sp ∈ (Φ sp).viableTree (Φ sp).tree :=
  ⟨Or.inl rfl, Relation.ReflTransGen.refl, P sp, Or.inl rfl, Or.inl rfl,
    Relation.ReflTransGen.refl⟩

theorem Bb_viable : Bb sp ∈ (Φ sp).viableTree (Φ sp).tree :=
  ⟨Or.inr rfl, Relation.ReflTransGen.single ⟨Or.inl rfl, Or.inr rfl, rfl⟩, Bb sp, Or.inr rfl,
    Or.inr rfl, Relation.ReflTransGen.refl⟩

/-! ## The lock -/

/-- **The lock.** In slot 11 before its 2Δ cut, `L` holds `w1` only. With one C1 seat,
`optimistic` writes the fast lock `(P, EMPTY)` with the capped first expiry and records it. -/
theorem lock_written (t : Time) (hs : sp.slot t = 11) (hw : t < sp.ts 11 + 2 * sp.Δ)
    (hc : sp.committeeSize = 1) :
    (AC.optimistic sp (L0 sp) (Φ sp) t).locks =
      [{lock with expiry := min (11 + sp.k) (11 + sp.c)}] ∧
    (AC.optimistic sp (L0 sp) (Φ sp) t).latestConfirmed = ⟨1, .empty⟩ := by
  classical
  have hw' : t < sp.ts (sp.slot t) + 2 * sp.Δ := by rw [hs]; exact_mod_cast hw
  have hj : AC.joined sp (L0 sp) t := bot_le
  have hheld : ((L0 sp).headView (Φ sp) (sp.slot t) ⊤).support = {w1 sp} := by
    apply singleton_support
    · rw [State.headView, read_top_held, hs]; ext v; simp [L0, w1]
    · unfold State.headStamp
      rw [ite_eq_left ⟨P sp, Or.inl rfl, rfl, by change 10 ≤ 11; decide, by simp [P, w1]⟩]
      simp [State.targetStamp, State.stamp, L0, w1, Bb, P, of_lt_top]
  have hnot : ¬ Extends (Φ sp) ⟨1, .empty⟩ ⟨1, .pending⟩ := fun h => by
    have := of_extends_closed (Q := (· = ⟨1, .pending⟩)) (fun a b he hb => by
      subst hb
      obtain ⟨B, hB, hBa, he | ⟨-, C, hC, hCb, hBC⟩⟩ := he
      · exact absurd he.2.2 (by simp)
      · obtain ⟨rfl, rfl⟩ := parent sp hB hC hBC.1
        cases hCb) h rfl
    cases this
  unfold AC.optimistic
  dsimp only
  rw [ite_eq_left ⟨hj, by omega, hw'⟩]
  set A1 : State sp.n := {L0 sp with tallies := _}
  have hsel : Confirmation.optimisticSelect sp (Φ sp) t (AC.joined sp A1 t)
      (AC.veto sp A1 (Φ sp) t) ((L0 sp).headView (Φ sp) (sp.slot t) ⊤) = some ⟨1, .empty⟩ := by
    unfold Confirmation.optimisticSelect
    rw [ite_eq_left ⟨hj, by omega, hw'⟩]
    refine deepest_eq_top (fin sp) (inj sp) ⟨⟨P sp, Or.inl rfl, Relation.ReflTransGen.refl, rfl,
      Or.inr (by simp [hs, P])⟩, fun h => h.2 ((anchor_nil sp (A := A1) rfl t) ▸
        Relation.ReflTransGen.single (edge_PE sp)), ?_⟩ fun y hy => ?_
    · rw [Confirmation.actual, hheld, Finset.filter_singleton, ite_eq_left
        ⟨Relation.ReflTransGen.refl, P sp, Or.inl rfl, rfl⟩, hc]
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

/-! ## The read in slot 12 -/

theorem live_AL (u : Time) (hs : sp.slot u = 12) : AC.live sp (AL sp) (Φ sp) u = [lock] := by
  have hd : Confirmation.deepest (Φ sp) (fun x => AC.domain sp (AL sp) (Φ sp) (Φ sp).tree x ∧
      Extends (Φ sp) x ⟨1, .empty⟩) = some ⟨1, .empty⟩ :=
    deepest_eq_top (fin sp) (inj sp) ⟨⟨P sp, P_viable sp, rfl,
      Or.inr ⟨fun h => Status.noConfusion h, Or.inl (Or.inl rfl)⟩⟩, Relation.ReflTransGen.refl⟩
      fun y hy => hy.2
  unfold AC.live
  rw [show (AL sp).locks = [lock] from rfl, List.filterMap_cons, List.filterMap_nil,
    ite_eq_left ⟨by simp [hs, lock], P sp, Or.inl rfl, rfl⟩]
  simp only [lock, hd, Option.map_some]

theorem anchor_AL (u : Time) (hs : sp.slot u = 12) :
    AC.anchor sp (AL sp) (Φ sp) u = ⟨1, .empty⟩ := by
  unfold AC.anchor
  rw [live_AL sp u hs, deepest_eq_single ⟨lock, List.mem_singleton_self _, rfl⟩
    (fun y ⟨l, hl, hy⟩ => by rw [List.mem_singleton.1 hl] at hy; exact hy.symm)]
  rfl

theorem beacon_P : AC.beacon sp (Φ sp) ⟨1, .empty⟩ = P sp := by
  unfold AC.beacon
  rw [dite_eq_left ⟨P sp, Or.inl rfl, rfl⟩]
  generalize_proofs h
  exact inj sp h.choose_spec.1 (Or.inl rfl) h.choose_spec.2

/-- Any record on root 1 keeps `b` off `L`'s confirmed chain. -/
theorem tip_excludes_b {A : State sp.n} (u : Time) (hb : A.blocks = (AL sp).blocks)
    (hA : A.latestConfirmed.root = 1) (st : Status) :
    (Bb sp, st) ∉ refinedPath (A.blocks.map Prod.fst) (AC.refinedTip sp A (Φ sp) u) := by
  have hr : (AC.refinedTip sp A (Φ sp) u).root = 1 := by
    unfold AC.refinedTip
    dsimp only
    cases hd : Confirmation.deepest (Φ sp) _ with
    | none => rfl
    | some x => exact anc_root sp (deepest_spec hd).2.1 hA
  rw [hb]
  revert hr
  generalize AC.refinedTip sp A (Φ sp) u = x
  intro hr
  obtain ⟨r, s'⟩ := x
  dsimp only at hr
  subst hr
  simp [refinedPath, refinedPath.collect, AL, P, Bb]

/-- **The read.** At every time `u` of slot 12 (in particular through `[t+4Δ, t+6Δ)`), the
slot-12 unlock keeps `L`'s slot-11 fast lock, the anchor is `(P, EMPTY)`, `(b, FULL)` is vetoed,
the raw head is `(P, EMPTY)`, and `b` is on `L`'s confirmed chain at no status. -/
theorem read_vetoes_full (u : Time) (hs : sp.slot u = 12) (V : Declaration sp.n Node) :
    AC.unlock sp (AL sp) (Φ sp) u V (sp.slot u - 1) = AL sp ∧
    AC.anchor sp (AL sp) (Φ sp) u = ⟨1, .empty⟩ ∧
    AC.veto sp (AL sp) (Φ sp) u ⟨(Bb sp).root, .full⟩ ∧
    AC.outputHead sp (AL sp) (Φ sp) u = ⟨1, .empty⟩ ∧
    ∀ st, (Bb sp, st) ∉ refinedPath ((AL sp).blocks.map Prod.fst)
      (AC.refinedTip sp (AL sp) (Φ sp) u) := by
  refine ⟨?_, anchor_AL sp u hs, ?_, ?_, tip_excludes_b sp u rfl rfl⟩
  · unfold AC.unlock
    rw [live_AL sp u hs, hs]
    simp [lock]
    rfl
  · unfold AC.veto
    rw [anchor_AL sp u hs]
    exact ⟨fun h => absurd (anc_root sp h rfl) (by simp [Bb]), fun h => by cases desc_E sp h⟩
  · unfold AC.outputHead
    dsimp only
    rw [anchor_AL sp u hs, beacon_P]
    generalize (Φ sp).tree.ncard = k
    cases k with
    | zero => rw [headWalk]; rfl
    | succ k =>
      rw [headWalk]
      dsimp only
      rw [dite_eq_right fun ⟨C, ⟨hC, _, hb, _⟩, _⟩ => not_binds_empty sp C hC hb]
      rfl

/-- Every node `L` does not veto in slot 12 is on root 1. -/
theorem unvetoed_root (u : Time) (hs : sp.slot u = 12) (x : Node)
    (hx : ¬ AC.veto sp (AL sp) (Φ sp) u x) : x.root = 1 := by
  rw [AC.veto, anchor_AL sp u hs, not_and_or, not_not, not_not] at hx
  rcases hx with h | h
  · exact anc_root sp h rfl
  · rw [desc_E sp h]

/-! ## The honest successors after relay -/

/-- **Successors.** With `f` a wildcard on both sides and a strict PTC YES majority for `b`, the
slot-12 walk from `(P, PENDING)` reaches `(b, FULL)`. -/
theorem successor_walk_full (a : Node) (heads votes : Declaration sp.n Node)
    (ptc : PtcCount sp.n) (dom : Node → Prop) (signed : Envelope sp.n → Prop)
    (hv : votes.held = {w2 sp, w1 sp}) (hF : dom ⟨1, .full⟩) (hB : dom ⟨3, .pending⟩)
    (hBF : dom ⟨3, .full⟩) (hHeld : FullHeld signed id (Bb sp))
    (hPtc : directMajority (Bb sp) ptc) (k : Nat) :
    headWalk (Φ sp) a 12 heads (fun _ => ptc) votes dom signed id (k + 2)
      (P sp) .pending = ⟨3, .full⟩ := by
  have hne : w2 sp ≠ w1 sp := by simp [w1, w2]
  have sc (p : Node → Prop) : votes.score p true = 1 := score_pair hv hne rfl p
  have hpv : ¬ ForkChoice.parentViable (Φ sp) (P sp) := by
    rintro ⟨X, hX | hX, hr⟩ <;> (subst hX; cases hr)
  have hstP : chooseStatus (Φ sp) a 12 (P sp) heads ptc dom signed id votes = .full := by
    unfold chooseStatus
    rw [ite_eq_right (show ¬ 12 ≤ (P sp).slot by simp [P]),
      ite_eq_right (show ¬ 12 = (P sp).slot + 1 by simp [P])]
    unfold ForkChoice.olderStatus
    dsimp only
    rw [ite_eq_left ⟨⟨hF, Or.inl hpv⟩, Or.inr (by rw [sc, sc])⟩]
  have hstB : chooseStatus (Φ sp) a 12 (Bb sp) heads ptc dom signed id votes = .full := by
    unfold chooseStatus
    rw [ite_eq_right (show ¬ 12 ≤ (Bb sp).slot by simp [Bb]),
      ite_eq_left (show 12 = (Bb sp).slot + 1 by simp [Bb])]
    dsimp only
    rw [ite_eq_left ⟨hBF, hHeld⟩, ite_eq_left (Or.inr (Or.inr ⟨by rw [sc, sc], hPtc⟩))]
  have hmaj : votes.participants.card <
      2 * votes.score (Extends (Φ sp) ⟨(Bb sp).root, .pending⟩) true := by
    rw [sc]; simp [Declaration.participants, hv, w1, w2]
  rw [headWalk]
  dsimp only
  generalize hg : @ite _ (Status.pending = Status.pending) _
    (chooseStatus (Φ sp) a 12 (P sp) heads ptc dom signed id votes) Status.pending = st
  rw [ite_eq_left rfl, hstP] at hg
  subst hg
  split
  · rename_i h
    obtain ⟨⟨hC, -, hb, -⟩, -⟩ := h.choose_spec
    rw [(parent sp (Or.inl rfl) hC hb.1).2, headWalk]
    dsimp only
    generalize hg : @ite _ (Status.pending = Status.pending) _
      (chooseStatus (Φ sp) a 12 (Bb sp) heads ptc dom signed id votes) Status.pending = st
    rw [ite_eq_left rfl, hstB] at hg
    subst hg
    split
    · rename_i h'
      obtain ⟨⟨hC', -, hb', -⟩, -⟩ := h'.choose_spec
      exact absurd (parent sp (Or.inr rfl) hC' hb'.1).1 (by simp [P, Bb])
    · rfl
  · rename_i h
    refine (h ⟨Bb sp, ⟨Or.inr rfl, hB, ⟨rfl, by simp [P, Bb], rfl⟩, Or.inr (Or.inr hmaj)⟩,
      fun D hD => ?_⟩).elim
    rw [(parent sp (Or.inl rfl) hD.1 hD.2.2.1.1).2]
    exact Or.inr ⟨rfl, le_rfl⟩

open Classical in
/-- **The successors' views.** The relay delivers `w1` at `t+3Δ−1`, not before the strict freeze
cut `c` of slot 12, so a successor voter's frozen read of slot 11 holds `w2` only. The slot-12
proposer reads at `⊤` and holds both, and its declaration (carried, backed, by the proposal)
merges `w1` back into the voter's view. Both views hold `{w2, w1}`, the premise of
`successor_walk_full`. -/
theorem successor_views (st : HeadVote sp.n → Goldilocks.AC.ETime) (c : Goldilocks.AC.ETime)
    (τ1 τ2 : Time) (h2 : Goldilocks.AC.ETime.of τ2 < c) (h1 : ¬ Goldilocks.AC.ETime.of τ1 < c)
    (resolved : HeadVote sp.n → Prop) :
    let pool : Pool sp.n Node := [(w2 sp, τ2), (w1 sp, τ1)]
    (pool.read 11 ⊤ st).held = {w2 sp, w1 sp} ∧ (pool.read 11 c st).held = {w2 sp} ∧
    ((pool.read 11 c st).merge 11 [pool.read 11 ⊤ st] (fun _ => True) resolved).held =
      {w2 sp, w1 sp} := by
  intro pool
  have hT : (pool.read 11 ⊤ st).held = {w2 sp, w1 sp} := by
    rw [read_top_held]; ext v; simp [pool, w1, w2]
  have hc : (pool.read 11 c st).held = {w2 sp} := by
    ext v; simp [Pool.read, pool, w1, w2, h1, h2]
  refine ⟨hT, hc, ?_⟩
  simp only [Declaration.merge, List.foldl_cons, List.foldl_nil, hT, hc]
  ext v; simp only [w1, w2, Finset.mem_union, Finset.mem_filter, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro (h | ⟨h, -⟩) <;> simp_all
  · rintro (rfl | rfl) <;> simp

end Consensus.EpbsGoldilocks.Test.G4bRejection.Full

end
