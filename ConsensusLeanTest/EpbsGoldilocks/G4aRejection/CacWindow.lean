module
public import ConsensusLeanTest.EpbsGoldilocks.G4bRejection.Kit

@[expose] public section

/-! # X4: the post-reset lock window for (C-AC)

The candidate run for the window is a lock written at `slot(g)+3` or `+4` that rests on a stale
anchor (a lock from slots `slot(g) .. slot(g)+2`) and conflicts with another post-reset honest fast
lock. These are the facts that exclude it, as lemmas on the Spec's `AC.unlock`, plus counting facts
and a control.

* `unlock_dest_below`: a voter's `unlock` moves a lock whose target `T` conflicts with `x` to an
  ancestor of `x` once the voter's frozen batch holds a set `S` of non-conflicting supporters of
  `x` with `c ≤ 2|S|`. This assumes ancestors in the frame form a chain (`hchain`, true in a
  root-injective tree).
* `optimistic_supporters`: an optimistic lock's `3c ≤ 4|S|` gives `c ≤ 2|S|`. So the next slot's
  unlock at every honest node that holds the same votes cuts every older conflicting lock, stale
  or not. Under post-GST relay (`NetService.message`) it holds them before the freeze.
* `same_slot_overlap`: two optimistic quorums of one batch overlap in more than `c/2` signers,
  which would all be equivocators; Healthy allows fewer than `c/2`.
* `later_optimistic_blocked`: once every honest seat of a batch extends `x`, a conflicting
  optimistic quorum is made of faulty seats only, below `3c/4`.
* `relay_needed` (control): without the faulty votes, which only relay delivers, the honest
  supporters alone (3 of 8 seats) do not cut the stale lock (`2·3 < 8`). The cut depends on
  post-GST relay, not on the honest votes alone.

**The gap (section `Camps`).** `unlock_dest_below` needs the supporters' votes in `support`. A
HEAD vote on `(X', FULL)` is held by everyone after relay, but it resolves only with the envelope
(`targetStamp`), whereas `Confirmation.actual`, the optimistic quorum, counts held votes. With the
envelope withheld from every honest node:

* `actual_xP`, `quorum_xP`: camp X's optimistic test counts 3 honest EMPTY votes and 3 faulty FULL
  votes on `X'`, 6 of 8, and passes.
* `conflict_yP`, `dest_yP`: camp Y's unlock counts only the 3 resolved honest `X'` votes against
  its lock on `(Y', PENDING)`, so `unlock` leaves the lock in place.
* `conflict_yP_resolved` (control): with the faulty votes resolved, 6 conflict and the lock
  would be cut.
* `chain_X`, `chain_Y`: the refined chains at the two camps' tips hold `X'` and `Y'`
  respectively. -/

namespace Consensus.EpbsGoldilocks.Test.G4aRejection.CacWindow

variable {n : Nat}

/-- The voter's conflict set at a candidate destination `d`, as in `AC.unlock`. -/
noncomputable def conflict (Φ : Frame n) (V : Declaration n Node) (d : Node) : Finset (Fin n) := by
  classical
  exact V.participants.filter fun i =>
    1 < (V.held.filter fun v => v.signer = i).card ∨ ∃ v ∈ V.support, v.signer = i ∧
      ¬Extends Φ d v.target ∧ ¬Extends Φ v.target d

/-- A destination candidate below a target that conflicts with `x`, and that is not an ancestor
of `x`, conflicts with every vote extending `x`. -/
theorem conflicts_of_not_below {Φ : Frame n}
    (hchain : ∀ a b c : Node, Extends Φ a c → Extends Φ b c → Extends Φ a b ∨ Extends Φ b a)
    {x T d w : Node} (hT : ¬Extends Φ x T) (hdT : Extends Φ d T) (hdx : ¬Extends Φ d x)
    (hw : Extends Φ x w) : ¬Extends Φ d w ∧ ¬Extends Φ w d := by
  refine ⟨fun hdw => ?_, fun hwd => hT ((hw.trans hwd).trans hdT)⟩
  rcases hchain d x w hdw hw with h | h
  · exact hdx h
  · exact hT (h.trans hdT)

/-- **The unlock cut.** If the voter's batch holds supporters `S` of `x` (each a participant with
a resolved vote extending `x`), `c ≤ 2|S|`, and the lock target `T` is not a descendant of `x`,
then every destination candidate is an ancestor of `x`. -/
theorem unlock_dest_below {Φ : Frame n}
    (hchain : ∀ a b c : Node, Extends Φ a c → Extends Φ b c → Extends Φ a b ∨ Extends Φ b a)
    {V : Declaration n Node} {c : Nat} {x T : Node} (S : Finset (Fin n))
    (hS : ∀ i ∈ S, i ∈ V.participants ∧ ∃ v ∈ V.support, v.signer = i ∧ Extends Φ x v.target)
    (hc : c ≤ 2 * S.card) (hT : ¬Extends Φ x T) :
    ∀ d, Extends Φ d T → 2 * (conflict Φ V d).card < c → Extends Φ d x := by
  classical
  intro d hdT hlt
  by_contra hdx
  have hsub : S ⊆ conflict Φ V d := by
    intro i hi
    obtain ⟨hp, v, hv, hvi, hxv⟩ := hS i hi
    unfold conflict
    rw [Finset.mem_filter]
    exact ⟨hp, Or.inr ⟨v, hv, hvi, conflicts_of_not_below hchain hT hdT hdx hxv⟩⟩
  have := Finset.card_le_card hsub
  omega

/-- The unlocked target, `deepest … |>.getD (F, PENDING)`, is an ancestor of `x` when the root
`(F, PENDING)` is. -/
theorem unlocked_target_below {Φ : Frame n}
    (hchain : ∀ a b c : Node, Extends Φ a c → Extends Φ b c → Extends Φ a b ∨ Extends Φ b a)
    {V : Declaration n Node} {c : Nat} {x T : Node} (S : Finset (Fin n))
    (hS : ∀ i ∈ S, i ∈ V.participants ∧ ∃ v ∈ V.support, v.signer = i ∧ Extends Φ x v.target)
    (hc : c ≤ 2 * S.card) (hT : ¬Extends Φ x T) (hFx : Extends Φ ⟨Φ.F.root, .pending⟩ x) :
    Extends Φ ((Confirmation.deepest Φ fun d => Extends Φ ⟨Φ.F.root, .pending⟩ d ∧
      Extends Φ d T ∧ 2 * (conflict Φ V d).card < c).getD ⟨Φ.F.root, .pending⟩) x := by
  classical
  cases h : Confirmation.deepest Φ (fun d => Extends Φ ⟨Φ.F.root, .pending⟩ d ∧
      Extends Φ d T ∧ 2 * (conflict Φ V d).card < c) with
  | none => exact hFx
  | some d =>
    have hd : Extends Φ ⟨Φ.F.root, .pending⟩ d ∧ Extends Φ d T ∧ 2 * (conflict Φ V d).card < c := by
      unfold Confirmation.deepest at h
      split_ifs at h with hx
      cases h
      exact hx.choose_spec.1
    exact unlock_dest_below hchain S hS hc hT d hd.2.1 hd.2.2

/-- The destination `AC.unlock` gives a lock on `T`. -/
noncomputable def dest (Φ : Frame n) (V : Declaration n Node) (c : Nat) (T : Node) : Node :=
  (Confirmation.deepest Φ (fun d => Extends Φ ⟨Φ.F.root, .pending⟩ d ∧
    Extends Φ d T ∧ 2 * (conflict Φ V d).card < c)).getD ⟨Φ.F.root, .pending⟩

/-- `AC.unlock` moves each live lock of an older slot to `dest`. -/
theorem unlock_eq (sp : Goldilocks.AC.ACParams) (A : State sp.n) (Φ : Frame sp.n) (t : Time)
    (V : Declaration sp.n Node) (b : Nat) :
    (AC.unlock sp A Φ t V b).locks = (AC.live sp A Φ t).map fun l =>
      if l.slot < b then {l with target := dest Φ V sp.committeeSize l.target} else l := by
  classical
  unfold AC.unlock dest conflict
  congr

/-! ## Counting -/

/-- An optimistic quorum is a cutting set. -/
theorem optimistic_supporters (c a : Nat) (h : 3 * c ≤ 4 * a) : c ≤ 2 * a := by omega

/-- Two optimistic quorums of one batch of `c` seats overlap in more than `c/2` seats. -/
theorem same_slot_overlap {k : Nat} (C X Y : Finset (Fin k)) (hX : X ⊆ C) (hY : Y ⊆ C)
    (hx : 3 * C.card ≤ 4 * X.card) (hy : 3 * C.card ≤ 4 * Y.card) :
    C.card ≤ 2 * (X ∩ Y).card := by
  have h1 := Finset.card_union_add_card_inter X Y
  have h2 := Finset.card_le_card (Finset.union_subset hX hY)
  omega

/-- With fewer than half the seats faulty, the overlap cannot consist of equivocators only. -/
theorem same_slot_impossible {k : Nat} (C X Y F : Finset (Fin k)) (hX : X ⊆ C) (hY : Y ⊆ C)
    (hx : 3 * C.card ≤ 4 * X.card) (hy : 3 * C.card ≤ 4 * Y.card) (hF : 2 * F.card < C.card)
    (hXY : X ∩ Y ⊆ F) : False := by
  have := same_slot_overlap C X Y hX hY hx hy
  have := Finset.card_le_card hXY
  omega

/-- Once every honest seat extends `x`, a conflicting quorum is faulty-only and below `3c/4`. -/
theorem later_optimistic_blocked {k : Nat} (C Y F : Finset (Fin k)) (hY : Y ⊆ F)
    (hF : 2 * F.card < C.card) : ¬3 * C.card ≤ 4 * Y.card := by
  have := Finset.card_le_card hY
  omega

/-- Control: in an 8-seat batch with 3 faulty seats, an optimistic lock on `x` can rest on 3
honest and 3 faulty votes. The honest 3 alone do not cut a stale conflicting lock; with the
relayed faulty votes, the 6 do. -/
theorem relay_needed : (3 * 8 ≤ 4 * (3 + 3)) ∧ ¬(8 ≤ 2 * 3) ∧ (8 ≤ 2 * (3 + 3)) ∧ (2 * 3 < 8) := by
  decide

/-! ## The two camps: unresolved FULL votes count for a lock but not against one

Ten validators, faulty `7, 8, 9`. `X'` (root 1) and `Y'` (root 2) are sibling slot-1 blocks on
genesis `G` (root 0), each binding `G` EMPTY; their envelopes are never released. In the slot-5
batch (8 seats) the honest `0, 1, 2` vote `(X', EMPTY)`, the honest `3, 4` vote `(Y', EMPTY)`, and
the faulty seats vote `(X', FULL)`; those votes are held but never resolved (no envelope). -/

section Camps

open G4bRejection

def hdr10 (k : Fin 10) : Header 10 := ⟨none, ⟨1, k, 0, 0⟩, ⟨∅, ∅⟩, []⟩

def G : Beacon 10 := ⟨0, none, 0, 0, 0, [], hdr10 0⟩
def X : Beacon 10 := ⟨1, some 0, 1, 7, 1, [], hdr10 7⟩
def Y : Beacon 10 := ⟨2, some 0, 1, 8, 2, [], hdr10 8⟩

def Φ : Frame 10 := ⟨{G, X, Y}, G, {G, X, Y}⟩

abbrev xP : Node := ⟨1, .pending⟩
abbrev xE : Node := ⟨1, .empty⟩
abbrev xF : Node := ⟨1, .full⟩
abbrev yP : Node := ⟨2, .pending⟩
abbrev yE : Node := ⟨2, .empty⟩

def hv (i : Fin 10) (x : Node) : HeadVote 10 := ⟨i, 5, x⟩

def honest : Finset (HeadVote 10) := {hv 0 xE, hv 1 xE, hv 2 xE, hv 3 yE, hv 4 yE}
def faulty : Finset (HeadVote 10) := {hv 7 xF, hv 8 xF, hv 9 xF}

/-- Camp `Y`'s frozen view of the batch: everything held, only the honest votes resolved. -/
def V : Declaration 10 Node := ⟨honest ∪ faulty, honest⟩

/-- The control: had the envelope been held, the faulty votes would resolve too. -/
def Vres : Declaration 10 Node := ⟨honest ∪ faulty, honest ∪ faulty⟩

theorem fin_Φ : Φ.tree.Finite := ((Set.finite_singleton _).insert _).insert _

theorem inj_Φ : Set.InjOn Goldilocks.Block.root Φ.tree := by
  rintro A (rfl | rfl | rfl) B (rfl | rfl | rfl) h <;> first | rfl | cases h

theorem parent_Φ {B C : Beacon 10} (hB : B ∈ Φ.tree) (hC : C ∈ Φ.tree)
    (h : C.parent = some B.root) : B = G := by
  rcases hB with rfl | rfl | rfl <;> rcases hC with rfl | rfl | rfl <;> first | rfl | cases h

theorem ext_xP_xE : Extends Φ xP xE :=
  Relation.ReflTransGen.single ⟨X, Or.inr (Or.inl rfl), rfl, Or.inl ⟨rfl, rfl, by decide⟩⟩

theorem ext_xP_xF : Extends Φ xP xF :=
  Relation.ReflTransGen.single ⟨X, Or.inr (Or.inl rfl), rfl, Or.inl ⟨rfl, rfl, by decide⟩⟩

theorem ext_yP_yE : Extends Φ yP yE :=
  Relation.ReflTransGen.single ⟨Y, Or.inr (Or.inr rfl), rfl, Or.inl ⟨rfl, rfl, by decide⟩⟩

theorem ext_gE_yP : Extends Φ ⟨0, .empty⟩ yP :=
  Relation.ReflTransGen.single ⟨G, Or.inl rfl, rfl,
    Or.inr ⟨rfl, Y, Or.inr (Or.inr rfl), rfl, rfl, by simp [G, Y], rfl⟩⟩

theorem ext_gP_gE : Extends Φ ⟨0, .pending⟩ ⟨0, .empty⟩ :=
  Relation.ReflTransGen.single ⟨G, Or.inl rfl, rfl, Or.inl ⟨rfl, rfl, by decide⟩⟩

/-- Descendants of a node off root 0 keep its root. -/
theorem desc_root {a b : Node} (h : Extends Φ a b) (ha : a.root ≠ 0) : b.root = a.root :=
  root_of_extended (R := {a.root}) (fun B hB C hC hBR hp => by
    rw [parent_Φ hB hC hp] at hBR; exact (ha hBR.symm).elim) h rfl

theorem not_ext (a b : Node) (ha : a.root ≠ 0) (hab : b.root ≠ a.root) : ¬Extends Φ a b :=
  fun h => hab (desc_root h ha)

/-- Ancestors of `(Y', PENDING)` are `(Y', PENDING)` or on root 0. -/
theorem anc_yP {a : Node} (h : Extends Φ a yP) : a = yP ∨ a.root = 0 := by
  refine of_extends_closed (Q := fun a : Node => a = yP ∨ a.root = 0) (fun a' b' he hb => ?_) h
    (Or.inl rfl)
  obtain ⟨B, hB, hBa, he | ⟨-, C, hC, hCb, hBC⟩⟩ := he
  · rcases hb with rfl | hb
    · exact absurd he.2.2 (by decide)
    · right; rw [← hBa, ← he.2.1, hb]
  · right; rw [← hBa, parent_Φ hB hC hBC.1]; rfl

theorem not_xE_yP : ¬Extends Φ xE yP := fun h => by
  rcases anc_yP h with h | h <;> simp [xE, yP] at h

open Classical in
theorem tree_mem (r : Nat) (hr : r = 0 ∨ r = 1 ∨ r = 2) : ∃ B ∈ Φ.tree, B.root = r := by
  rcases hr with rfl | rfl | rfl
  exacts [⟨G, Or.inl rfl, rfl⟩, ⟨X, Or.inr (Or.inl rfl), rfl⟩, ⟨Y, Or.inr (Or.inr rfl), rfl⟩]

/-- **Camp X's quorum.** Six held signatures extend `(X', PENDING)`: three resolved honest and
three unresolved faulty ones. `3 · 8 ≤ 4 · 6`, so `optimistic` locks it (its quorum test is
`3 * committeeSize ≤ 4 * (actual Φ (headView s ⊤) x).card`). -/
theorem actual_xP : (Confirmation.actual Φ V xP).card = 6 := by
  classical
  have hx := tree_mem 1 (by decide)
  have hy := tree_mem 2 (by decide)
  have hne : ¬Extends Φ xP yE := not_ext _ _ (by decide) (by decide)
  have h : Confirmation.actual Φ V xP = {0, 1, 2, 7, 8, 9} := by
    unfold Confirmation.actual
    simp only [V, honest, faulty, Finset.union_insert, Finset.insert_union,
      Finset.singleton_union, Finset.filter_insert, Finset.filter_singleton, hv,
      ext_xP_xE, ext_xP_xF, hne, hx, hy, true_and, false_and, ite_true, ite_false]
    decide
  rw [h]; rfl

theorem signer_inj : ∀ a ∈ honest ∪ faulty, ∀ b ∈ honest ∪ faulty, a.signer = b.signer → a = b := by
  decide

/-- Nobody equivocates: each signer holds at most one ballot. -/
theorem no_pair (i : Fin 10) [DecidablePred fun v : HeadVote 10 => v.signer = i] :
    ¬ 1 < ((honest ∪ faulty).filter fun v => v.signer = i).card := by
  refine not_lt.2 (Finset.card_le_one.2 fun a ha b hb => ?_)
  rw [Finset.mem_filter] at ha hb
  exact signer_inj a ha.1 b hb.1 (ha.2.trans hb.2.symm)

/-- **Camp Y's conflict count.** At its own lock target `(Y', PENDING)` only the three honest
`X'` votes conflict: the faulty votes are not in `support`, and nobody equivocates. -/
theorem conflict_yP : (conflict Φ V yP).card = 3 := by
  classical
  have c1 : ¬Extends Φ yP xE := not_ext _ _ (by decide) (by decide)
  have h : conflict Φ V yP = {0, 1, 2} := by
    unfold conflict Declaration.participants
    ext i
    simp only [V, no_pair, false_or]
    simp only [honest, faulty, Finset.mem_filter, Finset.mem_image, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton]
    simp only [or_and_right, exists_or, exists_eq_left, hv, c1, not_xE_yP, ext_yP_yE,
      not_false_eq_true, not_true_eq_false, and_true, false_and, and_false, or_false]
    revert i; decide
  rw [h]; rfl

/-- **The stale lock survives.** `unlock` keeps camp Y's lock on `(Y', PENDING)`. -/
theorem dest_yP : dest Φ V 8 yP = yP := by
  unfold dest
  rw [deepest_eq_top fin_Φ inj_Φ (x := yP)
    ⟨ext_gP_gE.trans ext_gE_yP, Relation.ReflTransGen.refl, by rw [conflict_yP]; decide⟩
    (fun y hy => hy.2.1)]
  rfl

/-- **Control.** With the envelope held (the faulty votes resolved) the six `X'` votes conflict
and `(Y', PENDING)` is no destination: the lock would be cut. -/
theorem conflict_yP_resolved : ¬ 2 * (conflict Φ Vres yP).card < 8 := by
  classical
  have c1 : ¬Extends Φ yP xE := not_ext _ _ (by decide) (by decide)
  have c2 : ¬Extends Φ yP xF := not_ext _ _ (by decide) (by decide)
  have c3 : ¬Extends Φ xF yP := fun h => by rcases anc_yP h with h | h <;> simp [xF, yP] at h
  have h : conflict Φ Vres yP = {0, 1, 2, 7, 8, 9} := by
    unfold conflict Declaration.participants
    ext i
    simp only [Vres, no_pair, false_or]
    simp only [honest, faulty, Finset.mem_filter, Finset.mem_image, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton]
    simp only [or_and_right, exists_or, exists_eq_left, hv, c1, c2, c3, not_xE_yP, ext_yP_yE,
      not_false_eq_true, not_true_eq_false, and_true, false_and, and_false, or_false]
    revert i; decide
  rw [h]; decide

/-- Camp X's optimistic quorum test passes on `(X', PENDING)`. -/
theorem quorum_xP : 3 * 8 ≤ 4 * (Confirmation.actual Φ V xP).card := by rw [actual_xP]

/-- The confirmed chains of the two camps: with tip `(X', PENDING)` the refined path holds `X'`
and not `Y'`, and symmetrically. With different inputs in `X'` and `Y'` the two ledgers are not
prefix-compatible. -/
theorem chain_X : refinedPath [X, Y, G] xP = [(G, .empty), (X, .pending)] := rfl
theorem chain_Y : refinedPath [X, Y, G] yP = [(G, .empty), (Y, .pending)] := rfl

end Camps

end Consensus.EpbsGoldilocks.Test.G4aRejection.CacWindow

end
