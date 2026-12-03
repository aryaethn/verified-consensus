module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Sleepy
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Lemmas.Model.Laws

/-! # The ePBS Sleepy invariant at engine cuts

Confirmation witnesses keep the tally's slot and refined node. The same engine event can
make more than one AC call, and a regular result can be vetoed without ceasing to be an event. -/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]
  {r : (epbsSystem ep V).Run}

/-- Like `ConfirmedEvent`, but retaining the slot of the HEAD batch read by the selection. -/
def SlottedConfirmation (r : (epbsSystem ep V).Run) (y : V) (i p s : Nat) (x : Node) : Prop :=
  ∃ e, (eventLog r y i)[p]? = some e ∧ ∃ ℓ, e.cut = .ac ℓ ∧
    ((∃ q ∈ e.acPost.tallies.take (e.acPost.tallies.length - e.acPre.tallies.length),
      q.kind = .regular ∧ q.slot = s ∧
        Confirmation.getConfirmation q.frame q.slot q.heads = some x) ∨
    let sp := Family.params (Reads.atCut r y i)
    let t := evtTime r i
    let Φ := eraseFrame ℓ.frame
    s = sp.slot t ∧ ∃ U, OptimisticInput e ℓ t U ∧ Confirmation.optimisticSelect sp Φ t
      (AC.joined sp U t) (AC.veto sp U Φ t) (U.headView Φ (sp.slot t) ⊤) = some x)

theorem confirmedEvent_iff_exists_slot {y : V} {i p : Nat} {x : Node} :
    ConfirmedEvent r y i p x ↔ ∃ s, SlottedConfirmation r y i p s x := by
  constructor
  · rintro ⟨e, he, ℓ, hℓ, h | h⟩
    · obtain ⟨q, hq, hk, hs⟩ := h
      exact ⟨q.slot, e, he, ℓ, hℓ, Or.inl ⟨q, hq, hk, rfl, hs⟩⟩
    · exact ⟨_, e, he, ℓ, hℓ, Or.inr ⟨rfl, h⟩⟩
  · rintro ⟨_, e, he, ℓ, hℓ, h | h⟩
    · obtain ⟨q, hq, hk, _, hs⟩ := h
      exact ⟨e, he, ℓ, hℓ, Or.inl ⟨q, hq, hk, hs⟩⟩
    · exact ⟨e, he, ℓ, hℓ, Or.inr h.2⟩

theorem SlottedConfirmation.event_lt_length {y : V} {i p s : Nat} {x : Node}
    (h : SlottedConfirmation r y i p s x) : i < r.2.events.length := by
  obtain ⟨_, he, _, _, _⟩ := h
  by_contra! hi
  simp [eventLog, List.getElem?_eq_none hi] at he

/-- Both kinds of event select an actual refined candidate in their own call frame.
The regular case supplies strict resolved support; the optimistic case supplies actual votes. -/
theorem SlottedConfirmation.support {y : V} {i p s : Nat} {x : Node}
    (h : SlottedConfirmation r y i p s x) :
    ∃ (Φ : Frame (Fintype.card V)) (D : Declaration (Fintype.card V) Node),
      Confirmation.Candidate Φ s x ∧
      (D.participants.card < 2 * D.score (Extends Φ x) ∨
        3 * (Family.params (Reads.atCut r y i)).committeeSize ≤
          4 * (Confirmation.actual Φ D x).card) := by
  classical
  obtain ⟨_, _, ℓ, _, h | h⟩ := h
  · obtain ⟨q, _, _, rfl, hs⟩ := h
    have hc := (Confirmation.deepest_spec hs).1
    exact ⟨q.frame, q.heads, hc.1, Or.inl hc.2⟩
  · obtain ⟨rfl, U, _, hs⟩ := h
    simp only [Confirmation.optimisticSelect] at hs
    split at hs
    · have hc := (Confirmation.deepest_spec hs).1
      exact ⟨_, _, hc.1, Or.inr hc.2.2⟩
    · contradiction

/-- A bound on the labels of the honest confirmation events before the cut. The bound is
exclusive, so label zero supplies the empty seed of slot induction. -/
def EventsBelow (r : (epbsSystem ep V).Run) (i s : Nat) (x : Node) : Prop :=
  ∃ y j p k, j < i ∧ k < s ∧ r.2.point.HonestAt y (evtTime r j) ∧
    SlottedConfirmation r y j p k x

theorem eventWithin_iff_exists_eventsBelow {i : Nat} {x : Node} :
    EventWithin r i x ↔ ∃ s, EventsBelow r i s x := by
  constructor
  · rintro ⟨y, j, p, hj, hy, hx⟩
    obtain ⟨k, hk⟩ := confirmedEvent_iff_exists_slot.mp hx
    exact ⟨k + 1, y, j, p, k, hj, Nat.lt_succ_self k, hy, hk⟩
  · rintro ⟨_, y, j, p, k, hj, _, hy, hx⟩
    exact ⟨y, j, p, hj, hy, confirmedEvent_iff_exists_slot.mpr ⟨k, hx⟩⟩

theorem EventsBelow.mono {i j s t : Nat} {x : Node} (h : EventsBelow r i s x)
    (hij : i ≤ j) (hst : s ≤ t) : EventsBelow r j t x := by
  obtain ⟨y, k, p, l, hk, hl, hy, hx⟩ := h
  exact ⟨y, k, p, l, hk.trans_le hij, hl.trans_le hst, hy, hx⟩

theorem eventsBelow_zero {i : Nat} {x : Node} : ¬ EventsBelow r i 0 x := by
  rintro ⟨_, _, _, k, _, hk, _, _⟩
  exact Nat.not_lt_zero k hk

theorem compatible_of_eventsBelow {i : Nat}
    (h : ∀ s x y, EventsBelow r i s x → EventsBelow r i s y → CompatibleNodes r x y)
    {x y : Node} (hx : EventWithin r i x) (hy : EventWithin r i y) : CompatibleNodes r x y := by
  obtain ⟨s, hs⟩ := eventWithin_iff_exists_eventsBelow.mp hx
  obtain ⟨t, ht⟩ := eventWithin_iff_exists_eventsBelow.mp hy
  exact h (max s t) x y (hs.mono le_rfl (le_max_left _ _)) (ht.mono le_rfl (le_max_right _ _))

theorem RunExtends.trans {a b c : Node} (hab : RunExtends r a b) (hbc : RunExtends r b c) :
    RunExtends r a c := by
  obtain ⟨B, hB, hab⟩ := hab
  obtain ⟨_, _, hbc⟩ := hbc
  -- Refined edges depend on the honest tree, not the frame's final or viable heads.
  exact ⟨B, hB, hab.trans hbc⟩

theorem RunExtends.total (hRoot : Set.InjOn Goldilocks.Block.root (HonestBlocks r))
    {a b c : Node} (ha : RunExtends r a c) (hb : RunExtends r b c) : CompatibleNodes r a b := by
  obtain ⟨B, hB, ha⟩ := ha
  obtain ⟨_, _, hb⟩ := hb
  exact (extends_total (Φ := ⟨HonestBlocks r, B, ∅⟩) hRoot ha hb).imp
    (fun h => ⟨B, hB, h⟩) (fun h => ⟨B, hB, h⟩)

/-- A read covers a prefix if FG has already finalized past it, or if both local
inputs to the confirmed read cover it above the frame root. -/
def ReadCoversAt (r : (epbsSystem ep V).Run) (y : V) (i : Nat) (x : Node) : Prop :=
  let L := Reads.atCut r y i
  let Φ := Goldilocks.Node.frame L.node
  RunExtends r x ⟨Φ.F.root, .pending⟩ ∨
    (Extends Φ ⟨Φ.F.root, .pending⟩ x ∧ Extends Φ x L.node.ac.latestConfirmed ∧
      Extends Φ x (headReadAtCut r y i))

/-- This is the local half of directional extension: a covered prefix lies below the
actual refined read. Establishing cover at the later ready cut is a separate obligation. -/
theorem read_extends_of_cover (hv : (epbsSystem ep V).Valid r) {y : V} {i : Nat} {x : Node}
    (hy : HonestCut r y i) (hx : ReadCoversAt r y i x) :
    RunExtends r x (confirmedReadAtCut r y i) := by
  let L := Reads.atCut r y i
  let Φ := Goldilocks.Node.frame L.node
  let f : Node := ⟨Φ.F.root, .pending⟩
  let good := fun z => Extends Φ f z ∧ Extends Φ z L.node.ac.latestConfirmed ∧
    Extends Φ z (headReadAtCut r y i)
  have hr := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y i)).1
  have ht := Goldilocks.Store.accepted_tree _ _ _ _ hr
  have hTree : Φ.tree.Finite := ht.1.subset fun _ hb => hb.1
  have hRoot : Set.InjOn Goldilocks.Block.root Φ.tree :=
    fun _ hB _ hC hEq => ht.2.1.1 hB.1 hC.1 hEq
  have hF : Φ.F ∈ Φ.tree := ⟨(Goldilocks.Store.cache_invariants _ _ _ _ hr).1, .refl⟩
  have laws := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  have hmono : ∀ k < i, evtTime r k ≤ r.2.cutTime i :=
    fun k hk => laws.cutTime_mono (k + 1) i hk hy.1
  have h0 : 0 ≤ r.2.cutTime i := by
    have h := laws.cutTime_mono 0 i (Nat.zero_le _) hy.1
    rwa [laws.cutTime_zero] at h
  have hsub : Φ.tree ⊆ HonestBlocks r :=
    fun B hB => ⟨y, i, r.2.cutTime i, hy.1, h0, hmono, hy.2, hB.1⟩
  have liftPath {a b : Node} (h : Extends Φ a b) : RunExtends r a b := by
    refine ⟨Φ.F, hsub hF, Relation.ReflTransGen.mono ?_ a b h⟩
    rintro u v ⟨B, hB, hBu, he | ⟨hp, C, hC, hCv, hb⟩⟩
    · exact ⟨B, hsub hB, hBu, Or.inl he⟩
    · exact ⟨B, hsub hB, hBu, Or.inr ⟨hp, C, hsub hC, hCv, hb⟩⟩
  change RunExtends r x ((Confirmation.deepest Φ good).getD f)
  rcases hx with hx | hx
  · apply hx.trans
    apply liftPath
    cases h : Confirmation.deepest Φ good with
    | none => exact .refl
    | some m => exact (Confirmation.deepest_spec h).1.1
  · have hx : good x := hx
    obtain ⟨m, hm⟩ := Confirmation.deepest_exists hTree hx
      (fun _ hz => root_of_extends ⟨Φ.F, hF, rfl⟩ hz.1)
    rw [hm]
    apply liftPath
    exact Confirmation.extends_deepest hTree hRoot hm hx
      (extends_total hRoot hx.2.1 (Confirmation.deepest_spec hm).1.2.1)

/-- The two consequences of the Sleepy invariant used by the row reductions. -/
structure SleepyInvariant (r : (epbsSystem ep V).Run) : Prop where
  eventSafety : ∀ i x y, i ≤ r.2.events.length →
    EventWithin r i x → EventWithin r i y → CompatibleNodes r x y
  extension : ∀ y i j, i ≤ j → ReadyCut r y i → ReadyCut r y j →
    RunExtends r (confirmedReadAtCut r y i) (confirmedReadAtCut r y j)

end Consensus.EpbsGoldilocks

end
