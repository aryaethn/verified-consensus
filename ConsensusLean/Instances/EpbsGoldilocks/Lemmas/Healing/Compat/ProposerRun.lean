module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Agree
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LocalPath
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RefinedCounted
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ProposerTally
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextComparable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ReadCuts
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayFrame

/-! # An honest proposal extends its proposer's walk head

The run-level end of the proposer-walk cover (`AC.walk_proposer_cover`): the proposal `C` of an
honest slot-start read binds its parent to the status of the proposer's walk head
(`proposed_walk_read`), and honest children bind their parent's status (`honestChildBinds`), so
every node at or below which the walk head lies in the proposer's erased frame is a run ancestor
of `⟨C, PENDING⟩`. -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

set_option backward.isDefEq.respectTransparency false in
/-- **An honest proposal extends every node below its proposer's walk head.** Let `C` be
proposed at event `i` (of positive slot) by a proposer honest at the cut before it, with `C` an
honest block, and let `x` have a root in the proposer's erased read frame with the walk head of
the proposal's read state at or below `x`. Then `x` is a run ancestor of `⟨C, PENDING⟩`. -/
theorem proposed_runExtends_of_walk (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {i : Nat} {C : Beacon (Fintype.card V)}
    (hC : Proposed ep r i C) (hpos : 0 < C.slot) (hCH : C ∈ HonestBlocks r)
    (hcut : HonestCut r (r.2.key C.proposer) i) {x : Node}
    (hx : ∃ B ∈ (eraseFrame (Goldilocks.Node.frame (proposalRead ep r i (r.2.key C.proposer)
      (4 * r.1.ΔAC * C.slot)).node)).tree, B.root = x.root)
    (hw : Extends (eraseFrame (Goldilocks.Node.frame (proposalRead ep r i (r.2.key C.proposer)
      (4 * r.1.ΔAC * C.slot)).node)) x
      (AC.walk (Family.params (proposalRead ep r i (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot)))
        (eraseState (proposalRead ep r i (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot)).node.ac)
        (eraseFrame (Goldilocks.Node.frame (proposalRead ep r i (r.2.key C.proposer)
          (4 * r.1.ΔAC * C.slot)).node)) (4 * r.1.ΔAC * C.slot) true).2.1) :
    RunExtends r x ⟨C.root, .pending⟩ := by
  classical
  set v := r.2.key C.proposer
  set t : Time := 4 * r.1.ΔAC * C.slot
  set L := proposalRead ep r i v t with hL
  set sp := Family.params L
  set Φ := eraseFrame (Goldilocks.Node.frame L.node)
  set w := AC.walk sp (eraseState L.node.ac) Φ t true
  obtain ⟨-, q, -, -, -, -, hpar, hpay, -⟩ := proposed_walk_read hC hpos
  change C.parent = some (AC.beacon sp Φ w.2.1).root at hpar
  change C.acPayload.parentPayload = (if w.2.1.status = .full then
    some (AC.beacon sp Φ w.2.1).acPayload.bid.digest else none) at hpay
  -- the store the proposal reads is the store of the cut before the event
  have hfg : L.node.fg = (Reads.atCut r v i).node.fg := by
    have h := proposalRead_fg_eq_atCut r v i (C.slot - 1)
    rw [show C.slot - 1 + 1 = C.slot by omega] at h
    exact h
  have hmono := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
  have hSeen : (Reads.atCut r v i).node.fg.tree ⊆ HonestBlocks r := fun B hB =>
    ⟨v, i, r.2.cutTime i, hcut.1, hmono 0 i (Nat.zero_le _) hcut.1,
      fun k hk => hmono (k + 1) i hk hcut.1, hcut.2, hB⟩
  have hsub : L.node.fg.tree ⊆ HonestBlocks r := by rw [hfg]; exact hSeen
  -- `x` up to the walk head is a run path
  have hxH : RunExtends r x w.2.1 :=
    runExtends_of_local hsub hCH (LocalExtends.of_erase hw)
  -- the walk head's beacon is an honest block, the parent of `C`
  obtain ⟨hDb, hDr⟩ := AC.beacon_spec (sp := sp) (root_of_extends hx hw)
  obtain ⟨X, ⟨hX, -⟩, hXe⟩ := hDb
  have hXH : X ∈ HonestBlocks r := hsub hX
  have hXr : X.root = w.2.1.root := by rw [← hDr, ← hXe]; rfl
  have hCX : C.parent = some X.root := by rw [hpar, ← hXe]; rfl
  have hbind := honestChildBinds_iff.mp (honestChildBinds hv hnc) X hXH C hCH hCX
  -- the last step, by the walk head's status
  have hstep : Extends ⟨HonestBlocks r, X, ∅⟩ w.2.1 ⟨C.root, .pending⟩ := by
    have hw1 : w.2.1 = ⟨X.root, w.2.1.status⟩ := by rw [hXr]
    rw [hw1]
    have edge : ∀ st, st ≠ .pending → ChildBinds X C st →
        Extends ⟨HonestBlocks r, X, ∅⟩ ⟨X.root, st⟩ ⟨C.root, .pending⟩ := fun st _ hb =>
      .single ⟨X, hXH, rfl, Or.inr ⟨rfl, C, hCH, rfl, hb⟩⟩
    have hdig : (AC.beacon sp Φ w.2.1).acPayload.bid.digest = X.acPayload.bid.digest := by
      rw [← hXe]; rfl
    cases hs : w.2.1.status with
    | full =>
      rw [hs] at hpay
      simp only [↓reduceIte] at hpay
      refine edge .full (by simp) (hbind.resolve_right fun hb => ?_)
      rw [hb.2.2] at hpay
      cases hpay
    | empty =>
      rw [hs] at hpay
      simp only [reduceCtorEq, ↓reduceIte] at hpay
      refine edge .empty (by simp) (hbind.resolve_left fun hb => ?_)
      rw [hb.2.2] at hpay
      cases hpay
    | pending =>
      rw [hs] at hpay
      simp only [reduceCtorEq, ↓reduceIte] at hpay
      have hb : ChildBinds X C .empty := hbind.resolve_left fun hb => by
        rw [hb.2.2] at hpay
        cases hpay
      exact (Relation.ReflTransGen.single ⟨X, hXH, rfl, Or.inl ⟨rfl, rfl, by simp⟩⟩).trans
        (edge .empty (by simp) hb)
  exact runExtends_trans hxH ⟨X, hXH, hstep⟩

/-- **The proposal's read pool keeps the pool of the cut before the event**: the read state is
the slot-start tick duty on the clocked state, and a tick duty keeps the HEAD pool. -/
theorem proposalRead_heads (v : V) (i : Nat) {t : Time} (ht : 0 ≤ t) :
    ∀ x ∈ (Reads.atCut r v i).node.ac.heads,
      x ∈ (proposalRead ep r i v t).node.ac.heads := by
  intro x hx
  exact Family.dutyStep_tick_heads r.2 ht v
    ⟨(Model.protoOf (epbsFamily ep) r.1).clock (r.2.stateBefore i v).st t
      (Model.mempool r.2.inbox v t), (r.2.stateBefore i v).seen⟩ x hx

open Family in
/-- **A previous-slot HEAD ballot reaches the read pool of a slot-start tick**: the form of
`proposalRead_head_held` for the tick of `y` at `ts(c)`, without the release of a proposal. -/
theorem proposalRead_head_held_of_tick (hv : (epbsSystem ep V).Valid r) {g z : Time}
    (hnet : NetService r g z) {i : Nat} {y : V} {c : Nat}
    (hti : evtTime r i = 4 * r.1.ΔAC * c)
    (hy : r.2.point.HonestAt y (evtTime r i))
    (hcall : IsCall r y i) (hz : evtTime r i ≤ z)
    {x : V} {j : Nat} {a : HeadVote (Fintype.card V)} (has : a.slot + 1 = c)
    (hrs : ∀ k ≤ i, RestartAt r y k → evtTime r k ≤ 4 * r.1.ΔAC * a.slot)
    (hx : r.2.point.HonestAt x (evtTime r j)) (hs : SendOrAdmitAt r x j (.head a))
    (hτ : max (evtTime r j) g < 4 * r.1.ΔAC * a.slot + 2 * r.1.ΔAC) :
    let H := (proposalRead ep r i y (4 * r.1.ΔAC * c)).node.ac.heads
    (∃ u < 4 * r.1.ΔAC * a.slot + 3 * r.1.ΔAC, (a, u) ∈ H) ∨
      ∃ a₁ a₂ : HeadVote (Fintype.card V), a₁ ≠ a₂ ∧ a₁ ≠ a ∧ a₂ ≠ a ∧
        a₁.signer = a.signer ∧ a₂.signer = a.signer ∧ a₁.slot = a.slot ∧ a₂.slot = a.slot ∧
        (∃ u < 4 * r.1.ΔAC * a.slot + 3 * r.1.ΔAC, (a₁, u) ∈ H) ∧
        ∃ u < 4 * r.1.ΔAC * a.slot + 3 * r.1.ΔAC, (a₂, u) ∈ H := by
  intro H
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hCs : (4 * r.1.ΔAC * c : Time) = 4 * r.1.ΔAC * a.slot + 4 * r.1.ΔAC := by
    rw [← has]; push_cast; ring
  have ht0 : (0 : Time) ≤ 4 * r.1.ΔAC * c := by positivity
  have hd := deadline_le (r := r) (y := y) (k := i)
    (τ := max (evtTime r j) g) (δ := r.1.ΔAC) hrs
  have hm : max (max (evtTime r j) g) (4 * r.1.ΔAC * a.slot) ≤
      4 * r.1.ΔAC * a.slot + 2 * r.1.ΔAC := max_le hτ.le (by linarith)
  have key := head_held_before_freeze_of_max hv hnet hx hs hτ hy hcall hz (by linarith)
    (by rw [hti, hCs]; linarith) hrs
  have hsub := proposalRead_heads (r := r) y i ht0
  rcases key with ⟨u, hu, ha⟩ | ⟨a₁, a₂, h1, h2, h3, h4, h5, h6, h7, ⟨u₁, hu₁, ha₁⟩, u₂, hu₂, ha₂⟩
  · exact Or.inl ⟨u, hu, hsub _ ha⟩
  · exact Or.inr ⟨a₁, a₂, h1, h2, h3, h4, h5, h6, h7, ⟨u₁, hu₁, hsub _ ha₁⟩, u₂, hu₂, hsub _ ha₂⟩


open Family in
/-- **A previous-slot HEAD ballot reaches the proposal's read pool.** Let an honest `x` send or
admit a HEAD ballot `a` of slot `C.slot - 1` at an event before `ts(a.slot) + 2Δ`, later than the
GST `g` or not (`max`). At the proposal `C` (event `i`, a call of its proposer, honest then and
within the service horizon, not restarted after `ts(a.slot)`), the proposal's read pool holds
`a`, or two other slot-`a.slot` ballots of its signer, stamped before `ts(a.slot) + 3Δ`
(`head_held_before_freeze_of_max`). This covers every honest ballot of the batch committee and
every ballot an honest node held, so in particular an optimistic quorum's supporters. -/
theorem proposalRead_head_held (hv : (epbsSystem ep V).Valid r) {g z : Time}
    (hnet : NetService r g z) {i : Nat} {C : Beacon (Fintype.card V)} (hC : Proposed ep r i C)
    (hy : r.2.point.HonestAt (r.2.key C.proposer) (evtTime r i))
    (hcall : IsCall r (r.2.key C.proposer) i) (hz : evtTime r i ≤ z)
    {x : V} {j : Nat} {a : HeadVote (Fintype.card V)} (has : a.slot + 1 = C.slot)
    (hrs : ∀ k ≤ i, RestartAt r (r.2.key C.proposer) k → evtTime r k ≤ 4 * r.1.ΔAC * a.slot)
    (hx : r.2.point.HonestAt x (evtTime r j)) (hs : SendOrAdmitAt r x j (.head a))
    (hτ : max (evtTime r j) g < 4 * r.1.ΔAC * a.slot + 2 * r.1.ΔAC) :
    let H := (proposalRead ep r i (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot)).node.ac.heads
    (∃ u < 4 * r.1.ΔAC * a.slot + 3 * r.1.ΔAC, (a, u) ∈ H) ∨
      ∃ a₁ a₂ : HeadVote (Fintype.card V), a₁ ≠ a₂ ∧ a₁ ≠ a ∧ a₂ ≠ a ∧
        a₁.signer = a.signer ∧ a₂.signer = a.signer ∧ a₁.slot = a.slot ∧ a₂.slot = a.slot ∧
        (∃ u < 4 * r.1.ΔAC * a.slot + 3 * r.1.ΔAC, (a₁, u) ∈ H) ∧
        ∃ u < 4 * r.1.ΔAC * a.slot + 3 * r.1.ΔAC, (a₂, u) ∈ H :=
  proposalRead_head_held_of_tick hv hnet (Proposed.evtTime_eq_slotStart hC) hy hcall hz has hrs
    hx hs hτ

end Consensus.EpbsGoldilocks

end
