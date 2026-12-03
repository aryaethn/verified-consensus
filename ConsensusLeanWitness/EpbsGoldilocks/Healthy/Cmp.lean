module
public import ConsensusLeanWitness.EpbsGoldilocks.Healthy.G5b
public import ConsensusLeanWitness.EpbsGoldilocks.Healthy.Control

@[expose] public section

/-! # Healthy kit: the CMP hypotheses are reached on HK

`HeadWalkBridge` compares the ePBS walk with the stock one under four hypotheses (M3 plan, item
5). On HK they hold at honest walks, and the two that read an older split do so with a
non-vacuous antecedent:

* `v1`'s HEAD walk at `8`, right after it proposes `C2` (slot 2): `StatusVotes`, `FullVotesHeld`
  and `NextSlotFullMajority`, whose antecedent holds for B1 (`C2` binds it FULL and the slot-1
  PTC is a strict YES majority);
* `v0`'s proposer walk at `12` (slot 3): `StatusVotes`, `FullVotesHeld` and
  `FullDescentSupported`, whose antecedent holds for B1 (a strict HEAD majority extends
  `(B1, FULL)`).

`FullVotesHeld` holds only vacuously on HK: every slot has a proposal, so every honest HEAD vote
targets PENDING. `Control.lean` shows it is not a run invariant. `NextSlotFullMajority` is shown
for every domain, and `FullDescentSupported` for every block of the frame with a FULL-binding child
in the frame, which contains the stock walk's FULL-descent parents. -/

namespace Consensus.EpbsGoldilocks.Healthy

open Goldilocks Model
open Consensus.EpbsGoldilocks.Test

variable {n : Nat}

/-! ## The hypotheses on a chain frame, computably -/

/-- `ChildBinds B C .full`, decidably. -/
def bindsFullC (B C : Beacon n) : Prop :=
  C.parent = some B.root ∧ B.slot < C.slot ∧ C.acPayload.parentPayload = some B.acPayload.bid.digest

instance (B C : Beacon n) : Decidable (bindsFullC B C) := by unfold bindsFullC; infer_instance

theorem bindsFull_iff {B C : Beacon n} : ChildBinds B C .full ↔ bindsFullC B C := Iff.rfl

/-- `StatusVotes` on a chain. -/
def statusVotesC (c : List (Beacon n)) (held : Finset (HeadVote n)) : Prop :=
  ∀ v ∈ held, ∃ B ∈ c, B.root = v.target.root ∧ B.slot ≤ v.slot ∧
    v.target.status = (if B.slot = v.slot then .pending else .full)

instance (c : List (Beacon n)) (held : Finset (HeadVote n)) : Decidable (statusVotesC c held) := by
  unfold statusVotesC; infer_instance

theorem statusVotes_of {c : List (Beacon n)} {F : Beacon n} {hr : List Nat}
    {held : Finset (HeadVote n)} (h : statusVotesC c held) :
    StatusVotes (chainFrame c F hr) (↑held : Set (HeadVote n)) := h

/-- `FullVotesHeld` on a chain: the envelope and the sample come before the vote. -/
def fullVotesHeldC (c : List (Beacon n)) (A : State n) : Prop :=
  ∀ x ∈ A.heads, x.1.target.status = .full → ∃ B ∈ c, B.root = x.1.target.root ∧
    ∃ e ∈ A.envelopes, e.2 ≤ x.2 ∧ e.1.Binds B id ∧
      ∃ o ∈ A.observations, o.1 = ⟨e.1.slot, e.1.root, e.1.payload⟩ ∧ o.2 ≤ x.2

instance (c : List (Beacon n)) (A : State n) : Decidable (fullVotesHeldC c A) := by
  unfold fullVotesHeldC; infer_instance

theorem fullVotesHeld_of {c : List (Beacon n)} {F : Beacon n} {hr : List Nat} {A : State n}
    (h : fullVotesHeldC c A) : FullVotesHeld (chainFrame c F hr) A := by
  intro v t hvt hs
  obtain ⟨B, hB, hr', e, he, hle, hb, o, ho, hoe, hot⟩ := h (v, t) hvt hs
  exact ⟨B, hB, hr', e.1, ⟨e.2, hle, he⟩, hb, o.2, hot, hoe ▸ ho⟩

/-- `NextSlotFullMajority` on a chain, for every domain. -/
def nextMajorityC (c : List (Beacon n)) (slot : Nat) (p : PtcDeclaration n) : Prop :=
  ∀ B ∈ c, slot = B.slot + 1 → (∃ C ∈ c, bindsFullC B C) →
    (participantsC p).card < 2 * scoreC p (· = ⟨B.root, B.acPayload.bid.digest, true⟩)

instance (c : List (Beacon n)) (slot : Nat) (p : PtcDeclaration n) :
    Decidable (nextMajorityC c slot p) := by
  unfold nextMajorityC; infer_instance

theorem nextMajority_of {c : List (Beacon n)} {F : Beacon n} {hr : List Nat} {slot : Nat}
    {p : PtcDeclaration n} (h : nextMajorityC c slot p) (D : Node → Prop) :
    NextSlotFullMajority (chainFrame c F hr) slot p D := by
  intro B hB hs ⟨C, hC, hbind, _⟩
  unfold directMajority
  rw [participants_eq, score_eq]
  exact h B hB hs ⟨C, hC, hbind⟩

/-- `FullDescentSupported` on a chain, with the HEAD-majority disjunct, for every block with a
FULL-binding child in the chain. -/
def descentC (c : List (Beacon n)) (slot : Nat) (V : Declaration n Node) : Prop :=
  ∀ B ∈ c, (∃ C ∈ c, bindsFullC B C) → B.slot + 2 ≤ slot →
    (participantsC V).card < 2 * scoreC V (Ext c ⟨B.root, .full⟩) true

instance (c : List (Beacon n)) (slot : Nat) (V : Declaration n Node) :
    Decidable (descentC c slot V) := by
  unfold descentC; infer_instance

theorem descent_of {c : List (Beacon n)} {F : Beacon n} {hr : List Nat} (hc : Chain c)
    {slot : Nat} {V : Declaration n Node} (h : descentC c slot V) :
    FullDescentSupported (chainFrame c F hr) slot V
      {B ∈ (chainFrame c F hr).tree | ∃ C ∈ (chainFrame c F hr).tree, ChildBinds B C .full} := by
  intro B ⟨hB, C, hC, hbind⟩ hs
  right
  rw [participants_eq, extends_eq hc, score_eq]
  exact h B hB ⟨C, hC, hbind⟩ hs

/-! ## The two walks on HK -/

/-- The world after `v1`'s tick at `8`. -/
noncomputable def W8' : Wd := (stepE W8 (.tick v1 8)).1

/-- The checks at `v1`'s HEAD walk at `8` (the third tally of its tick, on the chain frame it holds
after recording `C2`) and `v0`'s proposer walk at `12` (on the chain frame it holds before the
tick), with non-vacuous antecedents for B1. -/
def CmpFacts : Prop :=
  ((talW W8 (.tick v1 8) v1)[2]?.map fun q => decide (q.kind = .voter ∧
    statusVotesC (W8' v1).S.c q.heads.held ∧ (∃ p ∈ q.ptc, nextMajorityC (W8' v1).S.c 2 p))) =
      some true ∧
  fullVotesHeldC (W8' v1).S.c (W8 v1).S.ac ∧
  (∃ B ∈ (W8' v1).S.c, 2 = B.slot + 1 ∧ ∃ C ∈ (W8' v1).S.c, bindsFullC B C) ∧
  ((talW (worldH 11) (.tick v0 12) v0).head?.map fun q => decide (q.kind = .proposer ∧
    statusVotesC (worldH 11 v0).S.c q.heads.held ∧
    descentC (worldH 11 v0).S.c 3 q.heads)) = some true ∧
  fullVotesHeldC (worldH 11 v0).S.c (worldH 11 v0).S.ac ∧
  (∃ B ∈ (worldH 11 v0).S.c, B.slot + 2 ≤ 3 ∧ ∃ C ∈ (worldH 11 v0).S.c, bindsFullC B C)

noncomputable instance : Decidable CmpFacts := by unfold CmpFacts; infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
-- One kernel evaluation of HK up to `v0`'s tick at `12`.
theorem cmpFacts : CmpFacts := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
-- The HEAD walk tally's frame is `v1`'s chain frame after its tick: equal by evaluation.
theorem headFrame8 : (talW W8 (.tick v1 8) v1)[2]?.map (·.frame) =
    some (chainFrame (W8' v1).S.c (W8' v1).S.F (W8' v1).S.hr) := by
  kernel_rfl

theorem opt_true {α : Type} {o : Option α} {f : α → Bool} (h : o.map f = some true) :
    ∃ q, o = some q ∧ f q = true := by
  cases e : o with
  | none => rw [e] at h; cases h
  | some q => rw [e] at h; exact ⟨q, rfl, Option.some.inj h⟩

/-- **CMP hypotheses on HK.** At `v1`'s HEAD walk at `8` (a voter tally of its tick, event
`cutH 7 + 1`), `StatusVotes`, `FullVotesHeld` and `NextSlotFullMajority` hold, the last for every
domain and with its antecedent met by B1. At `v0`'s proposer walk at `12` (event `cutH 11`),
`StatusVotes`, `FullVotesHeld` and `FullDescentSupported` hold, the last with a strict HEAD majority
for `(B1, FULL)`. Both walks are honest, in the valid, admissible HK. `FullVotesHeld` holds
vacuously: HK has no FULL HEAD vote. -/
theorem cmp_hypotheses_reach : (epbsSystem epH VH).Valid RH ∧ Admissible epH RH availH ∧
    (∃ q ∈ Reads.talliesAt RH v1 (cutH 7 + 1), q.kind = .voter ∧
      StatusVotes q.frame (↑q.heads.held : Set _) ∧
      FullVotesHeld q.frame (Reads.atCut RH v1 (cutH 7 + 1)).node.ac ∧
      ∃ p, q.ptc = some p ∧ (∀ D, NextSlotFullMajority q.frame 2 p D) ∧
        ∃ B ∈ q.frame.tree, 2 = B.slot + 1 ∧ ∃ C ∈ q.frame.tree, ChildBinds B C .full) ∧
    (∃ q ∈ Reads.talliesAt RH v0 (cutH 11), q.kind = .proposer ∧
      StatusVotes q.frame (↑q.heads.held : Set _) ∧
      FullVotesHeld q.frame (Reads.atCut RH v0 (cutH 11)).node.ac ∧
      FullDescentSupported q.frame 3 q.heads
        {B ∈ q.frame.tree | ∃ C ∈ q.frame.tree, ChildBinds B C .full} ∧
      ∃ B ∈ q.frame.tree, B.slot + 2 ≤ 3 ∧ ∃ C ∈ q.frame.tree, ChildBinds B C .full) := by
  obtain ⟨h9, hfv9, ⟨B, hB, hs, C, hC, hbc⟩, h12, hfv12, ⟨B', hB', hs', C', hC', hbc'⟩⟩ := cmpFacts
  obtain ⟨q, hq, hq9⟩ := opt_true h9
  obtain ⟨q', hq', hq12⟩ := opt_true h12
  simp only [decide_eq_true_eq] at hq9 hq12
  obtain ⟨hk, hsv, p, hp, hnm⟩ := hq9
  obtain ⟨hk', hsv', hds⟩ := hq12
  have hf : q.frame = chainFrame (W8' v1).S.c (W8' v1).S.F (W8' v1).S.hr := by
    have := headFrame8; rw [hq] at this; exact Option.some.inj this
  have hf' : q'.frame = chainFrame (worldH 11 v0).S.c (worldH 11 v0).S.F (worldH 11 v0).S.hr := by
    have := propFrame12; rw [hq'] at this; exact Option.some.inj this
  have hok : (worldH 11 v0).S.Ok := (good_worldH hkOk (by decide) v0).ok
  have hR : Rooted (worldH 11 v0).S.c (worldH 11 v0).S.F := Sym.Ok.rooted hok
  have hw12 : simW w0 (esH.take (cutH 11)) = worldH 11 := simW_cutH (by decide)
  refine ⟨hk_valid', hk_admissible', ⟨q, ?_, hk, ?_, ?_, p, hp, ?_, ?_⟩,
    ⟨q', ?_, hk', ?_, ?_, ?_, ?_⟩⟩
  · rw [talliesAt_eq hkOk esH_C2, W8_eq]; exact List.mem_of_getElem? hq
  · rw [hf]; exact statusVotes_of hsv
  · have ha : (Reads.atCut RH v1 (cutH 7 + 1)).node.ac = (W8 v1).S.ac := by
      rw [atCut_eq hkOk, W8_eq, loc_ac]
    rw [ha, hf]; exact fullVotesHeld_of hfv9
  · intro D; rw [hf]; exact nextMajority_of hnm D
  · rw [hf]; exact ⟨B, hB, hs, C, hC, hbc⟩
  · rw [talliesAt_eq hkOk esH_C3, hw12]; exact List.mem_of_mem_head? hq'
  · rw [hf']; exact statusVotes_of hsv'
  · have ha : (Reads.atCut RH v0 (cutH 11)).node.ac = (worldH 11 v0).S.ac := by
      rw [atCut_eq hkOk, hw12, loc_ac]
    rw [ha, hf']; exact fullVotesHeld_of hfv12
  · rw [hf']; exact descent_of hR.chain hds
  · rw [hf']; exact ⟨B', hB', hs', C', hC', hbc'⟩

end Consensus.EpbsGoldilocks.Healthy

end
