module
public import ConsensusLeanTest.EpbsGoldilocks.G4bRejection.Kit
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks

@[expose] public section

/-! # A pre-GST camp split inside the post-GST window, with no high source against it

The (C)-AC item-4 window question: at honest casts of slot `≤ slot(max g 0) + k`, can a live
lock with a pre-GST label stay untrimmed and incomparable with a high source? This file pins the
camp split at the counting level of the Spec's `AC.unlock`, `AC.regular` and
`Confirmation.actual`, and why it produces no high source lock below
`W = slot(max g 0) + k + 2`.

Ten seats, committee size 10, three of them faulty (`2·3 < 10`, and `3·3 < 10` of all
validators). Honest seats `0..3` are camp X and `4..6` are camp Y. Blocks `X` and `Y` are siblings
on genesis.

* Before GST, slot `q`: honest `0..4` and the faulty seats vote `X`, a ¾ quorum
  (`pre_fast_x`); camp X writes a fast lock `L_X`. Slot `q' > q`: honest `2..6` and the faulty
  seats vote `Y`, again a ¾ quorum (`pre_fast_y`); camp Y writes `L_Y`, which conflicts with `X`.
* After GST, at batch slot `s − 1`: camp X votes `X`, camp Y votes `Y`, and the faulty seats
  abstain. At a camp-Y cast of slot `s`, `unlock` keeps `L_Y`: only the four `X` voters conflict
  with `Y` (`conflict_yP`), and `2·4 < 10` (`camp_y_lock_kept`). The split persists.
* **No high source lock forms against `L_Y`.** Four of seven participants extend `X`, a strict
  majority (`x_regular_majority`), so every honest reader's regular read confirms `X`. It writes
  `saved` and `record`, not a lock:
  - no regular-fast (f) lock: `AC.regular` writes one only when `c ≤ 2·score`, and `2·4 < 10`
    (`no_regular_fast_x`). An f lock's supporters would be at least `c/2` conflicts at camp Y's
    next unlock, which trims `L_Y` (`fastLock_trims`);
  - no slow (z) lock that is high: a z lock at label `q` needs saved confirmations extending its
    target at every `j ∈ (q − k, q)`. A high target is a post-reset block, so those saved reads are
    after the reset, which forces `q ≥ slot(max g 0) + k + 1` (adversarial checks §18d);
  - no optimistic fast lock, even with every faulty seat on `X` (`no_fast_x`).
  FG can still justify an `X`-line checkpoint (`fg_x_supermajority`), but no lock source names it
  below `W`.
* From `W` on, `L_Y` has expired (`expired_not_live`; it was written at a pre-GST label with
  expiry at most label `+ k`), and camp Y has formed no new lock: no ¾ quorum (`no_fast_y`) and no
  strict majority (`y_no_regular_majority`). -/

namespace Consensus.EpbsGoldilocks.Test.G4aRejection.SlowWindow

open G4bRejection

def hdr10 (k : Fin 10) : Header 10 := ⟨none, ⟨1, k, 0, 0⟩, ⟨∅, ∅⟩, []⟩
def G : Beacon 10 := ⟨0, none, 0, 0, 0, [], hdr10 0⟩
def X : Beacon 10 := ⟨1, some 0, 1, 7, 1, [], hdr10 7⟩
def Y : Beacon 10 := ⟨2, some 0, 1, 8, 2, [], hdr10 8⟩
def Φ : Frame 10 := ⟨{G, X, Y}, G, {G, X, Y}⟩
abbrev xP : Node := ⟨1, .pending⟩
abbrev yP : Node := ⟨2, .pending⟩
def hv (s : Nat) (i : Fin 10) (x : Node) : HeadVote 10 := ⟨i, s, x⟩

/-- The post-GST batch at slot `5`: camp X votes `X`, camp Y votes `Y`, the faulty seats abstain. -/
def post : Finset (HeadVote 10) :=
  {hv 5 0 xP, hv 5 1 xP, hv 5 2 xP, hv 5 3 xP, hv 5 4 yP, hv 5 5 yP, hv 5 6 yP}
def V : Declaration 10 Node := ⟨post, post⟩

/-- The same batch with every faulty seat voting `X`. -/
def postAll : Finset (HeadVote 10) := post ∪ {hv 5 7 xP, hv 5 8 xP, hv 5 9 xP}
def VAll : Declaration 10 Node := ⟨postAll, postAll⟩

/-- The pre-GST batches: slot `1` with honest `0..4` and the faulty seats on `X`, slot `2` with
honest `2..6` and the faulty seats on `Y`. -/
def preX : Finset (HeadVote 10) :=
  {hv 1 0 xP, hv 1 1 xP, hv 1 2 xP, hv 1 3 xP, hv 1 4 xP, hv 1 7 xP, hv 1 8 xP, hv 1 9 xP}
def preY : Finset (HeadVote 10) :=
  {hv 2 2 yP, hv 2 3 yP, hv 2 4 yP, hv 2 5 yP, hv 2 6 yP, hv 2 7 yP, hv 2 8 yP, hv 2 9 yP}

/-- The voter's conflict set at a destination `d`, as in `AC.unlock`. -/
noncomputable def conflict (Φ : Frame 10) (V : Declaration 10 Node) (d : Node) :
    Finset (Fin 10) := by
  classical
  exact V.participants.filter fun i =>
    1 < (V.held.filter fun v => v.signer = i).card ∨ ∃ v ∈ V.support, v.signer = i ∧
      ¬Extends Φ d v.target ∧ ¬Extends Φ v.target d

private theorem tree_closed (R : Set Nat) (h0 : 0 ∉ R) :
    ∀ B ∈ Φ.tree, ∀ C ∈ Φ.tree, B.root ∈ R → C.parent = some B.root → C.root ∈ R := by
  intro B hB C hC hBR hp
  rcases hB with rfl | rfl | rfl <;> rcases hC with rfl | rfl | rfl <;>
    first | exact absurd hBR h0 | contradiction

private theorem not_ext_x_y : ¬Extends Φ xP yP := fun h =>
  (by decide : (2 : Nat) ≠ 1) (root_of_extended (R := {1}) (Φ := Φ) (tree_closed {1} (by simp))
    h rfl)

private theorem not_ext_y_x : ¬Extends Φ yP xP := fun h =>
  (by decide : (1 : Nat) ≠ 2) (root_of_extended (R := {2}) (Φ := Φ) (tree_closed {2} (by simp))
    h rfl)

private theorem rootX : ∃ B ∈ Φ.tree, B.root = 1 := ⟨X, Or.inr (Or.inl rfl), rfl⟩
private theorem rootY : ∃ B ∈ Φ.tree, B.root = 2 := ⟨Y, Or.inr (Or.inr rfl), rfl⟩

private theorem post_target {v : HeadVote 10} (hv : v ∈ post) : v.target = xP ∨ v.target = yP := by
  simp only [post, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hv]

/-- At `Y`, a vote of the batch conflicts exactly when it names `X`. -/
private theorem conflicts_y {v : HeadVote 10} (h : v ∈ post) :
    (¬Extends Φ yP v.target ∧ ¬Extends Φ v.target yP) ↔ v.target = xP := by
  rcases post_target h with h' | h' <;> rw [h']
  · exact ⟨fun _ => rfl, fun _ => ⟨not_ext_y_x, not_ext_x_y⟩⟩
  · exact ⟨fun h => absurd .refl h.1, fun h => absurd h (by decide)⟩

/-- Only camp X conflicts with camp Y's lock on `Y`. -/
theorem conflict_yP : conflict Φ V yP = {0, 1, 2, 3} := by
  classical
  have : conflict Φ V yP = V.participants.filter fun i =>
      1 < (V.held.filter fun v => v.signer = i).card ∨
        ∃ v ∈ V.support, v.signer = i ∧ v.target = xP := by
    unfold conflict
    refine Finset.filter_congr fun i _ => or_congr Iff.rfl ?_
    exact ⟨fun ⟨v, hv, hs, hc⟩ => ⟨v, hv, hs, (conflicts_y hv).mp hc⟩,
      fun ⟨v, hv, hs, hc⟩ => ⟨v, hv, hs, (conflicts_y hv).mpr hc⟩⟩
  rw [this]
  decide

/-- On the two sibling targets, extending `X` is naming `X`. -/
private theorem ext_x_iff {t : Node} (ht : t = xP ∨ t = yP) : Extends Φ xP t ↔ t = xP := by
  rcases ht with rfl | rfl
  · exact ⟨fun _ => rfl, fun _ => .refl⟩
  · exact ⟨fun h => absurd h not_ext_x_y, fun h => absurd h (by decide)⟩

/-- On the two sibling targets, extending `Y` is naming `Y`. -/
private theorem ext_y_iff {t : Node} (ht : t = xP ∨ t = yP) : Extends Φ yP t ↔ t = yP := by
  rcases ht with rfl | rfl
  · exact ⟨fun h => absurd h not_ext_y_x, fun h => absurd h (by decide)⟩
  · exact ⟨fun _ => rfl, fun _ => .refl⟩

private theorem two_targets {S : Finset (HeadVote 10)}
    (hS : S ⊆ post ∪ {hv 5 7 xP, hv 5 8 xP, hv 5 9 xP} ∪ preX ∪ preY) {v : HeadVote 10}
    (h : v ∈ S) : v.target = xP ∨ v.target = yP :=
  (by decide : ∀ v ∈ post ∪ {hv 5 7 xP, hv 5 8 xP, hv 5 9 xP} ∪ preX ∪ preY,
    v.target = xP ∨ v.target = yP) v (hS h)

/-- The score of a node naming one sibling, on a batch of sibling votes. -/
private theorem score_eq {S : Finset (HeadVote 10)}
    (hS : S ⊆ post ∪ {hv 5 7 xP, hv 5 8 xP, hv 5 9 xP} ∪ preX ∪ preY) (x : Node)
    (hx : x = xP ∨ x = yP) :
    (⟨S, S⟩ : Declaration 10 Node).score (Extends Φ x) =
      ((⟨S, S⟩ : Declaration 10 Node).participants.filter fun i =>
        let own := S.filter fun v => v.signer = i
        if 1 < own.card then false = true else ∃ v ∈ own, v ∈ S ∧ v.target = x).card := by
  unfold Declaration.score
  congr 1
  ext i
  simp only [Finset.mem_filter]
  refine and_congr_right fun _ => ?_
  split
  · exact Iff.rfl
  · refine exists_congr fun v => and_congr_right fun hv => and_congr_right fun hvS => ?_
    have ht := two_targets hS hvS
    rcases hx with rfl | rfl
    · exact ext_x_iff ht
    · exact ext_y_iff ht

/-- The actual signers of a node naming one sibling, on a batch of sibling votes. -/
private theorem actual_eq {S : Finset (HeadVote 10)}
    (hS : S ⊆ post ∪ {hv 5 7 xP, hv 5 8 xP, hv 5 9 xP} ∪ preX ∪ preY) (x : Node)
    (hx : x = xP ∨ x = yP) :
    Confirmation.actual Φ ⟨S, S⟩ x = (S.filter fun v => v.target = x).image Ballot.signer := by
  unfold Confirmation.actual
  congr 1
  ext v
  simp only [Finset.mem_filter]
  refine and_congr_right fun hv => ?_
  have ht := two_targets hS hv
  have hr : ∃ B ∈ Φ.tree, B.root = v.target.root := by
    rcases ht with h | h <;> rw [h]
    · exact rootX
    · exact rootY
  rcases hx with rfl | rfl
  · exact ⟨fun h => (ext_x_iff ht).mp h.1, fun h => ⟨(ext_x_iff ht).mpr h, hr⟩⟩
  · exact ⟨fun h => (ext_y_iff ht).mp h.1, fun h => ⟨(ext_y_iff ht).mpr h, hr⟩⟩

private theorem sub_post : post ⊆ post ∪ {hv 5 7 xP, hv 5 8 xP, hv 5 9 xP} ∪ preX ∪ preY :=
  fun _ h => Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h))
private theorem sub_postAll :
    postAll ⊆ post ∪ {hv 5 7 xP, hv 5 8 xP, hv 5 9 xP} ∪ preX ∪ preY :=
  fun _ h => Finset.mem_union_left _ (Finset.mem_union_left _ h)
private theorem sub_preX : preX ⊆ post ∪ {hv 5 7 xP, hv 5 8 xP, hv 5 9 xP} ∪ preX ∪ preY :=
  fun _ h => Finset.mem_union_left _ (Finset.mem_union_right _ h)
private theorem sub_preY : preY ⊆ post ∪ {hv 5 7 xP, hv 5 8 xP, hv 5 9 xP} ∪ preX ∪ preY :=
  fun _ h => Finset.mem_union_right _ h

/-! ### Before GST: both camps' fast locks -/

/-- Slot `q`: eight of ten actual signers on `X`, a ¾ quorum (`3·10 ≤ 4·8`). -/
theorem pre_fast_x : 3 * 10 ≤ 4 * (Confirmation.actual Φ ⟨preX, preX⟩ xP).card := by
  rw [actual_eq sub_preX xP (Or.inl rfl)]; decide

/-- Slot `q'`: eight of ten actual signers on `Y`, a ¾ quorum. -/
theorem pre_fast_y : 3 * 10 ≤ 4 * (Confirmation.actual Φ ⟨preY, preY⟩ yP).card := by
  rw [actual_eq sub_preY yP (Or.inr rfl)]; decide

/-! ### After GST: camp Y's surviving lock, and no lock source on `X` -/

/-- Four of seven participants extend `X`: a strict regular majority. -/
theorem x_regular_majority : V.participants.card < 2 * V.score (Extends Φ xP) := by
  rw [show V = ⟨post, post⟩ from rfl, score_eq sub_post xP (Or.inl rfl)]; decide

/-- The regular read writes no regular-fast lock on `X`: `c ≤ 2·score` fails (`2·4 < 10`). -/
theorem no_regular_fast_x : ¬ 10 ≤ 2 * V.score (Extends Φ xP) := by
  rw [show V = ⟨post, post⟩ from rfl, score_eq sub_post xP (Or.inl rfl)]; decide

/-- Camp X and the faulty validators make 7 of 10 FG attestations, at least two thirds. -/
theorem fg_x_supermajority : 2 * 10 ≤ 3 * (4 + 3) := by decide

/-- The fault budget: fewer than half of the committee and a third of the validators. -/
theorem faults_within_budget : 2 * 3 < 10 ∧ 3 * 3 < 10 := by decide

/-- **Camp Y's lock survives the unlock.** Only four seats conflict with `Y`: `2·4 < 10`. -/
theorem camp_y_lock_kept : 2 * (conflict Φ V yP).card < 10 := by
  rw [conflict_yP]; decide

/-- No fast lock forms after GST, even with every faulty seat on `X`: `3·10 > 4·7`. -/
theorem no_fast_x : ¬ 3 * 10 ≤ 4 * (Confirmation.actual Φ VAll xP).card := by
  rw [show VAll = ⟨postAll, postAll⟩ from rfl, actual_eq sub_postAll xP (Or.inl rfl)]; decide

/-! ### Route (C): from `W` on, camp Y anchors at or above `X` -/

/-- Camp Y forms no fast lock after GST, even with every faulty seat on `Y`: at most six actual
signers. -/
theorem no_fast_y : ¬ 3 * 10 ≤ 4 * (Confirmation.actual Φ V yP).card := by
  rw [show V = ⟨post, post⟩ from rfl, actual_eq sub_post yP (Or.inr rfl)]; decide

/-- Camp Y forms no regular lock after GST: three of seven participants extend `Y`. -/
theorem y_no_regular_majority : ¬ V.participants.card < 2 * V.score (Extends Φ yP) := by
  rw [show V = ⟨post, post⟩ from rfl, score_eq sub_post yP (Or.inr rfl)]; decide

/-- **A lock past its expiry is not live.** Every live lock keeps its stored expiry, at least the
cast's slot (`mem_live`). A pre-GST lock, written at a label `≤ slot(max g 0) + 1` with expiry
at most label `+ k` (`AC.fastExpiry`), is therefore not live at a cast of slot
`≥ W = slot(max g 0) + k + 2`. -/
theorem expired_not_live (sp : Goldilocks.AC.ACParams) (A : State sp.n) (Φ' : Frame sp.n)
    (t : Time) {l : Lock} (hexp : l.expiry < sp.slot t) : l ∉ AC.live sp A Φ' t := fun hl => by
  obtain ⟨l₀, -, he, -, -, -, hee, -⟩ := AC.mem_live hl
  omega

end Consensus.EpbsGoldilocks.Test.G4aRejection.SlowWindow

end
