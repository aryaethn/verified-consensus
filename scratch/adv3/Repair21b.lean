import ConsensusLean.Instances.Goldilocks.Spec.FG.Client
import ConsensusLean.Instances.Goldilocks.Spec.FG.Store.View
import ConsensusLean.Instances.EpbsGoldilocks.Spec.ForkChoice

/-! # §21b repaired within faulty < n/3 (adv3)

Copy of `scratch/adv2/OlderWaiver.lean` with the repaired counts of
`docs/notes/epbs-adversarial-checks.md` §21b-r: slot-`k` votes `f = e = 5` (2 honest + 3 faulty
FULL, 5 honest EMPTY), 10 participants. Adds the fresh slot-`k` split that produces them
(`fresh_split_X`, `fresh_split_Y`) and the `regular (k-1)` lock arithmetic. -/

/-! Original header: §21: the older FULL waiver reads B's parent, so a withheld W splits p and q at B

Store-level witness for OH's slot-k-lock trace (`docs/notes/epbs-adversarial-checks.md` §21).

**FG layer (decided on the stock state transition).** 10 validators, `q = 7`, genesis root 0.
The line is `G (h 1) → P (root 1, slot 1, h 2) → B (root 2, slot 2, h 3)`. `W` (root 3) is the
block carrying 7 height-3 targets naming `B`, from honest validators whose slot-`(k−1)` regular
fast lock on `B` (written by `regular (k−1)` at `ts k + 2Δ`) made `B` their FG source. In the
repaired trace `W` is the honest proposal `Q` itself (binding `B` EMPTY), which includes every
valid pool attestation; a faulty `W` works too. `W` justifies `B` and enters height 4.

* proposer at its read: holds `G, P, B` (not its own `Q`): `hmax = 3`, `J = P`, `hj = 2`.
* caster after receiving `Q`: `hmax = 4`, `J = B`, `hj = 3`.
* `P` is viable at `p` (`h P + 1 = hmax` and `P` extends `J = P`) and not at `q` (`h P + 2 = hmax`).
* `B` is viable at both (`h B = hmax` at `p`; `h B + 1 = hmax` and `B` extends `J = B` at `q`).

**Fork-choice layer.** On the two frames (same beacons below `W`, viable heads `{P, B}` at `p` and
`{B, W}` at `q`), with the same declaration, `f = e = 3` and 10 participants, and FULL and EMPTY
both in the domain, `olderStatus` is FULL at `q` (the parent `P` is not a viable head, the waiver
applies, `e ≤ f`) and EMPTY at `p` (the parent is viable and `10 < 2·3` fails). Scores are
hypotheses: they are equal in both stores, and the split comes from viability alone. -/

namespace Consensus.EpbsGoldilocks.Scratch.Repair21b

open Goldilocks Goldilocks.FG

/-! ## FG layer -/

abbrev gp : FGParams := ⟨10, by decide, 6, 0⟩

theorem q_eq : gp.q = 7 := rfl

def a1 (i : Fin 10) : Att 10 := ⟨i, 1, 0, false, none⟩
def a2 (i : Fin 10) : Att 10 := ⟨i, 2, 1, false, some (1, 0)⟩
def a3 (i : Fin 10) : Att 10 := ⟨i, 3, 2, false, some (2, 1)⟩

/-- Seven signers (any seven; with all seven honest lockers no faulty row is needed). -/
def seven : List (Fin 10) := [0, 1, 2, 3, 7, 8, 9]

def summary (σ : ChainState 10) : Nat × Nat × Nat × Nat :=
  (σ.h, σ.Th, σ.J, σ.hj)

def σP : Option (ChainState 10) :=
  gp.stateTransition (ChainState.init gp) ⟨1, 1, (0 : Fin 10), seven.map a1⟩
def σB : Option (ChainState 10) :=
  σP.bind fun σ => gp.stateTransition σ ⟨2, 2, (7 : Fin 10), seven.map a2⟩
def σW : Option (ChainState 10) :=
  σB.bind fun σ => gp.stateTransition σ ⟨3, 3, (8 : Fin 10), seven.map a3⟩

theorem P_state : σP.map summary = some (2, 1, 0, 1) := by decide
theorem B_state : σB.map summary = some (3, 2, 1, 2) := by decide
/-- `W` justifies `B` (entry root 2) at height 3 and enters height 4. -/
theorem W_state : σW.map summary = some (4, 3, 2, 3) := by decide

/-- Four honest target rows naming `B` alone do not justify it. -/
theorem honest_short :
    (σB.bind fun σ => gp.stateTransition σ
      ⟨3, 3, (8 : Fin 10), ([0, 1, 2, 3] : List (Fin 10)).map a3⟩).map summary =
      some (3, 2, 1, 2) := by decide

variable {Pr : Params} {ACP : Type} (st : Store Pr ACP) (X : NodeBlock Pr ACP)

/-- Proposer store (`hmax = 3`, `J = P`): `P` at height 2 is viable. -/
theorem p_P_viable (hmax : st.hmax = 3) (h : (st.σ X.root).h = 2) (hJ : st.Anc st.J X) :
    st.IsViable X := Or.inr ⟨by omega, Or.inr hJ⟩

/-- Proposer store: `B` at height 3 is viable. -/
theorem p_B_viable (hmax : st.hmax = 3) (h : (st.σ X.root).h = 3) : st.IsViable X :=
  Or.inl (by omega)

/-- Caster store (`hmax = 4`): `P` at height 2 is not viable. -/
theorem q_P_not_viable (hmax : st.hmax = 4) (h : (st.σ X.root).h = 2) : ¬st.IsViable X := by
  rintro (h1 | ⟨h2, -⟩) <;> omega

/-- Caster store (`hmax = 4`, `J = B`): `B` at height 3 is viable. -/
theorem q_B_viable (hmax : st.hmax = 4) (h : (st.σ X.root).h = 3) (hJ : st.Anc st.J X) :
    st.IsViable X := Or.inr ⟨by omega, Or.inr hJ⟩

/-! ## Fork-choice layer -/

variable (sp : Goldilocks.AC.ACParams)

def key (i : Nat) : Fin sp.n := ⟨i % sp.n, Nat.mod_lt _ sp.toParams.hn⟩
def hdr (s : Nat) (k : Fin sp.n) : Header sp.n := ⟨none, ⟨s, k, 0, 0⟩, ⟨∅, ∅⟩, []⟩

def bG : Beacon sp.n := ⟨0, none, 0, key sp 0, 0, [], hdr sp 0 (key sp 0)⟩
def bP : Beacon sp.n := ⟨1, some 0, 1, key sp 0, 0, [], hdr sp 1 (key sp 0)⟩
def bB : Beacon sp.n := ⟨2, some 1, 2, key sp 7, 0, [], hdr sp 2 (key sp 7)⟩
def bW : Beacon sp.n := ⟨3, some 2, 3, key sp 8, 0, [], hdr sp 3 (key sp 8)⟩

/-- Proposer frame: no `W`; viable heads `P` and `B` (`p_P_viable`, `p_B_viable`). -/
def Φp : Frame sp.n := ⟨{bG sp, bP sp, bB sp}, bG sp, {bP sp, bB sp}⟩
/-- Caster frame: with `W`; viable heads `B` and `W` (`q_P_not_viable`, `q_B_viable`). -/
def Φq : Frame sp.n := ⟨{bG sp, bP sp, bB sp, bW sp}, bG sp, {bB sp, bW sp}⟩

theorem parentViable_p : ForkChoice.parentViable (Φp sp) (bB sp) :=
  ⟨bP sp, Or.inl rfl, rfl⟩

theorem not_parentViable_q : ¬ ForkChoice.parentViable (Φq sp) (bB sp) := by
  rintro ⟨X, hX, hpar⟩
  rcases hX with rfl | rfl <;> simp [bB, bW, bP] at hpar

theorem B_viable_both : bB sp ∈ (Φp sp).viableHeads ∧ bB sp ∈ (Φq sp).viableHeads :=
  ⟨Or.inr rfl, Or.inl rfl⟩

/-- **The split.** Same declaration, `f = e = 3`, 10 participants, both statuses in the domain:
the caster takes FULL, the proposer EMPTY. -/
theorem older_split (V : Declaration sp.n Node) (viable : Node → Prop)
    (hF : viable ⟨(bB sp).root, .full⟩) (hE : viable ⟨(bB sp).root, .empty⟩)
    (hn : V.participants.card = 10)
    (fq : V.score (Extends (Φq sp) ⟨(bB sp).root, .full⟩) true = 3)
    (eq : V.score (Extends (Φq sp) ⟨(bB sp).root, .empty⟩) true = 3)
    (fp : V.score (Extends (Φp sp) ⟨(bB sp).root, .full⟩) true = 3) :
    ForkChoice.olderStatus (Φq sp) V (bB sp) viable = .full ∧
      ForkChoice.olderStatus (Φp sp) V (bB sp) viable = .empty := by
  have hq := not_parentViable_q sp
  have hp := parentViable_p sp
  constructor
  · unfold ForkChoice.olderStatus
    exact if_pos ⟨⟨hF, Or.inl hq⟩, Or.inr (by rw [fq, eq])⟩
  · unfold ForkChoice.olderStatus
    rw [if_neg, if_pos hE]
    rintro ⟨⟨-, h | h⟩, -⟩
    · exact h hp
    · rw [hn, fp] at h; omega



/-- Repaired split: `f = e = 5`, 10 participants. Caster FULL, proposer EMPTY. -/
theorem older_split_55 (V : Declaration sp.n Node) (viable : Node → Prop)
    (hF : viable ⟨(bB sp).root, .full⟩) (hE : viable ⟨(bB sp).root, .empty⟩)
    (hn : V.participants.card = 10)
    (fq : V.score (Extends (Φq sp) ⟨(bB sp).root, .full⟩) true = 5)
    (eq : V.score (Extends (Φq sp) ⟨(bB sp).root, .empty⟩) true = 5)
    (fp : V.score (Extends (Φp sp) ⟨(bB sp).root, .full⟩) true = 5) :
    ForkChoice.olderStatus (Φq sp) V (bB sp) viable = .full ∧
      ForkChoice.olderStatus (Φp sp) V (bB sp) viable = .empty := by
  have hq := not_parentViable_q sp
  have hp := parentViable_p sp
  constructor
  · unfold ForkChoice.olderStatus
    exact if_pos ⟨⟨hF, Or.inl hq⟩, Or.inr (by rw [fq, eq])⟩
  · unfold ForkChoice.olderStatus
    rw [if_neg, if_pos hE]
    rintro ⟨⟨-, h | h⟩, -⟩
    · exact h hp
    · rw [hn, fp] at h; omega

/-- Slot `k = B.slot + 1`, group X (block, envelope and sample before `freeze k`, so FULL is in
the domain; PTC direct majority; slot-`(k-1)` votes are PENDING origin votes, `e = f = 0`). -/
theorem fresh_split_X {n : Nat} (Φ : Frame n) (a : Node) (B : Beacon n)
    (heads votes : Declaration n Node)
    (ptc : PtcCount n) (viable : Node → Prop) (signed : Envelope n → Prop) (dg : Nat → Nat)
    (hF : viable ⟨B.root, .full⟩) (hE : viable ⟨B.root, .empty⟩) (hH : FullHeld signed dg B)
    (f0 : votes.score (Extends Φ ⟨B.root, .full⟩) true = 0)
    (e0 : votes.score (Extends Φ ⟨B.root, .empty⟩) true = 0) (hd : directMajority B ptc) :
    chooseStatus Φ a (B.slot + 1) B heads ptc viable signed dg votes = .full := by
  unfold chooseStatus
  rw [if_neg (by omega), if_pos rfl]
  simp only [f0, e0]
  rw [if_pos ⟨hF, hH⟩, if_pos (Or.inr (Or.inr ⟨by rw [e0, f0], hd⟩))]

/-- Group Y (sample after `freeze k`: `freshFullReady` fails, FULL is not in the domain). -/
theorem fresh_split_Y {n : Nat} (Φ : Frame n) (a : Node) (B : Beacon n)
    (heads votes : Declaration n Node)
    (ptc : PtcCount n) (viable : Node → Prop) (signed : Envelope n → Prop) (dg : Nat → Nat)
    (hF : ¬ viable ⟨B.root, .full⟩) (hE : viable ⟨B.root, .empty⟩) :
    chooseStatus Φ a (B.slot + 1) B heads ptc viable signed dg votes = .empty := by
  unfold chooseStatus
  rw [if_neg (by omega), if_pos rfl]
  simp only
  rw [if_neg (fun h => hF h.1), if_pos hE]

/-- `regular (k-1)` at `ts k + 2Δ`: 10 held signers (all single), 6 early single `B` ballots
(3 honest + 3 faulty): `getConfirmation`'s strict majority and the half-committee lock test
(`AC.lean:259`, committee 10) both pass. The old count (f3 equivocating, 5 early) fails. -/
theorem regular_counts : 10 < 2 * 6 ∧ 10 ≤ 2 * 6 ∧ ¬ (10 < 2 * 5) := by decide

end Consensus.EpbsGoldilocks.Scratch.Repair21b
