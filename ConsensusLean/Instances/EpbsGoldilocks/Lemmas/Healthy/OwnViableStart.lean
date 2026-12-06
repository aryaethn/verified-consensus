module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.RecordedDomainTransport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.PriorWalkWitnessRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.StartPrefix
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.WalkHeadWitness
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.WalkHeadViable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.AcceptTime
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # A recorded start below the caster's own timely viable block

Case (A) of the later-writer start: a block `W` that the caster `y` itself held before one of
its calls at an earlier event `i < j`, viable there, with the event strictly before the cast's
freeze, is a viable head of the cast frame stamped before the freeze, so a recorded start at or
below its PENDING node (or its EMPTY node) is in the recorded voter domain. No relay is needed:
`y`'s own store at the cut after `i` holds `W`. -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **The caster's own timely viable block is a viable head of the cast frame below which the
recorded voter domain holds.** -/
theorem dq_below_own_viable {g lo hi : Time} {M : Nat} {top : Prop}
    {J W : Beacon (Fintype.card V)} (hh : HealthyRun r g)
    (hW : FrameWindow r lo hi M top J)
    {y : V} {i j p : Nat} {q : Tally (Fintype.card V)} {a : HeadVote (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y j) (hqa : q.emittedHead = some a)
    (hy : r.2.point.HonestAt y q.time) (hjl : lo ≤ evtTime r j) (hjh : evtTime r j ≤ hi)
    (hs : 0 < a.slot) (hij : i < j) (hp : p < (eventLog r y i).length)
    (hil : lo ≤ evtTime r i)
    (hfz : evtTime r i < Goldilocks.AC.freeze (Family.params (Reads.atCut r y j)) a.slot)
    (hWt : W ∈ (fgBeforeCall r y i p).tree) (hWV : (fgBeforeCall r y i p).IsViable W)
    {A : State (Fintype.card V)} (hA : CastState r y j q a A) (hΦ : FrameOK q.frame)
    {aq : Node} {dq : Node → Prop} (hd : q.walkDomain = some (aq, dq)) :
    eraseBlock W ∈ q.frame.viableHeads ∧ ∀ x, Extends q.frame x ⟨W.root, .pending⟩ → dq x := by
  have hv := hh.1.1
  have hΔ := r.1.ΔAC_pos
  obtain ⟨hSend, hjt, -, -⟩ := head_cast_sends hv hq hqa
  have hijt := Family.evtTime_le_evtTime hv hij.le hSend.2.1
  have hyi : r.2.point.HonestAt y (evtTime r i) := fun hf =>
    (hjt ▸ hy) (r.2.point.faultyAt_mono hijt hf)
  have hWk : W ∈ (Reads.atCut r y (i + 1)).node.fg.tree := (fgBeforeCall_tree_bounds y i p).2 hWt
  have hvh := viable_witness_in_window_cast hh hW hp hyi hil (hijt.trans hjh) hWt hWV
    hq hqa hy hjl hjh (Or.inr (Family.fg_blocks_mono hv y (Nat.succ_le_of_lt hij) hWk))
  obtain ⟨hslot, hfreeze, -⟩ := cast_times hv hq hqa hs
  have hWs : W.slot < a.slot := by
    by_contra! hslots
    have hbound := slotStart_le_of_held hv (isCall_of_log_index hp).1 hWt
    have hprod := mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hslots)
      (show 0 ≤ 4 * r.1.ΔAC by linarith)
    rw [← hslot, hfreeze] at hfz
    have hprev : ((a.slot - 1 : Nat) : Int) = (a.slot : Int) - 1 := by omega
    rw [hprev, mul_sub, mul_one] at hfz
    linarith
  refine ⟨hvh, voter_domain_below_early_head hv hq hqa hs hA hΦ hd hvh hWs
    (Nat.succ_le_of_lt hij) hWk ?_⟩
  dsimp only
  rw [hslot]
  exact hfz

/-- **Case (A): a recorded start below the caster's own timely viable block.** The start
`aq` is at or below `W`'s PENDING node, or is `W`'s EMPTY node. -/
theorem walkStart_of_own_viable {g lo hi : Time} {M : Nat} {top : Prop}
    {J W : Beacon (Fintype.card V)} (hh : HealthyRun r g)
    (hW : FrameWindow r lo hi M top J)
    {y : V} {i j p : Nat} {q : Tally (Fintype.card V)} {a : HeadVote (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y j) (hqa : q.emittedHead = some a)
    (hy : r.2.point.HonestAt y q.time) (hjl : lo ≤ evtTime r j) (hjh : evtTime r j ≤ hi)
    (hs : 0 < a.slot) (hij : i < j) (hp : p < (eventLog r y i).length)
    (hil : lo ≤ evtTime r i)
    (hfz : evtTime r i < Goldilocks.AC.freeze (Family.params (Reads.atCut r y j)) a.slot)
    (hWt : W ∈ (fgBeforeCall r y i p).tree) (hWV : (fgBeforeCall r y i p).IsViable W)
    {A : State (Fintype.card V)} (hA : CastState r y j q a A) (hΦ : FrameOK q.frame)
    {aq : Node} {dq : Node → Prop} (hd : q.walkDomain = some (aq, dq))
    (haq : ∃ B ∈ q.frame.tree, B.root = aq.root)
    (hpath : Extends q.frame aq ⟨W.root, .pending⟩ ∨ aq = ⟨W.root, .empty⟩) :
    dq ⟨aq.root, .pending⟩ ∧ (aq.status = .pending ∨ dq aq) := by
  obtain ⟨hvh, hline⟩ := dq_below_own_viable hh hW hq hqa hy hjl hjh hs hij hp hil hfz hWt hWV
    hA hΦ hd
  obtain ⟨-, -, -, -, -, -, hInput, -⟩ := castState_iff.mp hA
  exact walkStart_of_selected_line (W := eraseBlock W) hInput hΦ hd haq hline
    (hpath.imp id fun h => ⟨hvh, h⟩)

open Classical in
open Goldilocks.AC (ACParams) in
/-- **The recorded anchor inherits unlock's conflict bound.** A non-floor recorded anchor is below
the target of an unexpired stored lock `L`; when `L` predates the batch, fewer than half the
committee's participants equivocate or hold a supported ballot incomparable with the anchor
(unlock's own bound at the moved target, which only shrinks going down). -/
theorem voter_anchor_conflicts {sp : ACParams} {q : Tally sp.n} {A : State sp.n}
    (hA : WalkInput sp q false A) {aq : Node} {dq : Node → Prop}
    (hq : q.walkDomain = some (aq, dq))
    (hΦ : FrameOK q.frame) (hBound : BoundTree q.frame.tree)
    (hne : aq ≠ ⟨q.frame.F.root, .pending⟩) :
    ∃ L ∈ A.locks, sp.slot q.time ≤ L.expiry ∧ Extends q.frame aq L.target ∧
      (L.slot < sp.slot q.time - 1 →
        2 * (q.heads.participants.filter fun i =>
          1 < (q.heads.held.filter fun (v : HeadVote sp.n) => v.signer = i).card ∨
            ∃ v ∈ q.heads.support, v.signer = i ∧
              ¬Extends q.frame aq v.target ∧ ¬Extends q.frame v.target aq).card <
          sp.committeeSize) := by
  have ha := walk_head_eq hA hq
  set U := AC.unlock sp A q.frame q.time q.heads (sp.slot q.time - 1) with hU
  have ha' : aq = AC.anchor sp U q.frame q.time := by rw [hU, ha.2.1, ← ha.1]
  rcases AC.anchor_cases (A := U) (sp := sp) (Φ := q.frame) (t := q.time) with hf | ⟨m, hm, hma⟩
  · exact (hne (ha'.trans hf)).elim
  have hRoot := hΦ.coherent.1
  have hr : ∃ B ∈ q.frame.tree, B.root = aq.root := (hma.trans ha'.symm) ▸ AC.live_root hm
  obtain ⟨l, hl, -, -, -, -, -, -, hml⟩ := AC.mem_live hm
  obtain ⟨k, hk, hlk, -, -, hkeep, hmove⟩ := AC.unlock_locks hl
  obtain ⟨L, hL, he, -, hkL, -, -, -, hkT⟩ := AC.mem_live hk
  have hal : Extends q.frame aq l.target := (hma.trans ha'.symm) ▸ hml
  have hanc := anchored_of_bound hΦ.rooted.2 hBound hr
  refine ⟨L, hL, he, ?_, fun hLs => ?_⟩
  · rcases lt_or_ge k.slot (sp.slot q.time - 1) with hb | hb
    · rcases hmove hb with hf | ⟨_, rfl, _, h, _⟩
      · exact (hne (extends_antisymm hΦ.finite hRoot (hf ▸ hal) hanc)).elim
      · exact hal.trans (h.trans hkT)
    · exact hal.trans (hkeep hb ▸ hkT)
  have hb : k.slot < sp.slot q.time - 1 := hkL ▸ hLs
  rcases hmove hb with hf | ⟨x, hx, -, -, hbound⟩
  · exact (hne (extends_antisymm hΦ.finite hRoot (hf ▸ hal) hanc)).elim
  rw [hx] at hal
  refine lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Finset.card_le_card ?_)) hbound
  intro i hi
  obtain ⟨hip, hi⟩ := Finset.mem_filter.mp hi
  refine Finset.mem_filter.mpr ⟨hip, hi.imp id fun ⟨v, hv, hvs, h1, h2⟩ => ⟨v, hv, hvs, ?_, ?_⟩⟩
  · exact fun hxv => h1 (hal.trans hxv)
  · intro hvx
    rcases extends_total hRoot hvx hal with h | h
    · exact h2 h
    · exact h1 h

open Classical in
open Goldilocks.AC (ACParams) in
/-- **Case (B): an anchor from an older lock under a half-committee of supported ballots.** Let
the signers of the held ballots satisfying `P` (each supported) cover half the committee. Unless
the anchor comes from a lock of the batch slot or later, unlock's bound
(`voter_anchor_conflicts`) leaves such a signer that neither equivocates nor holds a supported
ballot incomparable with the anchor; its `P`-ballot is at or above the anchor (`above` settles
the start) or strictly below it (excluded by `below`). -/
theorem walkStart_of_supported_half {sp : ACParams} {q : Tally sp.n} {A : State sp.n}
    (hA : WalkInput sp q false A) {aq : Node} {dq : Node → Prop}
    (hq : q.walkDomain = some (aq, dq))
    (hΦ : FrameOK q.frame) (hBound : BoundTree q.frame.tree)
    (hne : aq ≠ ⟨q.frame.F.root, .pending⟩) (P : HeadVote sp.n → Prop)
    (hPsup : ∀ v ∈ q.heads.held, P v → v ∈ q.heads.support)
    (hPart : sp.committeeSize ≤ 2 * ((q.heads.held.filter P).image Ballot.signer).card)
    (above : ∀ v ∈ q.heads.held, P v → Extends q.frame aq v.target →
      dq ⟨aq.root, .pending⟩ ∧ (aq.status = .pending ∨ dq aq))
    (below : ∀ v ∈ q.heads.held, P v → Extends q.frame v.target aq → v.target ≠ aq → False) :
    (dq ⟨aq.root, .pending⟩ ∧ (aq.status = .pending ∨ dq aq)) ∨
      ∃ L ∈ A.locks, sp.slot q.time ≤ L.expiry ∧ Extends q.frame aq L.target ∧
        sp.slot q.time - 1 ≤ L.slot := by
  obtain ⟨L, hL, he, haL, hbound⟩ := voter_anchor_conflicts hA hq hΦ hBound hne
  rcases Nat.lt_or_ge L.slot (sp.slot q.time - 1) with hLs | hLs
  swap
  · exact Or.inr ⟨L, hL, he, haL, hLs⟩
  have hb := hbound hLs
  left
  by_contra hno
  have hsub : (q.heads.held.filter P).image Ballot.signer ⊆
      q.heads.participants.filter fun i =>
        1 < (q.heads.held.filter fun (v : HeadVote sp.n) => v.signer = i).card ∨
          ∃ v ∈ q.heads.support, v.signer = i ∧
            ¬Extends q.frame aq v.target ∧ ¬Extends q.frame v.target aq := by
    intro k hk
    obtain ⟨v, hv, hvk⟩ := Finset.mem_image.mp hk
    obtain ⟨hvh, hvP⟩ := Finset.mem_filter.mp hv
    have hkp : k ∈ q.heads.participants := by
      unfold Declaration.participants
      exact Finset.mem_image.mpr ⟨v, hvh, hvk⟩
    refine Finset.mem_filter.mpr ⟨hkp, Or.inr ⟨v, hPsup v hvh hvP, hvk, fun h => ?_, fun h => ?_⟩⟩
    · exact hno (above v hvh hvP h)
    · by_cases hva : v.target = aq
      · exact hno (above v hvh hvP (hva ▸ .refl))
      · exact below v hvh hvP h hva
  have := Finset.card_le_card hsub
  omega

open Classical in
open Goldilocks.AC (ACParams) in
/-- **The first recipient of a later regular writer** (`a.slot = s + 1`, the writer's batch two
slots back): with `hPart`, the honest supported slot-`s` held ballots covering half the
committee, the recorded start holds unless the anchor's lock is of slot `s` or later (`newer`),
given that an honest supported slot-`s` ballot at or above the anchor settles the start
(`above`, the counted-supporter route) and none is strictly below it (`below`, case (b)). -/
theorem deadline_walk_start_of_later_regular_first {sp : ACParams} {q : Tally sp.n}
    {A : State sp.n} (hA : WalkInput sp q false A) {aq : Node} {dq : Node → Prop}
    (hq : q.walkDomain = some (aq, dq))
    (hΦ : FrameOK q.frame) (hBound : BoundTree q.frame.tree)
    (hne : aq ≠ ⟨q.frame.F.root, .pending⟩) {s : Nat} (hslot : sp.slot q.time = s + 1)
    (honest : Fin sp.n → Prop)
    (hPart : sp.committeeSize ≤ 2 * ((q.heads.held.filter fun v =>
      v ∈ q.heads.support ∧ honest v.signer ∧ v.slot = s).image Ballot.signer).card)
    (above : ∀ v ∈ q.heads.held, v ∈ q.heads.support → honest v.signer → v.slot = s →
      Extends q.frame aq v.target → dq ⟨aq.root, .pending⟩ ∧ (aq.status = .pending ∨ dq aq))
    (below : ∀ v ∈ q.heads.held, v ∈ q.heads.support → honest v.signer → v.slot = s →
      Extends q.frame v.target aq → v.target ≠ aq → False)
    (newer : ∀ L ∈ A.locks, sp.slot q.time ≤ L.expiry → Extends q.frame aq L.target →
      s ≤ L.slot → dq ⟨aq.root, .pending⟩ ∧ (aq.status = .pending ∨ dq aq)) :
    dq ⟨aq.root, .pending⟩ ∧ (aq.status = .pending ∨ dq aq) := by
  rcases walkStart_of_supported_half hA hq hΦ hBound hne
      (fun v => v ∈ q.heads.support ∧ honest v.signer ∧ v.slot = s) (fun _ _ h => h.1)
      (by convert hPart)
      (fun v hv h => above v hv h.1 h.2.1 h.2.2) (fun v hv h => below v hv h.1 h.2.1 h.2.2) with
    h | ⟨L, hL, he, haL, hLs⟩
  · exact h
  · rw [hslot, Nat.add_sub_cancel] at hLs
    exact newer L hL he haL hLs

end Consensus.EpbsGoldilocks

end
