module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.WindowWarmCarry
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.WalkHeadViable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CastWindow
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.DeadlineFrame

/-! # A lock line in a later cast's domain from an earlier viable witness

The first disjunct of the walk-head lock-line premise (`hLines` of
`walk_beacon_viable_or_gate_of_receipts`) for a lock whose target is below a viable witness of an
earlier honest cast: every node below the target in the later cast's frame is in its recorded
domain (`castDomain_line_of_binding_witness`, from `castDomain_status_of_binding_witness` node by
node). When the witness has the target's root and the target is EMPTY, the PENDING line is in the
domain and the witness is a viable head of the cast frame, so the EMPTY node is too
(`castDomain_line_of_empty_witness`, through `voter_domain_below_viable_empty`). -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **The line below a lock target in a later cast's domain, from an earlier viable witness.**
With the hypotheses of `castDomain_status_of_binding_witness` (an earlier honest cast `a` holding
a viable `W`, a later honest cast `b` with tally `q` and recorded domain `dq`), a node `L` rooted
in `q`'s frame and below `⟨W, PENDING⟩` there has its whole line in `dq`. -/
theorem castDomain_line_of_binding_witness {g z lo hi : Time} {M : Nat} {top : Prop}
    {J W : Beacon (Fintype.card V)} (hh : HealthyRun r g) (hn : NetService r g z)
    (hW : FrameWindow r lo hi M top J)
    {a b : HeadVote (Fintype.card V)} {i j p : Nat} (ha : EmittedAt r a i) (hb : EmittedAt r b j)
    (hab : a.slot < b.slot) (hg : g ≤ slotStart r a.slot) (hjz : evtTime r j ≤ z)
    (hil : lo ≤ evtTime r i) (hih : evtTime r i ≤ hi)
    (hjl : lo ≤ evtTime r j) (hjh : evtTime r j ≤ hi)
    (hp : p < (eventLog r (r.2.key a.signer) i).length)
    (hWi : W ∈ (fgBeforeCall r (r.2.key a.signer) i p).tree)
    (hV : (fgBeforeCall r (r.2.key a.signer) i p).IsViable W)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key b.signer) j)
    (hqb : q.emittedHead = some b) {aq : Node} {dq : Node → Prop}
    (hd : q.walkDomain = some (aq, dq)) {L : Node} (hL : ∃ P ∈ q.frame.tree, P.root = L.root)
    (hcover : Extends q.frame L ⟨W.root, .pending⟩) :
    ∀ x, Extends q.frame x L → dq x := by
  intro x hx
  have hv := hh.1.1
  obtain ⟨q', hq', hqb', hhon⟩ := emittedAt_iff.mp hb
  have hjt := (head_cast_sends hv hq' hqb').2.1
  have hj := emittedAt_lt_length hv hb
  have hhj : r.2.point.HonestAt (r.2.key b.signer) (r.2.cutTime (j + 1)) := by
    change r.2.point.HonestAt _ (evtTime r j); rw [hjt]; exact hhon
  have hxr : ∃ P ∈ q.frame.tree, P.root = x.root := by
    rcases hx.cases_head with rfl | ⟨w, ⟨C, hC, hCr, -⟩, -⟩
    · exact hL
    · exact ⟨C, hC, hCr⟩
  exact castDomain_status_of_binding_witness hh hn hW ha hb hab hg hjz hil hih hjl hjh hp hWi hV
    hq hqb hxr (runExtends_of_tally hv hj hhj hq (hx.trans hcover)) hd

private theorem eraseBlock_root {n : Nat} (B : Beacon n) : (eraseBlock B).root = B.root := by
  cases B; rfl

/-- **An EMPTY lock target at a viable witness's root in a later cast's domain.** With the
hypotheses of `castDomain_line_of_binding_witness` and a walk input state of the later cast, the
witness is a viable head of the cast frame (`viableWitness_stored_before_cast_freeze`,
`fgAtCast_of_frameWindow`), its PENDING line is in the domain, and so is the line below its EMPTY
node (`voter_domain_below_viable_empty`). -/
theorem castDomain_line_of_empty_witness {g z lo hi : Time} {M : Nat} {top : Prop}
    {J W : Beacon (Fintype.card V)} (hh : HealthyRun r g) (hn : NetService r g z)
    (hW : FrameWindow r lo hi M top J)
    {a b : HeadVote (Fintype.card V)} {i j p : Nat} (ha : EmittedAt r a i) (hb : EmittedAt r b j)
    (hab : a.slot < b.slot) (hg : g ≤ slotStart r a.slot) (hjz : evtTime r j ≤ z)
    (hil : lo ≤ evtTime r i) (hih : evtTime r i ≤ hi)
    (hjl : lo ≤ evtTime r j) (hjh : evtTime r j ≤ hi)
    (hp : p < (eventLog r (r.2.key a.signer) i).length)
    (hWi : W ∈ (fgBeforeCall r (r.2.key a.signer) i p).tree)
    (hV : (fgBeforeCall r (r.2.key a.signer) i p).IsViable W)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key b.signer) j)
    (hqb : q.emittedHead = some b) {aq : Node} {dq : Node → Prop}
    (hd : q.walkDomain = some (aq, dq)) {A : State (Fintype.card V)}
    (hA : WalkInput (Family.params (Reads.atCut r (r.2.key b.signer) j)) q false A) :
    ∀ x, Extends q.frame x ⟨W.root, .empty⟩ → dq x := by
  have hv := hh.1.1
  obtain ⟨hLine, -, k, hkj, hWk, -⟩ :=
    viableWitness_stored_before_cast_freeze hh hn hW ha hb hab hg hjz hil hih hjl hjh hp hWi hV
  obtain ⟨q', hq', hqb', hhon⟩ := emittedAt_iff.mp hb
  have hjt := (head_cast_sends hv hq' hqb').2.1
  have hvj : r.2.point.HonestAt (r.2.key b.signer) (evtTime r j) := hjt ▸ hhon
  obtain ⟨p', -, hframe, hat⟩ := fgAtCast_of_frameWindow hv hW hh.1 hLine
    (horizon_faults_below_intersection hh.2.2.2.1.1) hq hqb hvj hjl hjh
  have hWj : W ∈ (fgBeforeCall r (r.2.key b.signer) j p').tree :=
    (fgBeforeCall_tree_bounds _ j p').1 (held_atCut_mono _ hkj hWk)
  obtain ⟨hWv, -, hFW, -⟩ := hat hWj
  have hWV : eraseBlock W ∈ q.frame.viableHeads := by
    rw [hframe]; exact ⟨W, ⟨hWj, hFW, hWv⟩, rfl⟩
  have hWt : ∃ P ∈ q.frame.tree, P.root = (⟨W.root, .pending⟩ : Node).root := by
    rw [hframe]; exact ⟨eraseBlock W, ⟨W, ⟨hWj, hFW⟩, rfl⟩, eraseBlock_root W⟩
  have hPending := castDomain_line_of_binding_witness hh hn hW ha hb hab hg hjz hil hih hjl hjh
    hp hWi hV hq hqb hd hWt .refl
  have h := voter_domain_below_viable_empty hA (deadline_cast_frame_ok hv hq hqb) hd hWV
    (by rw [eraseBlock_root]; exact hPending)
  rw [eraseBlock_root] at h
  exact h

end Consensus.EpbsGoldilocks

end
