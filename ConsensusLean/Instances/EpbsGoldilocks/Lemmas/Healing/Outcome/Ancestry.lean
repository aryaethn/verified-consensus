module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.Store.Handlers
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Tree
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Entries
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Frame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextComparable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Walk
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.StoreFacts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ProposerTally
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # Raw ancestry for healed proposals

The outcome is measured in raw beacons. A refined status step contributes no
raw edge; a binding child contributes exactly one, independent of its binding. -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks (Anc)

variable {n : Nat}

/-- Project a refined walk to raw ancestry, using raw representatives from the same frame. -/
theorem anc_of_erased_extends {Φ : Frame n} (hroot : Set.InjOn Goldilocks.Block.root Φ.tree)
    {B C : Beacon n} {a b : Node} (hB : B ∈ Φ.tree) (hC : C ∈ Φ.tree)
    (ha : B.root = a.root) (hb : C.root = b.root)
    (h : Extends (eraseFrame Φ) a b) : Φ.Anc B C := by
  revert C
  induction h with
  | refl =>
    intro C hC hc
    cases hroot hB hC (ha.trans hc.symm)
    exact .refl
  | @tail x y _ hed ih =>
    intro C hC hc
    obtain ⟨D', ⟨D, hD, rfl⟩, hd, he | he⟩ := hed
    · have hDC := hroot hD hC (he.2.1.symm.trans hc.symm)
      subst C
      exact ih hD hd
    · obtain ⟨_, E', ⟨E, hE, rfl⟩, he, hbind⟩ := he
      have hEC := hroot hE hC (he.trans hc.symm)
      subst C
      exact (ih hD hd).tail ⟨hD, hE, hbind.1⟩

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
  {r : (epbsSystem ep V).Run}

/-- The node chosen by a successful report is below an actual stored fast lock
in that report's own frame. Keep the chosen status and the age of the lock:
neither a raw root comparison nor a new lock at the reporting event suffices. -/
theorem report_entry_source {y : V} {i p : Nat} {Φ : Frame (Fintype.card V)}
    {E : Beacon (Fintype.card V)} (hreport : ReportEntry r y i p Φ E) :
    let sp := Family.params (Reads.atCut r y i)
    let Ψ := eraseFrame Φ
    let t := evtTime r i
    ∃ e, (eventLog r y i)[p]? = some e ∧ ∃ ℓ, e.cut = .ac ℓ ∧ ℓ.call = .toFG ∧
      ℓ.frame = Φ ∧ ∃ x l, E = AC.beacon sp Ψ x ∧ AC.domain sp (eraseState e.acPre) Ψ Ψ.tree x ∧
      l ∈ e.acPre.locks ∧ l.fast = true ∧ sp.slot t ≤ l.slot + 2 ∧
      sp.slot t ≤ l.expiry ∧ (∃ B ∈ Ψ.tree, B.root = l.target.root) ∧ Extends Ψ x l.target := by
  classical
  intro sp Ψ t
  obtain ⟨e, he, ℓ, hcut, hcall, rfl, hsrc⟩ := hreport
  refine ⟨e, he, ℓ, hcut, hcall, rfl, ?_⟩
  simp only [epbsAC] at hsrc
  split at hsrc
  · obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hsrc
    obtain ⟨hdom, l, hl, hf, hage, hxl⟩ := (Confirmation.deepest_spec hx).1
    obtain ⟨L, hL, hexp, hroot, hs, hfast, _, _, hlL⟩ := AC.mem_live hl
    exact ⟨x, L, rfl, hdom, hL, hfast ▸ hf, hs ▸ hage, hexp, hroot, hxl.trans hlL⟩
  · contradiction

/-- A successful report is a raw prefix of its own stored fast lock, in the report frame.
The lock can be ahead of the returned beacon because `live` clips the target. -/
theorem report_entry_ancestor_of_lock {y : V} {i p : Nat} {Φ : Frame (Fintype.card V)}
    {E : Beacon (Fintype.card V)} (hreport : ReportEntry r y i p Φ E)
    (hroot : Set.InjOn Goldilocks.Block.root Φ.tree) :
    ∃ e, (eventLog r y i)[p]? = some e ∧ ∃ l ∈ e.acPre.locks, l.fast = true ∧
      ∃ R ∈ Φ.tree, eraseBlock R = E ∧ ∃ T ∈ Φ.tree, T.root = l.target.root ∧ Φ.Anc R T := by
  obtain ⟨e, he, -, -, -, -, x, l, rfl, hdom, hl, hf, -, -, ⟨D, hD, hDr⟩, hxl⟩ :=
    report_entry_source hreport
  obtain ⟨X, hX, hXr, _⟩ := hdom
  obtain ⟨hE, hEr⟩ := AC.beacon_spec (sp := Family.params (Reads.atCut r y i))
    (Φ := eraseFrame Φ) ⟨X, hX.1, hXr⟩
  obtain ⟨R, hR, hRE⟩ := hE
  obtain ⟨T, hT, hTD⟩ := hD
  have hRr : R.root = x.root := (congrArg Goldilocks.Block.root hRE).trans hEr
  have hTr : T.root = l.target.root := (congrArg Goldilocks.Block.root hTD).trans hDr
  exact ⟨e, he, l, hl, hf, R, hR, hRE, T, hT, hTr,
    anc_of_erased_extends hroot hR hT hRr hTr hxl⟩

/-- A released proposal has the slot clock at the event's post-cut. -/
theorem proposed_evtTime {i : Nat} {B : Beacon (Fintype.card V)}
    (h : Proposed ep r i B) : evtTime r i = slotStart r B.slot := by
  simp only [evtTime, Model.Run.cutTime, h.1]
  rfl

/-- Proposal duties never release an item at slot zero. -/
theorem proposed_slot_pos {i : Nat} {B : Beacon (Fintype.card V)}
    (h : Proposed ep r i B) : 0 < B.slot := by
  obtain ⟨htick, o, ho, item, hm, ha, _⟩ := h
  exact (released_proposer_item_tick ⟨i, Or.inl htick, ho⟩ hm ha).1

/-- Own acceptance at the proposal event witnesses membership in the honest
tree; honesty at the slot's first-delay cutoff suffices for the earlier cut. -/
theorem honestBlocks_of_proposal_held (hv : (epbsSystem ep V).Valid r)
    {i : Nat} {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B)
    (hheld : B ∈ (Reads.atCut r (r.2.key B.proposer) (i + 1)).node.fg.tree) :
    B ∈ HonestBlocks r := by
  have hi := (List.getElem?_eq_some_iff.mp hB.1.1).1
  have ht := proposed_evtTime hB.1
  have hnonneg : 0 ≤ evtTime r i := ht.symm ▸ (hv.in_horizon _ (List.mem_of_getElem? hB.1.1)).1
  have htime : evtTime r i ≤ slotStart r B.slot + r.1.ΔAC :=
    ht.symm ▸ le_add_of_nonneg_right r.1.ΔAC_pos.le
  refine ⟨r.2.key B.proposer, i + 1, evtTime r i, hi, hnonneg, ?_,
    fun hf => hB.2 (r.2.faultyAt_mono htime hf), hheld⟩
  intro k hk
  exact ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
    (k + 1) (i + 1) (by omega) hi

/-- The unique new proposer tally identifies the parent edge of the signed child.
The raw representative need not be the erased head returned by the walk. -/
theorem proposed_parent_of_walk {i : Nat} {C P : Beacon (Fintype.card V)}
    (hC : Proposed ep r i C) (q : Tally (Fintype.card V))
    (hq : q ∈ Reads.talliesAt r (r.2.key C.proposer) i) (hk : q.kind = .proposer)
    (hhead : ∀ L : Family.Local ep (Model.pubOf r.1),
      let w := AC.walk (Family.params L) (eraseState L.node.ac)
        (eraseFrame (Goldilocks.Node.frame L.node)) (slotStart r C.slot) true
      w.1.tallies = q :: (eraseState L.node.ac).tallies → P.root = w.2.2.head.root) :
    C.parent = some P.root := by
  obtain ⟨L, _, q', _, hw, _, huniq, hp, _⟩ := proposed_walk hC (proposed_slot_pos hC)
  have hq' := huniq q hq hk
  subst q'
  exact hp.trans (congrArg some (hhead L hw).symm)

/-- A transfer through an erased proposal walk proves ancestry of the raw signed
child, without having to decide whether it binds the FULL or EMPTY status. -/
theorem anc_proposal_of_erased_extends {Φ : Frame (Fintype.card V)}
    (hroot : Set.InjOn Goldilocks.Block.root Φ.tree) (hsub : Φ.tree ⊆ HonestBlocks r)
    {B P C : Beacon (Fintype.card V)} {a b : Node} (hB : B ∈ Φ.tree) (hP : P ∈ Φ.tree)
    (ha : B.root = a.root) (hb : P.root = b.root) (h : Extends (eraseFrame Φ) a b)
    (hC : C ∈ HonestBlocks r) (hedge : C.parent = some P.root) : Anc (HonestBlocks r) B C :=
  ((anc_of_erased_extends hroot hB hP ha hb h).mono hsub).tail ⟨hsub hP, hC, hedge⟩

/-- Supply the parent witness for a chosen report. If the report's line is at or
below finality, the frame is enough. Otherwise a viable line needs a refined
walk transfer all the way to the node at the signed parent's root. -/
theorem proposal_parent_of_finalized_or_viable {Φ : Frame (Fintype.card V)}
    (hsub : Φ.tree ⊆ HonestBlocks r) (hroot : Set.InjOn Goldilocks.Block.root Φ.tree)
    {B P C : Beacon (Fintype.card V)} {tip : Node} (hP : P ∈ Φ.tree)
    (hFP : Φ.Anc Φ.F P) (hline : Anc (HonestBlocks r) B Φ.F ∨ B ∈ Φ.viableTree Φ.tree)
    (hwalk : B ∈ Φ.viableTree Φ.tree → Extends (eraseFrame Φ) ⟨B.root, .pending⟩ tip)
    (htip : P.root = tip.root) (hedge : C.parent = some P.root) :
    ∃ Q ∈ HonestBlocks r, C.parent = some Q.root ∧ Anc (HonestBlocks r) B Q := by
  refine ⟨P, hsub hP, hedge, ?_⟩
  rcases hline with hBF | hv
  · exact hBF.trans (hFP.mono hsub)
  · have hB : B ∈ Φ.tree := hv.1
    exact (anc_of_erased_extends hroot hB hP rfl htip (hwalk hv)).mono hsub

/-- Short-horizon parent transfer for a drained honest proposal. The earlier
anchor's close must fit, including at a gap of exactly two slots. The later
proposal and its own accepting call are needed, not the later close. -/
def ShortHorizonParentTransfer (r : (epbsSystem ep V).Run) (g a z : Time) : Prop :=
  ∀ u i j (C D : Beacon (Fintype.card V)), HealthyRun r g → DrainedAt ep r g a u z →
    HonestProposal r i C → HonestProposal r j D → u ≤ C.slot → C.slot + 2 ≤ D.slot →
    slotStart r C.slot + 6 * r.1.ΔAC ≤ z → slotStart r D.slot ≤ z →
    ∀ p e, (eventLog r (r.2.key D.proposer) j)[p]? = some e → e.cut = .fg (.block D true) →
    ∃ P ∈ HonestBlocks r, D.parent = some P.root ∧ Anc (HonestBlocks r) C P ∧
      P ∈ (fgBeforeCall r (r.2.key D.proposer) j p).tree

theorem shortHorizonParentTransfer_iff (r : (epbsSystem ep V).Run) (g a z : Time) :
    ShortHorizonParentTransfer r g a z ↔
      ∀ u i j (C D : Beacon (Fintype.card V)), HealthyRun r g → DrainedAt ep r g a u z →
        HonestProposal r i C → HonestProposal r j D → u ≤ C.slot → C.slot + 2 ≤ D.slot →
        slotStart r C.slot + 6 * r.1.ΔAC ≤ z → slotStart r D.slot ≤ z →
        ∀ p e, (eventLog r (r.2.key D.proposer) j)[p]? = some e → e.cut = .fg (.block D true) →
        ∃ P ∈ HonestBlocks r, D.parent = some P.root ∧ Anc (HonestBlocks r) C P ∧
          P ∈ (fgBeforeCall r (r.2.key D.proposer) j p).tree := Iff.rfl

/-- Read the signed parent from the store that actually accepts the proposal.
Only the replay of the accepting call and its prefix are needed. -/
theorem held_parent_of_accept_replay (hv : (epbsSystem ep V).Valid r)
    {i p : Nat} {D : Beacon (Fintype.card V)} (hD : HonestProposal r i D)
    (hstep : (fgBeforeCall r (r.2.key D.proposer) i p).onBlock D =
      some (fgBeforeCall r (r.2.key D.proposer) i (p + 1)))
    (hpre : (fgBeforeCall r (r.2.key D.proposer) i p).Reachable
      (epbsAC (Family.params (Reads.atCut r (r.2.key D.proposer) i))).genesisPayload)
    (hsub : (fgBeforeCall r (r.2.key D.proposer) i p).tree ⊆
      (Reads.atCut r (r.2.key D.proposer) (i + 1)).node.fg.tree) :
    ∃ P ∈ HonestBlocks r, D.parent = some P.root ∧
      P ∈ (fgBeforeCall r (r.2.key D.proposer) i p).tree := by
  obtain ⟨pr, _, _, hpr, hpar, _, _, _, _⟩ := Goldilocks.Store.onBlock_fields hstep
  obtain ⟨P, hP⟩ := Option.isSome_iff_exists.mp hpr
  have hr := Goldilocks.Store.Reachable.blocks_root hpre hP
  have hm : P ∈ (fgBeforeCall r (r.2.key D.proposer) i p).tree := by
    change (fgBeforeCall r (r.2.key D.proposer) i p).blocks P.root = some P
    rw [hr]
    exact hP
  have hi := (List.getElem?_eq_some_iff.mp hD.1.1).1
  have ht := proposed_evtTime hD.1
  have hnonneg : 0 ≤ evtTime r i := ht.symm ▸ (hv.in_horizon _ (List.mem_of_getElem? hD.1.1)).1
  have htime : evtTime r i ≤ slotStart r D.slot + r.1.ΔAC :=
    ht.symm ▸ le_add_of_nonneg_right r.1.ΔAC_pos.le
  refine ⟨P, ⟨r.2.key D.proposer, i + 1, evtTime r i, hi, hnonneg, ?_,
    fun hf => hD.2 (r.2.faultyAt_mono htime hf), hsub hm⟩, hr ▸ hpar, hm⟩
  intro k hk
  exact ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
    (k + 1) (i + 1) (by omega) hi

/-- When finality has already passed the source, acceptance alone gives its
ancestry to the signed parent; no viability or HEAD score is needed. -/
theorem held_parent_of_finalized_at_accept (hclean : CleanRun r)
    {i p : Nat} {C D : Beacon (Fintype.card V)} (hD : HonestProposal r i D)
    (hstep : (fgBeforeCall r (r.2.key D.proposer) i p).onBlock D =
      some (fgBeforeCall r (r.2.key D.proposer) i (p + 1)))
    (hpre : (fgBeforeCall r (r.2.key D.proposer) i p).Reachable
      (epbsAC (Family.params (Reads.atCut r (r.2.key D.proposer) i))).genesisPayload)
    (hsub : (fgBeforeCall r (r.2.key D.proposer) i p).tree ⊆
      (Reads.atCut r (r.2.key D.proposer) (i + 1)).node.fg.tree)
    (hpost : (fgBeforeCall r (r.2.key D.proposer) i (p + 1)).tree ⊆
      (Reads.atCut r (r.2.key D.proposer) (i + 1)).node.fg.tree)
    (hCF : Anc (HonestBlocks r) C (fgBeforeCall r (r.2.key D.proposer) i p).F) :
    ∃ P ∈ HonestBlocks r, D.parent = some P.root ∧ Anc (HonestBlocks r) C P ∧
      P ∈ (fgBeforeCall r (r.2.key D.proposer) i p).tree := by
  obtain ⟨P, hP, hp, hheld⟩ := held_parent_of_accept_replay hclean.1 hD hstep hpre hsub
  obtain ⟨_, _, _, hnew, _, hFD, _, _⟩ := Goldilocks.Store.onBlock_eq_some hstep
  have hFa := (Goldilocks.Store.cache_invariants _ _ _ _ hpre).1
  have hne : (fgBeforeCall r (r.2.key D.proposer) i p).F ≠ D := by
    intro he
    rw [he] at hFa
    change (fgBeforeCall r (r.2.key D.proposer) i p).blocks D.root = some D at hFa
    rw [hnew] at hFa
    cases hFa
  obtain ⟨_, _, _, _, _, _, hblocks, _, _⟩ := Goldilocks.Store.onBlock_fields hstep
  have hDpost : D ∈ (fgBeforeCall r (r.2.key D.proposer) i (p + 1)).tree :=
    (congrFun hblocks D.root).trans (Function.update_self ..)
  have hDH := honestBlocks_of_proposal_held hclean.1 hD (hpost hDpost)
  have hsubH : (fgBeforeCall r (r.2.key D.proposer) i p).tree ⊆ HonestBlocks r := by
    intro B hB
    have hi := (List.getElem?_eq_some_iff.mp hD.1.1).1
    have ht := proposed_evtTime hD.1
    have hnonneg : 0 ≤ evtTime r i :=
      ht.symm ▸ (hclean.1.in_horizon _ (List.mem_of_getElem? hD.1.1)).1
    have htime : evtTime r i ≤ slotStart r D.slot + r.1.ΔAC :=
      ht.symm ▸ le_add_of_nonneg_right r.1.ΔAC_pos.le
    refine ⟨r.2.key D.proposer, i + 1, evtTime r i, hi, hnonneg, ?_,
      fun hf => hD.2 (r.2.faultyAt_mono htime hf), hsub hB⟩
    intro k hk
    exact ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hclean.1).cutTime_mono
      (k + 1) (i + 1) (by omega) hi
  have hFD' := hFD.mono (show insert D _ ⊆ HonestBlocks r from Set.insert_subset hDH hsubH)
  rcases hFD'.cases_tail with h | ⟨Q, hFQ, hQD⟩
  · exact (hne h.symm).elim
  have hcoh := FGProjection.RunCuts.held_coherent r hclean.1 hclean.2 (S := HonestBlocks r)
    (fun _ ⟨x, j, _, _, _, _, _, h⟩ => FGProjection.RunCuts.mem_heldBlocks.mpr ⟨x, j, h⟩)
  have hQP : Q = P := hcoh.1 hQD.1 hP (Option.some.inj (hQD.2.2.symm.trans hp))
  subst Q
  exact ⟨P, hP, hp, hCF.trans hFQ, hheld⟩

/-- Replay to the actual accepting index. Only the writes in its prefix can move
the finalized block, and each movement keeps the old block on its ancestry. -/
theorem finalized_anc_fgBeforeCall {y : V} {i p : Nat}
    {U : Set (Beacon (Fintype.card V))} (hp : p ≤ (eventLog r y i).length)
    (hsub : ∀ q ≤ p, (fgBeforeCall r y i q).tree ⊆ U) :
    Anc U (Reads.atCut r y i).node.fg.F (fgBeforeCall r y i p).F := by
  induction p with
  | zero => exact .refl
  | succ p ih =>
    have h := ih (Nat.le_of_succ_le hp) (fun q hq => hsub q (hq.trans (Nat.le_succ p)))
    apply h.trans
    let pre := fgBeforeCall r y i p
    let e := (eventLog r y i)[p]'(Nat.lt_of_succ_le hp)
    have hpost : fgBeforeCall r y i (p + 1) = (match e.cut with
        | .fg (.block B true) => (pre.onBlock B).getD pre
        | .fg (.attestation a) => pre.onAttestation a
        | _ => pre) := by
      unfold fgBeforeCall
      rw [List.take_succ_eq_append_getElem (Nat.lt_of_succ_le hp), List.foldl_append]
      rfl
    have hsub' := hsub (p + 1) le_rfl
    change Anc U pre.F (fgBeforeCall r y i (p + 1)).F
    rw [hpost] at hsub' ⊢
    cases hc : e.cut with
    | ac l => exact .refl
    | fg l =>
      cases l with
      | attest B a => exact .refl
      | attestation a =>
        change Anc U pre.F (pre.onAttestation a).F
        rw [(Goldilocks.Store.finalized_monotone _ _ pre).2]
        exact .refl
      | block B accepted =>
        cases accepted with
        | false => exact .refl
        | true =>
          simp only [hc] at hsub' ⊢
          cases hb : pre.onBlock B with
          | none => exact .refl
          | some post =>
            rw [hb] at hsub'
            exact ((Goldilocks.Store.finalized_monotone _ _ pre).1 B post hb).mono hsub'

open Classical in
/-- The proposer needs agreement on the carrier's prefix, not equality of the
resolved targets. Incompatible branches can score at most the other seats. -/
private theorem headWalk_of_descendant_votes {sp : Goldilocks.AC.ACParams} {Φ : Frame sp.n}
    (hTree : Φ.tree.Finite) (hRoot : Set.InjOn Goldilocks.Block.root Φ.tree)
    {a : Node} (ha : ∃ B ∈ Φ.tree, B.root = a.root) {s : Nat}
    {V : Declaration sp.n Node} {P : Beacon sp.n → PtcCount sp.n} {dom : Node → Prop}
    {held : Envelope sp.n → Prop} {b : Beacon sp.n} (hb : b ∈ Φ.tree) (hbs : b.slot < s)
    (seats H : Finset (Fin sp.n)) (hHs : H ⊆ seats) (hFault : 2 * (seats \ H).card < seats.card)
    (hPart : V.participants ⊆ seats)
    (hVotes : ∀ k ∈ H, ∃ v ∈ V.held, v.signer = k ∧ v ∈ V.support ∧
      Extends Φ ⟨b.root, .pending⟩ v.target ∧ ∀ w ∈ V.held, w.signer = k → w = v)
    (hAnchor : Extends Φ ⟨b.root, .pending⟩ a ∨ Extends Φ a ⟨b.root, .pending⟩)
    (hDom : ∀ x, Extends Φ x ⟨b.root, .pending⟩ → dom x) :
    Extends Φ ⟨b.root, .pending⟩
      (headWalk Φ a s V P V dom held id Φ.tree.ncard (AC.beacon sp Φ a) a.status) := by
  classical
  let _ : DecidableEq Node := Classical.decEq _
  obtain ⟨hB, hBr⟩ := AC.beacon_spec (sp := sp) (Φ := Φ) ha
  have hae : (⟨(AC.beacon sp Φ a).root, a.status⟩ : Node) = a := by rw [hBr]
  rcases hAnchor with h | h
  · have hw := headWalk_extends a s V V P dom held Φ.tree.ncard _ a.status hB
    rw [hae] at hw
    exact h.trans hw
  rw [← hae] at h
  have hsd := Finset.card_sdiff_add_card_inter seats H
  rw [Finset.inter_eq_right.mpr hHs] at hsd
  have hp := Finset.card_le_card hPart
  have vote {k} (hk : k ∈ H) : ∃ v ∈ V.held, v.signer = k ∧ v ∈ V.support ∧
      Extends Φ ⟨b.root, .pending⟩ v.target ∧ V.held.filter (fun w => w.signer = k) = {v} := by
    obtain ⟨v, hv, hkey, hs, he, hu⟩ := hVotes k hk
    refine ⟨v, hv, hkey, hs, he, ?_⟩
    ext w
    simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun hw => hu w hw.1 hw.2, fun hw => hw.symm ▸ ⟨hv, hkey⟩⟩
  have up {x : Node} (hx : Extends Φ x ⟨b.root, .pending⟩) :
      H.card ≤ V.score (Extends Φ x) true := by
    apply Finset.card_le_card
    intro k hk
    obtain ⟨v, hv, rfl, hs, he, hu⟩ := vote hk
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨v, hv, rfl⟩, ?_⟩
    rw [hu]
    simpa only [Finset.card_singleton, lt_irrefl, ite_false, Finset.mem_singleton, exists_eq_left]
      using And.intro hs (hx.trans he)
  have down {x : Node} (hx : ¬ (Extends Φ x ⟨b.root, .pending⟩ ∨
      Extends Φ ⟨b.root, .pending⟩ x)) : V.score (Extends Φ x) true ≤ (seats \ H).card := by
    apply Finset.card_le_card
    intro k hk
    obtain ⟨hpart, hpos⟩ := Finset.mem_filter.mp hk
    refine Finset.mem_sdiff.mpr ⟨hPart hpart, fun hh => ?_⟩
    obtain ⟨v, _, _, _, he, hu⟩ := vote hh
    rw [hu] at hpos
    simp only [Finset.card_singleton, lt_irrefl, ite_false, Finset.mem_singleton,
      exists_eq_left] at hpos
    exact hx (extends_total hRoot hpos.2 he)
  refine headWalk_reaches hTree hRoot hb ?_ ?_ _ _ _ hB h ?_
  · intro B C st hB hC hbind hCb
    have hle : C.slot ≤ b.slot := by
      obtain ⟨X, hX, hXr, hle⟩ := slot_le_of_extends hRoot hCb hC rfl
      exact hRoot hX hb hXr ▸ hle
    have hBs : B.slot + 1 < s := by have := hbind.2.1; omega
    have hst : st ≠ .pending := fun h => by rw [h] at hbind; exact hbind.2.2
    have hline : Extends Φ ⟨B.root, st⟩ ⟨b.root, .pending⟩ :=
      (Relation.ReflTransGen.single ⟨B, hB, rfl, Or.inr ⟨rfl, C, hC, rfl, hbind⟩⟩).trans hCb
    have off {u : Status} (hu : u ≠ .pending) (hne : u ≠ st) :
        ¬ (Extends Φ ⟨B.root, u⟩ ⟨b.root, .pending⟩ ∨
          Extends Φ ⟨b.root, .pending⟩ ⟨B.root, u⟩) := by
      rintro (he | he)
      · exact hne (split_exclusive hRoot hB hu he hline hst)
      · exact hne (split_exclusive hRoot hB hu .refl (hline.trans he) hst)
    unfold chooseStatus
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
      ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    unfold ForkChoice.olderStatus
    dsimp only
    cases st with
    | pending => exact (hst rfl).elim
    | full =>
      have hf := up hline
      have he := down (off (u := .empty) (by decide) (by decide))
      rw [ite_eq_left_of_eq_true _ _
        (eq_true ⟨⟨hDom _ hline, Or.inr (by omega)⟩, Or.inr (by omega)⟩)]
    | empty =>
      have he := up hline
      have hf := down (off (u := .full) (by decide) (by decide))
      rw [ite_eq_right_of_eq_false _ _ (eq_false ?_),
        ite_eq_left_of_eq_true _ _ (eq_true (hDom _ hline))]
      rintro ⟨-, h | h⟩
      · exact h (hDom _ hline)
      · omega
  · intro B C st hB hC hbind hCb
    have hc := up hCb
    refine ⟨⟨hDom _ hCb, Or.inr (Or.inr (by omega))⟩, fun D hD hbD hne => ?_⟩
    have hoff : ¬ (Extends Φ ⟨D.root, .pending⟩ ⟨b.root, .pending⟩ ∨
        Extends Φ ⟨b.root, .pending⟩ ⟨D.root, .pending⟩) := by
      rintro (hd | hd)
      · exact hne (child_unique hRoot hB hD hC hbD hbind hd hCb)
      · exact hne (child_unique hRoot hB hD hC hbD hbind .refl (hCb.trans hd))
    have := down hoff
    omega
  · have hsub : {D ∈ Φ.tree | Extends Φ ⟨D.root, .pending⟩ ⟨b.root, .pending⟩} ⊆ Φ.tree :=
      fun _ h => h.1
    have := Set.ncard_le_ncard hsub hTree
    unfold Confirmation.rank
    simp only [ite_true]
    omega

/-- Unlike the voter walk, the proposal walk uses the unfrozen previous-slot
view, with no merge from a current proposal. A majority above a viable carrier
and a comparable post-unlock anchor keep the signed parent on its line. -/
theorem proposer_walk_extends_carrier {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} (hTree : Φ.tree.Finite)
    (hRoot : Set.InjOn Goldilocks.Block.root Φ.tree) (hF : Φ.F ∈ Φ.tree)
    {B : Beacon sp.n} (hB : B ∈ Φ.tree) (hBs : B.slot < sp.slot t)
    (seats honest : Finset (Fin sp.n)) (hHonest : honest ⊆ seats)
    (hFault : 2 * (seats \ honest).card < seats.card)
    (hPart : (AC.views sp A Φ t true).participants ⊆ seats)
    (hVotes : ∀ k ∈ honest, ∃ v ∈ (AC.views sp A Φ t true).held,
      v.signer = k ∧ v ∈ (AC.views sp A Φ t true).support ∧
      Extends Φ ⟨B.root, .pending⟩ v.target ∧
      ∀ w ∈ (AC.views sp A Φ t true).held, w.signer = k → w = v)
    (hWalk : ∀ a d, (AC.walk sp A Φ t true).1.tallies.head?.bind Tally.walkDomain = some (a, d) →
      (Extends Φ ⟨B.root, .pending⟩ a ∨ Extends Φ a ⟨B.root, .pending⟩) ∧
      ∀ x, Extends Φ x ⟨B.root, .pending⟩ → d x) :
    (AC.walk sp A Φ t true).2.2.head ∈ Φ.tree ∧
      Extends Φ ⟨B.root, .pending⟩ ⟨(AC.walk sp A Φ t true).2.2.head.root,
        (AC.walk sp A Φ t true).2.1.status⟩ := by
  classical
  have hExt : Extends Φ ⟨B.root, .pending⟩ (AC.walk sp A Φ t true).2.1 := by
    unfold AC.walk at hWalk ⊢
    dsimp only at hWalk ⊢
    obtain ⟨hAnchor, hDom⟩ := hWalk _ _ rfl
    generalize AC.unlock sp A Φ t _ _ = U at hAnchor hDom ⊢
    exact headWalk_of_descendant_votes hTree hRoot (AC.anchor_root hF) hB hBs seats honest
      hHonest hFault hPart hVotes hAnchor hDom
  obtain ⟨hmem, hroot⟩ := AC.beacon_spec (sp := sp) (Φ := Φ) (root_of_extends ⟨B, hB, rfl⟩ hExt)
  change AC.beacon sp Φ (AC.walk sp A Φ t true).2.1 ∈ Φ.tree ∧ _
  refine ⟨hmem, ?_⟩
  change Extends Φ ⟨B.root, .pending⟩ ⟨(AC.beacon sp Φ (AC.walk sp A Φ t true).2.1).root,
    (AC.walk sp A Φ t true).2.1.status⟩
  rw [hroot]
  exact hExt

/-- Even at gap two, the earlier close has a full relay delay before the
later proposer runs. Nothing is required after that proposal's start. -/
theorem close_relay_le_proposal_start {s w : Nat} (hgap : s + 2 ≤ w) :
    slotStart r s + 6 * r.1.ΔAC + r.1.ΔAC ≤ slotStart r w := by
  have h := mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hgap)
    (Int.mul_nonneg (by decide : (0 : Int) ≤ 4) r.1.ΔAC_pos.le)
  unfold slotStart
  push_cast at h
  linarith only [h, r.1.ΔAC_pos]

/-- The protocol output is the raw parent in the accepting store, not merely
the erased beacon selected earlier by AC. Match the two by the signed root. -/
theorem held_parent_of_proposer_line (hclean : CleanRun r)
    {i p : Nat} {C D : Beacon (Fintype.card V)} (hD : HonestProposal r i D)
    (hstep : (fgBeforeCall r (r.2.key D.proposer) i p).onBlock D =
      some (fgBeforeCall r (r.2.key D.proposer) i (p + 1)))
    (hpre : (fgBeforeCall r (r.2.key D.proposer) i p).Reachable
      (epbsAC (Family.params (Reads.atCut r (r.2.key D.proposer) i))).genesisPayload)
    (hsub : (fgBeforeCall r (r.2.key D.proposer) i p).tree ⊆
      (Reads.atCut r (r.2.key D.proposer) (i + 1)).node.fg.tree)
    (hline : let L := proposalRead ep r i (r.2.key D.proposer) (slotStart r D.slot)
      let Φ := Goldilocks.Node.frame L.node
      let A := eraseState L.node.ac
      let w := AC.walk (Family.params L) A (eraseFrame Φ) (slotStart r D.slot) true
      ∃ B ∈ Φ.tree, Φ.tree ⊆ HonestBlocks r ∧ Anc (HonestBlocks r) C B ∧
        w.2.2.head ∈ (eraseFrame Φ).tree ∧ Extends (eraseFrame Φ) ⟨B.root, .pending⟩
          ⟨w.2.2.head.root, w.2.1.status⟩) :
    ∃ P ∈ HonestBlocks r, D.parent = some P.root ∧ Anc (HonestBlocks r) C P ∧
      P ∈ (fgBeforeCall r (r.2.key D.proposer) i p).tree := by
  obtain ⟨P, hP, hp, hheld⟩ := held_parent_of_accept_replay hclean.1 hD hstep hpre hsub
  obtain ⟨_, _, _, _, _, _, hparent, _, _, _⟩ := proposed_walk_read hD.1 (proposed_slot_pos hD.1)
  obtain ⟨B, hB, hΦ, hCB, ⟨P', hP', hErase⟩, hExt⟩ := hline
  have hcoh := FGProjection.RunCuts.held_coherent r hclean.1 hclean.2 (S := HonestBlocks r)
    (fun _ ⟨x, j, _, _, _, _, _, h⟩ => FGProjection.RunCuts.mem_heldBlocks.mpr ⟨x, j, h⟩)
  have hroot := congrArg Goldilocks.Block.root hErase
  have hP'P := hcoh.1 (hΦ hP') hP (hroot.trans (Option.some.inj (hparent.symm.trans hp)))
  have hBP' := anc_of_erased_extends (a := ⟨B.root, .pending⟩) (hcoh.1.mono hΦ) hB hP' rfl
    (by exact hroot) hExt
  exact ⟨P, hP, hp, hCB.trans (hP'P ▸ hBP'.mono hΦ), hheld⟩

end Consensus.EpbsGoldilocks

end
