module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Sleepy
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LedgerPrefix
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Reductions.Read
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Common.Tree
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Retained
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Output
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.BuilderRelease
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ProposerTally
import ConsensusLean.Lemmas.Model.Objects

/-! # Sleepy safety on the restricted system -/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

set_option backward.isDefEq.respectTransparency false in
/-- A run-wide refined ancestor of a held tip is also an ancestor in the reader's retained
headers. Follow the path backwards: a held child names a held parent, whose erased header
is identified in the collision-free run. -/
private theorem restrict_extends_to_retained {r : (epbsSystem ep V).Run} (clean : CleanRun r)
    {v : V} {i : Nat} (hi : HonestCut r v i) {a b : Node}
    (hb : ∃ B ∈ (Reads.atCut r v i).node.fg.tree, B.root = b.root)
    (h : RunExtends r a b) :
    let L := Reads.atCut r v i
    let Φ : Frame (Fintype.card V) := ⟨eraseBlock '' L.node.fg.tree, eraseBlock L.node.fg.F, ∅⟩
    Extends Φ a b ∧ ∃ A ∈ Φ.tree, A.root = a.root := by
  intro L Φ
  obtain ⟨W, _, h⟩ := h
  have hr := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r v i)).1
  have go : Extends Φ a b ∧ ∃ A ∈ L.node.fg.tree, A.root = a.root := by
    induction h with
    | refl => exact ⟨.refl, hb⟩
    | @tail x y _ edge ih =>
      obtain ⟨B, hB, hBr⟩ := hb
      obtain ⟨U, hU, hUr, hs | ⟨hp, X, hX, hXr, hUX⟩⟩ := edge
      · have hroot := hBr.trans (hs.2.1.trans hUr)
        obtain ⟨he, ha⟩ := ih ⟨B, hB, hroot⟩
        exact ⟨he.tail ⟨eraseBlock B, ⟨B, hB, rfl⟩, hroot,
          Or.inl ⟨hs.1, hBr.symm, hs.2.2⟩⟩, ha⟩
      · have hXeq := honestBlocks_same_header clean.1 clean.2 hX
          (honestBlocks_of_cut clean.1 hi hB) (hXr.trans hBr.symm)
        have hpar : B.parent = some U.root :=
          (congrArg (fun D => D.parent) hXeq).symm.trans hUX.1
        obtain ⟨P, hP, hPr⟩ := Store.parent_held hr hB hpar
        obtain ⟨he, ha⟩ := ih ⟨P, hP, hPr.trans hUr⟩
        have hUeq := honestBlocks_same_header clean.1 clean.2 hU
          (honestBlocks_of_cut clean.1 hi hP) hPr.symm
        have hbind : ChildBinds (eraseBlock P) (eraseBlock B) x.status := by
          rw [← hUeq, ← hXeq]
          exact hUX
        exact ⟨he.tail ⟨eraseBlock P, ⟨P, hP, rfl⟩, hPr.trans hUr,
          Or.inr ⟨hp, eraseBlock B, ⟨B, hB, rfl⟩, hBr, hbind⟩⟩, ha⟩
  obtain ⟨he, A, hA, hroot⟩ := go
  exact ⟨he, eraseBlock A, ⟨A, hA, rfl⟩, hroot⟩

/-- A proposal covered by the refined tip is in the actual confirmed read. -/
theorem confirmed_proposal_onChain (localRead : LocalReadPoint ep V)
    {r : (epbsSystem ep V).Run} (clean : CleanRun r) {i : Nat}
    {B : Beacon (Fintype.card V)} (proposal : Proposed ep r i B)
    {v : V} {t : Time} (ready : ReadyRead ep r v t)
    (he : RunExtends r ⟨B.root, .pending⟩ (confirmedRead r v t)) :
    ∃ status, OnChain ep r .confirmed v t B status := by
  let j := ((epbsSystem ep V).trace r).endCut t
  let L := Reads.atCut r v j
  let Φ : Frame (Fintype.card V) := ⟨eraseBlock '' L.node.fg.tree, eraseBlock L.node.fg.F, ∅⟩
  have hi := ready.honestEndCut
  obtain ⟨he, A, ⟨D, hD, rfl⟩, hDB⟩ := restrict_extends_to_retained clean hi
    (localRead.held r clean.1 v j hi) he
  obtain ⟨o, ho, item, hm, ha, heq⟩ := proposal.2
  have hg : B.root ≠ ep.genesisRoot := by
    rw [heq]
    change Wire.taggedRoot ep.genesisRoot (r.2.hash item) ≠ ep.genesisRoot
    unfold Wire.taggedRoot
    split <;> omega
  have hsend : r.2.releases (r.2.key B.proposer) o (evtTime r i) := by
    rw [proposed_time proposal]
    exact ⟨i, Or.inl proposal.1, ho⟩
  have hwire : WireProposal ep r B :=
    ⟨r.2.key B.proposer, evtTime r i, o, Or.inl hsend, o,
      by rw [Model.Obj.parts_eq]; exact List.mem_cons_self, item, hm, ha, heq⟩
  change (eraseBlock D).root = B.root at hDB
  have hident := Family.wire_proposal_unique r clean.1 clean.2
    (fg_wireProposal r v j ⟨D, hD, rfl⟩ (fun hg' => hg (hDB.symm.trans hg'))) hwire hDB
  have hhold : ∀ C ∈ Φ.tree, C ∈ L.node.ac.blocks.map Prod.fst := by
    rintro _ ⟨C, hC, rfl⟩
    exact eraseBlock_mem_retained r v j hC
  have he' : Extends Φ ⟨(eraseBlock D).root, .pending⟩ (confirmedReadAtCut r v j) := by
    rw [hDB]; exact he
  have hE := mem_refinedPath_of_extends hhold (Family.retained_headers r v j).2
    (show eraseBlock D ∈ Φ.tree from ⟨D, hD, rfl⟩) he'
  obtain ⟨status, _, hm⟩ := hE
  exact ⟨status, hident ▸ hm⟩

private theorem retained_parent_common {r : (epbsSystem ep V).Run} (clean : CleanRun r)
    {v w : V} {j k : Nat} (hj : HonestCut r v j) (hk : HonestCut r w k) :
    let xs := (Reads.atCut r v j).node.ac.blocks.map Prod.fst
    let ys := (Reads.atCut r w k).node.ac.blocks.map Prod.fst
    ∀ B ∈ xs, B ∈ ys → ∀ p, B.parent = some p →
      ∃ C ∈ xs, C ∈ ys ∧ C.root = p ∧ C.slot < B.slot := by
  intro xs ys B hB hBw p hp
  obtain ⟨P, hP, hPr, hPlt⟩ := retained_parent r v j hB hp
  obtain ⟨Q, hQ, hQr, _⟩ := retained_parent r w k hBw hp
  have he := honestBlocks_same_header clean.1 clean.2 (honestBlocks_of_cut clean.1 hj hP)
    (honestBlocks_of_cut clean.1 hk hQ) (hPr.trans hQr.symm)
  exact ⟨eraseBlock P, eraseBlock_mem_retained r v j hP,
    he.symm ▸ eraseBlock_mem_retained r w k hQ, hPr, hPlt⟩

private theorem envelope_of_full_tip (r : (epbsSystem ep V).Run) (v : V) (i : Nat)
    {B : Beacon (Fintype.card V)}
    (hB : (Reads.atCut r v i).node.fg.blocks B.root = some B)
    (htip : confirmedReadAtCut r v i = ⟨B.root, .full⟩) :
    ∃ e, (Reads.atCut r v i).node.ac.holds e ∧ e.Binds B id := by
  let L := Reads.atCut r v i
  let Φ := Goldilocks.Node.frame L.node
  let H := AC.outputHead (Family.params L) L.node.ac Φ L.time
  have hext : Extends Φ ⟨B.root, .full⟩ H := by
    simp only [confirmedReadAtCut, AC.refinedTip, Confirmation.deepest] at htip
    split at htip
    · rename_i hex
      exact htip ▸ hex.choose_spec.1.2.2
    · have hstatus : Status.pending = Status.full := congrArg Node.status htip
      cases hstatus
  rcases hext.cases_head with he | ⟨_, ⟨D, hD, hr, hsplit | ⟨_, C, hC, _, hbind⟩⟩, -⟩
  · have hs : H.status = .full := (congrArg Node.status he).symm
    obtain ⟨D, hD, hr, hdom⟩ := outputHead_full_in_domain _ _ _ _ hs
    have hDs : L.node.fg.blocks D.root = some D := hD.1.1
    rw [show D.root = B.root from hr.trans (congrArg Node.root he).symm] at hDs
    obtain rfl := Option.some.inj (hDs.symm.trans hB)
    have hn (hp : H.status = .pending) : False := Status.noConfusion (hs.symm.trans hp)
    obtain ⟨E, hE, hEb, _⟩ := (hdom.resolve_left hn).1 hs
    exact ⟨E, hE, hEb⟩
  · cases hsplit.1
  · have hDs : L.node.fg.blocks D.root = some D := hD.1
    rw [show D.root = B.root from hr] at hDs
    obtain rfl := Option.some.inj (hDs.symm.trans hB)
    exact full_parent_envelope_atCut r v i hB hC.1 hbind

private theorem out_confirmed_eq (r : (epbsSystem ep V).Run) (v : V) (i : Nat) :
    Family.out (Reads.atCut r v i) .confirmed =
      ((Family.chain (Reads.atCut r v i) .confirmed).flatMap canonicalTxs).eraseDups := by
  apply out_eq_canonical r v i .confirmed (confirmedReadAtCut r v i) rfl
  intro B hB ht
  obtain ⟨D, hD, rfl⟩ := Family.retained_header_in_store r v i hB
  exact envelope_of_full_tip r v i (B := D) hD ht

/-- A refined extension of confirmed tips gives a prefix of actual ledger reads.
Readers may have different retained stores and different envelope receipt orders. -/
theorem confirmed_ledger_prefix (localRead : LocalReadPoint ep V) : ConfirmedLedgerPrefix ep V := by
  constructor
  intro r hv hc v w j k hj hk he
  have clean : CleanRun r := ⟨hv, hc⟩
  obtain ⟨he, _, ⟨D, hD, rfl⟩, hDa⟩ :=
    restrict_extends_to_retained clean hk (localRead.held r hv w k hk) he
  obtain ⟨C, hC, hCa⟩ := localRead.held r hv v j hj
  have same := honestBlocks_same_header hv hc (honestBlocks_of_cut hv hj hC)
    (honestBlocks_of_cut hv hk hD) (hCa.trans hDa.symm)
  rw [out_confirmed_eq, out_confirmed_eq]
  exact compare_retained_ledgers r v w j k (eraseBlock_mem_retained r v j hC)
    (same.symm ▸ eraseBlock_mem_retained r w k hD) hCa (retained_parent_common clean hj hk) he

namespace Correct

end Correct
end Consensus.EpbsGoldilocks

end
