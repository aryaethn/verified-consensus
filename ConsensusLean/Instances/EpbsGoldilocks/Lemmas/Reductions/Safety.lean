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
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadReceipt

/-! # Sleepy safety on the restricted system -/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

private theorem genesis_extends_of_held {r : (epbsSystem ep V).Run}
    (hv : (epbsSystem ep V).Valid r) {v : V} {i : Nat} (hi : HonestCut r v i)
    {x : Node} (hx : ∃ B ∈ (Reads.atCut r v i).node.fg.tree, B.root = x.root) :
    RunExtends r ⟨ep.genesisRoot, .pending⟩ x := by
  let L := Reads.atCut r v i
  let G := (Family.params L).toParams.genesisBlock (epbsAC (Family.params L)).genesisPayload
  obtain ⟨hr, hBound, _, _⟩ := AC.nodeChain_iff.mp (Family.nodeChain_atCut r v i)
  obtain ⟨_, _, hG, hAnc⟩ := Goldilocks.Store.accepted_tree _ _ _ _ hr
  have he : Extends ⟨L.node.fg.tree, G, ∅⟩ ⟨G.root, .pending⟩ x :=
    anchored_of_bound hAnc hBound hx
  refine ⟨G, honestBlocks_of_cut hv hi hG, ?_⟩
  clear hx
  induction he with
  | refl => exact .refl
  | tail _ edge ih =>
    obtain ⟨B, hB, hBr, h | ⟨hs, C, hC, hCr, hb⟩⟩ := edge
    · exact ih.tail ⟨B, honestBlocks_of_cut hv hi hB, hBr, Or.inl h⟩
    · exact ih.tail ⟨B, honestBlocks_of_cut hv hi hB, hBr,
        Or.inr ⟨hs, C, honestBlocks_of_cut hv hi hC, hCr, hb⟩⟩

private theorem run_extends_trans {r : (epbsSystem ep V).Run} {a b c : Node}
    (hab : RunExtends r a b) (hbc : RunExtends r b c) : RunExtends r a c := by
  obtain ⟨B, hB, hab⟩ := hab
  obtain ⟨C, _, hbc⟩ := hbc
  exact ⟨B, hB, hab.trans (show Extends ⟨HonestBlocks r, B, ∅⟩ b c from hbc)⟩

/-- Compare two confirmed reads through the events anchoring them, not through the
order of the read times. A genesis-anchored read also compares with every read. -/
theorem sleepy_read_agreement {r : (epbsSystem ep V).Run} (sleepy : SleepyLayer1 ep V)
    (clean : CleanRun r) (frames : AnchoredFrames r)
    (events : ∀ i x y, i ≤ r.2.events.length →
      EventWithin r i x → EventWithin r i y → CompatibleNodes r x y)
    {v w : V} {j k : Nat} (hv : HonestCut r v j) (hw : HonestCut r w k) :
    CompatibleNodes r (confirmedReadAtCut r v j) (confirmedReadAtCut r w k) := by
  have genesis (y : V) (i : Nat) (hy : HonestCut r y i) :
      RunExtends r ⟨ep.genesisRoot, .pending⟩ (confirmedReadAtCut r y i) :=
    genesis_extends_of_held clean.1 hy (sleepy.OutputProvenance r clean y i hy).1
  have anchor (y : V) (i : Nat) (hy : HonestCut r y i) :
      confirmedReadAtCut r y i = ⟨ep.genesisRoot, .pending⟩ ∨
      RunExtends r (confirmedReadAtCut r y i) ⟨ep.genesisRoot, .pending⟩ ∨
      ∃ x, EventWithin r r.2.events.length x ∧ RunExtends r (confirmedReadAtCut r y i) x := by
    have lift {x : Node} (hx : EventWithin r i x) : EventWithin r r.2.events.length x := by
      obtain ⟨z, n, p, hn, hh, he⟩ := hx
      exact ⟨z, n, p, hn.trans_le hy.1, hh, he⟩
    rcases (sleepy.OutputProvenance r clean y i hy).2 with (he | ⟨x, hx, he⟩) | he
    · exact Or.inl he
    · exact Or.inr (Or.inr ⟨x, lift hx, he⟩)
    · rcases (frames y i hy).1 with hF | ⟨x, hx, hF⟩
      · exact Or.inr (Or.inl (hF ▸ he))
      · exact Or.inr (Or.inr ⟨x, lift hx, run_extends_trans he hF⟩)
  rcases anchor v j hv with he | he | ⟨x, hx, hxe⟩
  · rw [he]; exact Or.inl (genesis w k hw)
  · exact Or.inl (run_extends_trans he (genesis w k hw))
  rcases anchor w k hw with he | he | ⟨y, hy, hye⟩
  · rw [he]; exact Or.inr (genesis v j hv)
  · exact Or.inr (run_extends_trans he (genesis v j hv))
  rcases events _ x y le_rfl hx hy with h | h
  · exact run_extends_total clean (run_extends_trans hxe h) hye
  · exact run_extends_total clean hxe (run_extends_trans hye h)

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

theorem confirmed_ledger_prefix_at_times (localRead : LocalReadPoint ep V)
    (r : (epbsSystem ep V).Run) (x : V) (T : Time) (y : V) (t : Time)
    (hv : (epbsSystem ep V).Valid r) (hc : ¬ (epbsSystem ep V).Excuse r)
    (hx : ReadyRead ep r x T) (hy : ReadyRead ep r y t)
    (he : RunExtends r (confirmedRead r x T) (confirmedRead r y t)) :
    ((epbsSystem ep V).trace r).readAt .confirmed x T <+:
      ((epbsSystem ep V).trace r).readAt .confirmed y t :=
  (confirmed_ledger_prefix localRead).prefix r hv hc x y _ _ hx.honestEndCut hy.honestEndCut he

namespace Correct

set_option backward.isDefEq.respectTransparency false in
theorem sleepySafe_of_readPoint (service : RegimeService ep V) (sleepy : SleepyLayer1 ep V)
    (localRead : LocalReadPoint ep V) : SleepySafe ep V := by
  intro cap out hcap hout r hv hs
  have prefix_of_extends := confirmed_ledger_prefix localRead
  by_cases hc : (epbsSystem ep V).Excuse r
  · exact Or.inr hc
  left
  have ho : out = .confirmed := by
    rcases hcap with rfl | rfl <;> exact (Option.some.inj hout).symm
  subst out
  have run : SleepyRun r := ⟨⟨hv, hc⟩, ⟨_, relayed_of_valid hv⟩, hs⟩
  have frames := sleepy.frames r run
  have sync := service.sleepy r hv hc ⟨_, relayed_of_valid hv⟩ hs
  constructor
  · intro v w j k hj hk hv' hw'
    exact (sleepy_read_agreement sleepy run.1 frames (sleepy.EventSafety r run sync frames)
      ⟨hj.1, hv'.1⟩ ⟨hk.1, hw'.1⟩).imp
      (prefix_of_extends.prefix r hv hc v w j k ⟨hj.1, hv'.1⟩ ⟨hk.1, hw'.1⟩)
      (prefix_of_extends.prefix r hv hc w v k j ⟨hk.1, hw'.1⟩ ⟨hj.1, hv'.1⟩)
  · intro v j k hj hjk hk hv' hw'
    exact prefix_of_extends.prefix r hv hc v v j k ⟨hj.1, hv'.1⟩ ⟨hk.1, hw'.1⟩
      (sleepy.Extension r run sync frames v j k hjk ⟨hj.1, hv'⟩ ⟨hk.1, hw'⟩)

end Correct
end Consensus.EpbsGoldilocks

end
