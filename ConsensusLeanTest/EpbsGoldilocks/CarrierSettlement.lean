module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FutureSlot
public import ConsensusLeanTest.EpbsGoldilocks.Singleton.Frames
public import ConsensusLeanTest.EpbsGoldilocks.ViewRejection
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Common.Block
public import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Entries

@[expose] public section

namespace Consensus.EpbsGoldilocks.Test.Carrier

open Goldilocks Model Wire

abbrev pub : Model.Public := ⟨2, 1, by decide, 1, by decide⟩
abbrev ep := Singleton.ep1
abbrev B := Test.beacon 2 1 1 0 1 7 (parent := some 0) (value := 5)
abbrev vote : HeadVote 2 := ⟨0, 1, ⟨1, .pending⟩⟩
abbrev evidence : PaymentEvidence 2 := ⟨1, {vote}⟩
abbrev item : Item 2 :=
  ⟨some 0, 2, 0, [], ⟨none, ⟨2, 0, 0, 0⟩, ⟨∅,∅⟩, [evidence]⟩⟩
abbrev C := item.beacon ep.genesisRoot 1 0
abbrev signature : Wire.Object 2 := .mk (.signed 0 (.c1 1)) (.data (.ac (.head vote))) []
abbrev carrier : Wire.Object 2 := .mk (.signed 0 (.proposer 2)) (.item item) [signature]

/-- Start at a finalized external block with the signed HEAD already seen. -/
noncomputable def pre : Family.Local ep pub :=
  let L := Family.init ep pub 0 fun _ => false
  let fg := {L.node.fg with F := B, J := B, blocks := Function.update L.node.fg.blocks 1 (some B)}
  {L with time := 8, seen := [signature], node := {L.node with fg := fg}}

noncomputable abbrev post := Family.ingest pre carrier [(item, 1)]

private theorem admitted : ∃ st, pre.node.fg.onBlock C = some st := by
  classical
  have ha : Goldilocks.Anc (insert C pre.node.fg.tree) pre.node.fg.F C :=
    .single ⟨Set.mem_insert_of_mem _ (by change pre.node.fg.blocks 1 = some B; rfl),
      Set.mem_insert _ _, rfl⟩
  have hn : pre.node.fg.blocks C.root = none := rfl
  have hp : pre.node.fg.blocks 1 = some B := rfl
  have ht : ∃ σ, (clock ep pub (by decide)).toParams.fg.stateTransition (pre.node.fg.σ 1) C.fgView =
      some σ := by
    unfold FG.FGParams.stateTransition
    split
    · exact ⟨_, rfl⟩
    · next h => exact (h ⟨by decide, fun _ h => (List.not_mem_nil h).elim⟩).elim
  obtain ⟨σ, ht⟩ := ht
  unfold Store.onBlock
  rw [show C.parent = some 1 from rfl]
  dsimp only
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [hn, hp]; exact ⟨rfl, ha⟩))]
  erw [ht]
  exact ⟨_, rfl⟩

private theorem stored (L : Family.Local ep pub) (hfg : L.node.fg = pre.node.fg)
    (ht : L.time = 8) :
    (Family.transition L (Goldilocks.Node.onBlock L.key L.node L.time C)).node.fg.blocks C.root =
      some C := by
  obtain ⟨fg, hf⟩ := admitted
  obtain ⟨_, _, _, _, _, _, hb, _⟩ := Store.onBlock_fields hf
  have ht' : ¬ (Family.params L).toParams.slotOf L.time < C.slot := by
    rw [ht]; change ¬ (clock ep pub (by decide)).toParams.slotOf 8 < C.slot; decide
  unfold Family.transition Goldilocks.Node.onBlock
  rw [ite_eq_right_of_eq_false _ _ (eq_false ht')]
  have hh : L.node.fg.onBlock C = some fg := by rw [hfg]; exact hf
  erw [hh]
  change fg.blocks C.root = some C
  rw [hb, Function.update_self]; rfl

private theorem ingested : post.node.fg.blocks C.root = some C ∧
    post.certificates = [(C.root, evidence)] ∧ signature ∈ post.seen := by
  classical
  have hn : carrier ∉ pre.seen := by simp [pre, carrier, signature]
  have hp : pre.node.fg.blocks (parentRoot ep.genesisRoot item.parent) = some B := rfl
  have hf : ¬ Family.missingDependency pre carrier := by
    rintro ⟨i, hi, h⟩; cases hi; rw [hp] at h; cases h.1
  have hv : Wire.backed carrier.parts (.head vote) :=
    ⟨signature, by simp [Obj.parts, Obj.parts.partsList], rfl, rfl⟩
  generalize he : post = U
  unfold post Family.ingest at he
  have hfut : ¬ Family.futureSlot pre carrier := Family.not_futureSlot_item pre rfl (by
    change 2 ≤ (clock ep pub (by decide)).toParams.slotOf 8; decide)
  have hw : ¬ Wire.Forwarding carrier := by rintro ⟨_, h | ⟨_, h⟩⟩ <;> cases h
  rw [ite_eq_right_of_eq_false _ _ (eq_false hw), ite_eq_right_of_eq_false _ _ (eq_false hn),
    ite_eq_right_of_eq_false _ _ (eq_false hfut), ite_eq_right_of_eq_false _ _ (eq_false hf)] at he
  have hl : ([(item, 1)] : List (Item 2 × Nat)).lookup item = some 1 := by simp [List.lookup]
  dsimp only [Obj.msg, Obj.auth] at he
  rw [hl] at he
  dsimp only at he
  have hg : (pre.node.fg.blocks C.root).isNone = true ∧ item.slot = 2 ∧ item.header.bid.slot = 2 ∧
      (∃ P, pre.node.fg.blocks (parentRoot ep.genesisRoot item.parent) = some P ∧
        (item.header.parentPayload = none ∨
          item.header.parentPayload = some P.acPayload.bid.digest)) ∧
      (∀ a ∈ item.atts, a.WellFormed ∧ ∃ x ∈ carrier.parts,
        x.auth = .signed a.val .fg ∧ x.msg = .data (.fg a)) ∧
      (item.header.bid.builder = 0 ∨ Family.backed carrier.parts (.bid item.header.bid)) :=
    ⟨rfl, rfl, rfl, ⟨B, hp, Or.inl rfl⟩, fun _ h => (List.not_mem_nil h).elim, Or.inl rfl⟩
  erw [ite_eq_left_of_eq_true _ _ (eq_true hg)] at he
  have takeAccepted {p : Prop} [Decidable p] {x y : Family.Local ep pub}
      (h : (if p then x else y) = U) (hp : p) : x = U := by simpa [hp] using h
  have hu := takeAccepted he (by apply stored <;> rfl)
  rw [← hu]
  refine ⟨stored _ rfl rfl, ?_, List.mem_cons_of_mem _ List.mem_cons_self⟩
  let vs := evidence.votes.filter (fun w => Family.backed carrier.parts (.head w))
  change [(C.root, {evidence with votes := vs})] ++ pre.certificates = _
  have hfilter : evidence.votes.filter (fun w => Family.backed carrier.parts (.head w)) = {vote} :=
    by simp [Finset.filter_singleton, hv, Family.backed]
  dsimp only [vs]; rw [hfilter]; rfl

/-- A signed carrier of a signed HEAD is admitted stripped, and its retained certificate credits
the proposer on the canonical EMPTY parent edge. No certificate is supplied independently. -/
theorem signed_carrier_credits_empty (opening : Fin 2 → Int) :
    let certs := fun r => post.certificates.filterMap fun (c,e) => if c = r then some e else none
    let L := ledgerFold opening (fun _ => False) id (fun _ => {0})
      (fun w => Wire.backed post.seen (.head w)) certs [(B,.empty), (C,.pending)]
    item.header.paymentEvidence ≠ [] ∧ post.node.fg.blocks C.root = some C ∧
      C.acPayload.paymentEvidence = [] ∧ L.balance 0 = opening 0 + 5 := by
  classical
  intro certs L
  obtain ⟨hb, hc, hs⟩ := ingested
  have hv : Wire.backed post.seen (.head vote) := ⟨signature, hs, rfl, rfl⟩
  have he : evidence ∈ certs C.root := by simp [certs, hc]
  have hvotes : exactSigners B {0} (fun w => Wire.backed post.seen (.head w)) evidence.votes =
      {0} := by simp [exactSigners, hv, Test.beacon]
  have hpay : B.slot < C.slot ∧ C.slot ≤ B.slot + 2 ∧ ({0} : Finset (Fin 2)).Nonempty ∧
      ∃ e ∈ certs C.root, e.root = B.root ∧ paymentCount ({0} : Finset (Fin 2)).card ≤
        (exactSigners B {0} (fun w => Wire.backed post.seen (.head w)) e.votes).card :=
    ⟨by decide, by decide, Finset.singleton_nonempty _, evidence, he, rfl, by rw [hvotes]; decide⟩
  refine ⟨by simp, hb, rfl, ?_⟩
  simp only [L, ledgerFold, List.foldl, hpay]
  simp [Ledger.pay, Test.beacon]

/-- Even a collision-free wire hash cannot be recovered as a digest of the FG block's
content. Erasure identifies the digest inputs of two items whose wire roots differ. -/
theorem wire_evidence_precludes_consensus_digest (hash : Item 2 → Nat)
    (hh : Function.Injective hash) :
    let stripped := {item with header := {item.header with paymentEvidence := []}}
    ¬ ∃ dg : Digest (List (FG.Att 2)) (Header 2),
      (item.beacon ep.genesisRoot (hash item) 0).RootOk dg ∧
      (stripped.beacon ep.genesisRoot (hash stripped) 0).RootOk dg := by
  intro stripped
  have hne : item ≠ stripped := by
    intro h
    have he := congrArg (fun i : Item 2 => i.header.paymentEvidence) h
    change [evidence] = [] at he
    cases he
  rintro ⟨dg, h₁, h₂⟩
  have hr : Wire.taggedRoot ep.genesisRoot (hash item) =
      Wire.taggedRoot ep.genesisRoot (hash stripped) := h₁.trans h₂.symm
  apply hne (hh ?_)
  unfold Wire.taggedRoot at hr
  split at hr <;> split at hr <;> omega

end Consensus.EpbsGoldilocks.Test.Carrier
