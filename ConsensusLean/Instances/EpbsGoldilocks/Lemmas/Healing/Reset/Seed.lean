module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.ProposalReady
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.ReportPair
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Records
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.ClientSteps
import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.ClientStep
import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.FinalityPair
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Order
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ProposerTally
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.ChainRows
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.CutStore

public section

/-! # The fixed anchor's height at its own proposal

The proposal's payload is the pool filtered against the chosen parent at the proposal
call. Rows processed at earlier events are in that pool, so a quorum of rows for the
parent's entry crosses it once the entry is a full FG timeout old. -/

namespace Consensus.EpbsGoldilocks

open Family Goldilocks Model

variable {ep : EpbsParams} {p : Model.Public}

set_option backward.isDefEq.respectTransparency false in
private theorem act_proposal_parent_payload (L : Local ep p) (s : Nat)
    (hF : L.node.fg.F ∈ L.node.fg.tree)
    {it : Wire.Item p.n} {args : List (Wire.Object p.n)}
    (hmem : (Model.Msg.item it, args) ∈ (Family.act L (.propose s)).2) :
    ∃ choice h Pr, (Node.acProposal L.node L.time).2.2 = some (choice, h) ∧
      Pr ∈ L.node.fg.tree ∧ eraseBlock Pr = choice.head ∧
      Wire.parentRoot ep.genesisRoot it.parent = Pr.root ∧
      it.atts = L.node.fg.proposalAttestations choice.head := by
  classical
  unfold Family.act at hmem
  dsimp only at hmem
  split at hmem
  · cases hmem
  rename_i choice h hc
  have hit := (Prod.mk.inj (List.mem_singleton.mp hmem)).1
  cases hit
  let Φ := eraseFrame (Node.frame L.node)
  have hproposal : (AC.proposal (params L) (eraseState L.node.ac) Φ L.time).2 =
      some (choice, h) := hc
  have hinj : ∀ B ∈ Φ.tree, ∀ C ∈ Φ.tree, B.root = C.root → B = C := by
    rintro _ ⟨B, hB, rfl⟩ _ ⟨C, hC, rfl⟩ he
    have hB' : L.node.fg.blocks B.root = some B := hB.1
    have hC' : L.node.fg.blocks C.root = some C := hC.1
    change B.root = C.root at he
    rw [he, hC'] at hB'
    rw [Option.some.inj hB']
  obtain ⟨_, _, hp, _⟩ := AC.proposal_parent_ready (params L) _ _ _ hinj (Prod.ext rfl hproposal)
  obtain ⟨Pr, hPr, hp⟩ : ∃ Pr ∈ L.node.fg.tree, eraseBlock Pr = choice.head := by
    rcases hp with ⟨Pr, hPr, h⟩ | he
    · exact ⟨Pr, hPr.1, h⟩
    · exact ⟨L.node.fg.F, hF, he.symm⟩
  refine ⟨choice, h, Pr, hc, hPr, hp, ?_, rfl⟩
  rw [FGProjection.Calls.parentRoot_parentRef, ← hp]
  rfl

variable {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

set_option backward.isDefEq.respectTransparency false in
private theorem proposed_parent_payload_at_read {i : Nat} {B : Beacon (Fintype.card V)}
    (hB : Proposed ep r i B) (hpos : 0 < B.slot) :
    let t : Time := 4 * r.1.ΔAC * B.slot
    let y := r.2.key B.proposer
    let P := protoOf (epbsFamily ep) r.1
    let nd := r.2.stateBefore i y
    let L := (r.2.dutyStep y ⟨P.clock nd.st t (mempool r.2.inbox y t), nd.seen⟩ (.tick t)).1.st
    L.node.fg.F ∈ L.node.fg.tree →
    ∃ choice h Pr, (Node.acProposal L.node t).2.2 = some (choice, h) ∧
      Pr ∈ L.node.fg.tree ∧ eraseBlock Pr = choice.head ∧ B.parent = some Pr.root ∧
      B.fgPayload = L.node.fg.proposalAttestations choice.head := by
  intro t y P nd L hF
  obtain ⟨htick, o, ho, it, hm, _, hbeacon⟩ := hB
  obtain ⟨ht, ⟨args, hmem, _⟩, _, _, _⟩ := released_item_propose_read hpos htick ho hm
  obtain ⟨choice, h, Pr, hc, hPr, hd, hparent, hpay⟩ :=
    act_proposal_parent_payload L B.slot hF hmem
  refine ⟨choice, h, Pr, ?_, hPr, hd, ?_, ?_⟩
  · change L.time = t at ht
    rw [← ht]; exact hc
  · exact (congrArg Block.parent hbeacon).trans (congrArg some hparent)
  · exact (congrArg Block.fgPayload hbeacon).trans hpay

private theorem foldLog_cons' {α β γ : Type} (f : β → α → β × List γ)
    (b : β) (x : α) (xs : List α) :
    CallLog.foldLog f b (x :: xs) =
      let a := f b x
      let z := CallLog.foldLog f a.1 xs
      (z.1, a.2 ++ z.2) := by
  have aux (b : β) (pre post : List γ) :
      xs.foldl (fun (r : β × List γ) a => let u := f r.1 a; (u.1, r.2 ++ u.2)) (b, pre ++ post) =
        let z := xs.foldl (fun (r : β × List γ) a => let u := f r.1 a; (u.1, r.2 ++ u.2)) (b, post)
        (z.1, pre ++ z.2) := by
    induction xs generalizing b pre post with
    | nil => rfl
    | cons a xs ih => simp only [List.foldl_cons, List.append_assoc, ih]
  simpa only [CallLog.foldLog, List.foldl_cons, List.nil_append, List.append_nil] using
    aux (f b x).1 (f b x).2 []

private theorem onChain_of_erase (L : Local ep p) {Pr row}
    (hPr : Pr ∈ L.node.fg.tree) (hrow : L.node.fg.OnChain (eraseBlock Pr) row) :
    L.node.fg.OnChain Pr row := by
  obtain ⟨X, hX, hanc, ha⟩ := hrow
  by_cases he : X = eraseBlock Pr
  · subst X
    exact ⟨Pr, hPr, .refl, ha⟩
  · have hh := (Anc.mem hanc he).2
    change L.node.fg.blocks Pr.root = some (eraseBlock Pr) at hh
    change L.node.fg.blocks Pr.root = some Pr at hPr
    rw [hPr] at hh
    exact ⟨X, hX, (Option.some.inj hh) ▸ hanc, ha⟩

private theorem runDutiesLog_cons {W : Type} [Fintype W] {E : Env W}
    (ρ : Model.Run (epbsFamily ep) E) (y : W) (nd : CallLog.EngineNode ep E) (d : Duty)
    (ds : List Duty) :
    CallLog.runDutiesLog ρ y nd (d :: ds) =
      let a := CallLog.dutyStepLog ρ y nd d
      let b := CallLog.runDutiesLog ρ y a.1.1 ds
      ((b.1.1, a.1.2 ++ b.1.2), a.2 ++ b.2) := by
  unfold CallLog.runDutiesLog
  rw [foldLog_cons']
  dsimp only
  let f (n : CallLog.EngineNode ep E × List (protoOf (epbsFamily ep) E).Object) (d : Duty) :
      (CallLog.EngineNode ep E × List (protoOf (epbsFamily ep) E).Object) ×
        List (LogEntry (params nd.st)) :=
    let a := CallLog.dutyStepLog ρ y n.1 d
    ((a.1.1, n.2 ++ a.1.2), a.2)
  have h (u : CallLog.EngineNode ep E) (pre post : List (protoOf (epbsFamily ep) E).Object) :
      CallLog.foldLog f (u, pre ++ post) ds =
      let z := CallLog.foldLog f (u, post) ds
      ((z.1.1, pre ++ z.1.2), z.2) := by
    induction ds generalizing u pre post with
    | nil => rfl
    | cons d ds ih => simp only [foldLog_cons', f, List.append_assoc, ih]
  simpa only [List.nil_append, List.append_nil] using
    congrArg (fun z => (z.1, (CallLog.dutyStepLog ρ y nd d).2 ++ z.2))
      (h (CallLog.dutyStepLog ρ y nd d).1.1 (CallLog.dutyStepLog ρ y nd d).1.2 [])


open Goldilocks in
/-- The tick that releases a proposal logs its tick duty first; the FG store after that
duty, read by the proposal duty, is the store before the matching log index. -/
private theorem proposal_store_index {i : Nat} {B : Beacon (Fintype.card V)}
    (hB : Proposed ep r i B) :
    let t : Time := 4 * r.1.ΔAC * B.slot
    let y := r.2.key B.proposer
    let P := protoOf (epbsFamily ep) r.1
    let nd := r.2.stateBefore i y
    let L := (r.2.dutyStep y ⟨P.clock nd.st t (mempool r.2.inbox y t), nd.seen⟩ (.tick t)).1.st
    ∃ pp, fgBeforeCall r y i pp = L.node.fg := by
  intro t y P nd L
  obtain ⟨htick, o, ho, -⟩ := hB
  let start : CallLog.EngineNode ep r.1 := ⟨P.clock nd.st t (mempool r.2.inbox y t), nd.seen⟩
  by_cases hw : r.1.awake y t = true
  · let a := CallLog.dutyStepLog r.2 y start (.tick t)
    obtain ⟨rest, hlog⟩ : ∃ rest, eventLog r y i = a.2 ++ rest := by
      unfold eventLog
      rw [htick]
      dsimp only
      rw [ite_eq_left rfl]
      unfold CallLog.tickLog
      dsimp only
      rw [ite_eq_left hw]
      obtain ⟨post, hds⟩ : ∃ post, P.duties t = .tick t :: post := ⟨_, rfl⟩
      have key : (CallLog.runDutiesLog r.2 y start (P.duties t)).2 =
          a.2 ++ (CallLog.runDutiesLog r.2 y a.1.1 post).2 := by
        rw [hds]
        exact congrArg Prod.snd (runDutiesLog_cons r.2 y start (.tick t) post)
      exact ⟨(CallLog.runDutiesLog r.2 y a.1.1 post).2 ++ (CallLog.releaseAllLog r.2 y none
        (CallLog.runDutiesLog r.2 y start (P.duties t)).1.1
        (gossipCandidates P (CallLog.runDutiesLog r.2 y start (P.duties t)).1.1.st t)).2, by
          change (CallLog.runDutiesLog r.2 y start (P.duties t)).2 ++ _ = _
          rw [key, List.append_assoc]⟩
    refine ⟨a.2.length, ?_⟩
    unfold fgBeforeCall Reads.atCut
    rw [hlog, List.take_left]
    have h := dutyStepLog_replay r.2 y start (.tick t)
    rw [CallLog.dutyStepLog_state] at h
    have hs : start.st.node.fg = (r.2.stateBefore i y).st.node.fg := rfl
    rw [hs] at h
    convert h using 2
    funext st e
    rcases e with ⟨o, c, pre, post⟩
    cases c with
    | ac ℓ => rfl
    | fg l =>
      cases l with
      | block B accepted => cases accepted <;> rfl
      | attest B a => rfl
      | attestation a => rfl
  · exfalso
    unfold Model.Run.releasesAt at ho
    rw [htick] at ho
    change o ∈ (r.2.tick nd y t).2 at ho
    rw [← CallLog.tickLog_state] at ho
    unfold CallLog.tickLog at ho
    simp [hw] at ho

set_option backward.isDefEq.respectTransparency false in
private theorem tick_proposal_log {i s : Nat} {y : V}
    (he : r.2.events[i]? = some (.tick y (slotStart r s)))
    (hwake : r.1.awake y (slotStart r s) = true)
    (hsel : r.2.ownKey y ∈ r.2.sel (.proposer s))
    (hds : (protoOf (epbsFamily ep) r.1).duties (slotStart r s) =
      [.tick (slotStart r s), .propose s, .receive (slotStart r s), .release, .attest, .retry]) :
    let t := slotStart r s
    let P := protoOf (epbsFamily ep) r.1
    let nd := r.2.stateBefore i y
    let start : CallLog.EngineNode ep r.1 :=
      ⟨P.clock nd.st t (mempool r.2.inbox y t), nd.seen⟩
    let a := CallLog.dutyStepLog r.2 y start (.tick t)
    ∃ log, eventLog r y i = a.2 ++ (CallLog.actLog a.1.1.st (.propose s)).2 ++ log := by
  intro t P nd start a
  unfold eventLog
  rw [he]
  simp only [↓reduceIte]
  unfold CallLog.tickLog
  dsimp only
  rw [ite_eq_left hwake, hds, runDutiesLog_cons r.2 y start]
  dsimp only
  rw [runDutiesLog_cons r.2 y a.1.1]
  dsimp only
  have hb : ∃ log, (CallLog.dutyStepLog r.2 y a.1.1 (.propose s)).2 =
      (CallLog.actLog a.1.1.st (.propose s)).2 ++ log := by
    unfold CallLog.dutyStepLog
    dsimp only
    rw [ite_eq_left (show r.2.ownKey y ∈ r.2.sel (P.role (.propose s)) from hsel)]
    exact ⟨_, rfl⟩
  obtain ⟨log, hlog⟩ := hb
  simp only [hlog, List.append_assoc]
  exact ⟨_, rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- **The logged proposal call of an honest proposal.** The proposing event logs, at the index
right after its `.tick` duty, the AC `.proposal` call on the proposal read: it reads that
state's AC state and frame, and the FG store before it is the read's store. -/
theorem proposal_call_logged {i : Nat} {B : Beacon (Fintype.card V)} (hB : Proposed ep r i B)
    (hpos : 0 < B.slot) :
    let y := r.2.key B.proposer
    let L := proposalRead ep r i y (slotStart r B.slot)
    ∃ pp e, (eventLog r y i)[pp]? = some e ∧
      e.cut = .ac ⟨.proposal, Goldilocks.Node.frame L.node, []⟩ ∧ e.acPre = L.node.ac ∧
      fgBeforeCall r y i pp = L.node.fg := by
  intro y L
  obtain ⟨htick, o, ho, it, hm, -⟩ := hB
  obtain ⟨hwake, hds, hsel⟩ := released_item_propose_selected hpos htick ho hm
  obtain ⟨log, hlog⟩ := tick_proposal_log (s := B.slot) htick hwake hsel hds
  let t := slotStart r B.slot
  let P := protoOf (epbsFamily ep) r.1
  let nd := r.2.stateBefore i y
  let start : CallLog.EngineNode ep r.1 := ⟨P.clock nd.st t (mempool r.2.inbox y t), nd.seen⟩
  let a := CallLog.dutyStepLog r.2 y start (.tick t)
  have hL : a.1.1.st = L := by
    change (CallLog.dutyStepLog r.2 y start (.tick t)).1.1.st = L
    rw [CallLog.dutyStepLog_state]
    rfl
  refine ⟨a.2.length, ⟨.duty (.propose B.slot),
    .ac ⟨.proposal, Goldilocks.Node.frame L.node, []⟩, L.node.ac,
    (Goldilocks.Node.acProposal L.node L.time).1.ac⟩, ?_, rfl, rfl, ?_⟩
  · rw [hlog, List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self]
    rw [hL]
    unfold CallLog.actLog
    dsimp only
    split <;> simp [CallLog.entries, Goldilocks.Node.acProposal]
  · unfold fgBeforeCall Reads.atCut
    rw [hlog, List.append_assoc, List.take_left]
    have h := dutyStepLog_replay r.2 y start (.tick t)
    rw [CallLog.dutyStepLog_state] at h
    have hs : start.st.node.fg = (r.2.stateBefore i y).st.node.fg := rfl
    rw [hs] at h
    convert h using 2
    case e'_3 => rfl
    funext st e
    rcases e with ⟨o, c, pre, post⟩
    cases c with
    | ac ℓ => rfl
    | fg l =>
      cases l with
      | block B accepted => cases accepted <;> rfl
      | attest B a => rfl
      | attestation a => rfl

set_option backward.isDefEq.respectTransparency false in
/-- **The parent of an honest proposal is the head of its logged proposal call**: the
proposing event logs a `.proposal` call returning a duty head, and the proposal's parent is a
block of the store before that call whose erasure is the head. The FG payload is that store's
proposal attestations for the head as the walk returns it (erased), which can differ from those
for the stored parent in the on-chain filter. -/
theorem proposal_parent_logged {i : Nat} {B : Beacon (Fintype.card V)} (hB : Proposed ep r i B)
    (hpos : 0 < B.slot) :
    let y := r.2.key B.proposer
    ∃ pp e ℓ choice h Pr, (eventLog r y i)[pp]? = some e ∧ e.cut = .ac ℓ ∧
      ℓ.call = .proposal ∧
      ((epbsAC (Family.params (Reads.atCut r y i))).proposal e.acPre ℓ.frame
        (evtTime r i)).2 = some (choice, h) ∧
      Pr ∈ (fgBeforeCall r y i pp).tree ∧ eraseBlock Pr = choice.head ∧
      B.parent = some Pr.root ∧
      B.fgPayload = (fgBeforeCall r y i pp).proposalAttestations (eraseBlock Pr) := by
  intro y
  obtain ⟨pp, e, he, hc, hpre, hfg⟩ := proposal_call_logged hB hpos
  have hreach := reachable_fgBeforeCall (r := r) y i pp
  have hF := (Store.cache_invariants _ _ _ _ hreach).1
  rw [hfg] at hF
  obtain ⟨choice, h, Pr, hch, hPr, hd, hparent, hpay⟩ :=
    proposed_parent_payload_at_read hB hpos hF
  have hti : evtTime r i = slotStart r B.slot := by
    simp [evtTime, Model.Run.cutTime, hB.1, Model.Event.time, slotStart]
  refine ⟨pp, e, _, choice, h, Pr, he, hc, rfl, ?_, hfg ▸ hPr, hd, hparent, ?_⟩
  · rw [hpre, hti]
    exact hch
  · rw [hfg, hd]
    exact hpay

private theorem onChain_erase_store {sp : Goldilocks.AC.ACParams}
    {st : Store sp.toParams (epbsAC sp).Payload} {Pr : Beacon sp.n} {row}
    (hPr : Pr ∈ st.tree) (hrow : st.OnChain (eraseBlock Pr) row) : st.OnChain Pr row := by
  obtain ⟨X, hX, hanc, ha⟩ := hrow
  by_cases he : X = eraseBlock Pr
  · subst X
    exact ⟨Pr, hPr, .refl, ha⟩
  · have hh := (Anc.mem hanc he).2
    change st.blocks Pr.root = some (eraseBlock Pr) at hh
    change st.blocks Pr.root = some Pr at hPr
    rw [hPr] at hh
    exact ⟨X, hX, (Option.some.inj hh) ▸ hanc, ha⟩

open Goldilocks in
/-- An erased head that is not itself the held block carries nothing on its chain: the store
holds the raw block at that root, so the erased block is not in the tree. -/
theorem not_onChain_erase_of_ne {sp : Goldilocks.AC.ACParams}
    {st : Store sp.toParams (epbsAC sp).Payload} {Pr : Beacon sp.n} {row}
    (hPr : Pr ∈ st.tree) (hne : eraseBlock Pr ≠ Pr) : ¬ st.OnChain (eraseBlock Pr) row := by
  rintro ⟨X, hX, hanc, -⟩
  have hmem : eraseBlock Pr ∈ st.tree := by
    by_cases he : X = eraseBlock Pr
    · exact he ▸ hX
    · exact (Anc.mem hanc he).2
  change st.blocks Pr.root = some (eraseBlock Pr) at hmem
  change st.blocks Pr.root = some Pr at hPr
  rw [hPr] at hmem
  exact hne (Option.some.inj hmem).symm

private theorem root_injOn {P : Goldilocks.Params} {ACP : Type} (st : Store P ACP) :
    Set.InjOn Block.root st.tree := by
  intro X hX Y hY h
  change st.blocks X.root = some X at hX
  change st.blocks Y.root = some Y at hY
  rw [h, hY] at hX
  exact (Option.some.inj hX).symm

open Goldilocks in
/-- **The anchor's height at its own acceptance.** At the proposal's own acceptance event,
the actual parent `Pr` read by the proposal call carries the bound: the anchor reaches
`H + 2` if `Pr` already has it, or if `Pr` is at `H + 1`, its entry is a full FG timeout
old, and a quorum of rows for that entry was processed at earlier events. -/
theorem anchor_height_of_parent_rows {i : Nat} {B : Beacon (Fintype.card V)} (H : Nat)
    (hB : Proposed ep r i B) (hpos : 0 < B.slot)
    (ha : AcceptAt r (r.2.key B.proposer) i B) :
    let y := r.2.key B.proposer
    ∃ pp Pr, B.parent = some Pr.root ∧ Pr ∈ (fgBeforeCall r y i pp).tree ∧
      let st := fgBeforeCall r y i pp
      (H + 2 ≤ (st.σ Pr.root).h ∨
        (H + 1 ≤ (st.σ Pr.root).h ∧ (st.σ Pr.root).ThSlot + ep.timeout ≤ B.slot ∧
          ∃ S : Finset (Fin (Fintype.card V)),
            (Family.params (Reads.atCut r y i)).toParams.fg.q ≤ S.card ∧
            ∀ v ∈ S, ∃ (a : FG.Att (Fintype.card V)) (k : Nat), a.val = v ∧
              a.h = (st.σ Pr.root).h ∧ a.T = (st.σ Pr.root).Th ∧ k < i ∧
              ProcessAttAt r y k a)) →
      H + 2 ≤ ((Reads.atCut r y (i + 1)).node.fg.σ B.root).h := by
  intro y
  obtain ⟨pp, hpp⟩ := proposal_store_index hB
  have hreach := reachable_fgBeforeCall (r := r) y i pp
  have hF := (Store.cache_invariants _ _ _ _ hreach).1
  rw [hpp] at hF
  obtain ⟨choice, h, Pr, -, hPr, hd, hparent, hpay⟩ := proposed_parent_payload_at_read hB hpos hF
  rw [← hpp] at hPr hpay
  refine ⟨pp, Pr, hparent, hPr, ?_⟩
  intro st hcase
  let st' := (Reads.atCut r y (i + 1)).node.fg
  have hsub := (fgBeforeCall_tree_bounds (r := r) y i pp).2
  have hreach' := reachable_atCut (r := r) y (i + 1)
  have hPr' : Pr ∈ st'.tree := hsub hPr
  have hσ : st'.σ Pr.root = st.σ Pr.root :=
    (ProtocolBlocks.σ_eq_of_mem hreach hreach' (root_injOn st') hsub (fun _ h => h) hPr hPr').symm
  have hroot : choice.head.root = Pr.root := by rw [← hd]; rfl
  apply accepted_height_of_parent_or_rows ha hparent hPr'
  rw [hσ]
  rcases hcase with hhigh | ⟨hlow, hage, S, hS, hrows⟩
  · exact Or.inl hhigh
  refine Or.inr ⟨hlow, hage, S, hS, fun v hv => ?_⟩
  obtain ⟨a, k, hav, hah, haT, hk, hproc⟩ := hrows v hv
  refine ⟨a, hav, hah, haT, ?_⟩
  have hpool := mem_atts_of_processed (p := pp) hk hproc
  by_cases hon : st.OnChain choice.head a
  · right
    obtain ⟨X, hX, hanc, hX'⟩ := onChain_erase_store hPr (by rw [hd]; exact hon)
    exact ⟨X, hsub hX, hanc.mono hsub, hX'⟩
  · left
    rw [hpay]
    refine List.mem_filter.mpr ⟨hpool, ?_⟩
    simp only [decide_eq_true_eq]
    refine ⟨?_, hon⟩
    rw [hroot]
    exact Or.inl ⟨hah, haT⟩

/-- Signed-row service delivers a row to a later call strictly before it, as an
earlier processing event of the receiver. -/
theorem served_row_processed {g z : Time} (hnet : NetService r g z) {x y : V} {j i : Nat}
    {row : Goldilocks.FG.Att (Fintype.card V)}
    (hx : r.2.point.HonestAt x (evtTime r j)) (hs : SignAt r x j row)
    (hy : r.2.point.HonestAt y (evtTime r i)) (hi : IsCall r y i) (hiz : evtTime r i ≤ z)
    (hd : deadline r y i (max (evtTime r j) g) r.1.ΔFG ≤ evtTime r i) :
    ∃ k < i, ProcessAttAt r y k row := by
  obtain ⟨k, hki, hproc, htime⟩ := hnet.signedRow x j row hx hs y i hy hi hiz hd
  exact ⟨k, lt_of_le_of_ne hki fun h => (h ▸ htime).not_ge hd, hproc⟩

/-- **High targets are comparable with the carrier** (supplier interface, not a
correctness premise; definitionally the Joint lane's `HonestTargetsOnLineBefore`). Every FG
attestation released before event `k` by a horizon-honest sender at a height above `H`
targets a block comparable with `P` in every store holding both. -/
def HighTargetsOnLine (r : (epbsSystem ep V).Run) (H : Nat) (P : Beacon (Fintype.card V))
    (k : Nat) : Prop :=
  ∀ j < k, ∀ w t o, r.2.SendsAt w j t → o ∈ r.2.releasesAt j →
    r.2.point.HonestAt w r.2.horizon →
    ∀ a : Goldilocks.FG.Att (Fintype.card V), o.msg = .data (.fg a) → H < a.h →
      ∀ z i, i ≤ r.2.events.length → let st := (Reads.atCut r z i).node.fg
        ∀ X ∈ st.tree, X.root = a.T → ∀ Y ∈ st.tree, Y.root = P.root → st.Anc X Y ∨ st.Anc Y X

theorem highTargetsOnLine_iff (r : (epbsSystem ep V).Run) (H : Nat)
    (P : Beacon (Fintype.card V)) (k : Nat) : HighTargetsOnLine r H P k ↔
      ∀ j < k, ∀ w t o, r.2.SendsAt w j t → o ∈ r.2.releasesAt j →
        r.2.point.HonestAt w r.2.horizon →
        ∀ a : Goldilocks.FG.Att (Fintype.card V), o.msg = .data (.fg a) → H < a.h →
          ∀ z i, i ≤ r.2.events.length → let st := (Reads.atCut r z i).node.fg
            ∀ X ∈ st.tree, X.root = a.T → ∀ Y ∈ st.tree, Y.root = P.root →
              st.Anc X Y ∨ st.Anc Y X := Iff.rfl

open Goldilocks in
/-- The finality pair of a client signature names a self-entry ancestor of the signed
entry, at the pair's height (G0.2 (h)). -/
theorem fin_pair_entry_of_attest {P : Goldilocks.Params} {ACP : Type} {acp₀ : ACP}
    {st : Store P ACP} (hr : st.Reachable acp₀) {Λ Λ' : FG.Record} {k : Fin P.n}
    {src : NodeBlock P ACP} {a : FG.Att P.n} (hatt : st.attest Λ k src = some (a, Λ'))
    {h T : Nat} (hfin : a.fin = some (h, T)) :
    ∃ J ∈ st.tree, ∃ E ∈ st.tree, E.root = a.T ∧ (st.σ E.root).h = a.h ∧ st.Anc J E ∧
      J.root = T ∧ (st.σ J.root).h = h ∧ (st.σ J.root).Th = J.root := by
  obtain ⟨E, hE, hEr, hET⟩ := ProtocolBlocks.source_entry hr src
  unfold Store.attest at hatt
  obtain ⟨-, -, hah, haT, hfp, -⟩ := FG.Record.createAtt_some hatt
  rw [← hEr] at hfp hah haT
  rw [hfin] at hfp
  obtain ⟨hJ, hpend⟩ := ProtocolBlocks.chain_pairs_entry hr hE
  unfold FG.Record.finalityPair at hfp
  split_ifs at hfp with hb
  · simp only [Option.some.injEq, Prod.mk.injEq] at hfp
    obtain ⟨rfl, rfl⟩ := hfp
    obtain ⟨Z, hZ, hZE, hZr, hZh, hZT⟩ := hJ hb.1
    exact ⟨Z, hZ, E, hE, by rw [haT, hET], hah.symm, hZE, hZr, hZh, hZT⟩
  · rcases FG.Record.foldl_newest_mem_or_initial hfp.symm with h' | h'
    · cases h'
    · obtain ⟨Z, hZ, hZE, hZr, hZh, hZT⟩ := hpend _ (List.mem_filter.1 h').1
      exact ⟨Z, hZ, E, hE, by rw [haT, hET], hah.symm, hZE, hZr, hZh, hZT⟩

section Entries

open Goldilocks

variable {P : Goldilocks.Params} {ACP : Type} {acp₀ : ACP} {st : Store P ACP}

/-- Two comparable self-entries of one height are the same block. -/
theorem self_entry_eq_of_anc (hr : st.Reachable acp₀) {E J : NodeBlock P ACP}
    (hE : E ∈ st.tree) (hJ : J ∈ st.tree) (hEs : (st.σ E.root).Th = E.root)
    (hJs : (st.σ J.root).Th = J.root) (hh : (st.σ E.root).h = (st.σ J.root).h)
    (hc : st.Anc E J ∨ st.Anc J E) : E = J := by
  have hinj := (Store.accepted_tree P ACP acp₀ st hr).2.1.1
  rcases hc with h | h
  · have hT := Healing.Th_eq_of_anc hr h hh.symm
    exact hinj hE hJ (by rw [← hEs, ← hJs, hT])
  · have hT := Healing.Th_eq_of_anc hr h hh
    exact hinj hE hJ (by rw [← hEs, ← hJs, hT])

/-- **The entry of one height on a block's line.** A self-entry comparable with `W` at the
height of a self-entry `E ⪯ W` is `E`. -/
theorem entry_eq_of_comparable (hr : st.Reachable acp₀) {E X W : NodeBlock P ACP}
    (hE : E ∈ st.tree) (hX : X ∈ st.tree) (_hW : W ∈ st.tree) (hEW : st.Anc E W)
    (hEs : (st.σ E.root).Th = E.root) (hXs : (st.σ X.root).Th = X.root)
    (hh : (st.σ X.root).h = (st.σ E.root).h) (hc : st.Anc X W ∨ st.Anc W X) : X = E := by
  have hcoh := (Store.accepted_tree P ACP acp₀ st hr).2.1
  rcases hc with h | h
  · exact self_entry_eq_of_anc hr hX hE hXs hEs hh (Anc.total hcoh h hEW)
  · have h1 := Healing.h_le_of_store_anc hr hEW
    have h2 := Healing.h_le_of_store_anc hr h
    have hWX : (st.σ X.root).h = (st.σ W.root).h := by omega
    have hEW' : (st.σ W.root).h = (st.σ E.root).h := by omega
    have hinj := (Store.accepted_tree P ACP acp₀ st hr).2.1.1
    refine hinj hX hE ?_
    rw [← hXs, ← hEs, Healing.Th_eq_of_anc hr h hWX,
      Healing.Th_eq_of_anc hr hEW hEW']

/-- A self-entry below a block comparable with `W` is the entry of its height on `W`'s line,
when that height is at most `W`'s and `W`'s line has a self-entry `E` there. -/
theorem entry_eq_of_below_comparable (hr : st.Reachable acp₀) {E J X W : NodeBlock P ACP}
    (hE : E ∈ st.tree) (hJ : J ∈ st.tree) (hW : W ∈ st.tree)
    (hEW : st.Anc E W) (hJX : st.Anc J X)
    (hEs : (st.σ E.root).Th = E.root) (hJs : (st.σ J.root).Th = J.root)
    (hh : (st.σ J.root).h = (st.σ E.root).h) (hc : st.Anc X W ∨ st.Anc W X) : J = E := by
  have hcoh := (Store.accepted_tree P ACP acp₀ st hr).2.1
  refine entry_eq_of_comparable hr hE hJ hW hEW hEs hJs hh ?_
  rcases hc with h | h
  · exact Or.inl (hJX.trans h)
  · exact Anc.total hcoh hJX h

end Entries

open Goldilocks in
/-- A store before a call of an event is contained, with the same chain states, in every
later event cut. -/
theorem fgBeforeCall_sub_atCut {y : V} {k q c : Nat} (hkc : k < c) :
    (fgBeforeCall r y k q).tree ⊆ (Reads.atCut r y c).node.fg.tree ∧
    ∀ X ∈ (fgBeforeCall r y k q).tree,
      (Reads.atCut r y c).node.fg.σ X.root = (fgBeforeCall r y k q).σ X.root := by
  have hsub : (fgBeforeCall r y k q).tree ⊆ (Reads.atCut r y c).node.fg.tree := fun X hX =>
    held_atCut_mono (r := r) y hkc ((fgBeforeCall_tree_bounds (r := r) y k q).2 hX)
  refine ⟨hsub, fun X hX => ?_⟩
  exact (ProtocolBlocks.σ_eq_of_mem (reachable_fgBeforeCall (r := r) y k q)
    (reachable_atCut (r := r) y c) (root_injOn _) hsub (fun _ h => h) hX (hsub hX)).symm

open Goldilocks in
/-- A logged signature names a self-entry of the signer's store before the attempt, at the
signed height. -/
theorem signAt_self_entry {x : V} {k : Nat} {a : FG.Att (Fintype.card V)} (hs : SignAt r x k a) :
    ∃ q X, X ∈ (fgBeforeCall r x k q).tree ∧ X.root = a.T ∧
      ((fgBeforeCall r x k q).σ X.root).h = a.h ∧
      ((fgBeforeCall r x k q).σ X.root).Th = X.root := by
  obtain ⟨q, Φ, E, -, -, -, hah, haT⟩ := signAt_report hs
  obtain ⟨X, hX, hXr, hXs⟩ := ProtocolBlocks.source_entry (reachable_fgBeforeCall (r := r) x k q) E
  refine ⟨q, X, hX, ?_, ?_, hXs⟩
  · rw [haT, ← hXr, hXs]
  · rw [hah, ← hXr]

open Goldilocks in
/-- A logged signature is the client's answer on the store before its attempt. -/
theorem signAt_attest {x : V} {k : Nat} {a : FG.Att (Fintype.card V)} (hs : SignAt r x k a) :
    ∃ q < (eventLog r x k).length, ∃ B Λ', (fgBeforeCall r x k q).attest
      (Reads.atCut r x k).node.record (Reads.atCut r x k).key B = some (a, Λ') := by
  obtain ⟨q, Φ, E, -, ⟨e, he, hc⟩, hfg, -⟩ := signAt_report hs
  have hans := attest_entry_answer he hc
  rw [hfg] at hans
  cases hx : (fgBeforeCall r x k q).attest (Reads.atCut r x k).node.record
    (Reads.atCut r x k).key E with
  | none => rw [hx] at hans; cases hans
  | some z =>
    rw [hx] at hans
    obtain ⟨a', Λ'⟩ := z
    simp only [Option.map_some] at hans
    obtain rfl := Option.some.inj hans
    exact ⟨q, by have := (List.getElem?_eq_some_iff.mp he).1; omega, E, Λ', hx⟩

open Goldilocks in
/-- The finality pair of a logged signature names a self-entry below the signed entry, in the
signer's store before the attempt. -/
theorem signAt_fin_entry {x : V} {k : Nat} {a : FG.Att (Fintype.card V)} (hs : SignAt r x k a)
    {h T : Nat} (hfin : a.fin = some (h, T)) :
    ∃ q, ∃ J ∈ (fgBeforeCall r x k q).tree, ∃ X ∈ (fgBeforeCall r x k q).tree,
      X.root = a.T ∧ ((fgBeforeCall r x k q).σ X.root).h = a.h ∧
      (fgBeforeCall r x k q).Anc J X ∧ J.root = T ∧
      ((fgBeforeCall r x k q).σ J.root).h = h ∧ ((fgBeforeCall r x k q).σ J.root).Th = J.root := by
  obtain ⟨q, Φ, E, -, ⟨e, he, hc⟩, hfg, -⟩ := signAt_report hs
  have hans := attest_entry_answer he hc
  rw [hfg] at hans
  obtain ⟨Λ', hatt⟩ : ∃ Λ', (fgBeforeCall r x k q).attest (Reads.atCut r x k).node.record
      (Reads.atCut r x k).key E = some (a, Λ') := by
    cases hx : (fgBeforeCall r x k q).attest (Reads.atCut r x k).node.record
      (Reads.atCut r x k).key E with
    | none => rw [hx] at hans; cases hans
    | some z =>
      rw [hx] at hans
      obtain ⟨a', Λ'⟩ := z
      cases Option.some.inj hans
      exact ⟨Λ', rfl⟩
  exact ⟨q, fin_pair_entry_of_attest (reachable_fgBeforeCall (r := r) x k q) hatt hfin⟩

open Goldilocks in
/-- A horizon-honest signature above `H` whose finality pair is at height `h` names, in that
pair, the entry `E` of height `h` on the carrier's line, read in a later cut of the signer
that holds `E ⪯ Q`. -/
theorem fin_pair_on_line {H : Nat} {Q : Beacon (Fintype.card V)} {K : Nat}
    (hT : HighTargetsOnLine r H Q K) {x : V} (hx : r.2.point.HonestAt x r.2.horizon)
    {k c' : Nat} (hkK : k < K) (hkc : k < c') (hc' : c' ≤ r.2.events.length)
    {a : FG.Att (Fintype.card V)} (hs : SignAt r x k a) (hah : H < a.h) {h T : Nat}
    (hfin : a.fin = some (h, T)) {E : Beacon (Fintype.card V)}
    (hQ : Q ∈ (Reads.atCut r x c').node.fg.tree) (hE : E ∈ (Reads.atCut r x c').node.fg.tree)
    (hEQ : (Reads.atCut r x c').node.fg.Anc E Q)
    (hEs : ((Reads.atCut r x c').node.fg.σ E.root).Th = E.root)
    (hEh : ((Reads.atCut r x c').node.fg.σ E.root).h = h) : T = E.root := by
  let st := (Reads.atCut r x c').node.fg
  have hr := reachable_atCut (r := r) x c'
  obtain ⟨q, J, hJ, X, hX, hXr, -, hJX, hJr, hJh, hJs⟩ := signAt_fin_entry hs hfin
  obtain ⟨hsub, hσ⟩ := fgBeforeCall_sub_atCut (r := r) (y := x) (q := q) hkc
  have hJh' : (st.σ J.root).h = (st.σ E.root).h :=
    ((congrArg FG.ChainState.h (hσ J hJ)).trans hJh).trans hEh.symm
  have hJs' : (st.σ J.root).Th = J.root := (congrArg FG.ChainState.Th (hσ J hJ)).trans hJs
  obtain ⟨t, o, hsend, hrel, hmsg⟩ := signAt_released hs
  have hc := (highTargetsOnLine_iff r H Q K).mp hT k hkK x t o hsend hrel hx a hmsg hah
    x c' hc' X (hsub hX) hXr Q hQ rfl
  have heq := entry_eq_of_below_comparable hr hE (hsub hJ) hQ hEQ (hJX.mono hsub) hEs hJs'
    hJh' hc
  rw [← hJr, heq]

open Goldilocks in
/-- **Honest records above the reset lie on the carrier's line.** Under the high-target cover,
a horizon-honest node's record at a cut `c` has its targets, timeouts and locks at a height
`h` above `H` naming the entry `E` of height `h` on the line of `Q`, measured in a later cut
of the same node that holds `E ⪯ Q`. -/
theorem record_on_line {H : Nat} {Q : Beacon (Fintype.card V)} {K : Nat}
    (hT : HighTargetsOnLine r H Q K) {x : V} (hx : r.2.point.HonestAt x r.2.horizon)
    {c c' : Nat} (hcc : c ≤ c') (hc' : c' ≤ r.2.events.length) (hcK : c ≤ K)
    {E : Beacon (Fintype.card V)}
    (hQ : Q ∈ (Reads.atCut r x c').node.fg.tree) (hE : E ∈ (Reads.atCut r x c').node.fg.tree)
    (hEQ : (Reads.atCut r x c').node.fg.Anc E Q)
    (hEs : ((Reads.atCut r x c').node.fg.σ E.root).Th = E.root)
    (hH : H < ((Reads.atCut r x c').node.fg.σ E.root).h) :
    let Λ := (Reads.atCut r x c).node.record
    let h := ((Reads.atCut r x c').node.fg.σ E.root).h
    (∀ T, (Λ.target h = some T ∨ T ∈ Λ.timeout h) → T = E.root) ∧
      ∀ T, Λ.lock h = some T → T = E.root := by
  intro Λ h
  let st := (Reads.atCut r x c').node.fg
  have hr := reachable_atCut (r := r) x c'
  have cover {k a} (hk : k < c) (hs : SignAt r x k a) (hah : H < a.h) {X}
      (hX : X ∈ st.tree) (hXr : X.root = a.T) : st.Anc X Q ∨ st.Anc Q X := by
    obtain ⟨t, o, hsend, hrel, hmsg⟩ := signAt_released hs
    exact (highTargetsOnLine_iff r H Q K).mp hT k (by omega) x t o hsend hrel hx a hmsg hah
      x c' hc' X hX hXr Q hQ rfl
  obtain ⟨hent, hlock⟩ := record_provenance (r := r) x c
  refine ⟨fun T hTr => ?_, fun T hTr => ?_⟩
  · obtain ⟨k, hk, a, hs, hah, haT⟩ := hent h T hTr
    obtain ⟨q, X, hX, hXr, hXh, hXs⟩ := signAt_self_entry hs
    obtain ⟨hsub, hσ⟩ := fgBeforeCall_sub_atCut (r := r) (y := x) (q := q) (lt_of_lt_of_le hk hcc)
    have hXst := hsub hX
    have hXh' : (st.σ X.root).h = a.h := (congrArg FG.ChainState.h (hσ X hX)).trans hXh
    have hXs' : (st.σ X.root).Th = X.root := (congrArg FG.ChainState.Th (hσ X hX)).trans hXs
    have heq := entry_eq_of_comparable hr hE hXst hQ hEQ hEs hXs' (hXh'.trans hah)
      (cover hk hs (hah ▸ hH) hXst hXr)
    rw [← haT, ← hXr, heq]
  · obtain ⟨k, hk, a, hs, hfin, hlt⟩ := hlock h T hTr
    obtain ⟨q, J, hJ, X, hX, hXr, hXh, hJX, hJr, hJh, hJs⟩ := signAt_fin_entry hs hfin
    obtain ⟨hsub, hσ⟩ := fgBeforeCall_sub_atCut (r := r) (y := x) (q := q) (lt_of_lt_of_le hk hcc)
    have hJh' : (st.σ J.root).h = h := (congrArg FG.ChainState.h (hσ J hJ)).trans hJh
    have hJs' : (st.σ J.root).Th = J.root := (congrArg FG.ChainState.Th (hσ J hJ)).trans hJs
    have heq := entry_eq_of_below_comparable hr hE (hsub hJ) hQ hEQ (hJX.mono hsub) hEs hJs'
      hJh' (cover hk hs (by omega) (hsub hX) hXr)
    rw [← hJr, heq]

open Goldilocks in
/-- **Normalization of a high signature on the carrier's line.** A horizon-honest signature
above `H` whose target is the entry `E`, held with `E ⪯ Q` at any later cut `c'` of the signer,
is a target vote by
the signer's key, and when that entry's previous height is justified above `H` it carries
the finality pair `(hj, J)`. -/
theorem signAt_normal {H : Nat} {Q : Beacon (Fintype.card V)} {K : Nat}
    (hT : HighTargetsOnLine r H Q K) {x : V} (hx : r.2.point.HonestAt x r.2.horizon)
    {k : Nat} {a : FG.Att (Fintype.card V)} (hs : SignAt r x k a) (hkK : k ≤ K)
    {c' : Nat} (hkc : k < c') (hc' : c' ≤ r.2.events.length) {E : Beacon (Fintype.card V)}
    (hQ : Q ∈ (Reads.atCut r x c').node.fg.tree)
    (hE : E ∈ (Reads.atCut r x c').node.fg.tree)
    (hEQ : (Reads.atCut r x c').node.fg.Anc E Q) (hEr : E.root = a.T)
    (hH : H < a.h) :
    let σe := (Reads.atCut r x c').node.fg.σ E.root
    a.val = (Reads.atCut r x k).key ∧ a.timeout = false ∧
      (σe.previousHeightJustified → H < σe.hj → a.fin = some (σe.hj, σe.J)) := by
  intro σe
  let st := (Reads.atCut r x c').node.fg
  have hr := reachable_atCut (r := r) x c'
  obtain ⟨q, -, B, Λ', hatt⟩ := signAt_attest hs
  obtain ⟨hsub, hσ⟩ := fgBeforeCall_sub_atCut (r := r) (y := x) (q := q) hkc
  have hfr := reachable_fgBeforeCall (r := r) x k q
  obtain ⟨X, hX, hXr, hXs⟩ := ProtocolBlocks.source_entry hfr B
  have hatt' := hatt
  unfold Store.attest at hatt'
  rw [← hXr] at hatt'
  obtain ⟨hval, -, hah, haT, hfp, -, hne, -, htimeout⟩ := FG.Record.createAtt_some hatt'
  have hXE : X = E := by
    have hinj := (Store.accepted_tree _ _ _ st hr).2.1.1
    refine hinj (hsub hX) hE ?_
    rw [hEr, haT, hXs]
  subst hXE
  have hσX := hσ X hX
  have hXs' : (st.σ X.root).Th = X.root := (congrArg FG.ChainState.Th hσX).trans hXs
  have hah' : a.h = (st.σ X.root).h := hah.trans (congrArg FG.ChainState.h hσX).symm
  have hon := fun {E'} (hE' : E' ∈ st.tree) (hE'Q : st.Anc E' Q)
      (hE's : (st.σ E'.root).Th = E'.root) (hHE' : H < (st.σ E'.root).h) =>
    record_on_line (r := r) hT hx hkc.le hc' hkK hQ hE' hE'Q hE's hHE'
  refine ⟨hval, ?_, fun hb hhj => ?_⟩
  · rw [← Bool.not_eq_true]
    intro hto
    have hnone : (Reads.atCut r x k).node.record.target a.h ≠ none := by
      intro hn; exact absurd (htimeout.mpr hn) (by simp [hto])
    obtain ⟨T', hT'⟩ := Option.ne_none_iff_exists'.mp hnone
    have := (hon (hsub hX) hEQ hXs' (hah' ▸ hH)).1 T' (Or.inl (by rw [← hah']; exact hT'))
    exact hne (by rw [hT', this, haT, hXs])
  · -- the justified predecessor
    have hb' : ((fgBeforeCall r x k q).σ X.root).previousHeightJustified := by
      rw [← hσX]; exact hb
    have hhj' : 1 ≤ ((fgBeforeCall r x k q).σ X.root).hj := by
      have : ((fgBeforeCall r x k q).σ X.root).hj = σe.hj := by rw [← hσX]
      omega
    obtain ⟨hJe, -⟩ := ProtocolBlocks.chain_pairs_entry hfr hX
    obtain ⟨Z, hZ, hZX, hZr, hZh, hZs⟩ := hJe hhj'
    have hσZ := hσ Z hZ
    have hZst := hsub hZ
    have hZQ : st.Anc Z Q := (hZX.mono hsub).trans hEQ
    have hZs' : (st.σ Z.root).Th = Z.root := (congrArg FG.ChainState.Th hσZ).trans hZs
    have hZh' : (st.σ Z.root).h = σe.hj := by
      rw [show (st.σ Z.root).h = ((fgBeforeCall r x k q).σ Z.root).h from
        congrArg FG.ChainState.h hσZ, hZh]
      exact congrArg FG.ChainState.hj hσX.symm
    obtain ⟨htgt, hlk⟩ := hon hZst hZQ hZs' (hZh' ▸ hhj)
    rw [hZh'] at htgt hlk
    have hJ : σe.J = Z.root := (congrArg FG.ChainState.J hσX).trans hZr.symm
    have hpermit : (Reads.atCut r x k).node.record.permits σe.hj σe.J := by
      refine ⟨?_, ?_, ?_⟩
      · cases ht : (Reads.atCut r x k).node.record.target σe.hj with
        | none => exact Or.inl rfl
        | some T => exact Or.inr (by rw [htgt T (Or.inl ht), hJ])
      · rw [Finset.eq_empty_iff_forall_notMem]
        intro T hTm
        have hTZ := htgt T (Or.inr hTm)
        obtain ⟨k', hk', a', -, -, -, T', hT', hT'ne⟩ :=
          record_timeout_provenance (r := r) x k hTm
        have hT'' := record_target_mono (r := r) x hk'.le hT'
        exact hT'ne ((htgt T' (Or.inl hT'')).trans hTZ.symm)
      · cases hl : (Reads.atCut r x k).node.record.lock σe.hj with
        | none => exact Or.inl rfl
        | some T => exact Or.inr (by rw [hlk T hl, hJ])
    rw [hfp]
    have hσe : (fgBeforeCall r x k q).σ X.root = σe := hσX.symm
    rw [hσe]
    unfold FG.Record.finalityPair
    rw [ite_eq_left_of_eq_true _ _ (eq_true hb), ite_eq_left_of_eq_true _ _ (eq_true hpermit)]

end Consensus.EpbsGoldilocks
