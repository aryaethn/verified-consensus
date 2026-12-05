module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.ProposalReady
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

/-- **High records lie on the carrier's line** (supplier interface, not a correctness
premise). Every signature through `t` by a node honest at its signing and at the reset cut,
whose height pair or finality pair is at a height `h` above the reset height, names the
entry at `h` of the carrier `Q`'s line, measured in any honest store through `z` that holds
that entry below `Q`. -/
def HighRecordsOnLine (r : (epbsSystem ep V).Run) (g : Time) (Q : Beacon (Fintype.card V))
    (t z : Time) : Prop :=
  ∀ x k (a : Goldilocks.FG.Att (Fintype.card V)),
    r.2.point.HonestAt x (max (resetCut r g) (evtTime r k)) → SignAt r x k a → evtTime r k ≤ t →
    ∀ h T, ((a.h = h ∧ a.T = T) ∨ a.fin = some (h, T)) → resetHeight r g + 1 ≤ h →
    ∀ y j E, HonestCut r y j → r.2.cutTime j ≤ z → E ∈ (Reads.atCut r y j).node.fg.tree →
      Goldilocks.Anc (HonestBlocks r) E Q →
      ((Reads.atCut r y j).node.fg.σ E.root).h = h →
      ((Reads.atCut r y j).node.fg.σ E.root).Th = E.root → T = E.root

theorem highRecordsOnLine_iff (r : (epbsSystem ep V).Run) (g : Time)
    (Q : Beacon (Fintype.card V)) (t z : Time) :
    HighRecordsOnLine r g Q t z ↔
      ∀ x k (a : Goldilocks.FG.Att (Fintype.card V)),
        r.2.point.HonestAt x (max (resetCut r g) (evtTime r k)) → SignAt r x k a →
        evtTime r k ≤ t →
        ∀ h T, ((a.h = h ∧ a.T = T) ∨ a.fin = some (h, T)) → resetHeight r g + 1 ≤ h →
        ∀ y j E, HonestCut r y j → r.2.cutTime j ≤ z → E ∈ (Reads.atCut r y j).node.fg.tree →
          Goldilocks.Anc (HonestBlocks r) E Q →
          ((Reads.atCut r y j).node.fg.σ E.root).h = h →
          ((Reads.atCut r y j).node.fg.σ E.root).Th = E.root → T = E.root := Iff.rfl

end Consensus.EpbsGoldilocks
