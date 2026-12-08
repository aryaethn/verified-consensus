module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.Agree
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlotRead
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ProposerTally
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.BuilderRelease
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Provenance.Provenance
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Model.Credentials
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Safety
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Frame
import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Entry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput

/-! # The immediate parent split at an A1.1 cast

The proposer's walk at its read state ends at the proposal's parent `B` with the status chosen
there, because no lock refines a node of `B`'s slot before the slot starts. A voter that agrees on
the HEAD scores, both status children and the PTC pools at `B`'s slot, and is FULL-bound exactly
when the proposal binds FULL, chooses the same status at `B`. -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks

section Frame

/-- The height events finalize the old finalization or a pending root. -/
private theorem heightEvents_F (gp : FG.FGParams) (σ : FG.ChainState gp.n) :
    (gp.heightEvents σ).F = σ.F ∨ ∃ p ∈ σ.pending, (gp.heightEvents σ).F = p.2 := by
  obtain ⟨F, hF, σ₁, rfl, hc, hcase⟩ := gp.heightEvents_cases σ
  have hFe : (gp.heightEvents σ).F = F := by
    rcases hcase with ⟨-, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ <;> rw [h] <;> rfl
  rcases hc with ⟨h1, -⟩ | ⟨hm, -⟩
  · exact Or.inl (hFe.trans h1)
  · exact Or.inr ⟨(hF, F), hm, hFe⟩

/-- A state transition finalizes the parent's finalization or one of its pending roots. -/
private theorem transition_F {gp : FG.FGParams} {σ σ' : FG.ChainState gp.n}
    {B : FG.FGBlock gp.n} (h : gp.stateTransition σ B = some σ') :
    σ'.F = σ.F ∨ ∃ p ∈ σ.pending, σ'.F = p.2 := by
  obtain ⟨-, he⟩ := gp.stateTransition_eq_some.1 h
  obtain ⟨f, p, t, hf⟩ := FG.ChainState.foldl_processAtt_eq { σ with s := B.slot } B.atts
  rw [hf] at he
  subst he
  exact heightEvents_F gp _

/-- **The finalized tip of a reachable store is genesis, or below a held block.** -/
private theorem store_F_genesis_or_lt {P : Goldilocks.Params} {ACP : Type} {acp₀ : ACP}
    {st : Goldilocks.Store P ACP} (hr : st.Reachable acp₀) :
    st.F = P.genesisBlock acp₀ ∨ ∃ W ∈ st.tree, st.F.slot < W.slot := by
  obtain ⟨hF, -, -, -, -, -, W, hW, hWF⟩ := Store.cache_invariants P ACP acp₀ st hr
  obtain ⟨-, hcoh, hg, hgW⟩ := Store.accepted_tree P ACP acp₀ st hr
  cases hp : W.parent with
  | none =>
    have hWg : W = P.genesisBlock acp₀ := by
      rcases Relation.ReflTransGen.cases_tail (hgW W hW) with h | ⟨Y, -, hY⟩
      · exact h
      · rw [hY.2.2] at hp; cases hp
    left
    apply hcoh.1 hF hg
    rw [← hWF, hWg]
    change (st.σ P.genesisRoot).F = P.genesisRoot
    rw [hr.σ_genesis]
    rfl
  | some pr =>
    right
    obtain ⟨X, hX, rfl, ht⟩ := hr.step_σ hW hp
    have hXW : X.slot < W.slot := hcoh.2 X hX W hW hp
    obtain ⟨c, hc, hl, hlast, hσ⟩ := Store.chain_state_of_chain P ACP acp₀ st hr X hX
    have hroots := P.fg.mem_roots_of_chainState hσ
    have hanc := Store.anc_of_linked c _ hg hc hl X (by
      rcases hlast with ⟨rfl, rfl⟩ | h
      · rfl
      · simp [List.getLast?_cons, h])
    have hmem : st.F.root ∈ P.fg.roots (c.map Block.fgView) := by
      rw [← hWF]
      rcases transition_F ht with h | ⟨q, hq, h⟩
      · rw [h]; exact hroots.2.2.1
      · rw [h]; exact hroots.2.2.2.2 q hq
    obtain ⟨Y, hY, hYr⟩ : ∃ Y ∈ P.genesisBlock acp₀ :: c, Y.root = st.F.root := by
      simpa [FG.FGParams.roots, Block.fgView, Goldilocks.Params.fg,
        Goldilocks.Params.genesisBlock, eq_comm] using hmem
    have hYt : Y ∈ st.tree := by
      rcases List.mem_cons.1 hY with rfl | h
      exacts [hg, hc _ h]
    rw [← hcoh.1 hYt hF hYr]
    exact ⟨W, hW, lt_of_le_of_lt ((hanc Y hY).slot_le hcoh).1 hXW⟩

variable {sp : Goldilocks.AC.ACParams}

/-- Under the slot bound `c`, a beacon of slot `c` in the viable tree is a viable head. -/
private theorem top_viable_head {c : Nat} {nd : Goldilocks.NodeState (epbsAC sp)}
    (hn : AC.NodeChain nd) (h : AC.LockSlot c nd) {B : Beacon sp.n}
    (hB : B ∈ (eraseFrame (Goldilocks.Node.frame nd)).viableTree
      (eraseFrame (Goldilocks.Node.frame nd)).tree) (hBs : B.slot = c) :
    B ∈ (eraseFrame (Goldilocks.Node.frame nd)).viableHeads := by
  obtain ⟨hr, -, -, -⟩ := AC.nodeChain_iff.mp hn
  obtain ⟨hT, -⟩ := AC.lockSlot_iff.mp h
  have hcoh := (Store.accepted_tree _ _ _ nd.fg hr).2.1
  obtain ⟨⟨B₀, hB₀, rfl⟩, -, W, -, hWv, hBW⟩ := hB
  obtain ⟨W₀, hW₀, rfl, hBW₀⟩ :=
    anc_of_anc_erase (Φ := Goldilocks.Node.frame nd) (fun X hX Y hY he => hcoh.1 hX.1 hY.1 he)
      hB₀ hBW
  have hle := (hBW₀.mono (fun _ h => h.1)).slot_le hcoh
  have hW₀s : W₀.slot ≤ c := hT W₀ hW₀.1
  have : B₀ = W₀ := by
    by_contra hne
    have := hle.2 hne
    change B₀.slot = c at hBs
    omega
  rw [this]
  exact hWv

/-- Under the slot bound `c`, a finalized tip of slot `c` is in the viable tree: it is genesis,
and a block of greatest state height is a viable head above it. -/
private theorem top_F_viable {c : Nat} {nd : Goldilocks.NodeState (epbsAC sp)}
    (hn : AC.NodeChain nd) (h : AC.LockSlot c nd)
    (hFs : (eraseFrame (Goldilocks.Node.frame nd)).F.slot = c) :
    (eraseFrame (Goldilocks.Node.frame nd)).F ∈ (eraseFrame (Goldilocks.Node.frame nd)).viableTree
      (eraseFrame (Goldilocks.Node.frame nd)).tree := by
  obtain ⟨hr, -, -, -⟩ := AC.nodeChain_iff.mp hn
  obtain ⟨hT, -⟩ := AC.lockSlot_iff.mp h
  change nd.fg.F.slot = c at hFs
  rcases store_F_genesis_or_lt hr with hg | ⟨W, hW, hlt⟩
  swap
  · have := hT W hW
    omega
  obtain ⟨-, -, -, -, -, ⟨W, hW, hWh⟩, -⟩ := Store.cache_invariants _ _ _ nd.fg hr
  have hFW : nd.fg.Anc nd.fg.F W := by
    rw [hg]; exact (Store.accepted_tree _ _ _ nd.fg hr).2.2.2 W hW
  have hv : nd.fg.IsViable W := Store.isViable_of_hmax_le hWh.symm.le
  exact ⟨AC.erase_F_mem hr, .refl, eraseBlock W, ⟨W, ⟨hW, hFW⟩, rfl⟩,
    ⟨W, ⟨hW, hFW, hv⟩, rfl⟩, anc_erase (Φ := nd.fg.toFrame) (Goldilocks.Anc.restrict .refl hFW)⟩

/-- A walk tip is its start beacon or a beacon whose PENDING node is in the domain. -/
private theorem headWalk_tip_reached {n : Nat} (Φ : Frame n) (a : Node) (s : Nat)
    (heads votes : Declaration n Node) (ptc : Beacon n → PtcCount n) (dom : Node → Prop)
    (signed : Envelope n → Prop) (fuel : Nat) (B : Beacon n) (initial : Status)
    (hB : B ∈ Φ.tree) :
    let H := headWalk Φ a s heads ptc votes dom signed id fuel B initial
    ∃ C ∈ Φ.tree, C.root = H.root ∧ (C = B ∨ dom ⟨C.root, .pending⟩) := by
  classical
  induction fuel generalizing B initial with
  | zero =>
      rw [headWalk]
      exact ⟨B, hB, rfl, Or.inl rfl⟩
  | succ k ih =>
      rw [headWalk]
      dsimp only
      generalize (if initial = .pending then
        chooseStatus Φ a s B heads (ptc B) dom signed id votes else initial) = st
      split
      · rename_i h
        obtain ⟨C, hC, hr, hs⟩ := ih h.choose .pending h.choose_spec.1.1
        refine ⟨C, hC, hr, Or.inr ?_⟩
        rcases hs with rfl | hs
        · exact h.choose_spec.1.2.1
        · exact hs
      · exact ⟨B, hB, rfl, Or.inl rfl⟩

/-- The proposer walk's tip is its start beacon or reached through its domain, which is the
unrestricted AC domain. -/
private theorem proposer_walk_tip_reached (A : State sp.n) (Φ : Frame sp.n) (t : Time)
    (hF : Φ.F ∈ Φ.tree) {q : Tally sp.n}
    (hq : (AC.walk sp A Φ t true).1.tallies = q :: A.tallies) {a : Node} {dom : Node → Prop}
    (hd : q.walkDomain = some (a, dom)) :
    (∃ C ∈ Φ.tree, C.root = (AC.walk sp A Φ t true).2.1.root ∧
      (C = AC.beacon sp Φ a ∨ dom ⟨C.root, .pending⟩)) ∧
      ∀ x, dom x ↔ AC.domain sp A Φ Φ.tree x := by
  classical
  have key : ∃ a' dom', q.walkDomain = some (a', dom') ∧
      (∀ x, dom' x ↔ AC.domain sp A Φ Φ.tree x) ∧
      (AC.walk sp A Φ t true).2.1 = headWalk Φ a' (sp.slot t) (AC.views sp A Φ t true)
        (AC.splitCount sp A Φ (sp.slot t) true) (AC.views sp A Φ t true) dom' A.holds id
        Φ.tree.ncard (AC.beacon sp Φ a') a'.status := by
    have he := (List.cons.inj hq).1
    subst he
    refine ⟨_, _, rfl, fun x => ?_, rfl⟩
    simp
  obtain ⟨a', dom', hd', hdom, hw⟩ := key
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hd'.symm.trans hd))
  have hStart : AC.beacon sp Φ a' ∈ Φ.tree := by
    unfold AC.beacon
    split
    · rename_i h
      exact h.choose_spec.1
    · exact hF
  refine ⟨?_, hdom⟩
  rw [hw]
  exact headWalk_tip_reached Φ a' _ _ _ _ _ _ _ _ _ hStart

/-- The start beacon of an anchor is the finalized tip or in the viable tree. -/
private theorem anchor_beacon_viable (U : State sp.n) (Φ : Frame sp.n) (t : Time)
    (hroot : Set.InjOn Goldilocks.Block.root Φ.tree) (hF : Φ.F ∈ Φ.tree) :
    AC.beacon sp Φ (AC.anchor sp U Φ t) = Φ.F ∨
      AC.beacon sp Φ (AC.anchor sp U Φ t) ∈ Φ.viableTree Φ.tree := by
  rcases AC.anchor_cases (sp := sp) (A := U) (Φ := Φ) (t := t) with he | ⟨l, hl, he⟩
  · rw [he]
    exact Or.inl (beacon_of_root sp hroot hF rfl)
  · obtain ⟨_, _, _, _, _, _, _, ⟨B₀, hB₀, hr, -⟩, -⟩ := AC.mem_live hl
    rw [← he, beacon_of_root sp hroot hB₀.1 hr]
    exact Or.inr hB₀

end Frame

section Run

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]
variable (r : (epbsSystem ep V).Run)

/-- A refined anchor names a block of the frame. -/
private theorem anchor_root_of_refined {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} (h : (AC.anchor sp A Φ t).status ≠ .pending) :
    ∃ X ∈ Φ.tree, X.root = (AC.anchor sp A Φ t).root := by
  rcases AC.anchor_cases (sp := sp) (A := A) (Φ := Φ) (t := t) with he | ⟨l, hl, he⟩
  · rw [he] at h
    exact (h rfl).elim
  · rw [← he]
    exact AC.live_root hl

/-- **The proposer's read state replays its recorded tally, and its walk names the proposal's
parent and binding.** -/
theorem proposed_read_walk {s i : Nat}
    {C : Beacon (Fintype.card V)} (hCs : C.slot = s + 1) (hC : Proposed ep r i C)
    {qp : Tally (Fintype.card V)}
    (hpq : qp ∈ Reads.talliesAt r (r.2.key C.proposer) i) (hpk : qp.kind = .proposer) :
    let t : Time := 4 * r.1.ΔAC * (s + 1 : Nat)
    let L := proposalRead ep r i (r.2.key C.proposer) t
    let sp := Family.params L
    let A := eraseState L.node.ac
    let Φ := eraseFrame (Goldilocks.Node.frame L.node)
    let w := AC.walk sp A Φ t true
    w.1.tallies = qp :: A.tallies ∧ qp.frame = Φ ∧ qp.time = t ∧ qp.emittedHead = none ∧
      C.parent = some w.2.2.head.root ∧
      C.acPayload.parentPayload = (if w.2.1.status = .full then
        some w.2.2.head.acPayload.bid.digest else none) := by
  intro t L sp A Φ w
  have hpos : 0 < C.slot := by omega
  have hread := proposed_walk_read hC hpos
  rw [hCs] at hread
  obtain ⟨-, q, hq, hw, hk, huniq, hpar, hpay, -, -⟩ := hread
  obtain rfl := huniq qp hpq hpk
  have he := (List.cons.inj hw).1
  have hdom := proposer_tally_domain sp A Φ t hw
  refine ⟨hw, hdom.1, ?_, ?_, hpar, hpay⟩
  · rw [← he]
  · rw [← he]
    rfl

set_option backward.isDefEq.respectTransparency false in
/-- **The recorded proposer tally replays the proposer's read state** (the `WalkInput` conjunct
of A1.1). -/
theorem proposed_read_walkInput {s i : Nat} {C : Beacon (Fintype.card V)}
    (hCs : C.slot = s + 1) (hC : Proposed ep r i C) {qp : Tally (Fintype.card V)}
    (hpq : qp ∈ Reads.talliesAt r (r.2.key C.proposer) i) (hpk : qp.kind = .proposer) :
    WalkInput (Family.params (Reads.atCut r (r.2.key C.proposer) i)) qp true
      (eraseState (proposalRead ep r i (r.2.key C.proposer)
        (4 * r.1.ΔAC * (s + 1 : Nat))).node.ac) := by
  obtain ⟨hw, hfr, htm, hno, -, -⟩ := proposed_read_walk r hCs hC hpq hpk
  have hq' : {qp with emittedHead := none} = qp := by cases qp; simp_all
  unfold WalkInput
  refine Eq.trans ?_ (congrArg (fun x : Tally (Fintype.card V) => x :: _) hq'.symm)
  rw [hfr, htm]
  exact hw

/-- A block of an AC store at a cut whose slot is positive is the beacon of a proposer-signed
item the node has seen, an object delivered to it or released by it before the next event. -/
private theorem held_block_item (v : V) (e : Nat)
    {E : Beacon (Fintype.card V)} {u : Time}
    (hE : (E, u) ∈ (Reads.atCut r v e).node.ac.blocks) (hs : 0 < E.slot) :
    ∃ o i, o.msg = .item i ∧ o.auth = .signed E.proposer (.proposer E.slot) ∧
      E = i.beacon ep.genesisRoot (r.2.hash i) E.proposer ∧
      FGProjection.RunCuts.Src r.2 v e o := by
  obtain ⟨-, -, -, hB⟩ := (Family.seenFrom_iff _ _ _).mp (Family.seenFrom_atCut r v e)
  have hng : E.parent.isSome = true ∨ E.root ≠ ep.genesisRoot := by
    by_contra hc
    push Not at hc
    obtain ⟨hp, hr⟩ := hc
    obtain ⟨hreach, -, -, -⟩ := AC.nodeChain_iff.mp (Family.nodeChain_atCut r v e)
    obtain ⟨X, hX, hXE⟩ := (blockCorrespondence_iff.mp (blockCorrespondence_atCut r v e)).2.1 E u hE
    obtain ⟨-, ⟨hinj, -⟩, hg, -⟩ := Store.accepted_tree _ _ _ _ hreach
    have hXr : X.root = ep.genesisRoot := by
      rw [← hr, ← hXE]; rfl
    have hXg := hinj hX hg (hXr.trans rfl)
    have : E.slot = 0 := by rw [← hXE, hXg]; rfl
    omega
  obtain ⟨o, ho, i, hm, ha, hEi⟩ := hB (E, u) hE hng
  have hheld := FGProjection.RunCuts.held_stateBefore r.2 e v
  exact ⟨o, i, hm, ha, hEi, ((FGProjection.Calls.held_iff.mp hheld).1 o ho).self⟩

/-- The selected signer of a proposer role is unique. -/
private theorem proposer_sel_unique (hv : (epbsSystem ep V).Valid r) {s : Nat}
    {k k' : Fin (Fintype.card V)} (hk : k ∈ r.2.sel (.proposer s))
    (hk' : k' ∈ r.2.sel (.proposer s)) : k = k' := by
  have h := hv.selValid (.proposer s)
  change (r.2.sel (.proposer s)).card = min 1 (Fintype.card V) at h
  exact Finset.card_le_one.mp (h ▸ min_le_left _ _) k hk k' hk'

/-- A proposer-signed item a node's tick releases is signed by a selected key. -/
private theorem released_item_selected {v : V} {o : Wire.Object (Fintype.card V)} {t : Time}
    (hr : r.2.releases v o t) {it : Wire.Item (Fintype.card V)} (hm : o.msg = .item it)
    {k : Fin (Fintype.card V)} {s : Nat} (ha : o.auth = .signed k (Role.proposer s)) :
    k ∈ r.2.sel (.proposer s) := by
  obtain ⟨-, -, i, he, ho⟩ := released_proposer_item_tick hr hm ha
  simp only [Model.Run.releasesAt, he] at ho
  exact r.2.tick_selected _ _ _ ho ha

/-- A positive-slot block held at a cut is the honest proposal of that slot, already released. -/
theorem held_eq_proposal (hv : (epbsSystem ep V).Valid r) {i e : Nat}
    {C : Beacon (Fintype.card V)} (hC : Proposed ep r i C) {v : V}
    {E : Beacon (Fintype.card V)} {u : Time}
    (hE : (E, u) ∈ (Reads.atCut r v e).node.ac.blocks) (hEs : E.slot = C.slot)
    (hpos : 0 < C.slot)
    (hhon : ∀ j < e, ∀ O τ, r.2.events[j]? = some (.deliver v O τ) →
      r.2.key C.proposer ∉ r.2.faultyAt τ) : E = C ∧ i < e := by
  obtain ⟨htick, oC, hoC, it, hmC, haC, hCit⟩ := hC
  have hrC : r.2.releases (r.2.key C.proposer) oC (4 * r.1.ΔAC * C.slot) := ⟨i, Or.inl htick, hoC⟩
  have hselC := released_item_selected r hrC hmC haC
  obtain ⟨o, it', hm, ha, hEi, hsrc⟩ := held_block_item r v e hE (hEs.symm ▸ hpos)
  rw [hEs] at ha
  obtain ⟨k, hk, t, hs, ho, hkey⟩ : ∃ k < e, ∃ t,
      r.2.SendsAt (r.2.key C.proposer) k t ∧ o ∈ r.2.releasesAt k ∧ E.proposer = C.proposer := by
    rcases (FGProjection.RunCuts.src_iff r.2).mp hsrc with
      ⟨j, hj, O, τ, he, hpart⟩ | ⟨j, hj, τ, hsend, hrel⟩
    · have hsel := hv.credentials.2 j v O τ he o hpart _ _ ha
        (fun b hb => by have := hm.symm.trans hb; cases this)
      have hkey := proposer_sel_unique r hv hsel hselC
      rw [hkey] at ha
      obtain ⟨k, hk, t, hs, ho⟩ := FGProjection.RunCuts.signed_part_released r.2 hv
        (Or.inr he) hpart ha (hhon j hj O τ he)
      exact ⟨k, hk.trans_lt hj, t, hs, ho, hkey⟩
    · have hsel := released_item_selected r ⟨j, hsend, hrel⟩ hm ha
      have hkey := proposer_sel_unique r hv hsel hselC
      rw [hkey] at ha
      have hv' := FGProjection.RunCuts.releasesAt_signed r.2 hsend hrel ha
      exact ⟨j, hj, τ, hv' ▸ hsend, hrel, hkey⟩
  rw [hkey] at ha
  have hoo := released_proposer_item_unique hv.nodup ⟨k, hs, ho⟩ hrC hm hmC ha haC
  obtain ⟨_, rfl, he⟩ := released_proposer_item_tick_at hs ho hm ha
  have hki := (hv.nodup.getElem?_inj (List.getElem?_eq_some_iff.mp he).1).mp (he.trans htick.symm)
  refine ⟨?_, hki ▸ hk⟩
  subst hoo
  have hii : it' = it := by rw [hm] at hmC; cases hmC; rfl
  subst hii
  rw [hEi, hCit, hkey]

/-- **No second proposal of the slot at a cast.** Every block of slot `s + 1` in the frame of
a voter's cast is, up to erased payment evidence, the honest proposal `C` of that slot. -/
theorem slot_succ_tree_unique (hv : (epbsSystem ep V).Valid r) {s i j : Nat}
    {C : Beacon (Fintype.card V)} {y : V} (hCs : C.slot = s + 1) (hC : Proposed ep r i C)
    {qy : Tally (Fintype.card V)} (hyq : qy ∈ Reads.talliesAt r y j)
    {h : HeadVote (Fintype.card V)} (hh : qy.emittedHead = some h)
    (hp : r.2.point.HonestAt (r.2.key C.proposer) qy.time) :
    ∀ D ∈ qy.frame.tree, D.slot = s + 1 → eraseBlock D = C := by
  intro D hD hDs
  obtain ⟨ev, hev, hevt⟩ := cast_event r hv hyq hh
  have hhon : ∀ j' < j + 1, ∀ O τ, r.2.events[j']? = some (Model.Event.deliver y O τ) →
      r.2.key C.proposer ∉ r.2.faultyAt τ := by
    intro j' hj' O τ hO hf
    have hle := FGProjection.RunCuts.evTime_mono r.2 hv (Nat.le_of_lt_succ hj')
    rw [FGProjection.RunCuts.evTime_of hO, FGProjection.RunCuts.evTime_of hev, hevt] at hle
    exact hp (r.2.faultyAt_mono hle hf)
  have hCe : eraseBlock C = C := by
    obtain ⟨-, -, -, it, -, -, hCit⟩ := hC
    rw [hCit]; rfl
  obtain ⟨u, hu | hu⟩ := cast_frame_blocks r hv hyq hh D hD
  · rw [(held_eq_proposal r hv hC hu (hDs.trans hCs.symm) (by omega) hhon).1, hCe]
  · exact (held_eq_proposal r hv hC hu (hDs.trans hCs.symm) (by omega) hhon).1

omit [DecidableEq V] in
/-- With its EMPTY child in the domain, the status chosen at the parent split is never
PENDING. -/
private theorem chooseStatus_ne_pending {Φ : Frame (Fintype.card V)} {a : Node} {s : Nat}
    {B : Beacon (Fintype.card V)} {d : Declaration (Fintype.card V) Node}
    {ptc : PtcCount (Fintype.card V)} {dom : Node → Prop}
    {signed : Envelope (Fintype.card V) → Prop} (hs : B.slot = s)
    (hE : dom ⟨B.root, .empty⟩) : chooseStatus Φ a (s+1) B d ptc dom signed id ≠ .pending := by
  classical
  unfold chooseStatus
  have h1 : ¬ s + 1 ≤ B.slot := by omega
  have h2 : s + 1 = B.slot + 1 := by omega
  simp only [h2, ↓reduceIte]
  split_ifs <;> simp_all

set_option backward.isDefEq.respectTransparency false in
/-- **The immediate parent split at an A1.1 cast.** At the deadline cast of a voter agreeing
with the honest proposer on the HEAD scores and on both status children of the proposal's
parent `B`, with PTC pool synchrony at `B`'s slot and no other proposal of the slot in its frame,
the voter's status choice at `B` is the status the proposal binds. -/
theorem proposed_parent_split_eq (hv : (epbsSystem ep V).Valid r) {s i j : Nat}
    {C : Beacon (Fintype.card V)} {y : V} (hCs : C.slot = s + 1) (hC : Proposed ep r i C)
    {qp qy : Tally (Fintype.card V)}
    (hpq : qp ∈ Reads.talliesAt r (r.2.key C.proposer) i) (hpk : qp.kind = .proposer)
    (hyq : qy ∈ Reads.talliesAt r y j) {h : HeadVote (Fintype.card V)}
    (hh : qy.emittedHead = some h)
    (htree : {B ∈ qp.frame.tree | B.slot ≤ s} = {B ∈ qy.frame.tree | B.slot ≤ s})
    {ap dp ay dy} (hpd : qp.walkDomain = some (ap, dp)) (hyd : qy.walkDomain = some (ay, dy))
    {Y : State (Fintype.card V)} :
    let t : Time := 4 * r.1.ΔAC * (s + 1 : Nat)
    let sp := Family.params (Reads.atCut r (r.2.key C.proposer) i)
    let P := eraseState (proposalRead ep r i (r.2.key C.proposer) t).node.ac
    WalkInput sp qy false Y → AC.uniqueProposal sp Y qy.frame (s+1) C →
    (∀ w u, (w, u) ∈ Y.ptc → w.slot = s → u < Goldilocks.AC.freeze sp (s+1) →
      P.ptc.counts w) →
    (∀ w u, (w, u) ∈ P.ptc → w.slot = s → Y.ptc.counts w) →
    r.2.point.HonestAt (r.2.key C.proposer) qy.time →
    ScoreViewAgree C.acPayload.heads qy.heads →
    ∀ B ∈ qp.frame.tree, B.slot = s →
    (dp ⟨B.root, .full⟩ ↔ dy ⟨B.root, .full⟩) → (dp ⟨B.root, .empty⟩ ↔ dy ⟨B.root, .empty⟩) →
    ∀ status, ChildBinds B C status →
    chooseStatus qy.frame ay (s+1) B qy.heads
      (AC.splitCount sp Y qy.frame (s+1) false B) dy Y.holds id = status := by
  intro t sp P hY hProp hFrozen hLive hHon hhead B hB hBs hFull hEmpty status hbind
  have hUnique := slot_succ_tree_unique r hv hCs hC hyq hh hHon
  have hpos : 0 < C.slot := by omega
  obtain ⟨hw, hfr, htm, hno, hpar, hpay⟩ := proposed_read_walk r hCs hC hpq hpk
  have hev : r.2.events[i]? = some (Model.Event.tick (r.2.key C.proposer) t) := by
    have := hC.1
    rw [hCs] at this
    exact this
  obtain ⟨hLS, hNC⟩ := Family.lockSlot_proposalRead r hv rfl hev
  let L := proposalRead ep r i (r.2.key C.proposer) t
  let Φ := eraseFrame (Goldilocks.Node.frame L.node)
  obtain ⟨hreach, -, -, -⟩ := AC.nodeChain_iff.mp hNC
  have hpr : Set.InjOn Goldilocks.Block.root qp.frame.tree := by
    rw [hfr]; exact AC.erase_injOn hreach
  have hF : qp.frame.F ∈ qp.frame.tree := by
    rw [hfr]; exact AC.erase_F_mem hreach
  have hP : WalkInput sp qp true P := proposed_read_walkInput r hCs hC hpq hpk
  obtain ⟨_, _, _, _, _, hyr, _⟩ := walkInput_of_head_cast r hv hyq hh
  have hps : sp.slot qp.time = s + 1 := htm ▸ slot_at_start r L (s+1)
  -- The proposer's walk tip is `B` with the status chosen there.
  have hw' : (AC.walk sp P qp.frame qp.time true).1.tallies = qp :: P.tallies := by
    rw [hfr, htm]; exact hw
  obtain ⟨B', hB', hhd, hBr', hcase⟩ :=
    proposer_walk_tip_status sp P qp.frame qp.time hpr hF hw' hpd
  -- The tip beacon is the proposal's parent `B`.
  have hBB : B' = B := by
    have h1 := hbind.1
    rw [hfr, htm] at hhd
    rw [hpar, hhd] at h1
    exact hpr hB' hB (Option.some.inj h1)
  subst hBB
  -- The anchor of the proposer walk.
  have hap : ap = AC.anchor sp (AC.unlock sp P qp.frame qp.time
      (AC.views sp P qp.frame qp.time true) (sp.slot qp.time - 1)) qp.frame qp.time := by
    have hw'' := hw'
    unfold AC.walk at hw''
    have hd := congrArg Tally.walkDomain (List.cons.inj hw'').1
    rw [hpd] at hd
    exact (congrArg Prod.fst (Option.some.inj hd)).symm
  -- The proposer's EMPTY child of `B` is in its domain: `B` is a viable head of the top slot.
  have hEd : dp ⟨B'.root, .empty⟩ := by
    obtain ⟨⟨C₀, hC₀, hC₀r, hC₀s⟩, hdom⟩ := proposer_walk_tip_reached P qp.frame qp.time hF hw' hpd
    have hCB : C₀ = B' := hpr hC₀ hB' (hC₀r.trans hBr')
    subst hCB
    have hvt : C₀ ∈ qp.frame.viableTree qp.frame.tree := by
      rcases hC₀s with he | hd
      · rw [hap] at he
        rcases anchor_beacon_viable (sp := sp) _ qp.frame qp.time hpr hF with h | h
        · rw [← he] at h
          rw [h, hfr]
          rw [h, hfr] at hBs
          exact top_F_viable hNC hLS hBs
        · rw [← he] at h
          exact h
      · obtain ⟨B₀, hB₀, hr, -⟩ := (hdom _).mp hd
        rw [← hpr hB₀.1 hC₀ hr]
        exact hB₀
    have hvh : C₀ ∈ qp.frame.viableHeads := by
      rw [hfr] at hvt ⊢
      exact top_viable_head hNC hLS hvt hBs
    exact (hdom _).mpr ⟨C₀, hvt, rfl, Or.inr ⟨nofun, Or.inl hvh⟩⟩
  -- A refined anchor at `B` is impossible: refined lock targets name blocks below slot `s`.
  have hst : chooseStatus qp.frame ap (s+1) B' qp.heads
      (AC.splitCount sp P qp.frame (s+1) true B') dp P.holds id = (AC.walk sp P qp.frame qp.time
        true).2.1.status := by
    rcases hcase with ⟨hb, ha, -⟩ | hc
    · exfalso
      rw [hap] at hb ha
      obtain ⟨X, hX, hXr⟩ := anchor_root_of_refined ha
      have hXB := beacon_of_root sp hpr hX hXr
      rw [← hb] at hXB
      have hlt := AC.anchor_unlock_slot_lt hNC hLS qp.time (AC.views sp P qp.frame qp.time true)
        (sp.slot qp.time - 1) (B := X) (by rw [← hfr]; exact hX)
        (by rw [← hfr]; exact hXr) (by rw [← hfr]; exact ha)
      rw [← hXB] at hlt
      omega
    · rw [hc, hps]
  -- The proposal binds exactly the status chosen at `B`.
  rw [hfr, htm] at hst
  have hne := chooseStatus_ne_pending (Φ := Φ) (a := ap) (d := qp.heads)
    (ptc := AC.splitCount sp P Φ (s+1) true B') (signed := P.holds) hBs hEd
  rw [hst] at hne
  have hpay' : C.acPayload.parentPayload =
      (if (AC.walk sp P Φ t true).2.1.status = .full then
        some (AC.walk sp P Φ t true).2.2.head.acPayload.bid.digest else none) := hpay
  rw [hfr, htm] at hhd
  rw [hhd] at hpay'
  have hbinds (st : Status) (hb : ChildBinds B' C st) :
      st = (AC.walk sp P Φ t true).2.1.status := by
    have hp := hb.2.2
    generalize (AC.walk sp P Φ t true).2.1.status = w at hpay' hne ⊢
    cases st <;> cases w <;> simp_all
  have hstat := hbinds status hbind
  -- The voter is FULL-bound exactly when the proposal binds FULL.
  have hbound : AC.fullBound sp Y qy.frame (s + 1) B' ↔ status = .full := by
    constructor
    · rintro ⟨D, hD, hDb⟩
      have hDC := hUnique D hD.1 hD.2.1
      have hDb' : ChildBinds B' (eraseBlock D) .full := hDb
      rw [hDC] at hDb'
      have hDb := hDb'
      exact ((hbinds .full hDb).trans hstat.symm).symm
    · intro hs
      rw [hs] at hbind
      exact ⟨C, hProp, hbind⟩
  have hhead' : ScoreViewAgree qp.heads qy.heads := by
    obtain ⟨_, _, _, hc⟩ := proposed_carrier_views r hC hpos hpq hpk
    rw [← hc]; exact hhead
  rw [hstat]
  rw [hstat] at hbound
  refine walk_parent_split_eq sp hP hY hpd hyd hpr hyr htree hB hBs hhead'
    (tally_proposer_support sp P hP hps) hFull hEmpty (hBs ▸ hFrozen) (hBs ▸ hLive) ?_ hbound hne
  rw [hfr]; exact hst

end Run

end Consensus.EpbsGoldilocks

end
