module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.Agree
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlotRead
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ProposerTally
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.BuilderRelease
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Provenance.Provenance
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Model.Credentials

/-! # The immediate parent split at an A1.1 cast

The proposer's walk at its read state ends at the proposal's parent `B` with the status chosen
there, because no lock refines a node of `B`'s slot before the slot starts. A voter that agrees on
the HEAD scores, both status children and the PTC pools at `B`'s slot, and is FULL-bound exactly
when the proposal binds FULL, chooses the same status at `B`. -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks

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
    obtain ⟨X, hX, hXE⟩ := (blockCorrespondence_iff.mp (blockCorrespondence_atCut r v e)).2 E u hE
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

/-- **A held block of the slot of an honest proposal is that proposal.** -/
private theorem held_eq_proposal (hv : (epbsSystem ep V).Valid r) {s i e : Nat}
    {C : Beacon (Fintype.card V)} (hCs : C.slot = s + 1) (hC : Proposed ep r i C) {v : V}
    {E : Beacon (Fintype.card V)} {u : Time}
    (hE : (E, u) ∈ (Reads.atCut r v e).node.ac.blocks) (hEs : E.slot = s + 1)
    (hhon : ∀ j < e, ∀ τ, (∃ O, r.2.events[j]? = some (Model.Event.deliver v O τ)) →
      r.2.key C.proposer ∉ r.2.faultyAt τ) : E = C := by
  obtain ⟨htick, oC, hoC, it, hmC, haC, hCit⟩ := hC
  have hrC : r.2.releases (r.2.key C.proposer) oC (4 * r.1.ΔAC * C.slot) := ⟨i, Or.inl htick, hoC⟩
  have hselC := released_item_selected r hrC hmC haC
  obtain ⟨o, i', hm, ha, hEi, hsrc⟩ := held_block_item r v e hE (by omega)
  -- The signer is the slot's unique selected proposer.
  have hkC : E.proposer = C.proposer := by
    rw [hEs, ← hCs] at ha
    apply proposer_sel_unique r hv _ hselC
    rcases (FGProjection.RunCuts.src_iff r.2).mp hsrc with
      ⟨j, -, O, τ, hev, hoO⟩ | ⟨j, -, τ, hsend, hrel⟩
    · exact hv.credentials.2 j v O τ hev o hoO _ _ ha
        (fun b hb => by have := hm.symm.trans hb; cases this)
    · exact released_item_selected r ⟨j, hsend, hrel⟩ hm ha
  -- So the honest proposer released the item.
  have hrel : ∃ τ, r.2.releases (r.2.key C.proposer) o τ := by
    rcases (FGProjection.RunCuts.src_iff r.2).mp hsrc with
      ⟨j, hj, O, τ, hev, hoO⟩ | ⟨j, -, τ, hsend, hrel⟩
    · rw [hkC] at ha
      obtain ⟨j', -, τ', hs', hr'⟩ := FGProjection.RunCuts.signed_part_released r.2 hv
        (Or.inr hev) hoO ha (hhon j hj τ ⟨O, hev⟩)
      exact ⟨τ', j', hs', hr'⟩
    · have hk := FGProjection.RunCuts.releasesAt_signed r.2 hsend hrel ha
      rw [hkC] at hk
      exact ⟨τ, j, hk ▸ hsend, hrel⟩
  obtain ⟨τ, hr⟩ := hrel
  rw [hkC, hEs, ← hCs] at ha
  have hoo := released_proposer_item_unique hv.nodup hr hrC hm hmC ha haC
  subst hoo
  have hii : i' = it := by rw [hm] at hmC; cases hmC; rfl
  subst hii
  rw [hEi, hCit, hkC]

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
  have hhon : ∀ j' < j + 1, ∀ τ, (∃ O, r.2.events[j']? = some (Model.Event.deliver y O τ)) →
      r.2.key C.proposer ∉ r.2.faultyAt τ := by
    rintro j' hj' τ ⟨O, hO⟩ hf
    have hle := FGProjection.RunCuts.evTime_mono r.2 hv (Nat.le_of_lt_succ hj')
    rw [FGProjection.RunCuts.evTime_of hO, FGProjection.RunCuts.evTime_of hev, hevt] at hle
    exact hp (r.2.faultyAt_mono hle hf)
  have hCe : eraseBlock C = C := by
    obtain ⟨-, -, -, it, -, -, hCit⟩ := hC
    rw [hCit]; rfl
  obtain ⟨u, hu | hu⟩ := cast_frame_blocks r hv hyq hh D hD
  · rw [held_eq_proposal r hv hCs hC hu hDs hhon, hCe]
  · exact held_eq_proposal r hv hCs hC hu (by rw [← hDs]; rfl) hhon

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
the voter's status choice at `B` is the status the proposal binds. The proposer's EMPTY child of
`B` is in its domain. -/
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
    dp ⟨B.root, .empty⟩ →
    ∀ status, ChildBinds B C status →
    chooseStatus qy.frame ay (s+1) B qy.heads
      (AC.splitCount sp Y qy.frame (s+1) false B) dy Y.holds id = status := by
  intro t sp P hY hProp hFrozen hLive hHon hhead B hB hBs hFull hEmpty hEd status hbind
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
  obtain ⟨B', hB', hhd, -, hcase⟩ :=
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
