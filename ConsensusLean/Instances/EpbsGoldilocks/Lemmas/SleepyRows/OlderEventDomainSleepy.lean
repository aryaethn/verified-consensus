module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Inputs
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.SlottedConfirmation
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.PayloadReady
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.SampleTiming
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.EarlierFullReady
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.SplitReady
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Seed
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.SeatCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReadDomainProof
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.NextSlotViable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.AnchorCompare
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.CastCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Invariant
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.AttReleasedBefore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.FullParentReady
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlotRead
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.DomainLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.LineViable
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Safety
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Quorum
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordTransport

/-! # The proposer's walk domain on the line below an earlier confirmation, in a Sleepy run

`olderEvent_domain_sleepy`: at a ready proposal `C` of slot `s + 1`, every node of the
proposer's read frame below an honest confirmation `x` of label at most `s`, with `x`'s block in
the frame above the finalized block, is in the proposer's walk domain.

* The line from the finalized block to `x`'s block, and for a refined `x` a child of its status,
  are in the viable tree: every honest FG row of the proposer's store names a block comparable
  with `x` (`released_row_comparable`, every event comparable with `x` by `sleepy_eventSafety`),
  and fewer than an FG quorum are faulty (`mem_viableTree_of_line`, `tipChild_viable`).
* A FULL edge strictly below `x` has a FULL child in the store (`proposalRead_childReady`); a
  FULL `x` itself has its payload ready at the proposal: an honest supporter of `x` sampled it by
  its cast, its envelope reaches the proposer before `ts(s) + 2Δ` under AC service, and the
  proposer, awake through its catch-up window, samples it before the proposal
  (`proposalRead_full_ready_sleepy`). -/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

open Family in
set_option backward.isDefEq.respectTransparency false in
/-- **A FULL payload below an honest earlier HEAD is ready at a ready proposal**, in a Sleepy
run: an honest HEAD `c` of slot at most `s` extending `⟨B, FULL⟩` makes `B`'s payload ready in the
read state of a ready proposal of slot `s + 1`. -/
theorem proposalRead_full_ready_sleepy (hrun : SleepyRun r)
    (hsvc : ACServiceBefore r r.2.horizon) {i s : Nat} {C : Beacon (Fintype.card V)}
    (hC : Proposed ep r i C) (hs : C.slot = s + 1)
    (hready : ReadyRead ep r (r.2.key C.proposer) (evtTime r i))
    {c : HeadVote (Fintype.card V)} {jc : Nat} (hec : EmittedAt r c jc) (hcs : c.slot ≤ s)
    {B : Beacon (Fintype.card V)} (hB : B ∈ HonestBlocks r)
    (hBc : RunExtends r ⟨B.root, .full⟩ c.target) :
    let L := proposalRead ep r i (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot)
    ReadyPayload B L.node.ac.holds L.node.ac.sampled id := by
  intro L
  have hv := hrun.1.1
  have hnc := hrun.1.2
  have hΔ := r.1.ΔAC_pos
  obtain ⟨avail, -, -, hS, hSS⟩ := hrun.2.1
  have hl := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  set y := r.2.key C.proposer with hydef
  have he : r.2.events[i]? = some (.tick y (4 * r.1.ΔAC * C.slot)) := hC.1
  have hil : i < r.2.events.length := (List.getElem?_eq_some_iff.mp he).1
  have hti : evtTime r i = 4 * r.1.ΔAC * C.slot := by
    simp only [evtTime, Model.Run.cutTime, he]; rfl
  have htS : evtTime r i = 4 * r.1.ΔAC * s + 4 * r.1.ΔAC := by rw [hti, hs]; push_cast; ring
  have hs0 : (0 : Time) ≤ 4 * r.1.ΔAC * s := by positivity
  have hpos : 0 < C.slot := by omega
  have hyi : r.2.point.HonestAt y (evtTime r i) := hready.2.2.1
  have hiH : evtTime r i ≤ r.2.horizon := hready.2.1
  -- the supporter's voter sampled `B`'s payload by its cast
  have hjcl : jc < r.2.events.length := emittedAt_lt_length hv hec
  obtain ⟨Q, hQ, hQc, hHon⟩ := emittedAt_iff.mp hec
  have hxc : r.2.point.HonestAt (r.2.key c.signer) (r.2.cutTime (jc + 1)) :=
    show r.2.point.HonestAt (r.2.key c.signer) (evtTime r jc) from
      (head_cast_sends hv hQ hQc).2.1.symm ▸ hHon
  have hcT : r.2.cutTime (jc + 1) ≤ 4 * r.1.ΔAC * s + r.1.ΔAC := by
    have h := (emittedAt_time hv hec).2
    have : (4 * r.1.ΔAC * c.slot : Time) ≤ 4 * r.1.ΔAC * s :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hcs) (by linarith)
    linarith
  obtain ⟨P, x, i', u, hPB, hsnd, hxH, hi'T, hav, huT⟩ := payloadSample_iff.mp
    (payloadSample_of_emittedFull_honestCut hv hnc hSS hec hxc hB hBc (T₀ := r.2.cutTime (jc + 1))
      le_rfl)
  -- the proposer's restarts are before its catch-up window, so by `ts(s)`
  have hrs : ∀ k ≤ i, RestartAt r y k → evtTime r k ≤ 4 * r.1.ΔAC * s := by
    intro k hk hR
    have h1 := ready_restart_le hv hready hR (evtTime_le_evtTime hv hk hil)
    have h2 : max 0 (evtTime r i - 19 * r.1.ΔAC) ≤ 4 * r.1.ΔAC * s :=
      max_le hs0 (by rw [htS]; linarith)
    exact h1.trans h2
  -- the envelope reaches the proposer before `ts(s) + 2Δ`
  obtain ⟨pp, e, hpe, hecut, -, -⟩ := proposal_call_logged hC hpos
  have hdl : deadline r y i (evtTime r i') r.1.ΔAC ≤ 4 * r.1.ΔAC * s + 2 * r.1.ΔAC := by
    have h1 := deadline_le (r := r) (y := y) (k := i) (τ := evtTime r i') (δ := r.1.ΔAC) hrs
    have h2 : max (evtTime r i') (4 * r.1.ΔAC * s) ≤ 4 * r.1.ΔAC * s + r.1.ΔAC :=
      max_le (by linarith) (by linarith)
    linarith
  obtain ⟨u', hu'T, hu'⟩ := envelope_held_before_of_service hv hsvc hxH hsnd hyi
    ⟨pp, e, _, hpe, hecut⟩ hdl (by linarith) (by rw [htS]; linarith)
  -- the first stamp of `P` at the proposer
  let Lf := (Reads.atCut r y r.2.events.length).node.ac.envelopes
  have huf : (P, u') ∈ Lf := envelope_mono r.2 hv y hil.le le_rfl hu'
  let Fs := Lf.toFinset.filter (fun q : Envelope (Fintype.card V) × Time => q.1 = P)
  obtain ⟨q, hq, hmin⟩ := Fs.exists_min_image Prod.snd
    ⟨(P, u'), Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr huf, rfl⟩⟩
  obtain ⟨hqL, hqP⟩ := Finset.mem_filter.mp hq
  obtain ⟨P', e₀⟩ := q
  simp only at hqP
  subst hqP
  have hheld : (P', e₀) ∈ Lf := List.mem_toFinset.mp hqL
  have hfirst : ∀ τ, (P', τ) ∈ Lf → e₀ ≤ τ := fun τ hτ =>
    hmin (P', τ) (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hτ, rfl⟩)
  have he₀ : e₀ < 4 * r.1.ΔAC * s + 2 * r.1.ΔAC := lt_of_le_of_lt (hfirst u' huf) hu'T
  -- the proposer samples it within its catch-up window, before the proposal
  set W : Time := max 0 (evtTime r i - (epbsSystem ep V).cDur (epbsContract ep) r - 1) with hWdef
  have hW0 : 0 ≤ W := le_max_left _ _
  have hWi : W + r.1.ΔAC ≤ 4 * r.1.ΔAC * s + 3 * r.1.ΔAC := by
    have : W ≤ 4 * r.1.ΔAC * s + r.1.ΔAC := by
      change max 0 (evtTime r i - 19 * r.1.ΔAC - 1) ≤ _
      exact max_le (by linarith) (by rw [htS]; linarith)
    linarith
  have hM : max (max u W) e₀ + r.1.ΔAC ≤ evtTime r i := by
    have : max (max u W) e₀ ≤ 4 * r.1.ΔAC * s + 2 * r.1.ΔAC :=
      max_le (max_le (by linarith) (by linarith)) he₀.le
    rw [htS]; linarith
  obtain ⟨j, hj, -, hjlt, hjP, rc, -, hsam⟩ := sample_before_max hS hPB hav hW0 hheld hfirst
    (hM.trans hiH) (fun hf => hyi (r.2.point.faultyAt_mono hM hf))
    (fun τ h₁ h₂ => hready.2.2.2 τ h₁ (h₂.trans hM))
  have hji : j ≤ i := by
    by_contra hn
    have hmono := hl.cutTime_mono (i + 1) j (by omega) hj
    change evtTime r i ≤ r.2.cutTime j at hmono
    linarith
  have hR : ReadyPayload B (Reads.atCut r y j).node.ac.holds
      (Reads.atCut r y j).node.ac.sampled id := by
    refine ⟨P', ⟨e₀, hjP⟩, hPB, rc, ?_⟩
    obtain ⟨-, h1, h2, h3⟩ := hPB
    have hid : (⟨P'.slot, P'.root, P'.payload⟩ : PayloadId) = payloadId B := by
      simp only [payloadId, h1, h2, ← h3, id]
    rw [hid]
    exact hsam
  exact proposalRead_readyPayload hC hpos (readyPayload_persist hv hji hil.le hR)

open Goldilocks in
/-- Store ancestry inside a frame above the finalized tip is frame ancestry. -/
private theorem frameAnc_of_storeAnc' {sp : Goldilocks.AC.ACParams}
    {st : Store sp.toParams (Header sp.n)} {B C : Beacon sp.n} (hFB : st.Anc st.F B)
    (hBC : st.Anc B C) : st.toFrame.Anc B C := by
  induction hBC with
  | refl => exact .refl
  | @tail Y C hBY hYC ih =>
    exact ih.tail ⟨⟨hYC.1, hFB.trans hBY⟩, ⟨hYC.2.1, (hFB.trans hBY).tail hYC⟩, hYC.2.2⟩

open Goldilocks in
/-- A block with a viable descendant, above the finalized tip, is in the frame's viable tree. -/
private theorem mem_viableTree_of_desc' {sp : Goldilocks.AC.ACParams}
    {st : Store sp.toParams (Header sp.n)} {B W : Beacon sp.n} (hB : B ∈ st.tree)
    (hFB : st.Anc st.F B) (hW : W ∈ st.tree) (hBW : st.Anc B W) (hv : st.IsViable W) :
    B ∈ st.toFrame.viableTree st.toFrame.tree :=
  ⟨⟨hB, hFB⟩, frameAnc_of_storeAnc' .refl hFB, W, ⟨hW, hFB.trans hBW⟩, ⟨hW, hFB.trans hBW, hv⟩,
    frameAnc_of_storeAnc' hFB hBW⟩

/-- Viability survives erasure. -/
private theorem viableTree_erase' {n : Nat} {Φ : Frame n} {B : Beacon n}
    (h : B ∈ Φ.viableTree Φ.tree) :
    eraseBlock B ∈ (eraseFrame Φ).viableTree (eraseFrame Φ).tree := by
  obtain ⟨hB, hFB, W, hW, hWv, hBW⟩ := h
  exact ⟨⟨B, hB, rfl⟩, anc_erase hFB, eraseBlock W, ⟨W, hW, rfl⟩, ⟨W, hWv, rfl⟩, anc_erase hBW⟩

/-- Run ancestry between blocks of an honest cut store is store ancestry. -/
private theorem cutAnc_of_run' (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {y : V} {k : Nat} (hk : HonestCut r y k)
    {E B : Beacon (Fintype.card V)} (hE : E ∈ (Reads.atCut r y k).node.fg.tree)
    (hB : B ∈ (Reads.atCut r y k).node.fg.tree) {s₁ s₂ : Status}
    (h : RunExtends r ⟨E.root, s₁⟩ ⟨B.root, s₂⟩) : (Reads.atCut r y k).node.fg.Anc E B := by
  have hR := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y k)).1
  have hinj := (Goldilocks.Store.accepted_tree _ _ _ _ hR).2.1.1
  obtain ⟨C, hC, hCr, hEC⟩ := anc_of_extends hinj hE
    (extends_store_of_run_valid hv hnc hk h ⟨B, hB, rfl⟩)
  obtain rfl : C = B := hinj hC hB hCr
  exact hEC

/-- A block run-above a refined node `⟨X, s⟩` of an honest cut store is above a status-`s` child
of `X`. -/
private theorem cutChild_of_run' (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {y : V} {k : Nat} (hk : HonestCut r y k)
    {X E : Beacon (Fintype.card V)} (hX : X ∈ (Reads.atCut r y k).node.fg.tree)
    (hE : E ∈ (Reads.atCut r y k).node.fg.tree) {s : Status} (hs : s ≠ .pending)
    (h : RunExtends r ⟨X.root, s⟩ ⟨E.root, .pending⟩) :
    ∃ C ∈ (Reads.atCut r y k).node.fg.tree, ChildBinds X C s ∧
      (Reads.atCut r y k).node.fg.Anc C E := by
  have hR := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y k)).1
  have hinj := (Goldilocks.Store.accepted_tree _ _ _ _ hR).2.1.1
  have he := extends_store_of_run_valid hv hnc hk h ⟨E, hE, rfl⟩
  rcases Relation.ReflTransGen.cases_head he with heq | ⟨w, edge, hrest⟩
  · exact absurd (congrArg Node.status heq) hs
  obtain ⟨B', hB', hB'r, e1 | ⟨hw, C, hC, hCr, hbind⟩⟩ := edge
  · exact absurd e1.1 hs
  obtain rfl : B' = X := hinj hB' hX hB'r
  obtain ⟨wr, ws⟩ := w
  simp only at hw hCr
  subst hw
  rw [← hCr] at hrest
  obtain ⟨D, hD, hDr, hCD⟩ := anc_of_extends hinj hC hrest
  obtain rfl : D = E := hinj hD hE hDr
  exact ⟨C, hC, hbind, hCD⟩

/-- Fewer than an FG quorum of validators are faulty at the horizon of a Sleepy run. -/
private theorem sleepy_quorum' (hrun : SleepyRun r) {y : V} {k : Nat}
    (hk : k ≤ r.2.events.length) :
    {x : Fin (Fintype.card V) | r.2.point.HonestAt (r.2.key x) r.2.horizon}ᶜ.ncard <
      (Family.params (Reads.atCut r y k)).toParams.fg.q := by
  have hv := hrun.1.1
  have he : {x : Fin (Fintype.card V) | r.2.point.HonestAt (r.2.key x) r.2.horizon}ᶜ =
      r.2.key ⁻¹' (↑(r.2.point.faultyAt r.2.horizon) : Set V) := by
    ext x
    simp [EnvPoint.HonestAt]
  have hc : {x : Fin (Fintype.card V) | r.2.point.HonestAt (r.2.key x) r.2.horizon}ᶜ.ncard =
      r.2.point.faultCount r.2.horizon := by
    rw [he, Set.ncard_preimage_of_injective_subset_range r.2.key.injective,
      Set.ncard_coe_finset]
    · rfl
    · rw [r.2.key.surjective.range_eq]
      exact Set.subset_univ _
  have h0 : 0 ≤ r.2.horizon := by
    have hlaws := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
    have h1 : r.2.cutTime 0 ≤ r.2.cutTime k := hlaws.cutTime_mono 0 k (by omega) hk
    have h2 : r.2.cutTime k ≤ r.2.horizon := hlaws.cutTime_le_horizon k hk
    exact (show (0 : Time) ≤ r.2.cutTime 0 from le_refl 0).trans (h1.trans h2)
  have hf2 := sleepy_faults_half hrun h0
  rw [hc]
  change r.2.point.faultCount r.2.horizon < (2 * Fintype.card V + 2) / 3
  omega

private theorem eraseBlock_root'' {n : Nat} (B : Beacon n) : (eraseBlock B).root = B.root := by
  cases B; rfl

set_option backward.isDefEq.respectTransparency false in
/-- **The proposer's walk domain contains the line below an earlier confirmation**, in a Sleepy
run: `olderEvent_domain_of_sleepy` with `x`'s block in the proposer's read frame (`hxΦ`). -/
theorem olderEvent_domain_sleepy (hrun : SleepyRun r)
    (hsvc : ACServiceBefore r r.2.horizon) (hfr : AnchoredFrames r)
    {i s : Nat} {C : Beacon (Fintype.card V)} (hC : Proposed ep r i C) (hs : C.slot = s + 1)
    (hready : ReadyRead ep r (r.2.key C.proposer) (evtTime r i))
    {y : V} {j p t : Nat} {x : Node} (hy : r.2.point.HonestAt y (evtTime r j))
    (hx : SlottedConfirmation r y j p t x) (ht : t ≤ s)
    (hj : evtTime r j ≤ 4 * r.1.ΔAC * C.slot)
    (hxΦ : ∃ B ∈ (eraseFrame (Goldilocks.Node.frame (proposalRead ep r i (r.2.key C.proposer)
        (4 * r.1.ΔAC * C.slot)).node)).tree, B.root = x.root) :
    ∀ w, Extends (eraseFrame (Goldilocks.Node.frame (proposalRead ep r i
        (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot)).node)) w x →
      AC.domain (Family.params (proposalRead ep r i (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot)))
        (eraseState (proposalRead ep r i (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot)).node.ac)
        (eraseFrame (Goldilocks.Node.frame (proposalRead ep r i (r.2.key C.proposer)
          (4 * r.1.ΔAC * C.slot)).node))
        (eraseFrame (Goldilocks.Node.frame (proposalRead ep r i (r.2.key C.proposer)
          (4 * r.1.ΔAC * C.slot)).node)).tree w := by
  have hv := hrun.1.1
  have hnc := hrun.1.2
  have hΔ := r.1.ΔAC_pos
  have hl := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  set yp := r.2.key C.proposer with hypdef
  set L := proposalRead ep r i yp (4 * r.1.ΔAC * C.slot) with hLdef
  have he : r.2.events[i]? = some (.tick yp (4 * r.1.ΔAC * C.slot)) := hC.1
  have hil : i < r.2.events.length := (List.getElem?_eq_some_iff.mp he).1
  have hyi : r.2.point.HonestAt yp (evtTime r i) := hready.2.2.1
  have hcut : HonestCut r yp i :=
    ⟨hil.le, fun hf => hyi (r.2.point.faultyAt_mono (hl.cutTime_mono i (i + 1) (by omega) hil) hf)⟩
  have hfg : L.node.fg = (Reads.atCut r yp i).node.fg := by
    have h := proposalRead_fg_eq_atCut r yp i s
    rw [show slotStart r (s + 1) = 4 * r.1.ΔAC * C.slot by rw [hs]; rfl] at h
    exact h
  set S := (Reads.atCut r yp i).node.fg with hSdef
  have hΦ : eraseFrame (Goldilocks.Node.frame L.node) = eraseFrame S.toFrame := by
    change eraseFrame L.node.fg.toFrame = _
    rw [hfg]
  have hRS := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r yp i)).1
  have hinjS := (Goldilocks.Store.accepted_tree _ _ _ _ hRS).2.1.1
  have hcohS := (Goldilocks.Store.accepted_tree _ _ _ _ hRS).2.1
  have hFS := (Goldilocks.Store.cache_invariants _ _ _ _ hRS).1
  -- `x`'s block `X`, above the finalized block
  obtain ⟨Xe, hXe, hXer⟩ := hxΦ
  rw [hΦ] at hXe
  obtain ⟨X, ⟨hXS, hFX⟩, rfl⟩ := hXe
  have hXr : X.root = x.root := (eraseBlock_root'' X).symm.trans hXer
  have hxX : x = ⟨X.root, x.status⟩ := by rw [hXr]
  -- every event up to a cut covering `i` and `x` is compatible with `x`
  have hjl : j < r.2.events.length := hx.event_lt_length
  set N := max i (j + 1) with hNdef
  have hN : N ≤ r.2.events.length := max_le hil.le hjl
  have hxE : EventWithin r N x :=
    ⟨y, j, p, by omega, hy, (confirmedEvent_iff_exists_slot).mpr ⟨t, hx⟩⟩
  have hsafe := sleepy_eventSafety hrun hsvc hfr
  have hP : ∀ z, EventWithin r N z → CompatibleNodes r z x := fun z hz => hsafe N z x hN hz hxE
  have hFx : RunExtends r ⟨S.F.root, .pending⟩ x := by
    obtain ⟨-, -, -, hanch⟩ := rawFrame_wellFormed r yp i
    exact runExtends_of_honestCut hv hcut (hanch x ⟨X, ⟨hXS, hFX⟩, hXr⟩)
  have hgx : RunExtends r ⟨ep.genesisRoot, .pending⟩ x :=
    (genesis_le_store hv hcut hFS).trans hFx
  -- honest rows name blocks comparable with `x`
  have hq := sleepy_quorum' hrun (y := yp) hcut.1
  have hrow : ∀ Y ∈ S.tree, ∀ a ∈ Y.fgPayload,
      a.val ∈ {x : Fin (Fintype.card V) | r.2.point.HonestAt (r.2.key x) r.2.horizon} →
      ∀ E ∈ S.tree, E.root = a.T → NodesComparable r ⟨E.root, .pending⟩ x := by
    intro Y hY a ha haH E _ hEr
    obtain ⟨j', hj', t', o, hso, ho, hom⟩ :=
      held_att_released_before hv (Fintype.card_pos_iff.mpr ⟨y⟩)
        (store_tree_mono_le (Nat.le_succ i) (Nat.succ_le_of_lt hil) hY) ha haH
    exact released_row_comparable hrun hP hgx (attest_locks_anchored hv) hso ho hom
      (by omega) haH hEr
  have hXv : X ∈ S.toFrame.viableTree S.toFrame.tree := by
    obtain ⟨-, -, W, hW, hWv, hPW⟩ := ProtocolBlocks.mem_viableTree_of_line hRS hq 0 (Pb := X)
      (fun Y hY a ha haH _ E hE hEr => by
        rcases nodesComparable_iff.mp (hrow Y hY a ha haH E hE hEr) with h | h
        · exact Or.inl (cutAnc_of_run' hv hnc hcut hE hXS (by rw [← hxX]; exact h))
        · exact Or.inr (cutAnc_of_run' hv hnc hcut hXS hE (by rw [← hxX]; exact h)))
      hXS hFX .refl (by have := ProtocolBlocks.hj_lt_h hRS hXS; omega)
    exact mem_viableTree_of_desc' hXS hFX hW (Goldilocks.Anc.mono (fun _ h => h.1) hPW) hWv.2.2
  -- the erased proposal frame
  have hCs : (4 * r.1.ΔAC * C.slot : Time) = 4 * r.1.ΔAC * ((s + 1 : Nat) : Int) := by rw [hs]
  obtain ⟨-, hchain⟩ := Family.lockSlot_proposalRead r hv hCs he
  obtain ⟨hr, -, -, -⟩ := AC.nodeChain_iff.mp hchain
  have hRooted : ∀ B ∈ (eraseFrame (Goldilocks.Node.frame L.node)).tree,
      (eraseFrame (Goldilocks.Node.frame L.node)).Anc
        (eraseFrame (Goldilocks.Node.frame L.node)).F B := by
    rintro _ ⟨D, ⟨hD, hFD⟩, rfl⟩
    exact anc_erase (Φ := L.node.fg.toFrame) (Goldilocks.Anc.restrict .refl hFD)
  have hbx : eraseBlock X ∈ (eraseFrame (Goldilocks.Node.frame L.node)).viableTree
      (eraseFrame (Goldilocks.Node.frame L.node)).tree := by
    rw [hΦ]; exact viableTree_erase' hXv
  -- the supporter of `x`, for a FULL `x`
  obtain ⟨_w, _ic, _kc, c, _hc, hec, _hle, hcs, hxc⟩ :=
    hx.sleepy_supporter hrun hsvc hy (hj.trans (by
      have := hready.2.1; rw [show (4 * r.1.ΔAC * C.slot : Time) = evtTime r i by
        simp only [evtTime, Model.Run.cutTime, he]; rfl]; exact this))
  have hReady : ∀ B ∈ (eraseFrame (Goldilocks.Node.frame L.node)).tree,
      Extends (eraseFrame (Goldilocks.Node.frame L.node)) ⟨B.root, .full⟩ x →
      ReadyPayload B (eraseState L.node.ac).holds (eraseState L.node.ac).sampled id := by
    intro B hB hpath
    rcases Relation.ReflTransGen.cases_head hpath with heq | ⟨_, ⟨D, hD, hDr, e1 | ⟨-, E, hE, -,
        hbind⟩⟩, -⟩
    · -- `x = ⟨B, FULL⟩`: sampled by the proposer from the supporter's sample
      have hB' := hB
      rw [hΦ] at hB'
      obtain ⟨B₀, ⟨hB₀, -⟩, rfl⟩ := hB'
      have hBH := (store_honest_erased hv hcut hB₀).1
      exact proposalRead_full_ready_sleepy hrun hsvc hC hs hready hec (hcs ▸ ht) hBH
        (heq ▸ hxc)
    · cases e1.1
    · have hDB : D = B := AC.erase_injOn hr hD hB hDr
      subst hDB
      have h := proposalRead_childReady (r := r) hC hs (B := D) (C := E)
        (by rw [← hCs]; exact hD) (by rw [← hCs]; exact hE) hbind
      rw [← hCs] at h
      exact h
  -- the top: a viable tip, or a viable child of `x`'s status
  have hTop : x.status ≠ .pending →
      eraseBlock X ∈ (eraseFrame (Goldilocks.Node.frame L.node)).viableHeads ∨
      ∃ D ∈ (eraseFrame (Goldilocks.Node.frame L.node)).viableTree
        (eraseFrame (Goldilocks.Node.frame L.node)).tree, ChildBinds (eraseBlock X) D x.status := by
    intro hpend
    have tip := tipChild_viable hRS hq hXS hFX (s := x.status)
      (fun Y hY a ha haH _ E hE hEr => by
        rcases nodesComparable_iff.mp (hrow Y hY a ha haH E hE hEr) with h | h
        · exact Or.inl (cutAnc_of_run' hv hnc hcut hE hXS (by rw [← hxX]; exact h))
        · rw [hxX] at h
          exact Or.inr (cutChild_of_run' hv hnc hcut hXS hE hpend h))
    rw [hΦ]
    rcases tip with hvX | ⟨D, hD, hb, W, hW, hDW, hvW⟩
    · exact Or.inl ⟨X, ⟨hXS, hFX, hvX⟩, rfl⟩
    · have hFD : S.Anc S.F D := hFX.tail ⟨hXS, hD, hb.1⟩
      exact Or.inr ⟨eraseBlock D, viableTree_erase' (mem_viableTree_of_desc' hD hFD hW hDW hvW),
        hb⟩
  exact AC.domain_on_line_tree (AC.erase_injOn hr) hRooted hbx
    ((eraseBlock_root'' X).trans hXr).symm hReady hTop

end Consensus.EpbsGoldilocks

end
