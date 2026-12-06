module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Service
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Reductions.FinalHeight
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.AnchorFloor
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LockWrite
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Common.Tree
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.Store.Handlers
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.Agree
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AvailablePrefix
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LockLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextComparable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Walk
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.StoreFacts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.WriteRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.Ancestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.OldOrigin
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Cache
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Prefix
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Quorum
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Tree
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Order
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Entries
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.StepBits
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.CutStore
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.SeedCandidacy
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.StoreCache

/-! # FG viability of a healed line

A held descendant above the reset snapshot supplies viability to the line below
it. The crossed-entry and low-finality bounds belong to the same pre-call store
as the held witness. No increase of the justified height is needed. -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks (Store)

section Seed

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
  (r : (epbsSystem ep V).Run)

/-- Every actual honest HEAD emission of the opening slot, through `z`, names the
opening proposal's PENDING node. This does not assert agreement on FULL or EMPTY. -/
def OpeningHeadUnanimous (Q : Beacon (Fintype.card V)) (z : Time) : Prop :=
  ∀ x k e ℓ em v, r.2.point.HonestAt x (evtTime r k) →
    e ∈ eventLog r x k → e.cut = .ac ℓ → em ∈ ℓ.emits → em.msg = .head v →
    v.slot = Q.slot → evtTime r k ≤ z → v.target = ⟨Q.root, .pending⟩

theorem openingHeadUnanimous_iff (Q : Beacon (Fintype.card V)) (z : Time) :
    OpeningHeadUnanimous r Q z ↔
      ∀ x k e ℓ em v, r.2.point.HonestAt x (evtTime r k) →
        e ∈ eventLog r x k → e.cut = .ac ℓ → em ∈ ℓ.emits → em.msg = .head v →
        v.slot = Q.slot → evtTime r k ≤ z → v.target = ⟨Q.root, .pending⟩ := Iff.rfl

/-- The old reset origin is the actual entry at height `resetHeight + 1` named by the
first reset signature. It precedes the opening, lies on the unanimous opening's line,
and supplies the height bound in each honest store holding that opening. -/
def OldOriginBelowUnanimousAt (g a z : Time) : Prop :=
  ∀ i Q, HealthyRun r g → DrainedAt ep r g a Q.slot z → HonestProposal r i Q →
    Q ∈ HonestBlocks r → OpeningHeadUnanimous r Q z →
    max g 0 + 4 * r.1.ΔAC ≤ slotStart r Q.slot → slotStart r Q.slot + r.1.ΔAC ≤ z →
    ∀ x k att O, r.2.point.HonestAt x (max (resetCut r g) (evtTime r k)) →
      SignAt r x k att → evtTime r k = a → evtTime r k < slotStart r Q.slot →
      O ∈ (Reads.atCut r x (k + 1)).node.fg.tree → O.root = att.T →
      ((Reads.atCut r x (k + 1)).node.fg.σ O.root).h = resetHeight r g + 1 →
      Goldilocks.Anc (HonestBlocks r) O Q ∧
      ∀ y j, HonestCut r y j → r.2.cutTime j ≤ z → Q ∈ (Reads.atCut r y j).node.fg.tree →
        resetHeight r g + 1 ≤ ((Reads.atCut r y j).node.fg.σ Q.root).h

end Seed

/-- Restrict a global refined comparison to the reader's actual erased FG frame.
Only the path between the two held endpoints is imported; an earlier suffix or
an unrelated branch of the global tree need not be held. -/
theorem extends_in_held_frame {P : Goldilocks.Params} {genesis : Header P.n}
    {fg : Store P (Header P.n)} {U : Frame P.n} (hfg : fg.Reachable genesis)
    (hU : Goldilocks.Coherent U.tree) (hsub : fg.tree ⊆ U.tree)
    {x y : Node} {B C : Beacon P.n} (hB : B ∈ fg.toFrame.tree) (hC : C ∈ fg.toFrame.tree)
    (hBx : B.root = x.root) (hCy : C.root = y.root) (h : Extends (eraseFrame U) x y) :
    Extends (eraseFrame fg.toFrame) x y := by
  have hB' := hsub hB.1
  have hC' := hsub hC.1
  apply extends_transport_between (h := h)
  intro Z hZ s hx hz
  obtain ⟨D, hD, rfl⟩ := hZ
  have hBD := anc_of_erased_extends hU.1 hB' hD hBx rfl hx
  have hDC := anc_of_erased_extends hU.1 hD hC' rfl hCy hz
  have hDC' := ProtocolBlocks.anc_of_anc_universe hfg hU hsub hDC hC.1
  have hDt : D ∈ fg.tree := by
    by_cases h : D = C
    · exact h ▸ hC.1
    · exact (hDC'.mem h).1
  have hBD' := ProtocolBlocks.anc_of_anc_universe hfg hU hsub hBD hDt
  exact ⟨D, ⟨hDt, hB.2.trans hBD'⟩, rfl⟩

/-- A signed HEAD delivered during the cast event was already emitted at a
strictly earlier event if its signer is still honest. Equal event times do not
affect the strict index bound. -/
theorem emitted_before_head_delivery {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {y : V} {j : Nat} {t : Time} {o x : Wire.Object (Fintype.card V)}
    {b : HeadVote (Fintype.card V)} (he : r.2.events[j]? = some (.deliver y o t))
    (hx : x ∈ o.parts) (hauth : x.auth = .signed b.signer (.c1 b.slot))
    (hm : x.msg = .data (.ac (.head b)))
    (hh : r.2.point.HonestAt (r.2.key b.signer) (evtTime r j)) :
    ∃ i < j, EmittedAt r b i := by
  have hv' : r.2.ExecutionValid := hv
  have hs : r.2.signerOf x = some (r.2.key b.signer) := by
    cases x with
    | mk auth msg args => cases hauth; rfl
  have ht : evtTime r j = t := Family.evtTime_of he
  obtain ⟨k, τ, hkj, hk, hr⟩ :=
    hv'.unforgeable j y o t he x hx _ hs (ht ▸ hh)
  obtain ⟨i, hik, hi⟩ := emittedAt_of_release hv hk hr hm
  exact ⟨i, lt_of_le_of_lt hik hkj, hi⟩

/-- Resolve a current-slot supporter using only sources available before the
cast. The voting guard discards the branch for ballots emitted during this event. -/
theorem pre_cast_supporter_emitted_earlier {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {y : V} {j : Nat} {b : HeadVote (Fintype.card V)}
    (hj : j < r.2.events.length) (hh : r.2.point.HonestAt (r.2.key b.signer) (evtTime r j))
    {guard : Int} (hguard : guard < (b.slot : Int))
    (source : (∃ t, (b, t) ∈ (Reads.atCut r y j).node.ac.heads) ∨
      (∃ o x, r.2.events[j]? = some (.deliver y o (evtTime r j)) ∧ x ∈ o.parts ∧
        x.msg = .data (.ac (.head b)) ∧ Wire.authentic x (.head b)) ∨
      (b.slot : Int) ≤ guard) : ∃ i < j, EmittedAt r b i := by
  rcases source with ⟨t, hpre⟩ | ⟨o, x, he, hx, hm, ha⟩ | hlate
  · exact pool_ballot_emitted hv hj.le hpre
      (fun hf => hh (r.2.faultyAt_mono (cutTime_le hv (Nat.le_succ j) hj) hf))
  · exact emitted_before_head_delivery hv he hx ha hm hh
  · exact (not_le_of_gt hguard hlate).elim

/-- Restrict the logged opening invariant to a counted emission. This uses the
writing event of the tally, not a later observation of the same ballot. -/
theorem emitted_opening_target {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {Q : Beacon (Fintype.card V)} {z : Time} (hun : OpeningHeadUnanimous r Q z)
    {v : HeadVote (Fintype.card V)} {j : Nat} (he : EmittedAt r v j)
    (hs : v.slot = Q.slot) (hz : evtTime r j ≤ z) : v.target = ⟨Q.root, .pending⟩ := by
  obtain ⟨q, hq, hhead, hh⟩ := emittedAt_iff.mp he
  obtain ⟨⟨e, he, ℓ, hcut, em, hem, hmsg⟩, _⟩ := Family.mem_talliesAt hv hq hhead
  exact (openingHeadUnanimous_iff r Q z).mp hun _ j e ℓ em v
    ((head_cast_sends hv hq hhead).2.1.symm ▸ hh) he hcut hem hmsg hs hz

/-- Count the opening slot's horizon-honest seats at their real vote deadline.
Unlike a uniform committee bound, this needs no deadline beyond the opening. -/
theorem opening_directional_majority {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} (hclean : CleanRun r)
    {g a z : Time} {u : Nat} (hd : DrainedAt ep r g a u z)
    {Q : Beacon (Fintype.card V)} (hQ : Q ∈ HonestBlocks r)
    (hs : 1 ≤ Q.slot) (hg : g ≤ slotStart r (Q.slot - 1))
    (hz : slotStart r Q.slot + r.1.ΔAC ≤ z)
    (headsTargetProposal : ∀ b i, EmittedAt r b i → b.slot = Q.slot →
      r.2.point.HonestAt (r.2.key b.signer) r.2.horizon → b.target = ⟨Q.root, .pending⟩) :
    ∃ H ⊆ r.2.sel (.c1 Q.slot), (r.2.sel (.c1 Q.slot)).card < 2 * H.card ∧
      ∀ k ∈ H, r.2.point.HonestAt (r.2.key k) r.2.horizon ∧
        ∃ b i, b.signer = k ∧ b.slot = Q.slot ∧ EmittedAt r b i ∧
          RunExtends r ⟨Q.root, .pending⟩ b.target := by
  classical
  let seats := r.2.sel (.c1 Q.slot)
  let honest := fun k => r.2.point.HonestAt (r.2.key k) r.2.horizon
  have : Nonempty V := ⟨r.2.key Q.proposer⟩
  have hsize := hclean.1.selValid (.c1 Q.slot)
  change seats.card = min ep.headSeats (Fintype.card V) at hsize
  have hne : seats.Nonempty := Finset.card_pos.mp
    (hsize.symm ▸ lt_min ep.headSeats_pos Fintype.card_pos)
  have hH := hd.2.2.1
  have hΔ := r.1.ΔAC_pos
  have hZ := hd.2.2.2.2.2
  have hT : slotStart r Q.slot + r.1.ΔAC ≤ r.2.horizon := hz.trans hZ
  have hG : max g 0 ≤ slotStart r Q.slot + r.1.ΔAC := by
    have hle : (Q.slot - 1 : Nat) ≤ Q.slot := Nat.sub_le _ _
    have hle' : ((Q.slot - 1 : Nat) : Int) ≤ (Q.slot : Int) := by exact_mod_cast hle
    unfold slotStart at hg ⊢
    exact max_le (by nlinarith) (by positivity)
  have hbad := seatHonestMajority_iff.mp (seatHonestMajority_of_healthy hH hG hT) hne
  change 2 * (seats.filter fun k => ¬ honest k).card < seats.card at hbad
  have hcard := Finset.card_filter_add_card_filter_not (s := seats) honest
  refine ⟨seats.filter honest, Finset.filter_subset _ _, ?_, ?_⟩
  · change seats.card < 2 * (seats.filter honest).card
    omega
  · intro k hk
    obtain ⟨hks, hHon⟩ := Finset.mem_filter.mp hk
    obtain ⟨b, i, hem, hkey, hb, _⟩ := honest_seat_casts_by hclean.1 hH.2.1.2 hs hg hT hks hHon
    refine ⟨hHon, b, i, hkey, hb, hem, ?_⟩
    rw [headsTargetProposal b i hem hb (hkey ▸ hHon)]
    exact ⟨Q, hQ, .refl⟩

/-- If a consumer holds a descendant of the designated carrier, the carrier and
the protected source are in its own tree. The carrier keeps its height even if
the consumer has a different finalized block, justification or frame key. -/
theorem heldDescendantAboveReset_of_served_carrier {P : Goldilocks.Params} {ACP : Type}
    {genesis : ACP} {writer reader : Store P ACP} {U : Set (Goldilocks.NodeBlock P ACP)}
    (hw : writer.Reachable genesis) (hr : reader.Reachable genesis)
    (hU : Goldilocks.Coherent U) (hwriter : writer.tree ⊆ U) (hreader : reader.tree ⊆ U)
    {H : Nat} {B W D : Goldilocks.NodeBlock P ACP}
    (hBW : Goldilocks.Anc U B W) (hWD : Goldilocks.Anc U W D)
    (hW : W ∈ writer.tree) (hhigh : H < (writer.σ W.root).h) (hD : D ∈ reader.tree) :
    B ∈ reader.tree ∧ D ∈ reader.tree ∧ reader.Anc B D ∧ H < (reader.σ D.root).h := by
  have hWD' := ProtocolBlocks.anc_of_anc_universe hr hU hreader hWD hD
  have hW' : W ∈ reader.tree := by
    by_cases h : W = D
    · exact h ▸ hD
    · exact (hWD'.mem h).1
  have hBD := ProtocolBlocks.anc_of_anc_universe hr hU hreader (hBW.trans hWD) hD
  have hB : B ∈ reader.tree := by
    by_cases h : B = D
    · exact h ▸ hD
    · exact (hBD.mem h).1
  have hstate := ProtocolBlocks.σ_eq_of_mem hw hr hU.1 hwriter hreader hW hW'
  have hhigh' : H < (reader.σ W.root).h := hstate ▸ hhigh
  exact ⟨hB, hD, hBD, hhigh'.trans_le (Goldilocks.Healing.h_le_of_store_anc hr hWD')⟩

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
  {r : (epbsSystem ep V).Run} {g : Time} {y : V} {i p : Nat}

open FGProjection.RunCuts in
private theorem reachable_at_held_cut (w : V) {k : Nat} (hk : k ≤ r.2.events.length) :
    (Reads.atCut r w k).node.fg.Reachable
      (epbsAC (Family.params (Reads.atCut r w k))).genesisPayload := by
  have hn : 0 < (Model.pubOf r.1).n := Fintype.card_pos_iff.mpr ⟨w⟩
  have hs := congrArg Prod.fst (state_offs r.2 hn hk (r.2.ownKey w))
  rw [show r.2.key (r.2.ownKey w) = w from r.2.key.apply_symm_apply w] at hs
  have hr := fg_reachable r.2 hn (r.2.ownKey w) (offs r.2 hn k)
  change ((runTrace r.2 hn).projFG.state (r.2.ownKey w) (offs r.2 hn k)).1.Reachable _ at hr
  rwa [hs] at hr

open Goldilocks FGProjection.RunCuts in
/-- A seed below the proposer cut's finalized block is also below the floor at
its accepting call, even if a prior call in that event advanced finality. -/
theorem seed_below_accepting_floor (hv : (epbsSystem ep V).Valid r)
    {j p : Nat} {B D : Beacon (Fintype.card V)} (hD : HonestProposal r j D)
    {e : LogEntry (Family.params (Reads.atCut r (r.2.key D.proposer) j))}
    (he : (eventLog r (r.2.key D.proposer) j)[p]? = some e)
    (hB : Anc (HonestBlocks r) B (Reads.atCut r (r.2.key D.proposer) j).node.fg.F) :
    Anc (HonestBlocks r) B (fgBeforeCall r (r.2.key D.proposer) j p).F := by
  have hj := (List.getElem?_eq_some_iff.mp hD.1.1).1
  have hy : r.2.point.HonestAt (r.2.key D.proposer) (r.2.cutTime (j + 1)) :=
    fun hf => hD.2 (r.2.point.faultyAt_mono
      ((proposed_evtTime hD.1).symm ▸ le_add_of_nonneg_right r.1.ΔAC_pos.le) hf)
  exact hB.trans (finalized_anc_fgBeforeCall (List.getElem?_eq_some_iff.mp he).1.le
    (fun q _ => (fgBeforeCall_tree_bounds (r := r) (r.2.key D.proposer) j q).2.trans
      (store_subset_honestBlocks hv hj hy)))

open FGProjection.RunCuts in
/-- The report's strict height bound passes to an honest holder of its descendant.
Only the report store needs an internal-call replay; the holder is at an engine cut. -/
theorem height_lt_at_cut_of_report_anc (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {C P : Beacon (Fintype.card V)} {H : Nat}
    (hi : i < r.2.events.length) (hy : r.2.point.HonestAt y (evtTime r i))
    (reportReachable : (fgBeforeCall r y i p).Reachable
      (epbsAC (Family.params (Reads.atCut r y i))).genesisPayload)
    (reportTreeBound : (fgBeforeCall r y i p).tree ⊆ (Reads.atCut r y (i + 1)).node.fg.tree)
    (hC : C ∈ (fgBeforeCall r y i p).tree) (hH : H < ((fgBeforeCall r y i p).σ C.root).h)
    (hCP : Goldilocks.Anc (HonestBlocks r) C P)
    {w : V} {k : Nat} {t : Time} (hk : k ≤ r.2.events.length) (ht : 0 ≤ t)
    (hbefore : ∀ n < k, evtTime r n ≤ t) (hw : r.2.point.HonestAt w t)
    (hP : P ∈ (Reads.atCut r w k).node.fg.tree) : H < ((Reads.atCut r w k).node.fg.σ P.root).h := by
  have hrsub : (fgBeforeCall r y i p).tree ⊆ HonestBlocks r := by
    intro B hB
    have htime : 0 ≤ evtTime r i := by
      simp only [evtTime, Model.Run.cutTime, List.getElem?_eq_getElem hi]
      exact (hv.in_horizon _ (List.getElem_mem hi)).1
    exact ⟨y, i + 1, evtTime r i, hi, htime, fun n hn =>
      ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
        (n + 1) (i + 1) (by omega) hi, hy, reportTreeBound hB⟩
  have hwsub : (Reads.atCut r w k).node.fg.tree ⊆ HonestBlocks r :=
    fun B hB => ⟨w, k, t, hk, ht, hbefore, hw, hB⟩
  have hcoh := held_coherent r hv hnc (S := HonestBlocks r)
    (fun B ⟨x, j, _, _, _, _, _, hB⟩ => mem_heldBlocks.mpr ⟨x, j, hB⟩)
  exact (heldDescendantAboveReset_of_served_carrier reportReachable (reachable_at_held_cut w hk)
    hcoh hrsub hwsub
    .refl hCP hC hH hP).2.2.2

/-- Separate replay of the report store and the actual report-to-signed-parent
transfer from the height conclusion at every holder. -/
theorem finalCrossedParent_of_transfer {g a z : Time}
    (reportReachable : ∀ x j q, (fgBeforeCall r x j q).Reachable
      (epbsAC (Family.params (Reads.atCut r x j))).genesisPayload)
    (reportTreeBound : ∀ x j q,
      (fgBeforeCall r x j q).tree ⊆ (Reads.atCut r x (j + 1)).node.fg.tree)
    (reportParent : ∀ u x j q Φ E C h i B, HealthyRun r g → DrainedAt ep r g a u z →
      r.2.point.HonestAt x (evtTime r j) → ReportEntry r x j q Φ E →
      C ∈ Φ.tree → eraseBlock C = E → C ∈ (fgBeforeCall r x j q).tree →
      slotStart r u ≤ evtTime r j → h < ((fgBeforeCall r x j q).σ C.root).h →
      HonestProposal r i B → evtTime r j + r.1.ΔAC ≤ slotStart r B.slot →
      slotStart r B.slot ≤ z →
      ∃ P ∈ HonestBlocks r, B.parent = some P.root ∧ Goldilocks.Anc (HonestBlocks r) C P) :
    FinalCrossedParent r g a z := by
  apply (finalCrossedParent_iff r g a z).mpr
  intro u x j q Φ E C h i B hrun hdr hx hreport hCΦ hE hC hu hh hB hdelay hz
  obtain ⟨P, hP, hparent, hCP⟩ :=
    reportParent u x j q Φ E C h i B hrun hdr hx hreport hCΦ hE hC hu hh hB hdelay hz
  have hj : j < r.2.events.length := by
    by_contra! hlen
    obtain ⟨e, he, _⟩ := hreport
    simp only [eventLog, List.getElem?_eq_none hlen] at he
    cases he
  exact ⟨P, hP, hparent, hCP, fun y k t hk ht hbefore hy hheld =>
    height_lt_at_cut_of_report_anc hrun.1.1 hrun.1.2 hj hx (reportReachable x j q)
      (reportTreeBound x j q) hC hh hCP hk ht hbefore hy hheld⟩

/-- Strict report-to-proposal ancestry identifies the actual signed parent as the last
edge, so the carry proof need not replay the proposer call a second time. -/
theorem finalCrossedParent_of_strict_report_ancestry {g a z : Time}
    (carry : ∀ u x j q Φ E C h i B, HealthyRun r g → DrainedAt ep r g a u z →
      r.2.point.HonestAt x (evtTime r j) → ReportEntry r x j q Φ E →
      C ∈ Φ.tree → eraseBlock C = E → C ∈ (fgBeforeCall r x j q).tree →
      slotStart r u ≤ evtTime r j → h < ((fgBeforeCall r x j q).σ C.root).h →
      HonestProposal r i B → evtTime r j + r.1.ΔAC ≤ slotStart r B.slot →
      slotStart r B.slot ≤ z →
      C.slot < B.slot ∧ Goldilocks.Anc (HonestBlocks r) C B) :
    FinalCrossedParent r g a z := by
  refine finalCrossedParent_of_transfer (reachable_fgBeforeCall (r := r))
    (fun x j q => (fgBeforeCall_tree_bounds (r := r) x j q).2) ?_
  intro u x j q Φ E C h i B hrun hdr hx hreport hCΦ hE hC hu hh hB hdelay hz
  obtain ⟨hslot, hCB⟩ := carry u x j q Φ E C h i B hrun hdr hx hreport hCΦ hE hC hu hh hB hdelay hz
  rcases hCB.cases_tail with heq | ⟨P, hCP, hp⟩
  · subst B
    exact (Nat.lt_irrefl _ hslot).elim
  · exact ⟨P, hp.1, hp.2.2, hCP⟩

end Consensus.EpbsGoldilocks

end
