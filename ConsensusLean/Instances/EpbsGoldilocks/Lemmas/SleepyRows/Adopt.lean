module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Walk
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Inputs
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.TickRun
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Proposal
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReaderBatch
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.TargetSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.ParentSplit
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ProposerTally
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.TallyIndex
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.RegularTallyNative
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReadMajority
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReadClock
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.WalkDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.OwnHeld

/-! # A later regular update adopts a held proposal

A reader ready at `u ≥ t + 6Δ` ticks at the regular update `d = t_m + 6Δ ≤ u` of slot
`m = slot(u − 6Δ) ≥ slot(B)`. Right after that tick its record extends the PENDING node of a
proposal `B` whose proposer was ready at `t` and honest through `t + Δ`.

Mirrors stock `later_update_adopts_at` (`Goldilocks/Lemmas/Growing/Sleepy/Service/Later.lean:289`).
The reader's finalized root `F` is genesis or below an event, and every event is comparable
with the proposal: before the proposal slot's update directly (`pivot_event`, in place of stock
`updater_F_anc_proposal_at`, `Service/Held.lean:303`), later through an event above the
proposal. So `F` is comparable with the proposal; when the proposal is at or below `F`, `F`
covers it (stock `update_adopts_origin_at`, `Service/Later.lean:209`). Otherwise:
* the update reads a strict honest majority above the proposal (`reader_batch`, stock
  `proposal_majority_at_update_from`, `Service/Adopt.lean:101`), so its result is above it
  (`AC.regular_result_above`);
* the result is an event and is not vetoed (`regular_not_vetoed`, stock
  `result_not_vetoed_at`, `Service/Adopt.lean:180`), so it is recorded (`tick_regular`);
* in the proposal's own slot every honest HEAD extends it (`pivot_heads`, stock
  `honest_votes_eq_proposal_at_update_at`, `Service/Held.lean:283`); in a later slot a witness's
  update of the proposal's slot is an event above it, and `headExtends` carries it to the
  later HEADs (stock `later_update_adopts_gt_at`, `Service/Later.lean:253`); that event is
  the witness's confirmation or an earlier event above the proposal of label at most
  `slot(B) + 1`, and for slot `slot(B) + 1` the next-slot carry supplies the HEADs. -/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

/-- Every honest HEAD of slot `m`, recorded by an honest tally, extends `b` in the run. -/
def HeadsAbove (r : (epbsSystem ep V).Run) (m : Nat) (b : Node) : Prop :=
  ∀ (a : HeadVote (Fintype.card V)) (j : Nat), EmittedAt r a j → a.slot = m →
    RunExtends r b a.target

theorem headsAbove_iff {r : (epbsSystem ep V).Run} {m : Nat} {b : Node} : HeadsAbove r m b ↔
    ∀ (a : HeadVote (Fintype.card V)) (j : Nat), EmittedAt r a j → a.slot = m →
      RunExtends r b a.target := Iff.rfl

/-- A proposal is of a positive slot. -/
theorem Proposed.slot_pos {r : (epbsSystem ep V).Run} {i : Nat} {B : Beacon (Fintype.card V)}
    (hB : Proposed ep r i B) : 0 < B.slot := by
  obtain ⟨o, ho, it, hm, hauth, -⟩ := hB.2
  exact (released_proposer_item_tick ⟨i, Or.inl hB.1, ho⟩ hm hauth).1

/-- **An early HEAD targets a block of its slot**: before the deadline the gate admits only a
ready walk tip whose beacon is of the current slot, and `present` keeps its root. -/
theorem tryHead_early_slot {sp : Goldilocks.AC.ACParams} (A : State sp.n) (Φ : Frame sp.n)
    (t : Time) (self : Fin sp.n) (hroot : Set.InjOn Goldilocks.Block.root Φ.tree)
    (hEarly : t < sp.ts (sp.slot t) + sp.Δ) {e : AC.Em sp} (he : e ∈ (AC.tryHead sp A Φ t self).2)
    {v : HeadVote sp.n} (hv : e.msg = .head v) {B : Beacon sp.n} (hB : B ∈ Φ.tree)
    (hBr : B.root = v.target.root) : B.slot = v.slot := by
  classical
  unfold AC.tryHead at he
  dsimp only at he
  split at he
  · cases he
  rcases hw : AC.walk sp A Φ t false with ⟨U, H, d⟩
  rw [hw] at he
  dsimp only at he
  have hd : d.head = AC.beacon sp Φ H :=
    (congrArg (fun w : State sp.n × Node × _ => w.2.2.head) hw).symm.trans
      (congrArg (AC.beacon sp Φ) (congrArg (fun w => w.2.1) hw))
  split at he
  · cases he
  rename_i hgate
  have hwins := not_or.mp (not_or.mp (not_and.mp hgate hEarly)).2
  have hs : d.head.slot = sp.slot t := Classical.not_not.mp hwins.1
  rw [ite_eq_left (Classical.not_not.mp hwins.2)] at he
  split at he
  · cases he
  rw [List.mem_singleton] at he
  subst he
  cases hv
  have hHr : B.root = H.root := by rw [hBr, relabel_root]; rfl
  have hbe : AC.beacon sp Φ H = B := by
    unfold AC.beacon
    split
    · rename_i h
      exact hroot h.choose_spec.1 hB (h.choose_spec.2.trans hHr.symm)
    · rename_i h
      exact (h ⟨B, hB, hHr⟩).elim
  rw [← hbe, ← hd, hs]

section Leaves

variable (r : (epbsSystem ep V).Run)

/-- **An honest regular result is not vetoed**: every stored lock target is below genesis or an
earlier event (stock `SleepyInvariantUpTo.locks`, `Node/Defs.lean:157`), and events agree. -/
theorem regular_not_vetoed
    (hsafe : ∀ (r : (epbsSystem ep V).Run), SleepyRun r → ACServiceBefore r r.2.horizon →
      AnchoredFrames r → ∀ i x y, i ≤ r.2.events.length →
      EventWithin r i x → EventWithin r i y → CompatibleNodes r x y)
    (hrun : SleepyRun r) (hsvc : ACServiceBefore r r.2.horizon) (hfr : AnchoredFrames r)
    {y : V} {k p m : Nat} {c : Node} (hy : r.2.point.HonestAt y (evtTime r k))
    (hc : SlottedConfirmation r y k p m c) (hcΦ : ∃ X ∈
      (eraseFrame (Goldilocks.Node.frame (Reads.atCut r y k).node)).tree, X.root = c.root) :
    ¬ AC.veto (Family.params (Reads.atCut r y k)) (eraseState (Reads.atCut r y k).node.ac)
      (eraseFrame (Goldilocks.Node.frame (Reads.atCut r y k).node)) (evtTime r k) c := by
  have hv := hrun.1.1
  have hkl := hc.event_lt_length
  have hcut : HonestCut r y k := by
    refine ⟨hkl.le, fun hf => hy (r.2.faultyAt_mono ?_ hf)⟩
    have hl := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
    exact hl.cutTime_mono k (k + 1) (Nat.le_succ k) hkl
  obtain ⟨hT, hR, hFmem, hanch, -⟩ := Family.frame_wellFormed_atCut r y k
  have hcE : EventWithin r (k + 1) c :=
    ⟨y, k, p, Nat.lt_succ_self k, hy, confirmedEvent_iff_exists_slot.mpr ⟨m, hc⟩⟩
  have hFc := hanch c hcΦ
  -- every stored lock target in the frame is comparable with the result
  have hlocks : ∀ l ∈ (eraseState (Reads.atCut r y k).node.ac).locks,
      (Family.params (Reads.atCut r y k)).slot (evtTime r k) ≤ l.expiry →
      (∃ B ∈ (eraseFrame (Goldilocks.Node.frame (Reads.atCut r y k).node)).tree,
        B.root = l.target.root) →
      Extends (eraseFrame (Goldilocks.Node.frame (Reads.atCut r y k).node)) c l.target ∨
        Extends (eraseFrame (Goldilocks.Node.frame (Reads.atCut r y k).node)) l.target c := by
    intro l hl _ hlΦ
    have hla := locksAnchored r hrun hsvc hfr y k hcut l hl
    have hrun_cmp : CompatibleNodes r c l.target := by
      rcases hla with hg | ⟨x, hx, hlx⟩
      · -- the target is genesis, below every node of the frame
        right
        obtain ⟨QZ, hQZ, hZe⟩ := hFmem
        have hg' := genesis_le_store hv hcut hQZ.1
        rw [hg]
        refine RunExtends.trans hg' ⟨eraseBlock QZ, frame_honest hv hcut _ ⟨QZ, hQZ, rfl⟩, ?_⟩
        refine extends_mono (Ψ := ⟨HonestBlocks r, eraseBlock QZ, ∅⟩) (frame_honest hv hcut) ?_
        have hzr : (eraseBlock QZ).root =
            (eraseFrame (Goldilocks.Node.frame (Reads.atCut r y k).node)).F.root :=
          congrArg Goldilocks.Block.root hZe
        rw [show (⟨QZ.root, .pending⟩ : Node) = ⟨(eraseFrame (Goldilocks.Node.frame
          (Reads.atCut r y k).node)).F.root, .pending⟩ from by
            rw [← hzr]; rfl]
        exact hFc
      · have hx' : EventWithin r (k + 1) x := by
          obtain ⟨y', j, p', hj, hy', hc'⟩ := hx
          exact ⟨y', j, p', by omega, hy', hc'⟩
        rcases hsafe r hrun hsvc hfr (k + 1) x c hkl hx' hcE with hxc | hcx
        · exact Or.inr (RunExtends.trans hlx hxc)
        · exact run_extends_total hrun.1 hcx hlx
    rcases hrun_cmp with h1 | h1
    · exact Or.inl (extends_frame_of_run hrun.1 hcut hcΦ hlΦ h1)
    · exact Or.inr (extends_frame_of_run hrun.1 hcut hlΦ hcΦ h1)
  have hcmp := AC.anchor_comparable (sp := Family.params (Reads.atCut r y k))
    (A := eraseState (Reads.atCut r y k).node.ac) (t := evtTime r k) hFc
    (fun l hl => AC.live_comparable hR hlocks hl)
  exact fun hv' => hcmp.elim hv'.1 hv'.2

/-- **A deadline HEAD of the proposal's slot targets a block of that slot**: the deadline replay
(`deadline_cast_target_of_subset`) on the inputs `SleepyReadInputs.deadlineCast`. -/
theorem pivot_deadline_cast (hr : SleepyReadInputs ep V) (hrun : SleepyRun r)
    (hsvc : ACServiceBefore r r.2.horizon) (hfr : AnchoredFrames r)
    {i : Nat} {B : Beacon (Fintype.card V)} (hB : Proposed ep r i B)
    (hready : ReadyRead ep r (r.2.key B.proposer) (evtTime r i))
    (hhold : r.2.point.HonestAt (r.2.key B.proposer) (evtTime r i + r.1.ΔAC))
    {a : HeadVote (Fintype.card V)} {j : Nat} (hE : EmittedAt r a j) (ham : a.slot = B.slot)
    (hdl : evtTime r j = 4 * r.1.ΔAC * B.slot + r.1.ΔAC) :
    ∃ T ∈ (Reads.atCut r (r.2.key a.signer) (j + 1)).node.fg.tree,
      T.root = a.target.root ∧ T.slot = B.slot := by
  have hv := hrun.1.1
  obtain ⟨q, hq, hqa, hhon⟩ := emittedAt_iff.mp hE
  obtain ⟨-, hjt, -, -⟩ := head_cast_sends hv hq hqa
  have ht : q.time = slotStart r B.slot + r.1.ΔAC := hjt ▸ hdl
  have hHP : HonestProposal r i B := by
    refine ⟨hB, ?_⟩
    change r.2.point.HonestAt _ (4 * r.1.ΔAC * B.slot + r.1.ΔAC)
    rw [← hB.evtTime_eq]
    exact hhold
  obtain ⟨htgt, T, hT, hTr, hTs⟩ := deadline_cast_target_of_subset hv hHP
    (hr.deadlineCast r hrun hsvc hfr hB hready hhold) hq hqa ham ht hhon
  exact ⟨T, hT, hTr.trans (by rw [htgt]), hTs⟩

/-- **An honest HEAD of the proposal's slot targets a block of that slot.** Early casts take the
walk tip, of the current slot (`tryHead_early_slot`); deadline casts are `pivot_deadline_cast`. -/
theorem pivot_cast_slot (hr : SleepyReadInputs ep V) (hrun : SleepyRun r)
    (hsvc : ACServiceBefore r r.2.horizon) (hfr : AnchoredFrames r)
    {i : Nat} {B : Beacon (Fintype.card V)} (hB : Proposed ep r i B)
    (hready : ReadyRead ep r (r.2.key B.proposer) (evtTime r i))
    (hhold : r.2.point.HonestAt (r.2.key B.proposer) (evtTime r i + r.1.ΔAC))
    {a : HeadVote (Fintype.card V)} {j : Nat} (hE : EmittedAt r a j) (ham : a.slot = B.slot) :
    ∃ T ∈ (Reads.atCut r (r.2.key a.signer) (j + 1)).node.fg.tree,
      T.root = a.target.root ∧ T.slot = B.slot := by
  have hv := hrun.1.1
  obtain ⟨q, hq, hqa, -⟩ := emittedAt_iff.mp hE
  obtain ⟨e0, he0, -⟩ := cast_event r hv hq hqa
  have hjl : j < r.2.events.length := (List.getElem?_eq_some_iff.mp he0).1
  obtain ⟨-, hjt, -, -⟩ := head_cast_sends hv hq hqa
  obtain ⟨A, -, hs, hdl, -, hroot, -, -, -, -, -, ⟨self, e, he, hm⟩, -⟩ :=
    walkInput_of_head_cast r hv hq hqa
  have hF := cast_frame_F_mem r hv hq hqa
  obtain ⟨B', hB', hB'r⟩ := tryHead_target_root A q.frame q.time self hF e he a hm
  obtain ⟨D, hD, rfl⟩ := (tally_frame_retained r.2 hv _ j hjl q hq).2 hB'
  rcases hdl.lt_or_eq with hlt | hdeq
  · exact ⟨D, hD, hB'r, (tryHead_early_slot A q.frame q.time self hroot hlt he hm hB' hB'r).trans
      ham⟩
  · refine pivot_deadline_cast r hr hrun hsvc hfr hB hready hhold hE ham ?_
    rw [hjt, hdeq, ← ham, hs]
    rfl

/-- **An honest HEAD of the proposal's slot targets the proposal's PENDING node**, the
proposer ready at its slot start and honest one delay later; the proposal is then above
genesis in the run. -/
theorem pivot_head_eq (hr : SleepyReadInputs ep V) (hrun : SleepyRun r)
    (hsvc : ACServiceBefore r r.2.horizon) (hfr : AnchoredFrames r)
    {i : Nat} {B : Beacon (Fintype.card V)} (hB : Proposed ep r i B)
    (hready : ReadyRead ep r (r.2.key B.proposer) (evtTime r i))
    (hhold : r.2.point.HonestAt (r.2.key B.proposer) (evtTime r i + r.1.ΔAC))
    {a : HeadVote (Fintype.card V)} {j : Nat} (hE : EmittedAt r a j) (ham : a.slot = B.slot) :
    a.target = ⟨B.root, .pending⟩ ∧ RunExtends r ⟨B.root, .pending⟩ ⟨B.root, .pending⟩ ∧
      RunExtends r ⟨ep.genesisRoot, .pending⟩ ⟨B.root, .pending⟩ := by
  have hclean := hrun.1
  have hv := hclean.1
  have hΔ := r.1.ΔAC_pos
  obtain ⟨T, hT, hTr, hTs⟩ := pivot_cast_slot r hr hrun hsvc hfr hB hready hhold hE ham
  have hpend := emitted_target_pending hv hE hT hTr (hTs.trans ham.symm)
  obtain ⟨q, hq, hqa, hhon⟩ := emittedAt_iff.mp hE
  obtain ⟨e0, he0, -⟩ := cast_event r hv hq hqa
  have hjl : j < r.2.events.length := (List.getElem?_eq_some_iff.mp he0).1
  obtain ⟨-, hjt, -, hhi⟩ := head_cast_sends hv hq hqa
  -- the proposer is honest at the cast
  have hp : r.2.point.HonestAt (r.2.key B.proposer) q.time := by
    intro hf
    refine hhold (r.2.point.faultyAt_mono ?_ hf)
    rw [← hjt, hB.evtTime_eq]
    rw [ham] at hhi
    exact hhi
  -- the proposal is of a positive slot
  have hpos := hB.slot_pos
  obtain ⟨s, hs⟩ : ∃ s, B.slot = s + 1 := ⟨B.slot - 1, by omega⟩
  -- the cast frame's block of the target root is the proposal
  have hF := cast_frame_F_mem r hv hq hqa
  obtain ⟨A, -, -, -, -, -, -, -, -, -, -, ⟨self, e, he, hm'⟩, -⟩ :=
    walkInput_of_head_cast r hv hq hqa
  obtain ⟨B', hB', hB'r⟩ := tryHead_target_root A q.frame q.time self hF e he a hm'
  obtain ⟨D, hD, rfl⟩ := (tally_frame_retained r.2 hv _ j hjl q hq).2 hB'
  have hDT : D = T := by
    have h1 : (Reads.atCut r (r.2.key a.signer) (j + 1)).node.fg.blocks D.root = some D := hD
    have h2 : (Reads.atCut r (r.2.key a.signer) (j + 1)).node.fg.blocks T.root = some T := hT
    rw [show D.root = T.root from hB'r.trans hTr.symm, h2] at h1
    exact (Option.some.inj h1).symm
  subst hDT
  have hEB := slot_succ_tree_unique r hv hs hB hq hqa hp _ hB' (hTs.trans hs)
  have hroot : a.target.root = B.root := hB'r.symm.trans (congrArg Goldilocks.Block.root hEB)
  have htgt : a.target = ⟨B.root, .pending⟩ := by
    cases ht : a.target
    rw [ht] at hroot hpend
    simp only at hroot hpend
    rw [hroot, hpend]
  have hxj : r.2.point.HonestAt (r.2.key a.signer) (evtTime r j) := hjt ▸ hhon
  have hxcut : HonestCut r (r.2.key a.signer) (j + 1) := ⟨hjl, hxj⟩
  have hg := genesis_le_store hv hxcut hT
  rw [show (⟨D.root, .pending⟩ : Node) = ⟨B.root, .pending⟩ by rw [hTr, hroot]] at hg
  exact ⟨htgt, ⟨D, honestBlocks_of_cut hv hxcut hT, .refl⟩, hg⟩

/-- **In the proposal's slot every honest HEAD extends it**, the proposer ready at its slot
start and honest one delay later. -/
theorem pivot_heads (hr : SleepyReadInputs ep V) (hrun : SleepyRun r)
    (hsvc : ACServiceBefore r r.2.horizon) (hfr : AnchoredFrames r)
    {i : Nat} {B : Beacon (Fintype.card V)} (hB : Proposed ep r i B)
    (hready : ReadyRead ep r (r.2.key B.proposer) (evtTime r i))
    (hhold : r.2.point.HonestAt (r.2.key B.proposer) (evtTime r i + r.1.ΔAC)) :
    HeadsAbove r B.slot ⟨B.root, .pending⟩ := by
  intro a j hE ham
  obtain ⟨h1, h2, -⟩ := pivot_head_eq r hr hrun hsvc hfr hB hready hhold hE ham
  rw [h1]
  exact h2

/-- **Some honest HEAD of a slot is recorded** when its update is before the horizon: a
committee member ready at the HEAD duty (`committee_bound`) casts one (`ready_seat_casts`). -/
theorem honest_head_exists (hrun : SleepyRun r) (y : V) {s : Nat}
    (hd : updateTime r s ≤ r.2.horizon) :
    ∃ (a : HeadVote (Fintype.card V)) (j : Nat), EmittedAt r a j ∧ a.slot = s := by
  classical
  have hΔ := r.1.ΔAC_pos
  have hc := committee_bound hrun y s hd
  obtain ⟨v, hv'⟩ := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hc)
  obtain ⟨hvK, hrd, -⟩ := Finset.mem_filter.mp hv'
  obtain ⟨k', hk', rfl⟩ := Finset.mem_map.mp hvK
  obtain ⟨a, j, hE, -, ham⟩ := ready_seat_casts r hrun.1.1 hk' hrd
    (le_trans (by unfold updateTime; linarith) hd)
  exact ⟨a, j, hE, ham⟩

/-- **The label of a confirmation event is at most its slot**, on the unfolded body of
`SlottedConfirmation`: an optimistic read is of the current slot, a regular read is the update
tick's read of the previous slot (`regularTally_native`). -/
theorem event_label_le_of (hv : (epbsSystem ep V).Valid r) {y : V} {j p ℓ : Nat} {x : Node}
    (hx : ∃ e, (eventLog r y j)[p]? = some e ∧ ∃ ℓ', e.cut = .ac ℓ' ∧
      ((∃ q ∈ e.acPost.tallies.take (e.acPost.tallies.length - e.acPre.tallies.length),
        q.kind = .regular ∧ q.slot = ℓ ∧
          Confirmation.getConfirmation q.frame q.slot q.heads = some x) ∨
      let sp := Family.params (Reads.atCut r y j)
      let t := evtTime r j
      let Φ := eraseFrame ℓ'.frame
      ℓ = sp.slot t ∧ ∃ U, OptimisticInput e ℓ' t U ∧ Confirmation.optimisticSelect sp Φ t
        (AC.joined sp U t) (AC.veto sp U Φ t) (U.headView Φ (sp.slot t) ⊤) = some x)) :
    4 * r.1.ΔAC * ℓ ≤ evtTime r j := by
  have hl := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  have hΔ := r.1.ΔAC_pos
  obtain ⟨e, he, ℓ', -, ⟨q, hq, hk, hs, -⟩ | ⟨hs, -⟩⟩ := hx
  · -- a regular read is the tick's update of the previous slot
    have hqi : q ∈ Reads.talliesAt r y j :=
      (mem_talliesAt_iff hv).mpr ⟨p, e, he, (tallyDelta_eq e).symm ▸ hq⟩
    obtain ⟨t, s', hev, -, hst, ht, hqe⟩ := regularTally_native
      (by simpa only [tallyDelta_eq] using (mem_talliesAt_iff hv (q := q)))
      (fun he' _ hc => eventLog_ac_step r hv he' hc) hqi hk
    have hqs : q.slot = s' := by rw [hqe]
    have htj : evtTime r j = t := by
      simp only [evtTime, Model.Run.cutTime, hev]
      rfl
    have hts : (Family.params (Reads.atCut r y j)).ts ((s' + 1 : Nat) : Int) =
        4 * r.1.ΔAC * ((s' + 1 : Nat) : Int) := rfl
    have hD : (Family.params (Reads.atCut r y j)).Δ = r.1.ΔAC := rfl
    rw [hst, hts, hD] at ht
    rw [htj, ← hs, hqs, ht]
    push_cast
    nlinarith
  · -- an optimistic read is of the current slot
    have hlen : j < r.2.events.length := by
      by_contra! hi
      simp [eventLog, List.getElem?_eq_none hi] at he
    have hj0 : 0 ≤ evtTime r j :=
      hl.cutTime_mono 0 (j + 1) (Nat.zero_le _) (Nat.succ_le_of_lt hlen)
    rw [hs]
    exact (ProtocolBlocks.ts_le_iff_le_slot (Family.params (Reads.atCut r y j)) hj0
      ((Family.params (Reads.atCut r y j)).slot (evtTime r j))).mpr le_rfl

/-- **The label of a confirmation event is at most its slot** (`event_label_le_of`). -/
theorem event_label_le (hv : (epbsSystem ep V).Valid r) {y : V} {j p ℓ : Nat} {x : Node}
    (hx : SlottedConfirmation r y j p ℓ x) : 4 * r.1.ΔAC * ℓ ≤ evtTime r j :=
  event_label_le_of r hv (slottedConfirmation_iff.mp hx)

/-- **An honest confirmation event of the proposal's slot or later, before that slot's update,
is comparable with the proposal**: its label is the slot or the next (`event_label_le`), an
honest HEAD of its label supports it (`SlottedConfirmation.sleepy_supporter`), and those HEADs
extend the proposal (`pivot_heads`, and the next-slot carry for slot `s + 1`). -/
theorem pivot_event_late (hr : SleepyReadInputs ep V)
    (hrun : SleepyRun r) (hsvc : ACServiceBefore r r.2.horizon) (hfr : AnchoredFrames r)
    {i : Nat} {B : Beacon (Fintype.card V)} (hB : Proposed ep r i B)
    (hready : ReadyRead ep r (r.2.key B.proposer) (evtTime r i))
    (hhold : r.2.point.HonestAt (r.2.key B.proposer) (evtTime r i + r.1.ΔAC))
    (hd : updateTime r B.slot ≤ r.2.horizon)
    {y : V} {j p ℓ : Nat} {x : Node} (hy : r.2.point.HonestAt y (evtTime r j))
    (hx : SlottedConfirmation r y j p ℓ x) (hℓ : B.slot ≤ ℓ)
    (hj : evtTime r j ≤ updateTime r B.slot) :
    CompatibleNodes r x ⟨B.root, .pending⟩ := by
  have hv := hrun.1.1
  have hΔ := r.1.ΔAC_pos
  obtain ⟨-, k, -, a, -, hE, -, haℓ, hxa⟩ :=
    SlottedConfirmation.sleepy_supporter hrun hsvc hy (hj.trans hd) hx
  have hpivot := pivot_heads r hr hrun hsvc hfr hB hready hhold
  -- the label is the proposal's slot or the next
  have hℓ1 : ℓ ≤ B.slot + 1 := by
    have h1 := event_label_le r hv hx
    by_contra hc
    have : ((B.slot + 2 : Nat) : Time) ≤ ℓ := Nat.cast_le.mpr (by omega)
    push_cast at this
    unfold updateTime at hj
    nlinarith
  have hBa : RunExtends r ⟨B.root, .pending⟩ a.target := by
    rcases hℓ.lt_or_eq with hlt | heq
    · exact hr.nextSlotCarry r hrun hsvc hfr hB hready hhold hpivot
        (honest_head_exists r hrun (r.2.key B.proposer) hd) a k hE (by omega)
    · exact hpivot a k hE (haℓ.trans heq.symm)
  exact run_extends_total hrun.1 hxa hBa

/-- **Every honest confirmation event before the update of the proposal's slot is comparable
with the proposal.** Events of an earlier batch slot are below every honest HEAD of the
proposal's slot (`headExtends`), which targets the proposal (`pivot_head_eq`). -/
theorem pivot_event (hr : SleepyReadInputs ep V)
    (hrun : SleepyRun r) (hsvc : ACServiceBefore r r.2.horizon) (hfr : AnchoredFrames r)
    {i : Nat} {B : Beacon (Fintype.card V)} (hB : Proposed ep r i B)
    (hready : ReadyRead ep r (r.2.key B.proposer) (evtTime r i))
    (hhold : r.2.point.HonestAt (r.2.key B.proposer) (evtTime r i + r.1.ΔAC))
    (hd : updateTime r B.slot ≤ r.2.horizon)
    {y : V} {j p ℓ : Nat} {x : Node} (hy : r.2.point.HonestAt y (evtTime r j))
    (hx : SlottedConfirmation r y j p ℓ x) (hj : evtTime r j ≤ updateTime r B.slot) :
    CompatibleNodes r x ⟨B.root, .pending⟩ := by
  rcases Nat.lt_or_ge ℓ B.slot with hlt | hge
  · obtain ⟨a, j', hE, ham⟩ := honest_head_exists r hrun (r.2.key B.proposer) hd
    obtain ⟨htgt, -, -⟩ := pivot_head_eq r hr hrun hsvc hfr hB hready hhold hE ham
    obtain ⟨w', j'', q, e, ℓ', hw', he, hc, hem⟩ :=
      honestLogHead_iff.mp (honestLogHead_of_emitted hrun.1.1 hE)
    have := hr.headExtends r hrun hsvc hfr y j p ℓ x hy hx w' j'' q e ℓ' a hw' he hc hem
      (ham ▸ hlt)
    rw [htgt] at this
    exact Or.inl this
  · exact pivot_event_late r hr hrun hsvc hfr hB hready hhold hd hy hx hge hj

end Leaves

variable {r : (epbsSystem ep V).Run}

private theorem time_of_tick {k : Nat} {y : V} {d : Time} (hk : r.2.events[k]? = some (.tick y d)) :
    evtTime r k = d := by
  simp only [evtTime, Model.Run.cutTime, hk]
  rfl

/-- **A reader ready within four delays after an update time ticks there and has joined.** -/
theorem update_tick (hv : (epbsSystem ep V).Valid r) {y : V} {u : Time} {m : Nat}
    (hy : ReadyRead ep r y u) (hdu : updateTime r m ≤ u)
    (hud : u ≤ updateTime r m + 4 * r.1.ΔAC) :
    ∃ k, r.2.events[k]? = some (.tick y (updateTime r m)) ∧
      AC.joined (Family.params (Reads.atCut r y k)) (eraseState (Reads.atCut r y k).node.ac)
        (updateTime r m) := by
  have hΔ := r.1.ΔAC_pos
  let d := updateTime r m
  have hd0 : 0 ≤ d := by unfold d updateTime; positivity
  have hc : (epbsSystem ep V).cDur (epbsContract ep) r = 19 * r.1.ΔAC := rfl
  obtain ⟨-, huh, hhon, hawk⟩ := hy
  have hhd : r.2.point.HonestAt y d := fun hf => hhon (r.2.faultyAt_mono hdu hf)
  have hawake : r.1.awake y d = true := hawk d (max_le hd0 (by rw [hc]; linarith)) hdu
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp (hv.tick_total y d hd0 (hdu.trans huh) hhd hawake)
  refine ⟨k, hk, ?_⟩
  change (Reads.atCut r y k).node.ac.restartTime ≤ (((Family.params (Reads.atCut r y k)).ts
    (((Family.params (Reads.atCut r y k)).slot d : Nat) - 1 : Int) : Time) : WithBot Time)
  rw [slot_updateTime]
  rcases restartTime_atCut (r := r) y k with he | ⟨j, hj, w, hw, he⟩
  · rw [he]; exact bot_le
  rw [he, WithBot.coe_le_coe]
  obtain ⟨-, hwk, hsl⟩ := hv.restart_at_wake y w (List.mem_of_getElem? hw)
  obtain ⟨hkl, e2⟩ := List.getElem?_eq_some_iff.mp hk
  obtain ⟨hjl, e1⟩ := List.getElem?_eq_some_iff.mp hw
  have hwd : w ≤ d := by
    have hkey := List.pairwise_iff_getElem.mp hv.sorted j k hjl hkl hj
    rw [e1, e2] at hkey
    rcases hkey with h | h
    · exact h.le
    · exact h.1.le
  have hlt : w - 1 < max 0 (u - 19 * r.1.ΔAC - 1) := by
    by_contra hge
    have h2 : r.1.awake y (w - 1) = true :=
      hawk (w - 1) (by rw [hc]; exact not_lt.mp hge) (by linarith)
    rw [h2] at hsl
    exact Bool.noConfusion hsl
  have hlt' := Int.add_one_le_of_lt hlt
  change w ≤ 4 * r.1.ΔAC * (((m + 1 : Nat) : Int) - 1)
  push_cast
  rcases max_cases 0 (u - 19 * r.1.ΔAC - 1) with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm] at hlt' <;>
    nlinarith

/-- **Sleepy participation has a ready validator at every represented time.** -/
theorem exists_ready (hrun : SleepyRun r) {t : Time} (ht0 : 0 ≤ t) (hth : t ≤ r.2.horizon) :
    ∃ w, ReadyRead ep r w t := by
  classical
  have hs := hrun.2.2.2.1 t ht0 hth
  let q := r.2.point.retain (r.2.point.lookAhead ((epbsSystem ep V).aheadDur (epbsContract ep) r) t)
  change (1 / 2 : ℚ) * ((q.readyAt _ t).card + q.faultCount t : ℚ) < (q.readyAt _ t).card at hs
  obtain ⟨w, hw⟩ : (q.readyAt ((epbsSystem ep V).cDur (epbsContract ep) r) t).Nonempty := by
    rw [← Finset.card_pos]
    by_contra h0
    have : (q.readyAt ((epbsSystem ep V).cDur (epbsContract ep) r) t).card = 0 := by omega
    rw [this] at hs
    have : (0 : ℚ) ≤ q.faultCount t := Nat.cast_nonneg _
    push_cast at hs
    linarith
  have hwq := (Finset.mem_filter.mp hw).2
  refine ⟨w, ht0, hth, fun hf => hwq.1 ?_, hwq.2⟩
  change w ∈ r.2.point.faultyAt _
  refine r.2.faultyAt_mono ?_ hf
  have hΔ := r.1.ΔAC_pos
  change t ≤ min (t + _) r.2.horizon
  refine le_min ?_ hth
  have : (0 : Time) ≤ (epbsSystem ep V).aheadDur (epbsContract ep) r := by
    change (0 : Time) ≤ ((5 : Nat) : Time) * r.1.ΔAC
    positivity
  linarith

/-- **The update's cover of `b` for a read at `u`**: at a cut up to the read, `b` is below the
finalized root, or below the record and an honest event with the read's walk taking its branch
once it is in the read frame. -/
def AdoptCover (r : (epbsSystem ep V).Run) (y : V) (u : Time) (b : Node) : Prop :=
  ∃ k ≤ ((epbsSystem ep V).trace r).endCut u,
    (RunExtends r b (Reads.atCut r y k).node.ac.latestConfirmed ∧
      (∃ z, EventWithin r k z ∧ RunExtends r b z) ∧
      ((∃ X ∈ (Goldilocks.Node.frame
          (Reads.atCut r y (((epbsSystem ep V).trace r).endCut u)).node).tree, X.root = b.root) →
        WalkSteps r y (((epbsSystem ep V).trace r).endCut u) b)) ∨
    RunExtends r b ⟨(Reads.atCut r y k).node.fg.F.root, .pending⟩

theorem adoptCover_iff {r : (epbsSystem ep V).Run} {y : V} {u : Time} {b : Node} :
    AdoptCover r y u b ↔ ∃ k ≤ ((epbsSystem ep V).trace r).endCut u,
      (RunExtends r b (Reads.atCut r y k).node.ac.latestConfirmed ∧
        (∃ z, EventWithin r k z ∧ RunExtends r b z) ∧
      ((∃ X ∈ (Goldilocks.Node.frame
          (Reads.atCut r y (((epbsSystem ep V).trace r).endCut u)).node).tree, X.root = b.root) →
        WalkSteps r y (((epbsSystem ep V).trace r).endCut u) b)) ∨
      RunExtends r b ⟨(Reads.atCut r y k).node.fg.F.root, .pending⟩ := Iff.rfl

/-- **The reader's update adopts every node all of whose slot's honest HEADs extend it.** -/
theorem update_adopts_of_heads
    (hsafe : ∀ (r : (epbsSystem ep V).Run), SleepyRun r → ACServiceBefore r r.2.horizon →
      AnchoredFrames r → ∀ i x y, i ≤ r.2.events.length →
      EventWithin r i x → EventWithin r i y → CompatibleNodes r x y)
    (hrun : SleepyRun r) (hsvc : ACServiceBefore r r.2.horizon) (hfr : AnchoredFrames r)
    {y : V} {u : Time} {m : Nat} (hy : ReadyRead ep r y u) (hdu : updateTime r m ≤ u)
    (hud : u < updateTime r m + 4 * r.1.ΔAC) {k : Nat}
    (hk : r.2.events[k]? = some (.tick y (updateTime r m)))
    (hjoin : AC.joined (Family.params (Reads.atCut r y k)) (eraseState (Reads.atCut r y k).node.ac)
      (updateTime r m)) {b : Node} (hb : b.status = .pending)
    (hFb : RunExtends r ⟨(Reads.atCut r y k).node.fg.F.root, .pending⟩ b)
    (hheads : HeadsAbove r m b) :
    (∃ p c, SlottedConfirmation r y k p m c ∧ RunExtends r b c) ∧
      RunExtends r b (Reads.atCut r y (k + 1)).node.ac.latestConfirmed := by
  have hv := hrun.1.1
  obtain ⟨x, H, hx, hbx, hVotes, hMaj⟩ :=
    reader_batch hrun hsvc hk hy hdu hud hjoin hb hFb
      fun a ha ham => by
        obtain ⟨j, hE⟩ := honestHead_iff.mp ha
        exact hheads a j hE ham
  obtain ⟨hT, hR, -, -, -⟩ := Family.frame_wellFormed_atCut r y k
  obtain ⟨c, hc, hxc⟩ := AC.regular_result_above hT hR hx H hVotes hMaj
  obtain ⟨⟨p, hp⟩, hrec⟩ := tick_regular r hv hk hjoin hc
  -- the frame of the pre-tick state holds only honest blocks
  have hkl : k < r.2.events.length := (List.getElem?_eq_some_iff.mp hk).1
  have hyk : r.2.point.HonestAt y (evtTime r k) := by
    rw [time_of_tick hk]
    exact fun hf => hy.2.2.1 (r.2.faultyAt_mono hdu hf)
  have hcut : HonestCut r y k := by
    refine ⟨hkl.le, fun hf => hyk (r.2.faultyAt_mono ?_ hf)⟩
    have hl := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
    exact hl.cutTime_mono k (k + 1) (Nat.le_succ k) hkl
  have hhon := frame_honest hv hcut
  have hxcR : RunExtends r x c := by
    obtain ⟨X, hX, -⟩ := hx
    exact ⟨X, hhon X hX, extends_mono (Ψ := ⟨HonestBlocks r, X, ∅⟩) hhon hxc⟩
  have hbc := RunExtends.trans hbx hxcR
  refine ⟨⟨p, c, hp, hbc⟩, RunExtends.trans hbc (hrec ?_)⟩
  have hcΦ := root_of_extends (by obtain ⟨X, hX, -, hXr, -⟩ := hx; exact ⟨X, hX, hXr⟩) hxc
  have := regular_not_vetoed r hsafe hrun hsvc hfr hyk hp hcΦ
  rwa [time_of_tick hk] at this

/-- **The update tick of a slot at or after the proposal's slot adopts it.** The reader is
ready at `u`, at most four delays after its update tick at `t_m + 6Δ`. -/
theorem update_adopts
    (hsafe : ∀ (r : (epbsSystem ep V).Run), SleepyRun r → ACServiceBefore r r.2.horizon →
      AnchoredFrames r → ∀ i x y, i ≤ r.2.events.length →
      EventWithin r i x → EventWithin r i y → CompatibleNodes r x y) (hr : SleepyReadInputs ep V)
    (hrun : SleepyRun r) (hsvc : ACServiceBefore r r.2.horizon) (hfr : AnchoredFrames r)
    {i : Nat} {B : Beacon (Fintype.card V)} (hB : Proposed ep r i B)
    (hready : ReadyRead ep r (r.2.key B.proposer) (evtTime r i))
    (hhold : r.2.point.HonestAt (r.2.key B.proposer) (evtTime r i + r.1.ΔAC))
    {y : V} {u : Time} (hy : ReadyRead ep r y u) {m : Nat} (hsm : B.slot ≤ m)
    (hmu : updateTime r m ≤ u) (hum : u < updateTime r m + 4 * r.1.ΔAC) :
    AdoptCover r y u ⟨B.root, .pending⟩ := by
  have hv := hrun.1.1
  have hΔ := r.1.ΔAC_pos
  have hl := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  have hpivot := pivot_heads r hr hrun hsvc hfr hB hready hhold
  obtain ⟨k, hk, hjoin⟩ := update_tick hv hy hmu hum.le
  have hkl : k < r.2.events.length := (List.getElem?_eq_some_iff.mp hk).1
  have hyd : r.2.point.HonestAt y (updateTime r m) :=
    fun hf => hy.2.2.1 (r.2.faultyAt_mono hmu hf)
  have hcut : HonestCut r y k := by
    refine ⟨hkl.le, fun hf => hyd (r.2.faultyAt_mono ?_ hf)⟩
    rw [← time_of_tick hk]
    exact hl.cutTime_mono k (k + 1) (Nat.le_succ k) hkl
  have hk1 : k + 1 ≤ ((epbsSystem ep V).trace r).endCut u := by
    refine Nat.le_findGreatest (m := k + 1) hkl ?_
    change r.2.cutTime (k + 1) ≤ u
    simp only [Model.Run.cutTime, hk]
    exact hmu
  have hdh : updateTime r B.slot ≤ r.2.horizon := by
    refine le_trans ?_ (hmu.trans hy.2.1)
    have := (Nat.cast_le (α := Time)).mpr hsm
    unfold updateTime
    nlinarith
  have hgB : RunExtends r ⟨ep.genesisRoot, .pending⟩ ⟨B.root, .pending⟩ := by
    obtain ⟨a, j, hE, ham⟩ := honest_head_exists r hrun (r.2.key B.proposer) hdh
    exact (pivot_head_eq r hr hrun hsvc hfr hB hready hhold hE ham).2.2
  -- events before the cut `i` of a tick at the proposal slot's update are comparable with it
  have hcmpAt : ∀ {x' : V} {i : Nat}, r.2.events[i]? = some (.tick x' (updateTime r B.slot)) →
      ∀ x, EventWithin r i x → CompatibleNodes r x ⟨B.root, .pending⟩ := by
    intro x' i hi x ⟨y', j, p, hj, hy', hc⟩
    obtain ⟨ℓ, hc⟩ := confirmedEvent_iff_exists_slot.mp hc
    refine pivot_event r hr hrun hsvc hfr hB hready hhold hdh hy' hc ?_
    have hle := hl.cutTime_mono (j + 1) (i + 1) (by omega) (List.getElem?_eq_some_iff.mp hi).1
    change evtTime r j ≤ evtTime r i at hle
    rwa [time_of_tick hi] at hle
  -- the reader's update adopts the proposal or its finalized root covers it, given the HEADs
  have hyk : r.2.point.HonestAt y (evtTime r k) := by rw [time_of_tick hk]; exact hyd
  have cover : (∀ x, EventWithin r k x → CompatibleNodes r x ⟨B.root, .pending⟩) →
      HeadsAbove r m ⟨B.root, .pending⟩ → HeadsAbove r (m + 1) ⟨B.root, .pending⟩ →
      AdoptCover r y u ⟨B.root, .pending⟩ := by
    intro hcmp hh hh1
    have adopt : RunExtends r ⟨(Reads.atCut r y k).node.fg.F.root, .pending⟩
        ⟨B.root, .pending⟩ → AdoptCover r y u ⟨B.root, .pending⟩ := by
      intro hF
      obtain ⟨⟨p, c, hc, hbc⟩, hrec⟩ :=
        update_adopts_of_heads hsafe hrun hsvc hfr hy hmu hum hk hjoin rfl hF hh
      refine ⟨k + 1, hk1, Or.inl ⟨hrec, ⟨c, ⟨y, k, p, Nat.lt_succ_self k, hyk,
        confirmedEvent_iff_exists_slot.mpr ⟨m, hc⟩⟩, hbc⟩, ?_⟩⟩
      intro hbΦ
      have hu0 : 0 ≤ u := hy.1
      have hKl : ((epbsSystem ep V).trace r).endCut u ≤ r.2.events.length := Nat.findGreatest_le _
      have hjK := honestCut_endCut hv hu0 hy.2.2.1
      have hzE : EventWithin r (((epbsSystem ep V).trace r).endCut u) c :=
        ⟨y, k, p, by omega, hyk, confirmedEvent_iff_exists_slot.mpr ⟨m, hc⟩⟩
      -- the proposal's block in the read frame is the proposal itself, of slot at most `m`
      have hbm : ∀ X ∈ (Goldilocks.Node.frame
          (Reads.atCut r y (((epbsSystem ep V).trace r).endCut u)).node).tree,
          X.root = B.root → X.slot ≤ m := by
        intro X hX hXr
        have hHP : HonestProposal r i B := by
          refine ⟨hB, ?_⟩
          change r.2.point.HonestAt _ (4 * r.1.ΔAC * B.slot + r.1.ΔAC)
          rw [← hB.evtTime_eq]
          exact hhold
        have hil : i < r.2.events.length := (List.getElem?_eq_some_iff.mp hB.1).1
        have hPcut : HonestCut r (r.2.key B.proposer) (i + 1) :=
          ⟨hil, fun hf => hhold (r.2.faultyAt_mono (show evtTime r i ≤ evtTime r i + r.1.ΔAC by
            linarith) hf)⟩
        have hBh := honestBlocks_of_cut hv hPcut (proposal_held_after hv hrun.1.2 hHP hB.slot_pos)
        rw [honestBlocks_root_inj hrun.1 (honestBlocks_of_cut hv hjK hX.1) hBh hXr]
        exact hsm
      exact walkSteps_iff.mpr (walkSteps_at_read hrun hsvc hk hy hmu hum.le hjoin (by omega) hKl
        (cutTime_endCut_le hv hu0) hF hbΦ hh1 (readClock hv hk hmu hum) hbm
        (walkPath_domain hrun hfr (hsafe r hrun hsvc hfr) hjK hzE hbc _))
    rcases (hfr y k hcut).1 with hg | ⟨x', hx', hFx'⟩
    · exact adopt (hg ▸ hgB)
    · rcases hcmp x' hx' with hxB | hBx
      · exact adopt (RunExtends.trans hFx' hxB)
      · rcases run_extends_total hrun.1 hFx' hBx with hFB | hBF
        · exact adopt hFB
        · exact ⟨k, by omega, Or.inr hBF⟩
  rcases hsm.lt_or_eq with hlt | rfl
  · -- a witness ready at the proposal slot's update
    obtain ⟨w, hw⟩ : ∃ w, ReadyRead ep r w (updateTime r B.slot) := by
      refine exists_ready hrun (by unfold updateTime; positivity) hdh
    obtain ⟨kw, hkw, hjw⟩ := update_tick hv hw le_rfl (by linarith)
    have hwd : r.2.point.HonestAt w (updateTime r B.slot) := hw.2.2.1
    have hwk : r.2.point.HonestAt w (evtTime r kw) := by
      rw [time_of_tick hkw]; exact hwd
    have hkwl : kw < r.2.events.length := (List.getElem?_eq_some_iff.mp hkw).1
    have hwcut : HonestCut r w kw := by
      refine ⟨hkwl.le, fun hf => hwk (r.2.faultyAt_mono ?_ hf)⟩
      exact hl.cutTime_mono kw (kw + 1) (Nat.le_succ kw) hkwl
    have hkwk : kw < k := by
      by_contra hge
      have hle := hl.cutTime_mono (k + 1) (kw + 1) (by omega) hkwl
      change evtTime r k ≤ evtTime r kw at hle
      rw [time_of_tick hk, time_of_tick hkw] at hle
      have := (Nat.cast_lt (α := Time)).mpr hlt
      unfold updateTime at hle
      nlinarith
    -- an honest event at or before the witness's update, above the proposal, of label `≤ s + 1`
    obtain ⟨y', j, p, ℓ, z, hjk, hy', hz, hℓ, hBz⟩ : ∃ y' j p ℓ z, j ≤ kw ∧
        r.2.point.HonestAt y' (evtTime r j) ∧ SlottedConfirmation r y' j p ℓ z ∧
        ℓ ≤ B.slot + 1 ∧ RunExtends r ⟨B.root, .pending⟩ z := by
      have viaF : RunExtends r ⟨(Reads.atCut r w kw).node.fg.F.root, .pending⟩
          ⟨B.root, .pending⟩ → ∃ y' j p ℓ z, j ≤ kw ∧
            r.2.point.HonestAt y' (evtTime r j) ∧ SlottedConfirmation r y' j p ℓ z ∧
            ℓ ≤ B.slot + 1 ∧ RunExtends r ⟨B.root, .pending⟩ z := by
        intro hFw
        obtain ⟨⟨pw, cw, hcw, hbcw⟩, -⟩ := update_adopts_of_heads hsafe hrun hsvc hfr hw
          le_rfl (by linarith) hkw hjw rfl hFw hpivot
        exact ⟨w, kw, pw, B.slot, cw, le_rfl, hwk, hcw, by omega, hbcw⟩
      rcases (hfr w kw hwcut).1 with hg | ⟨x', hx', hFx'⟩
      · exact viaF (hg ▸ hgB)
      · rcases hcmpAt hkw x' hx' with hxB | hBx
        · exact viaF (RunExtends.trans hFx' hxB)
        · obtain ⟨y', j, p, hj, hy', hc⟩ := hx'
          obtain ⟨ℓ, hc⟩ := confirmedEvent_iff_exists_slot.mp hc
          refine ⟨y', j, p, ℓ, x', hj.le, hy', hc, ?_, hBx⟩
          have h1 := event_label_le r hv hc
          have h2 := hl.cutTime_mono (j + 1) (kw + 1) (by omega) hkwl
          change evtTime r j ≤ evtTime r kw at h2
          rw [time_of_tick hkw] at h2
          by_contra hc'
          have : ((B.slot + 2 : Nat) : Time) ≤ ℓ := Nat.cast_le.mpr (by omega)
          push_cast at this
          unfold updateTime at h2
          nlinarith
    -- every honest HEAD of slot `m` extends the proposal
    have hheads : HeadsAbove r m ⟨B.root, .pending⟩ := by
      intro a j' hE hslot
      rcases Nat.lt_or_ge ℓ m with hℓm | hℓm
      · obtain ⟨w', j'', q, e, ℓ', hw', he, hc, hem⟩ :=
          honestLogHead_iff.mp (honestLogHead_of_emitted hv hE)
        exact RunExtends.trans hBz
          (hr.headExtends r hrun hsvc hfr y' j p ℓ z hy' hz w' j'' q e ℓ' a hw' he hc hem
            (hslot ▸ hℓm))
      · have hm1 : m = B.slot + 1 := by omega
        exact hr.nextSlotCarry r hrun hsvc hfr hB hready hhold hpivot
          (honest_head_exists r hrun (r.2.key B.proposer) hdh) a j' hE (hslot.trans hm1)
    -- and every honest HEAD of slot `m + 1`: the event's label is below it
    have hheads1 : HeadsAbove r (m + 1) ⟨B.root, .pending⟩ := by
      intro a j' hE hslot
      obtain ⟨w', j'', q, e, ℓ', hw', he, hc, hem⟩ :=
        honestLogHead_iff.mp (honestLogHead_of_emitted hv hE)
      exact RunExtends.trans hBz
        (hr.headExtends r hrun hsvc hfr y' j p ℓ z hy' hz w' j'' q e ℓ' a hw' he hc hem
          (by omega))
    -- the reader's events are comparable with the proposal, through the event above it
    refine cover (fun x hx => ?_) hheads hheads1
    have hzE : EventWithin r k z :=
      ⟨y', j, p, by omega, hy', confirmedEvent_iff_exists_slot.mpr ⟨ℓ, hz⟩⟩
    rcases hsafe r hrun hsvc hfr k x z hkl.le hx hzE with hxz | hzx
    · exact run_extends_total hrun.1 hxz hBz
    · exact Or.inr (RunExtends.trans hBz hzx)
  · exact cover (hcmpAt hk) hpivot fun a j hE hs =>
      hr.nextSlotCarry r hrun hsvc hfr hB hready hhold hpivot
        (honest_head_exists r hrun (r.2.key B.proposer) hdh) a j hE hs

/-- **The slot-`m` regular update adopts the proposal.** -/
theorem slot_update_adopts
    (hsafe : ∀ (r : (epbsSystem ep V).Run), SleepyRun r → ACServiceBefore r r.2.horizon →
      AnchoredFrames r → ∀ i x y, i ≤ r.2.events.length →
      EventWithin r i x → EventWithin r i y → CompatibleNodes r x y) (hr : SleepyReadInputs ep V)
    (r : (epbsSystem ep V).Run)
    (hrun : SleepyRun r) (hsvc : ACServiceBefore r r.2.horizon) (hfr : AnchoredFrames r)
    {i : Nat} {B : Beacon (Fintype.card V)} (hB : Proposed ep r i B)
    (hready : ReadyRead ep r (r.2.key B.proposer) (evtTime r i))
    (hhold : r.2.point.HonestAt (r.2.key B.proposer) (evtTime r i + r.1.ΔAC))
    {y : V} {u : Time} (hu : evtTime r i + 6 * r.1.ΔAC ≤ u) (hy : ReadyRead ep r y u) :
    AdoptCover r y u ⟨B.root, .pending⟩ := by
  have hΔ := r.1.ΔAC_pos
  have h4 : 0 < 4 * r.1.ΔAC := by linarith
  rw [hB.evtTime_eq] at hu
  -- the latest update before `u`: slot `m = slot(u − 6Δ)`
  let m : Nat := ((u - 6 * r.1.ΔAC) / (4 * r.1.ΔAC)).toNat
  have hu6 : 0 ≤ u - 6 * r.1.ΔAC := by
    have : (0 : Time) ≤ 4 * r.1.ΔAC * B.slot := by positivity
    linarith
  have hq : 0 ≤ (u - 6 * r.1.ΔAC) / (4 * r.1.ΔAC) := Int.ediv_nonneg hu6 h4.le
  have hm : (m : Int) = (u - 6 * r.1.ΔAC) / (4 * r.1.ΔAC) := Int.toNat_of_nonneg hq
  have hlo : 4 * r.1.ΔAC * m ≤ u - 6 * r.1.ΔAC := by
    rw [hm]; exact Int.mul_ediv_self_le h4.ne'
  have hhi : u - 6 * r.1.ΔAC < 4 * r.1.ΔAC * m + 4 * r.1.ΔAC := by
    rw [hm]
    have := Int.emod_lt_of_pos (u - 6 * r.1.ΔAC) h4
    have := Int.mul_ediv_add_emod (u - 6 * r.1.ΔAC) (4 * r.1.ΔAC)
    linarith
  have hsm : B.slot ≤ m := by
    by_contra hc
    have : (m : Int) + 1 ≤ B.slot := by exact_mod_cast Nat.lt_of_not_le hc
    nlinarith
  exact update_adopts hsafe hr hrun hsvc hfr hB hready hhold hy hsm
    (by unfold updateTime; linarith) (by unfold updateTime; linarith)

end Consensus.EpbsGoldilocks

end
