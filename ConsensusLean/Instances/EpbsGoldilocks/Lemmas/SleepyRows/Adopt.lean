module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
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

/-! # A later regular update adopts a held proposal

A reader ready at `u ≥ t + 6Δ` ticks at the regular update `d = t_m + 6Δ ≤ u` of slot
`m = slot(u − 6Δ) ≥ slot(B)`. Right after that tick its record extends the PENDING node of a
proposal `B` whose proposer was ready at `t` and honest through `t + Δ`.

Mirrors stock `later_update_adopts_at` (`Goldilocks/Lemmas/Growing/Sleepy/Service/Later.lean:289`).
The reader's finalized root `F` is at or below the proposal in its own slot (`pivot_F`, stock
`updater_F_anc_proposal_at`, `Service/Held.lean:303`) and comparable with it later (it is
anchored, and events agree); when the proposal is at or below `F`, `F` covers it (stock
`update_adopts_origin_at`, `Service/Later.lean:209`). Otherwise:
* the update reads a strict honest majority above the proposal (`reader_batch`, stock
  `proposal_majority_at_update_from`, `Service/Adopt.lean:101`), so its result is above it
  (`AC.regular_result_above`);
* the result is an event and is not vetoed (`regular_not_vetoed`, stock
  `result_not_vetoed_at`, `Service/Adopt.lean:180`), so it is recorded (`tick_regular`);
* in the proposal's own slot every honest HEAD extends it (`pivot_heads`, stock
  `honest_votes_eq_proposal_at_update_at`, `Service/Held.lean:283`); in a later slot a witness's
  update of the proposal's slot is an event above it, and `headExtends` carries it to the
  later HEADs (stock `later_update_adopts_gt_at`, `Service/Later.lean:253`). -/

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

section Leaves

variable (r : (epbsSystem ep V).Run)

/-- **An honest regular result is not vetoed**: every stored lock target is below genesis or an
earlier event (stock `SleepyInvariantUpTo.locks`, `Node/Defs.lean:157`), and events agree. -/
theorem regular_not_vetoed (h : SleepyRowInputs ep V) (hr : SleepyReadInputs ep V)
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
    have hla := hr.locksAnchored r hrun hsvc hfr y k hcut l hl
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
        rcases h.EventSafety r hrun hsvc hfr (k + 1) x c hkl hx' hcE with hxc | hcx
        · exact Or.inr (RunExtends.trans hlx hxc)
        · exact run_extends_total hrun.1 hcx hlx
    rcases hrun_cmp with h1 | h1
    · exact Or.inl (extends_frame_of_run hrun.1 hcut hcΦ hlΦ h1)
    · exact Or.inr (extends_frame_of_run hrun.1 hcut hlΦ hcΦ h1)
  have hcmp := AC.anchor_comparable (sp := Family.params (Reads.atCut r y k))
    (A := eraseState (Reads.atCut r y k).node.ac) (t := evtTime r k) hFc
    (fun l hl => AC.live_comparable hR hlocks hl)
  exact fun hv' => hcmp.elim hv'.1 hv'.2

/-- **An honest HEAD of the proposal's slot targets a block of that slot.** Early casts take the
walk tip, of the current slot (`tryHead_early_target`); deadline casts follow the proposer's walk
to the proposal (lane B's `walk_eq_pending_of_line` with `tryHead_target_of_ready_walk`). -/
theorem pivot_cast_slot (h : SleepyRowInputs ep V) (hrun : SleepyRun r)
    (hsvc : ACServiceBefore r r.2.horizon) (hfr : AnchoredFrames r)
    {i : Nat} {B : Beacon (Fintype.card V)} (hB : Proposed ep r i B)
    (hready : ReadyRead ep r (r.2.key B.proposer) (evtTime r i))
    (hhold : r.2.point.HonestAt (r.2.key B.proposer) (evtTime r i + r.1.ΔAC))
    {a : HeadVote (Fintype.card V)} {j : Nat} (hE : EmittedAt r a j) (ham : a.slot = B.slot) :
    ∃ T ∈ (Reads.atCut r (r.2.key a.signer) (j + 1)).node.fg.tree,
      T.root = a.target.root ∧ T.slot = B.slot := by
  sorry

/-- **In the proposal's slot every honest HEAD extends it**, the proposer ready at its slot
start and honest one delay later. -/
theorem pivot_heads (h : SleepyRowInputs ep V) (hrun : SleepyRun r)
    (hsvc : ACServiceBefore r r.2.horizon) (hfr : AnchoredFrames r)
    {i : Nat} {B : Beacon (Fintype.card V)} (hB : Proposed ep r i B)
    (hready : ReadyRead ep r (r.2.key B.proposer) (evtTime r i))
    (hhold : r.2.point.HonestAt (r.2.key B.proposer) (evtTime r i + r.1.ΔAC)) :
    HeadsAbove r B.slot ⟨B.root, .pending⟩ := by
  have hclean := hrun.1
  have hv := hclean.1
  have hΔ := r.1.ΔAC_pos
  intro a j hE ham
  obtain ⟨T, hT, hTr, hTs⟩ := pivot_cast_slot r h hrun hsvc hfr hB hready hhold hE ham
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
  obtain ⟨o, ho, it, hm, hauth, -⟩ := hB.2
  obtain ⟨hpos, -⟩ := released_proposer_item_tick ⟨i, Or.inl hB.1, ho⟩ hm hauth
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
  rw [htgt]
  have hxj : r.2.point.HonestAt (r.2.key a.signer) (evtTime r j) := hjt ▸ hhon
  have hxcut : HonestCut r (r.2.key a.signer) (j + 1) := ⟨hjl, hxj⟩
  refine ⟨D, honestBlocks_of_cut hv hxcut hT, .refl⟩

/-- **At the update of the proposal's slot an honest reader's finalized root is at or below
the proposal** (stock `updater_F_anc_proposal_at`, `Service/Held.lean:303`). -/
theorem pivot_F (h : SleepyRowInputs ep V) (hrun : SleepyRun r)
    (hsvc : ACServiceBefore r r.2.horizon) (hfr : AnchoredFrames r)
    {i : Nat} {B : Beacon (Fintype.card V)} (hB : Proposed ep r i B)
    (hready : ReadyRead ep r (r.2.key B.proposer) (evtTime r i))
    (hhold : r.2.point.HonestAt (r.2.key B.proposer) (evtTime r i + r.1.ΔAC))
    {y : V} {k : Nat} (hk : r.2.events[k]? = some (.tick y (updateTime r B.slot)))
    (hy : r.2.point.HonestAt y (updateTime r B.slot)) :
    RunExtends r ⟨(Reads.atCut r y k).node.fg.F.root, .pending⟩ ⟨B.root, .pending⟩ := by
  sorry

end Leaves

variable {r : (epbsSystem ep V).Run}

private theorem time_of_tick {k : Nat} {y : V} {d : Time} (hk : r.2.events[k]? = some (.tick y d)) :
    evtTime r k = d := by
  simp only [evtTime, Model.Run.cutTime, hk]
  rfl

/-- **A reader ready within four delays after an update time ticks there and has joined.** -/
theorem update_tick (hv : (epbsSystem ep V).Valid r) {y : V} {u : Time} {m : Nat}
    (hy : ReadyRead ep r y u) (hdu : updateTime r m ≤ u)
    (hud : u < updateTime r m + 4 * r.1.ΔAC) :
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

/-- **The reader's update adopts every node all of whose slot's honest HEADs extend it.** -/
theorem update_adopts_of_heads (h : SleepyRowInputs ep V) (hr : SleepyReadInputs ep V)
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
  have := regular_not_vetoed r h hr hrun hsvc hfr hyk hp hcΦ
  rwa [time_of_tick hk] at this

/-- **The update tick of a slot at or after the proposal's slot adopts it.** The reader is
ready at `u`, at most four delays after its update tick at `t_m + 6Δ`. -/
theorem update_adopts (h : SleepyRowInputs ep V) (hr : SleepyReadInputs ep V)
    (hrun : SleepyRun r) (hsvc : ACServiceBefore r r.2.horizon) (hfr : AnchoredFrames r)
    {i : Nat} {B : Beacon (Fintype.card V)} (hB : Proposed ep r i B)
    (hready : ReadyRead ep r (r.2.key B.proposer) (evtTime r i))
    (hhold : r.2.point.HonestAt (r.2.key B.proposer) (evtTime r i + r.1.ΔAC))
    {y : V} {u : Time} (hy : ReadyRead ep r y u) {m : Nat} (hsm : B.slot ≤ m)
    (hmu : updateTime r m ≤ u) (hum : u < updateTime r m + 4 * r.1.ΔAC) :
    ∃ k ≤ ((epbsSystem ep V).trace r).endCut u,
      RunExtends r ⟨B.root, .pending⟩ (Reads.atCut r y k).node.ac.latestConfirmed ∨
        RunExtends r ⟨B.root, .pending⟩ ⟨(Reads.atCut r y k).node.fg.F.root, .pending⟩ := by
  have hv := hrun.1.1
  have hΔ := r.1.ΔAC_pos
  have hl := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  have hpivot := pivot_heads r h hrun hsvc hfr hB hready hhold
  obtain ⟨k, hk, hjoin⟩ := update_tick hv hy hmu hum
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
  -- with the reader's finalized root at or below the proposal, the update adopts it
  have adopt : HeadsAbove r m ⟨B.root, .pending⟩ →
      RunExtends r ⟨(Reads.atCut r y k).node.fg.F.root, .pending⟩ ⟨B.root, .pending⟩ →
      ∃ k ≤ ((epbsSystem ep V).trace r).endCut u,
        RunExtends r ⟨B.root, .pending⟩ (Reads.atCut r y k).node.ac.latestConfirmed ∨
          RunExtends r ⟨B.root, .pending⟩ ⟨(Reads.atCut r y k).node.fg.F.root, .pending⟩ :=
    fun hh hF => ⟨k + 1, hk1, Or.inl
      (update_adopts_of_heads h hr hrun hsvc hfr hy hmu hum hk hjoin rfl hF hh).2⟩
  rcases hsm.lt_or_eq with hlt | rfl
  · -- a witness ready at the proposal slot's update confirms above the proposal
    obtain ⟨w, hw⟩ : ∃ w, ReadyRead ep r w (updateTime r B.slot) := by
      refine exists_ready hrun (by unfold updateTime; positivity) (le_trans ?_ hy.2.1)
      have := (Nat.cast_le (α := Time)).mpr (Nat.succ_le_of_lt hlt)
      unfold updateTime at hmu ⊢
      push_cast at this
      nlinarith
    obtain ⟨kw, hkw, hjw⟩ := update_tick hv hw le_rfl (by linarith)
    have hwd : r.2.point.HonestAt w (updateTime r B.slot) := hw.2.2.1
    have hFw := pivot_F r h hrun hsvc hfr hB hready hhold hkw hwd
    obtain ⟨⟨pw, cw, hcw, hbcw⟩, -⟩ := update_adopts_of_heads h hr hrun hsvc hfr hw
      le_rfl (by linarith) hkw hjw rfl hFw hpivot
    have hwk : r.2.point.HonestAt w (evtTime r kw) := by
      rw [time_of_tick hkw]; exact hwd
    have hheads : HeadsAbove r m ⟨B.root, .pending⟩ := by
      intro a j' hE hslot
      obtain ⟨w', j, q, e, ℓ, hw', he, hc, hem⟩ :=
        honestLogHead_iff.mp (honestLogHead_of_emitted hv hE)
      exact RunExtends.trans hbcw
        (hr.headExtends r hrun hsvc hfr w kw pw B.slot cw hwk hcw w' j q e ℓ a hw' he hc hem
          (hslot ▸ hlt))
    -- the reader's finalized root is comparable with the proposal
    have hcmp : CompatibleNodes r ⟨(Reads.atCut r y k).node.fg.F.root, .pending⟩
        ⟨B.root, .pending⟩ := by
      rcases (hfr y k hcut).1 with hg | ⟨x', hx', hFx'⟩
      · -- genesis is below the witness's finalized root, hence below the proposal
        have hwcut : HonestCut r w kw := by
          have hkwl : kw < r.2.events.length := (List.getElem?_eq_some_iff.mp hkw).1
          refine ⟨hkwl.le, fun hf => hwk (r.2.faultyAt_mono ?_ hf)⟩
          exact hl.cutTime_mono kw (kw + 1) (Nat.le_succ kw) hkwl
        have hFmem : (Reads.atCut r w kw).node.fg.F ∈ (Reads.atCut r w kw).node.fg.tree := by
          obtain ⟨hr', -⟩ := AC.nodeChain_iff.mp (Family.nodeChain_atCut r w kw)
          exact (Goldilocks.Store.cache_invariants _ _ _ _ hr').1
        left
        rw [hg]
        exact RunExtends.trans (genesis_le_store hv hwcut hFmem) hFw
      · have hkwk : kw < k := by
          by_contra hge
          have hle := hl.cutTime_mono (k + 1) (kw + 1) (by omega)
            ((List.getElem?_eq_some_iff.mp hkw).1)
          change evtTime r k ≤ evtTime r kw at hle
          rw [time_of_tick hk, time_of_tick hkw] at hle
          have := (Nat.cast_lt (α := Time)).mpr hlt
          unfold updateTime at hle
          nlinarith
        have hcwE : EventWithin r k cw :=
          ⟨w, kw, pw, hkwk, hwk, confirmedEvent_iff_exists_slot.mpr ⟨B.slot, hcw⟩⟩
        rcases h.EventSafety r hrun hsvc hfr k x' cw hkl.le hx' hcwE with hxc | hcx
        · exact run_extends_total hrun.1 (RunExtends.trans hFx' hxc) hbcw
        · exact run_extends_total hrun.1 hFx' (RunExtends.trans hbcw hcx)
    rcases hcmp with hFB | hBF
    · exact adopt hheads hFB
    · exact ⟨k, by omega, Or.inr hBF⟩
  · exact adopt hpivot (pivot_F r h hrun hsvc hfr hB hready hhold hk hyd)

/-- **The slot-`m` regular update adopts the proposal.** -/
theorem slot_update_adopts (h : SleepyRowInputs ep V) (hr : SleepyReadInputs ep V)
    (r : (epbsSystem ep V).Run)
    (hrun : SleepyRun r) (hsvc : ACServiceBefore r r.2.horizon) (hfr : AnchoredFrames r)
    {i : Nat} {B : Beacon (Fintype.card V)} (hB : Proposed ep r i B)
    (hready : ReadyRead ep r (r.2.key B.proposer) (evtTime r i))
    (hhold : r.2.point.HonestAt (r.2.key B.proposer) (evtTime r i + r.1.ΔAC))
    {y : V} {u : Time} (hu : evtTime r i + 6 * r.1.ΔAC ≤ u) (hy : ReadyRead ep r y u) :
    ∃ k ≤ ((epbsSystem ep V).trace r).endCut u,
      RunExtends r ⟨B.root, .pending⟩ (Reads.atCut r y k).node.ac.latestConfirmed ∨
        RunExtends r ⟨B.root, .pending⟩ ⟨(Reads.atCut r y k).node.fg.F.root, .pending⟩ := by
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
  exact update_adopts h hr hrun hsvc hfr hB hready hhold hy hsm
    (by unfold updateTime; linarith) (by unfold updateTime; linarith)

end Consensus.EpbsGoldilocks

end
