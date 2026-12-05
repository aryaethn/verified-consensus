module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Inputs
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Regular
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Proposal
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # A later regular update adopts a held proposal

A reader ready at `u ≥ t + 6Δ` ticks at the regular update `d = t_m + 6Δ ≤ u` of slot
`m = slot(u − 6Δ) ≥ slot(B)`. Right after that tick its record extends the PENDING node of a
proposal `B` whose proposer was ready at `t` and honest through `t + Δ`.

Mirrors stock `later_update_adopts_at` (`Goldilocks/Lemmas/Growing/Sleepy/Service/Later.lean:289`):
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

/-- The time of the regular update of slot `m`: `t_m + 6Δ = t_{m+1} + 2Δ`. -/
abbrev updateTime (r : (epbsSystem ep V).Run) (m : Nat) : Time := 4 * r.1.ΔAC * m + 6 * r.1.ΔAC

/-- Every honest HEAD of slot `m`, as its exact emission, extends `b` in the run. -/
def HeadsAbove (r : (epbsSystem ep V).Run) (m : Nat) (b : Node) : Prop :=
  ∀ (w : V) (j q : Nat) (e : LogEntry (Family.params (Reads.atCut r w j)))
    (ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r w j))))
    (a : HeadVote (Fintype.card V)), r.2.point.HonestAt w (evtTime r j) →
    (eventLog r w j)[q]? = some e → e.cut = .ac ℓ → (∃ em ∈ ℓ.emits, em.msg = .head a) →
    a.slot = m → RunExtends r b a.target

section Leaves

variable (r : (epbsSystem ep V).Run)

/-- **The update tick runs the regular update of slot `m` on the pre-tick state.** Its result
is a slotted confirmation of `y` at the tick, and if not vetoed it is below the record after
the tick. -/
theorem tick_regular {y : V} {k m : Nat}
    (hk : r.2.events[k]? = some (.tick y (updateTime r m)))
    (hjoin : AC.joined (Family.params (Reads.atCut r y k)) (eraseState (Reads.atCut r y k).node.ac)
      (updateTime r m)) {c : Node}
    (hc : Confirmation.getConfirmation (eraseFrame (Goldilocks.Node.frame (Reads.atCut r y k).node))
      m (AC.regularView (eraseState (Reads.atCut r y k).node.ac)
        (eraseFrame (Goldilocks.Node.frame (Reads.atCut r y k).node)) m) = some c) :
    (∃ p, SlottedConfirmation r y k p m c) ∧
      (¬ AC.veto (Family.params (Reads.atCut r y k)) (eraseState (Reads.atCut r y k).node.ac)
          (eraseFrame (Goldilocks.Node.frame (Reads.atCut r y k).node)) (updateTime r m) c →
        RunExtends r c (Reads.atCut r y (k + 1)).node.ac.latestConfirmed) := by
  sorry

/-- **The update reads a strict honest majority above `b`.** Every honest HEAD of slot `m`
extends `b`; the reader is ready within four delays after its update. Then a node `x` above
`b` (`b` itself, or the reader's finalized root when `b` is below it) is a candidate with an
early, unique vote from each signer of a set `H` that outnumbers the other participants. -/
theorem reader_batch (h : SleepyRowInputs ep V) (hrun : SleepyRun r)
    (hsvc : ACServiceBefore r r.2.horizon) (hfr : AnchoredFrames r) {y : V} {k m : Nat} {u : Time}
    (hk : r.2.events[k]? = some (.tick y (updateTime r m))) (hy : ReadyRead ep r y u)
    (hdu : updateTime r m ≤ u) (hud : u < updateTime r m + 4 * r.1.ΔAC) {b : Node}
    (hheads : HeadsAbove r m b) :
    let L := Reads.atCut r y k
    let A := eraseState L.node.ac
    let Φ := eraseFrame (Goldilocks.Node.frame L.node)
    ∃ x H, Confirmation.Candidate Φ m x ∧ RunExtends r b x ∧
      (∀ k ∈ H, ∃ a ∈ (A.headView Φ m ⊤).held, a.signer = k ∧
        a ∈ (A.headView Φ m (Goldilocks.AC.ETime.of
          ((Family.params L).ts m + 2 * (Family.params L).Δ))).support ∧ Extends Φ x a.target ∧
        ∀ a' ∈ (A.headView Φ m ⊤).held, a'.signer = k → a' = a) ∧
      ((A.headView Φ m ⊤).participants \ H).card < H.card := by
  sorry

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
        refine extends_mono (Ψ := ⟨HonestBlocks r, eraseBlock QZ, ∅⟩)
          (fun {_} h => frame_honest hv hcut _ h) ?_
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

/-- **In the proposal's slot every honest HEAD extends it**, the proposer ready at its slot
start and honest one delay later. -/
theorem pivot_heads (h : SleepyRowInputs ep V) (hrun : SleepyRun r)
    (hsvc : ACServiceBefore r r.2.horizon) (hfr : AnchoredFrames r)
    {i : Nat} {B : Beacon (Fintype.card V)} (hB : Proposed ep r i B)
    (hready : ReadyRead ep r (r.2.key B.proposer) (evtTime r i))
    (hhold : r.2.point.HonestAt (r.2.key B.proposer) (evtTime r i + r.1.ΔAC)) :
    HeadsAbove r B.slot ⟨B.root, .pending⟩ := by
  sorry

end Leaves

variable {r : (epbsSystem ep V).Run}

private theorem time_of_tick {k : Nat} {y : V} {d : Time} (hk : r.2.events[k]? = some (.tick y d)) :
    evtTime r k = d := by
  simp only [evtTime, Model.Run.cutTime, hk]
  rfl

/-- The slot of an update time. -/
private theorem slot_updateTime (L : Family.Local ep (Model.pubOf r.1)) (m : Nat) :
    (Family.params L).slot (updateTime r m) = m + 1 := by
  have hΔ := r.1.ΔAC_pos
  have h0 : 0 ≤ updateTime r m := by unfold updateTime; positivity
  have h := ProtocolBlocks.slot_eq (Family.params L) h0
  have hq : updateTime r m / (4 * (Family.params L).Δ) = (m + 1 : Nat) := by
    change (4 * r.1.ΔAC * m + 6 * r.1.ΔAC) / (4 * r.1.ΔAC) = _
    rw [show 4 * r.1.ΔAC * m + 6 * r.1.ΔAC = 2 * r.1.ΔAC + 4 * r.1.ΔAC * ((m + 1 : Nat) : Int) by
      push_cast; ring]
    rw [Int.add_mul_ediv_left _ _ (by positivity : (4 * r.1.ΔAC) ≠ 0)]
    rw [Int.ediv_eq_zero_of_lt (by positivity) (by linarith), zero_add]
  rw [hq] at h
  exact_mod_cast h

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
    (hud : u < updateTime r m + 4 * r.1.ΔAC) {b : Node} (hheads : HeadsAbove r m b) :
    ∃ k, r.2.events[k]? = some (.tick y (updateTime r m)) ∧
      (∃ p c, SlottedConfirmation r y k p m c ∧ RunExtends r b c) ∧
      RunExtends r b (Reads.atCut r y (k + 1)).node.ac.latestConfirmed := by
  have hv := hrun.1.1
  obtain ⟨k, hk, hjoin⟩ := update_tick hv hy hdu hud
  obtain ⟨x, H, hx, hbx, hVotes, hMaj⟩ :=
    reader_batch r h hrun hsvc hfr hk hy hdu hud hheads
  obtain ⟨hT, hR, -, -, -⟩ := Family.frame_wellFormed_atCut r y k
  obtain ⟨c, hc, hxc⟩ := AC.regular_result_above hT hR hx H hVotes hMaj
  obtain ⟨⟨p, hp⟩, hrec⟩ := tick_regular r hk hjoin hc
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
    exact ⟨X, hhon X hX, extends_mono (Ψ := ⟨HonestBlocks r, X, ∅⟩)
      (fun {_} h => hhon _ h) hxc⟩
  have hbc := RunExtends.trans hbx hxcR
  refine ⟨k, hk, ⟨p, c, hp, hbc⟩, RunExtends.trans hbc (hrec ?_)⟩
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
      RunExtends r ⟨B.root, .pending⟩ (Reads.atCut r y k).node.ac.latestConfirmed := by
  have hv := hrun.1.1
  have hΔ := r.1.ΔAC_pos
  have hpivot := pivot_heads r h hrun hsvc hfr hB hready hhold
  have hheads : HeadsAbove r m ⟨B.root, .pending⟩ := by
    rcases hsm.lt_or_eq with hlt | rfl
    · -- a witness ready at the proposal slot's update confirms above the proposal
      obtain ⟨w, hw⟩ : ∃ w, ReadyRead ep r w (updateTime r B.slot) := by
        refine exists_ready hrun (by unfold updateTime; positivity) (le_trans ?_ hy.2.1)
        have := (Nat.cast_le (α := Time)).mpr (Nat.succ_le_of_lt hlt)
        unfold updateTime at hmu ⊢
        push_cast at this
        nlinarith
      obtain ⟨kw, hkw, ⟨pw, cw, hcw, hbcw⟩, -⟩ := update_adopts_of_heads h hr hrun hsvc hfr hw
        le_rfl (by linarith) hpivot
      have hwk : r.2.point.HonestAt w (evtTime r kw) := by
        rw [time_of_tick hkw]; exact hw.2.2.1
      intro w' j q e ℓ a hw' he hcut hem hslot
      exact RunExtends.trans hbcw
        (hr.headExtends r hrun hsvc hfr w kw pw B.slot cw hwk hcw w' j q e ℓ a hw' he hcut hem
          (hslot ▸ hlt))
    · exact hpivot
  obtain ⟨k, hk, -, hrec⟩ := update_adopts_of_heads h hr hrun hsvc hfr hy hmu hum hheads
  refine ⟨k + 1, ?_, hrec⟩
  have hkl : k < r.2.events.length := (List.getElem?_eq_some_iff.mp hk).1
  refine Nat.le_findGreatest (m := k + 1) hkl ?_
  change r.2.cutTime (k + 1) ≤ u
  simp only [Model.Run.cutTime, hk]
  exact hmu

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
  obtain ⟨k, hk, hrec⟩ := update_adopts h hr hrun hsvc hfr hB hready hhold hy hsm
    (by unfold updateTime; linarith) (by unfold updateTime; linarith)
  exact ⟨k, hk, Or.inl hrec⟩

end Consensus.EpbsGoldilocks

end
