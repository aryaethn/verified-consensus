module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Seed
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.ReportPair
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextComparable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.StoreFacts
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlotRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.HeadEntries
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.TallyIndex
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Safety
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # The source lock of a report

A report returns the deepest domain node below some live fast lock of its reporter
(`toFG`, `Spec/AC.lean`). Its raw source therefore lies below a held block named by a live
fast lock whose slot is at most two before the report's slot: the lock whose carry makes later
proposals extend the report (stock `FollowReportOrigin.lean:toFG_fast_candidate_origin_at`). -/

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

open Goldilocks

/-- **The source lock of a report.** The raw source `R` of a logged report lies below a block
of the report's frame named by a live fast lock of the reporter's pre-call AC state, of slot
at least the report's slot minus two. -/
theorem report_source_lock {y : V} {j p : Nat} {Φ : Frame (Fintype.card V)}
    {E : Beacon (Fintype.card V)} (hrep : ReportEntry r y j p Φ E)
    {R : Beacon (Fintype.card V)} (hR : R ∈ Φ.tree) (hRE : eraseBlock R = E) :
    let sp := Family.params (Reads.atCut r y j)
    ∃ e, (eventLog r y j)[p]? = some e ∧
      ∃ l ∈ AC.live sp (eraseState e.acPre) (eraseFrame Φ) (evtTime r j), l.fast ∧
        sp.slot (evtTime r j) ≤ l.slot + 2 ∧
        ∃ L ∈ Φ.tree, L.root = l.target.root ∧ Φ.Anc R L := by
  intro sp
  obtain ⟨e, he, ℓ, hc, hcall, hΦ, hsrc⟩ := hrep
  refine ⟨e, he, ?_⟩
  have hΦst : Φ = (fgBeforeCall r y j p).toFrame :=
    hΦ.symm.trans (report_frame_eq_replay he hc hcall)
  have hreach := reachable_fgBeforeCall (r := r) y j p
  have hinjΦ : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) Φ.tree := by
    rw [hΦst]
    intro X hX Y hY h
    exact (Store.accepted_tree _ _ _ _ hreach).2.1.1 hX.1 hY.1 h
  have hinjΨ : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (eraseFrame Φ).tree := by
    rw [hΦst]
    exact AC.erase_injOn hreach
  rw [hΦ] at hsrc
  dsimp only [epbsAC] at hsrc
  split at hsrc
  swap
  · cases hsrc
  obtain ⟨m, hm, hmE⟩ := Option.map_eq_some_iff.mp hsrc
  obtain ⟨⟨X, hX, hXr, -⟩, l, hl, hlf, hls, hml⟩ := (Confirmation.deepest_spec hm).1
  have hbs := AC.beacon_spec (sp := sp) (Φ := eraseFrame Φ) ⟨X, hX.1, hXr⟩
  have hRm : (eraseBlock R).root = m.root := by
    rw [hRE, ← hmE]; exact hbs.2
  have hmR : m = ⟨(eraseBlock R).root, m.status⟩ := by rw [hRm]
  rw [hmR] at hml
  obtain ⟨C, hC, hCr, hRC⟩ := anc_of_extends hinjΨ ⟨R, hR, rfl⟩ hml
  obtain ⟨L, hL, hLC, hRL⟩ := anc_of_anc_erase hinjΦ hR hRC
  refine ⟨l, hl, hlf, hls, L, hL, ?_, hRL⟩
  rw [← hCr, ← hLC]
  rfl

/-- **The locks a report starts from have slot at most the report's slot** (the `LockSlot`
invariant at the attest duty's pre-state, `report_acPre_tickPre`). -/
theorem report_lock_slot_le (hv : (epbsSystem ep V).Valid r) {y : V} {j p : Nat}
    {Φ : Frame (Fintype.card V)} {E : Beacon (Fintype.card V)} (hrep : ReportEntry r y j p Φ E) :
    ∃ e, (eventLog r y j)[p]? = some e ∧ ∀ l ∈ e.acPre.locks,
      l.slot ≤ (Family.params (Reads.atCut r y j)).slot (evtTime r j) := by
  obtain ⟨t, pre, e, hev, hw, hds, -, he, hpre⟩ := report_acPre_tickPre hrep
  refine ⟨e, he, fun l hl => ?_⟩
  have hjl : j < r.2.events.length := (List.getElem?_eq_some_iff.mp hev).1
  have hjt : evtTime r j = t := by
    change r.2.cutTime (j + 1) = t
    simp only [Model.Run.cutTime, hev]; rfl
  have hevj : r.2.events[j] = .tick y t :=
    Option.some.inj ((List.getElem?_eq_getElem hjl).symm.trans hev)
  have h0 : 0 ≤ t := by
    have h := (show r.2.ExecutionValid from hv).in_horizon _ (List.getElem_mem hjl)
    rw [hevj] at h
    exact h.1
  set c := (Family.params (Reads.atCut r y j)).slot (evtTime r j) with hc
  have hd : (0 : Int) < 4 * r.1.ΔAC := Int.mul_pos (by decide) r.1.ΔAC_pos
  have hts : t < 4 * r.1.ΔAC * (c + 1 : Nat) := by
    have hs := ProtocolBlocks.slot_eq (Family.params (Reads.atCut r y j)) (hjt ▸ h0)
    change (c : Int) = evtTime r j / (4 * r.1.ΔAC) at hs
    have h1 := Int.lt_ediv_add_one_mul_self (evtTime r j) hd
    push_cast
    rw [hs, ← hjt]
    linarith
  have hT : ∀ k < j, ∀ ev, r.2.events[k]? = some ev → ev.node = y → ev.phase ≠ 0 →
      ev.time < 4 * r.1.ΔAC * (c + 1 : Nat) := by
    intro k hk ev hke _ _
    have hkl : k < r.2.events.length := hk.trans hjl
    have hsort := List.pairwise_iff_getElem.mp (show r.2.ExecutionValid from hv).sorted k j hkl
      hjl hk
    rw [Option.some.inj ((List.getElem?_eq_getElem hkl).symm.trans hke), hevj] at hsort
    rcases hsort with hlt | ⟨heq, -⟩
    · exact lt_trans hlt hts
    · exact heq ▸ hts
  have hLS := (Family.nodeStepOn_tickPre r (Family.lockSlot_lift _ c).toStep y hev hw hts
    (pre := pre) (post := [.attest, .retry]) hds (Family.lockSlot_atCut r hv y hjl.le c hT)).1
  rw [hpre] at hl
  exact ((AC.lockSlot_iff.mp hLS).2 l (by erw [Family.tickPre_eq]; exact hl)).1

/-- **The fast-lock carry in a frame window** (named input; stock
`RegularTransfer.lean:244`, `regular_later_heads_at`, second clause). In a warm frame window,
every honest proposal at least two slots after an honest cut holding a live fast lock of slot
at least that cut's slot minus two extends the held block that the lock names. The offset is
from the cut's slot, which is at least the lock's slot, so this is weaker than stock's
`l.slot + 2` for a lock first held in the slot after its own (a regular fast lock). To be
supplied from the joint carry in its pre-reset form. -/
def WindowFastCarry (r : (epbsSystem ep V).Run) (g b : Time) (s₀ N M : Nat) (top : Prop)
    (J : Beacon (Fintype.card V)) : Prop :=
  HealthyRun r g → NetService r g b → CatchRun r g (2 * r.1.ΔAC) → b ≤ r.2.horizon →
  FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J →
  max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀ → slotStart r N + 2 * r.1.ΔAC ≤ b →
  ∀ y j p e, r.2.point.HonestAt y (evtTime r j) → (eventLog r y j)[p]? = some e →
  slotStart r (s₀ + 2 * ep.k) ≤ evtTime r j → evtTime r j ≤ slotStart r N + 2 * r.1.ΔAC →
  ∀ l ∈ AC.live (Family.params (Reads.atCut r y j)) (eraseState e.acPre)
    (eraseFrame (fgBeforeCall r y j p).toFrame) (evtTime r j), l.fast →
  (Family.params (Reads.atCut r y j)).slot (evtTime r j) ≤ l.slot + 2 →
  ∀ L ∈ HonestBlocks r, L.root = l.target.root →
  ∀ w k q e' ℓ, r.2.point.HonestAt w (evtTime r k) →
  (eventLog r w k)[q]? = some e' → e'.cut = .ac ℓ → ℓ.call = .proposal →
  ℓ.frame = (fgBeforeCall r w k q).toFrame →
  ∀ d h, ((epbsAC (Family.params (Reads.atCut r w k))).proposal
    e'.acPre ℓ.frame (evtTime r k)).2 = some (d, h) →
  slotStart r ((Family.params (Reads.atCut r y j)).slot (evtTime r j) + 2) ≤ evtTime r k →
  evtTime r k ≤ slotStart r N →
  ∃ D ∈ ℓ.frame.tree, eraseBlock D = d.head ∧ D ∈ HonestBlocks r ∧
    Goldilocks.Anc (HonestBlocks r) L D

/-- Moving a live lock in the current domain preserves its slot and fast bit and puts its
beacon below the stored lock's beacon. This transfer needs no agreement on the payload status
used by a later walk. -/
theorem liveLock_ancestor_of_stored (hclean : CleanRun r) {y : V} {j p : Nat}
    (hy : r.2.point.HonestAt y (evtTime r j))
    {e : LogEntry (Family.params (Reads.atCut r y j))} (he : (eventLog r y j)[p]? = some e)
    {l : Lock} (hl : l ∈ AC.live (Family.params (Reads.atCut r y j)) (eraseState e.acPre)
      (eraseFrame (fgBeforeCall r y j p).toFrame) (evtTime r j))
    {L : Beacon (Fintype.card V)} (hL : L ∈ HonestBlocks r) (hLr : L.root = l.target.root) :
    ∃ m ∈ e.acPre.locks, m.slot = l.slot ∧ m.fast = l.fast ∧
      ∃ P ∈ HonestBlocks r, P.root = m.target.root ∧ Anc (HonestBlocks r) L P := by
  obtain ⟨m, hm, _, _, hslot, hfast, _, _, hbelow⟩ := AC.mem_live hl
  obtain ⟨L', hL', hL'r⟩ := AC.live_root hl
  obtain ⟨X, hX, rfl⟩ := hL'
  have hr := reachable_fgBeforeCall (r := r) y j p
  have hsub := fgBeforeCall_honestBlocks hclean.1
    (isCall_of_log_index (List.getElem?_eq_some_iff.mp he).1).1 hy (p := p)
  have hcoh := FGProjection.RunCuts.held_coherent r hclean.1 hclean.2
    (S := HonestBlocks r) fun _ ⟨z, i, _, _, _, _, _, h⟩ =>
      FGProjection.RunCuts.mem_heldBlocks.mpr ⟨z, i, h⟩
  obtain rfl : X = L := hcoh.1 (hsub hX.1) hL (hL'r.trans hLr.symm)
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root)
      (fgBeforeCall r y j p).toFrame.tree :=
    (Store.accepted_tree _ _ _ _ hr).2.1.1.mono fun _ h => h.1
  have htarget : l.target = ⟨(eraseBlock X).root, l.target.status⟩ := by
    rw [hL'r]
  rw [htarget] at hbelow
  obtain ⟨C, _, hCr, hLC⟩ := anc_of_extends (AC.erase_injOn hr) ⟨X, hX, rfl⟩ hbelow
  obtain ⟨P, hP, hPC, hLP⟩ := anc_of_anc_erase hinj hX hLC
  exact ⟨m, hm, hslot.symm, hfast.symm, P, hsub hP.1, by rw [← hCr, ← hPC]; rfl,
    hLP.mono (fun _ h => hsub h.1)⟩

/-- It suffices to carry the stored fast locks at the logged pre-state: the live read can
shorten a lock's beacon line, but cannot move it to a different branch. -/
theorem windowFastCarry_of_stored {g b : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)}
    (carry : HealthyRun r g → NetService r g b → CatchRun r g (2 * r.1.ΔAC) → b ≤ r.2.horizon →
      FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J →
      max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀ → slotStart r N + 2 * r.1.ΔAC ≤ b →
      ∀ y j (p : Nat) (e : LogEntry (Family.params (Reads.atCut r y j))),
      r.2.point.HonestAt y (evtTime r j) → (eventLog r y j)[p]? = some e →
      slotStart r (s₀ + 2 * ep.k) ≤ evtTime r j → evtTime r j ≤ slotStart r N + 2 * r.1.ΔAC →
      ∀ (m : Lock), m ∈ e.acPre.locks → m.fast →
      (Family.params (Reads.atCut r y j)).slot (evtTime r j) ≤ m.slot + 2 →
      ∀ P ∈ HonestBlocks r, P.root = m.target.root →
      ∀ w k q e' ℓ, r.2.point.HonestAt w (evtTime r k) →
      (eventLog r w k)[q]? = some e' → e'.cut = .ac ℓ → ℓ.call = .proposal →
      ℓ.frame = (fgBeforeCall r w k q).toFrame →
      ∀ d h, ((epbsAC (Family.params (Reads.atCut r w k))).proposal
        e'.acPre ℓ.frame (evtTime r k)).2 = some (d, h) →
      slotStart r ((Family.params (Reads.atCut r y j)).slot (evtTime r j) + 2) ≤ evtTime r k →
      evtTime r k ≤ slotStart r N →
      ∃ D ∈ ℓ.frame.tree, eraseBlock D = d.head ∧ D ∈ HonestBlocks r ∧ Anc (HonestBlocks r) P D) :
    WindowFastCarry r g b s₀ N M top J := by
  intro hh hn hc hb hW hg hNb y j p e hy he hj hhi l hl hf hs L hL hLr
    w k q e' ℓ hw he' hcut hcall hframe d h hd hk hkN
  obtain ⟨m, hm, hms, hmf, P, hP, hPr, hLP⟩ := liveLock_ancestor_of_stored hh.1 hy he hl hL hLr
  obtain ⟨D, hD, hDe, hDH, hPD⟩ := carry hh hn hc hb hW hg hNb y j p e hy he hj hhi
    m hm (hmf.symm ▸ hf) (hms.symm ▸ hs) P hP hPr w k q e' ℓ hw he' hcut hcall hframe d h hd hk hkN
  exact ⟨D, hD, hDe, hDH, hLP.trans hPD⟩

/-- A fast lock in any honest logged pre-state has a same-slot writing tally, including when
the write occurred in an earlier call of the enclosing event. -/
theorem entry_fastLock_writer (hv : (epbsSystem ep V).Valid r) {y : V} {j p : Nat}
    (hy : r.2.point.HonestAt y (evtTime r j))
    {e : LogEntry (Family.params (Reads.atCut r y j))} (he : (eventLog r y j)[p]? = some e)
    {l : Lock} (hl : l ∈ e.acPre.locks) (hf : l.fast = true) :
    ∃ v k q x, WrittenBy r l (j + 1) v k q x ∧ FastWriter r l v k q := by
  have hj := (isCall_of_log_index (List.getElem?_eq_some_iff.mp he).1).1
  let Good (ls : List Lock) := ∀ l ∈ ls, l.fast = true →
    ∃ v k q x, WrittenBy r l (j + 1) v k q x ∧ FastWriter r l v k q
  have chain {a b c : Node} (hab : RunExtends r a b) (hbc : RunExtends r b c) : RunExtends r a c := by
    obtain ⟨B, hB, hab⟩ := hab
    obtain ⟨_, _, hbc⟩ := hbc
    exact ⟨B, hB, hab.trans (extends_mono (fun _ h => h) hbc)⟩
  have down {a b : Lock} (hs : a.slot = b.slot) (hf' : a.fast = b.fast)
      (hx : RunExtends r a.target b.target) :
      (∃ v k q x, WrittenBy r b (j + 1) v k q x ∧ FastWriter r b v k q) →
        ∃ v k q x, WrittenBy r a (j + 1) v k q x ∧ FastWriter r a v k q := by
    rintro ⟨v, k, q, x, hw, hfast⟩
    obtain ⟨hk, hkl, hvh, hq, hqs, hp, hc, hbx⟩ := writtenBy_iff.mp hw
    refine ⟨v, k, q, x, writtenBy_iff.mpr ⟨hk, hkl, hvh, hq, hqs.trans hs.symm, hp, hc,
      chain hx hbx⟩, fastWriter_iff.mpr fun hkind hfa => ?_⟩
    obtain ⟨f, x', hbf, hfx, hc', hh, hB, hn⟩ := fastWriter_iff.mp hfast hkind (hf'.symm ▸ hfa)
    exact ⟨f, x', chain hx hbf, hfx, hc', hh, hB, hn⟩
  have h0 : Good (Reads.atCut r y j).node.ac.locks := by
    intro a ha _
    have hcut : r.2.point.HonestAt y (r.2.cutTime j) :=
      fun hbad => hy (r.2.point.faultyAt_mono
        (((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
          j (j + 1) (Nat.le_succ j) hj) hbad)
    obtain ⟨v, k, q, x, hw, _, hfast⟩ := lock_writer_atCut_fast hv hj.le hcut ha
    obtain ⟨hk, hkl, hvh, hq, hs, hp, hc, hx⟩ := writtenBy_iff.mp hw
    exact ⟨v, k, q, x, writtenBy_iff.mpr ⟨hk.trans (Nat.lt_succ_self j), hkl, hvh, hq,
      hs, hp, hc, hx⟩, hfast⟩
  have hstep (i : Nat) (en : LogEntry (Family.params (Reads.atCut r y j)))
      (hi : (eventLog r y j)[i]? = some en) (ih : Good en.acPre.locks) : Good en.acPost.locks := by
    have hmem := List.mem_of_getElem? hi
    cases hc : en.cut with
    | fg f => rw [eventLog_fg_locks hmem hc]; exact ih
    | ac ℓ =>
      obtain ⟨self, hr⟩ := eventLog_ac_step r hv hmem hc
      by_cases hres : ℓ.call = .restart
      · rw [hres] at hr
        rw [← congrArg (fun z => z.1.locks) hr]
        exact ih
      have hfr := acCall_frame_eq_replay hi hc
      let st := fgBeforeCall r y j i
      have hb : BoundTree st.tree := by
        have hN := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y (j + 1))).2.1
        have hsub := (fgBeforeCall_tree_bounds (r := r) y j i).2
        exact boundTree_iff.mpr fun C hC P hP => boundTree_iff.mp hN C (hsub hC) P (hsub hP)
      have lift {a b : Node} (hx : Extends (eraseFrame ℓ.frame) a b) : RunExtends r a b := by
        have hsub := fgBeforeCall_honestBlocks hv hj hy (p := i)
        have hF := (Store.cache_invariants _ _ _ _ (reachable_fgBeforeCall (r := r) y j i)).1
        exact ⟨st.F, hsub hF, extends_of_erase (Ψ := st.toFrame) (fun _ h => hsub h.1)
          (hfr ▸ hx)⟩
      have hwrite := Compat.writeStep_step (t := evtTime r j) (AC.erase_anchored hb) (congrArg eraseFrame hfr.symm)
        en.acPre self ℓ.call hres
      rw [hr] at hwrite
      obtain ⟨_, qs, hqs, hw⟩ := Compat.writeStep_iff.mp hwrite
      intro a ha hfa
      rcases hw a ha with ⟨b, hb', hfb, hsb, hx, -⟩ | ⟨q, hq, hqf, hqa, _, hw', hfast, hpool⟩
      · exact down hsb.symm hfb.symm (lift (hfr.symm ▸ hx)) (ih b hb' (hfb.trans hfa))
      · have hq' : q ∈ Reads.talliesAt r y j := (mem_talliesAt_iff hv).mpr ⟨i, en, hi, by
          rw [tallyDelta_eq, hqs, List.length_append, Nat.add_sub_cancel, List.take_left]
          exact hq⟩
        obtain ⟨x, hx, hcx⟩ := Compat.writes_iff.mp hw'
        have hpooled : ReadPooled r y j q := readPooled_iff.mpr fun c hc => by
          obtain ⟨hs, u, hu⟩ := hpool c hc
          exact ⟨hs, u, entry_heads_cut hv y hmem _ hu⟩
        have hEq : q.frame = eraseFrame ℓ.frame := hqf.trans (congrArg eraseFrame hfr.symm)
        refine ⟨y, j, q, x, writtenBy_iff.mpr ⟨Nat.lt_succ_self j, hj, hy, hq', hqa, hpooled, hcx,
          lift (hEq ▸ hx)⟩, fastWriter_iff.mpr fun hk hf => ?_⟩
        obtain ⟨f, x', hf', hfx, hcx', hsc, hB, hne⟩ := Compat.fastWrites_iff.mp (hfast hk hf)
        exact ⟨f, x', lift (hEq ▸ hf'), hfx, hcx', hsc, hB, hne⟩
  exact (eventLog_locks_forward (P := fun _ => Good) h0 hstep).2 p e he l hl hf

/-- **Later proposals above an unfinalized report** (the body of D2's `FollowAboveFinality`),
from the frame-window fast-lock carry: the report's raw source lies below the block named by
its own source lock (`report_source_lock`), of slot at least the report's slot minus two, and
the carry puts every later honest proposal above that block. The finality and B-lock premises
are not needed. -/
theorem followAboveFinality_of_carry {g b : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (carry : WindowFastCarry r g b s₀ N M top J) :
    HealthyRun r g → NetService r g b → CatchRun r g (2 * r.1.ΔAC) → b ≤ r.2.horizon →
    FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J →
    max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀ → slotStart r N + 2 * r.1.ΔAC ≤ b →
    ∀ i B, HonestProposal r i B → s₀ + 2 * ep.k ≤ B.slot → B.slot + 1 ≤ N →
    ∀ y j p Φ E R, r.2.point.HonestAt y (evtTime r j) →
    evtTime r j = slotStart r (B.slot + 1) + 2 * r.1.ΔAC →
    ReportEntry r y j p Φ E → R ∈ Φ.tree → eraseBlock R = E →
    R ∈ HonestBlocks r → Goldilocks.Anc (HonestBlocks r) B R →
    (∃ e expiry, (eventLog r y j)[p]? = some e ∧
      (⟨⟨B.root, .pending⟩, B.slot, true, expiry⟩ : Lock) ∈ e.acPre.locks ∧
        B.slot + 1 ≤ expiry) →
    ∀ w k q e ℓ, r.2.point.HonestAt w (evtTime r k) →
    (eventLog r w k)[q]? = some e → e.cut = .ac ℓ → ℓ.call = .proposal →
    ℓ.frame = (fgBeforeCall r w k q).toFrame →
    ∀ d h, ((epbsAC (Family.params (Reads.atCut r w k))).proposal
      e.acPre ℓ.frame (evtTime r k)).2 = some (d, h) →
    slotStart r (B.slot + 3) ≤ evtTime r k → evtTime r k ≤ slotStart r N →
    ¬ Goldilocks.Anc (HonestBlocks r) R ℓ.frame.F →
    ∃ D ∈ ℓ.frame.tree, eraseBlock D = d.head ∧ D ∈ HonestBlocks r ∧
      Goldilocks.Anc (HonestBlocks r) R D := by
  intro hrun hnet hcatch hb hW hg hNb i B hB hwarm hBN y j p Φ E R hy hjt hrep hR hRE _ _ _
    w k q e ℓ hw he hc hcall hfr d h hd hk hkN _
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hrep' := hrep
  obtain ⟨e₀, he₀, ℓ₀, hc₀, hcall₀, hΦ₀, -⟩ := hrep'
  have hΦst : Φ = (fgBeforeCall r y j p).toFrame :=
    hΦ₀.symm.trans (report_frame_eq_replay he₀ hc₀ hcall₀)
  have hjl : j < r.2.events.length :=
    (isCall_of_log_index (List.getElem?_eq_some_iff.mp he₀).1).1
  have hsub : Φ.tree ⊆ HonestBlocks r := by
    rw [hΦst]
    exact fun X hX => fgBeforeCall_honestBlocks hrun.1.1 hjl hy hX.1
  obtain ⟨e', he', l, hl, hlf, hls, L, hL, hLr, hRL⟩ := report_source_lock hrep hR hRE
  obtain rfl : e' = e₀ := Option.some.inj (he'.symm.trans he₀)
  have hslot : (Family.params (Reads.atCut r y j)).slot (evtTime r j) = B.slot + 1 := by
    refine ProtocolBlocks.slot_of_mem _ (B.slot + 1) ?_ ?_
    · change 4 * r.1.ΔAC * ((B.slot + 1 : Nat) : Int) ≤ evtTime r j
      rw [hjt]; unfold slotStart; linarith only [hΔ]
    · change evtTime r j < 4 * r.1.ΔAC * ((B.slot + 1 + 1 : Nat) : Int)
      rw [hjt]; unfold slotStart; push_cast; linarith only [hΔ]
  have hmono {u v : Nat} (huv : u ≤ v) : slotStart r u ≤ slotStart r v :=
    mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr huv) (by linarith only [hΔ])
  rw [hΦst] at hl
  obtain ⟨D, hD, hDd, hDH, hLD⟩ := carry hrun hnet hcatch hb hW hg hNb y j p e' hy he'
    (by
      rw [hjt]
      have := hmono (show s₀ + 2 * ep.k ≤ B.slot + 1 by omega)
      linarith only [this, hΔ])
    (by rw [hjt]; have := hmono hBN; linarith only [this])
    l hl hlf hls L (hsub hL) hLr w k q e ℓ hw he hc hcall hfr d h hd
    (by rw [hslot]; exact hk) hkN
  exact ⟨D, hD, hDd, hDH, (hRL.mono hsub).trans hLD⟩

end Consensus.EpbsGoldilocks

end
