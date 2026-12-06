module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Seed
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CastWindow
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.FastLocks
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.ReportPair
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextComparable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.RunFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Walk
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.Agree
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlotRead
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.StoreFacts
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlotRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CommitteeHalf
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Kernel
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OptimisticSupporter
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposalHonest
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RefinedCounted
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.AfterReset
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.Ancestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReady
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.ProposalCall
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.WindowDescendant
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.SeedAssembly
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointStatus
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusChoice
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.SplitDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.HeadEntries
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.TallyIndex
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Safety
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.SeedCandidacy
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

/-- A report reads a joint lock at its attest duty, not necessarily a lock already present
at the pre-event cut. The report's block is below the stored target even when `live` clips it. -/
theorem report_jointLock (hv : (epbsSystem ep V).Valid r)
    {y : V} {j p : Nat} {Φ : Frame (Fintype.card V)} {E R : Beacon (Fintype.card V)}
    (hrep : ReportEntry r y j p Φ E) (hy : r.2.point.HonestAt y (evtTime r j))
    (hR : R ∈ Φ.tree) (hRE : eraseBlock R = E) :
    ∃ l, JointLock r ((Family.params (Reads.atCut r y j)).slot (evtTime r j) - 2) l (j + 1) ∧
      ∃ L ∈ (fgBeforeCall r y j p).tree, L.root = l.target.root ∧
        Anc (HonestBlocks r) R L := by
  obtain ⟨e, he, ℓ, hc, hcall, hΦ, a, l, ha, hdom, hl, hf, hage, _, ⟨D, hD, hDr⟩, hal⟩ :=
    report_entry_source hrep
  have hframe := hΦ.symm.trans (report_frame_eq_replay he hc hcall)
  have hj := (isCall_of_log_index (List.getElem?_eq_some_iff.mp he).1).1
  have hreach := reachable_fgBeforeCall (r := r) y j p
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) Φ.tree := by
    rw [hframe]
    exact (Store.accepted_tree _ _ _ _ hreach).2.1.1.mono fun _ h => h.1
  obtain ⟨Y, hY, hYr, _⟩ := hdom
  have hRr := (congrArg Block.root (hRE.trans ha)).trans
    (AC.beacon_spec (sp := Family.params (Reads.atCut r y j))
      (Φ := eraseFrame Φ) ⟨Y, hY.1, hYr⟩).2
  obtain ⟨L, hL, rfl⟩ := hD
  have hRL := anc_of_erased_extends hinj hR hL hRr hDr hal
  obtain ⟨t, pre, e', hev, hw, hds, _, he', hepre⟩ := report_acPre_tickPre hrep
  obtain rfl : e' = e := Option.some.inj (he'.symm.trans he)
  have ht : evtTime r j = t := by simp [evtTime, Model.Run.cutTime, hev]; rfl
  refine ⟨l, jointLock_iff.mpr (Or.inr
    ⟨y, j, t, pre, [.retry], rfl, hev, hw, hds, ht ▸ hy, ?_, hf, by omega⟩),
    L, (hframe ▸ hL).1, hDr, hRL.mono ?_⟩
  · have hpre : e'.acPre = (Family.tickPre r y j t pre).1.st.node.ac := by
      erw [Family.tickPre_eq r y j t pre]
      exact hepre
    exact hpre ▸ hl
  · intro X hX
    exact fgBeforeCall_honestBlocks hv hj hy (hframe ▸ hX).1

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
  have down {a b : Lock} (hs : a.slot = b.slot) (hf' : a.fast = b.fast)
      (hx : RunExtends r a.target b.target) :
      (∃ v k q x, WrittenBy r b (j + 1) v k q x ∧ FastWriter r b v k q) →
        ∃ v k q x, WrittenBy r a (j + 1) v k q x ∧ FastWriter r a v k q := by
    rintro ⟨v, k, q, x, hw, hfast⟩
    obtain ⟨hk, hkl, hvh, hq, hqs, hp, hc, hbx⟩ := writtenBy_iff.mp hw
    refine ⟨v, k, q, x, writtenBy_iff.mpr ⟨hk, hkl, hvh, hq, hqs.trans hs.symm, hp, hc,
      runExtends_trans hx hbx⟩, fastWriter_iff.mpr fun hkind hfa => ?_⟩
    obtain ⟨f, x', hbf, hfx, hc', hh, hB, hn⟩ := fastWriter_iff.mp hfast hkind (hf'.symm ▸ hfa)
    exact ⟨f, x', runExtends_trans hx hbf, hfx, hc', hh, hB, hn⟩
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
      have hwrite := Compat.writeStep_step (t := evtTime r j) (AC.erase_anchored hb)
        (congrArg eraseFrame hfr.symm) en.acPre self ℓ.call hres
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

open Classical in
/-- The writer of a fast lock gives a horizon-honest counted ballot of its slot, emitted no
later than the writing event. For a regular writer it is counted at the fast threshold, not
necessarily at the read's confirmation. -/
theorem fastWriter_countedBallot (hv : (epbsSystem ep V).Valid r)
    {l : Lock} {n k : Nat} {v : V} {q : Tally (Fintype.card V)} {x : Node}
    (hw : WrittenBy r l n v k q x) (hfast : FastWriter r l v k q) (hf : l.fast = true)
    (hhalf : 2 * ((r.2.sel (.c1 l.slot)).filter
        (fun i => ¬ r.2.point.HonestAt (r.2.key i) r.2.horizon)).card <
      min (Fintype.card V) ep.headSeats) :
    ∃ a i, i ≤ k ∧ EmittedAt r a i ∧ a.slot = l.slot ∧ RunExtends r l.target a.target ∧
      r.2.point.HonestAt (r.2.key a.signer) r.2.horizon := by
  obtain ⟨_, hkl, hvh, hq, hqs, hp, hc, hx⟩ := writtenBy_iff.mp hw
  have hτ : r.2.cutTime (k + 1) ≤ r.2.horizon := by
    have hv' : r.2.ExecutionValid := hv
    simp only [Model.Run.cutTime, List.getElem?_eq_getElem hkl]
    exact (hv'.in_horizon _ (List.getElem_mem hkl)).2
  have hhalf' := hqs.symm ▸ hhalf
  rcases Compat.confirms_iff.mp hc with ⟨hreg, _⟩ | ⟨hopt, _⟩
  · obtain ⟨f, _, hlf, _, _, hsc, _, _⟩ := fastWriter_iff.mp hfast hreg hf
    obtain ⟨S, hSc, _, hS⟩ := Compat.exists_score_set (D := q.heads) (P := Extends q.frame f)
    have hseat : S ⊆ r.2.sel (.c1 q.slot) := by
      intro i hi
      obtain ⟨a, ha, rfl, _, _, _⟩ := hS i hi
      exact hp.seated hv _ (Finset.mem_union_left _ ha)
    have hhalf'' : 2 * ((r.2.sel (.c1 q.slot)) ∩ (r.2.sel (.c1 q.slot)).filter
        (fun i => ¬ r.2.point.HonestAt (r.2.key i) r.2.horizon)).card <
        min (Fintype.card V) ep.headSeats := by
      rwa [Finset.inter_eq_right.mpr (Finset.filter_subset _ _)]
    obtain ⟨i, hi, hbad⟩ := Compat.half_quorum_honest hseat (hSc ▸ hsc) hhalf''
    have hhon : r.2.point.HonestAt (r.2.key i) r.2.horizon :=
      fun hn => hbad (Finset.mem_filter.mpr ⟨hseat hi, fun hh => hh hn⟩)
    obtain ⟨a, ha, rfl, _, hfa, _⟩ := hS i hi
    obtain ⟨hs, _, hpool⟩ := readPooled_iff.mp hp a (Finset.mem_union_left _ ha)
    obtain ⟨i, hik, he⟩ := pool_ballot_emitted hv (Nat.succ_le_of_lt hkl) hpool
      (fun hn => hhon (r.2.point.faultyAt_mono hτ hn))
    exact ⟨a, i, Nat.le_of_lt_succ hik, he, hs.trans hqs,
      runExtends_trans hlf (runExtends_of_tally hv hkl hvh hq hfa), hhon⟩
  · obtain ⟨hcard, hsup⟩ := optimistic_quorum hopt hc
    obtain ⟨a, i, hik, he, hs, hxa, _, hhon⟩ :=
      optimistic_supporter_emitted hv hkl hvh hq hopt hτ hhalf' hcard hsup
    exact ⟨a, i, hik, he, hs.trans hqs, runExtends_trans hx hxa, hhon⟩

/-- In the warm part of a frame window a recent stored fast lock has a horizon-honest
counted ballot, cast inside the window and no later than its source call. -/
theorem windowFastLock_countedBallot {g : Time} {s₀ : Nat}
    (hh : HealthyRun r g) (hg : g ≤ slotStart r s₀)
    {y : V} {j p : Nat} (hy : r.2.point.HonestAt y (evtTime r j))
    {e : LogEntry (Family.params (Reads.atCut r y j))} (he : (eventLog r y j)[p]? = some e)
    (hjw : slotStart r (s₀ + 2 * ep.k) ≤ evtTime r j)
    {l : Lock} (hl : l ∈ e.acPre.locks) (hf : l.fast = true)
    (hs : (Family.params (Reads.atCut r y j)).slot (evtTime r j) ≤ l.slot + 2) :
    ∃ a i, i ≤ j ∧ EmittedAt r a i ∧ a.slot = l.slot ∧ s₀ + ep.k ≤ a.slot ∧
      RunExtends r l.target a.target ∧ r.2.point.HonestAt (r.2.key a.signer) r.2.horizon := by
  let _ : Nonempty V := ⟨y⟩
  have hv := hh.1.1
  have hj := (isCall_of_log_index (List.getElem?_eq_some_iff.mp he).1).1
  have hjH : 0 ≤ evtTime r j ∧ evtTime r j ≤ r.2.horizon := by
    have hv' : r.2.ExecutionValid := hv
    change 0 ≤ r.2.cutTime (j + 1) ∧ r.2.cutTime (j + 1) ≤ r.2.horizon
    simp only [Model.Run.cutTime, List.getElem?_eq_getElem hj]
    exact hv'.in_horizon _ (List.getElem_mem hj)
  have hsw : s₀ + 2 * ep.k ≤ (Family.params (Reads.atCut r y j)).slot (evtTime r j) := by
    exact_mod_cast (ProtocolBlocks.ts_le_iff_le_slot (Family.params (Reads.atCut r y j)) hjH.1
      ((s₀ + 2 * ep.k : Nat) : Int)).mp hjw
  have hlo : s₀ + ep.k ≤ l.slot := by have := ep.two_le_k; omega
  obtain ⟨v, k, q, x, hw, hfast⟩ := entry_fastLock_writer hv hy he hl hf
  obtain ⟨hkj, hkl, _, hq, hqs, _, hc, _⟩ := writtenBy_iff.mp hw
  have hslot : slotStart r l.slot ≤ evtTime r j := by
    have hle : evtTime r k ≤ evtTime r j := cutTime_le hv (by omega) (by omega)
    rw [← hqs]
    rcases Compat.confirms_iff.mp hc with ⟨hr, _⟩ | ⟨ho, _⟩
    · obtain ⟨_, _, _, hqt, A, hA, _⟩ := Family.regular_event hv v hq hr
      have hclock : q.time = 4 * r.1.ΔAC * ((q.slot + 1 : Nat) : Int) + 2 * r.1.ΔAC :=
        (AC.regTally_iff.mp hA).1
      unfold slotStart
      push_cast at hclock
      linarith only [hclock, hqt, hle, r.1.ΔAC_pos]
    · have hqt := (tally_frame_retained r.2 (show r.2.ExecutionValid from hv) v k hkl q hq).1
      have hqs' := (AC.optTally_iff.mp (Family.optimistic_event hv v hq ho)).1
      have h0 : 0 ≤ q.time := by
        rw [hqt]
        have hv' : r.2.ExecutionValid := hv
        simp only [Model.Run.cutTime, List.getElem?_eq_getElem hkl]
        exact (hv'.in_horizon _ (List.getElem_mem hkl)).1
      exact ((ProtocolBlocks.ts_le_iff_le_slot (Family.params (Reads.atCut r v k)) h0 q.slot).mpr
        (by rw [hqs'])).trans (hqt ▸ hle)
  have hF := committeeHonestHalf_iff.mp (committeeHonestHalf_of_healthy_gst hv hh.2.2 hg)
    l.slot (by omega) (hslot.trans hjH.2)
  obtain ⟨a, i, hik, ha, has, hla, hah⟩ := fastWriter_countedBallot hv hw hfast hf hF
  exact ⟨a, i, by omega, ha, has, has ▸ hlo, hla, hah⟩

/-- The counted ballot of a warm-window fast lock has a target beacon descending from
the stored lock's beacon. The ancestry is in the honest block tree, independent of status. -/
theorem windowFastLock_ballotAbove {g : Time} {s₀ : Nat}
    (hh : HealthyRun r g) (hg : g ≤ slotStart r s₀)
    {y : V} {j p : Nat} (hy : r.2.point.HonestAt y (evtTime r j))
    {e : LogEntry (Family.params (Reads.atCut r y j))} (he : (eventLog r y j)[p]? = some e)
    (hjw : slotStart r (s₀ + 2 * ep.k) ≤ evtTime r j)
    {l : Lock} (hl : l ∈ e.acPre.locks) (hf : l.fast = true)
    (hs : (Family.params (Reads.atCut r y j)).slot (evtTime r j) ≤ l.slot + 2)
    {P : Beacon (Fintype.card V)} (hP : P ∈ HonestBlocks r) (hPr : P.root = l.target.root) :
    ∃ a i Q, i ≤ j ∧ EmittedAt r a i ∧ a.slot = l.slot ∧ s₀ + ep.k ≤ a.slot ∧
      r.2.point.HonestAt (r.2.key a.signer) r.2.horizon ∧ Q ∈ HonestBlocks r ∧
      Q.root = a.target.root ∧ Anc (HonestBlocks r) P Q := by
  obtain ⟨a, i, hij, ha, has, haw, hla, hah⟩ :=
    windowFastLock_countedBallot hh hg hy he hjw hl hf hs
  obtain ⟨F, _, hpath⟩ := runExtends_iff.mp hla
  have hcoh := FGProjection.RunCuts.held_coherent r hh.1.1 hh.1.2
    (S := HonestBlocks r) fun _ ⟨z, k, _, _, _, _, _, h⟩ =>
      FGProjection.RunCuts.mem_heldBlocks.mpr ⟨z, k, h⟩
  have htarget : l.target = ⟨P.root, l.target.status⟩ := by rw [hPr]
  rw [htarget] at hpath
  obtain ⟨Q, hQ, hQr, hPQ⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, F, ∅⟩) hcoh.1 hP hpath
  exact ⟨a, i, Q, hij, ha, has, haw, hah, hQ, hQr, hPQ⟩

private def CastViableLine {n : Nat} (Φ : Frame n) (x : Node) : Prop :=
  ∃ W ∈ Φ.tree, W ∈ Φ.viableHeads ∧
    (W.root = x.root ∨ Extends Φ x ⟨W.root, .pending⟩)

private theorem castViableLine_of_resolved_domain {sp : Goldilocks.AC.ACParams}
    {A : State sp.n} {Φ : Frame sp.n} (hBound : BoundTree Φ.tree)
    {S : Set (Beacon sp.n)} (hS : S ⊆ Φ.tree) {x : Node} (hx : x.status ≠ .pending)
    (hd : AC.domain sp A Φ S x) : CastViableLine Φ x := by
  obtain ⟨B, hB, hBr, hp | ⟨_, hV | ⟨C, hC, hbind⟩⟩⟩ := hd
  · simp [hx] at hp
  · exact ⟨B, hS hB.1, hV, Or.inl hBr⟩
  · obtain ⟨hCS, -, W, hWS, hWV, hCW⟩ := hC
    have hstep : RefinedEdge Φ x ⟨C.root, .pending⟩ :=
      ⟨B, hS hB.1, hBr, Or.inr ⟨rfl, C, hS hCS, rfl, hbind⟩⟩
    exact ⟨W, hS hWS, hWV, Or.inr <|
      (Relation.ReflTransGen.single hstep).trans (extends_pending_of_anc_bound hBound hCW)⟩

open Classical in
private theorem chooseStatus_full_domain {n : Nat} {Φ : Frame n} {a : Node} {s : Nat}
    {B : Beacon n} {H V : Declaration n Node} {P : PtcCount n} {d : Node → Prop}
    {held : Envelope n → Prop}
    (h : chooseStatus Φ a s B H P d held id V = .full) : d ⟨B.root, .full⟩ := by
  unfold chooseStatus at h
  split at h
  · contradiction
  split at h
  · dsimp only at h
    split at h
    · rename_i hFull
      exact hFull.1
    · split at h <;> contradiction
  · unfold ForkChoice.olderStatus at h
    dsimp only at h
    split at h
    · rename_i hFull
      exact hFull.1.1
    · split at h <;> contradiction

open Classical in
private theorem chooseStatus_resolved_domain {n : Nat} {Φ : Frame n} {a : Node} {s : Nat}
    {B : Beacon n} {H V : Declaration n Node} {P : PtcCount n} {d : Node → Prop}
    {held : Envelope n → Prop} {st : Status}
    (h : chooseStatus Φ a s B H P d held id V = st) (hst : st ≠ .pending) : d ⟨B.root, st⟩ := by
  cases st with
  | pending => exact absurd rfl hst
  | full => exact chooseStatus_full_domain h
  | empty =>
    unfold chooseStatus at h
    split at h
    · contradiction
    split at h
    · dsimp only at h
      split at h
      · split at h
        · contradiction
        · rename_i hne
          exact Classical.not_not.mp (not_or.mp hne).1
      · split at h
        · assumption
        · contradiction
    · unfold ForkChoice.olderStatus at h
      dsimp only at h
      split at h
      · contradiction
      split at h
      · assumption
      · contradiction

open Classical in
/-- The walk tip is at the floor or on a viable beacon line. If it is FULL, its
viable witness is at its own beacon or on its FULL side, from the anchor or the chosen status. -/
private theorem voter_tip_viable {sp : Goldilocks.AC.ACParams} (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) (hroot : Set.InjOn (fun B => B.root) Φ.tree)
    (hF : Φ.F ∈ Φ.tree) (hBound : BoundTree Φ.tree) :
    let H := (AC.walk sp A Φ t false).2.1
    (∃ B, B.root = H.root ∧ (B = Φ.F ∨ B ∈ Φ.viableTree Φ.tree)) ∧
      (H.status ≠ .pending → CastViableLine Φ H) := by
  let a := AC.anchor sp (AC.unlock sp A Φ t (AC.views sp A Φ t false)) Φ t
  have hStart : (AC.beacon sp Φ a = Φ.F ∨ AC.beacon sp Φ a ∈ Φ.viableTree Φ.tree) ∧
      (a.status ≠ .pending → CastViableLine Φ ⟨(AC.beacon sp Φ a).root, a.status⟩) := by
    rcases AC.anchor_cases (sp := sp) (A := AC.unlock sp A Φ t (AC.views sp A Φ t false))
      (Φ := Φ) (t := t) with he | ⟨l, hl, he⟩
    · change a = ⟨Φ.F.root, .pending⟩ at he
      rw [he]
      exact ⟨Or.inl (beacon_of_root sp hroot hF rfl), by simp⟩
    · obtain ⟨_, _, _, _, _, _, _, hdom, -⟩ := AC.mem_live hl
      have hdom' := hdom
      obtain ⟨B, hB, hr, -⟩ := hdom'
      change l.target = a at he
      rw [← he, beacon_of_root sp hroot hB.1 hr]
      refine ⟨Or.inr hB, fun hf => ?_⟩
      have h := castViableLine_of_resolved_domain hBound Set.Subset.rfl hf hdom
      have hl : l.target = ⟨B.root, l.target.status⟩ := by rw [hr]
      rwa [hl] at h
  have walk (S : Set (Beacon sp.n)) (hS : S ⊆ Φ.tree) (dom : Node → Prop)
      (hdom : ∀ x, dom x → AC.domain sp A Φ S x) (fuel : Nat) (B : Beacon sp.n)
      (st : Status) (hB : B = Φ.F ∨ B ∈ Φ.viableTree Φ.tree)
      (hf : st ≠ .pending → CastViableLine Φ ⟨B.root, st⟩) :
      let H := headWalk Φ a (sp.slot t) (AC.views sp A Φ t false)
        (AC.splitCount sp A Φ (sp.slot t) false) (AC.views sp A Φ t false)
        dom A.holds id fuel B st
      (∃ C, C.root = H.root ∧ (C = Φ.F ∨ C ∈ Φ.viableTree Φ.tree)) ∧
        (H.status ≠ .pending → CastViableLine Φ H) := by
    have here (B : Beacon sp.n) (st : Status) (hf : st ≠ .pending → CastViableLine Φ ⟨B.root, st⟩)
        (c : Status) (e : (if st = .pending then chooseStatus Φ a (sp.slot t) B
        (AC.views sp A Φ t false) (AC.splitCount sp A Φ (sp.slot t) false B) dom A.holds id
        (AC.views sp A Φ t false) else st) = c) (hc : c ≠ .pending) :
        CastViableLine Φ ⟨B.root, c⟩ := by
      split at e
      · exact castViableLine_of_resolved_domain hBound hS hc
          (hdom _ (chooseStatus_resolved_domain e hc))
      · subst e; exact hf hc
    induction fuel generalizing B st with
    | zero =>
      rw [headWalk]
      exact ⟨⟨B, rfl, hB⟩, fun h => here B st hf _ rfl h⟩
    | succ k ih =>
      rw [headWalk]
      dsimp only
      generalize hc : (if st = .pending then
        chooseStatus Φ a (sp.slot t) B (AC.views sp A Φ t false)
        (AC.splitCount sp A Φ (sp.slot t) false B) dom A.holds id (AC.views sp A Φ t false)
        else st) = chosen
      split
      · rename_i h
        obtain ⟨X, hX, hXr, -⟩ := hdom _ h.choose_spec.1.2.1
        have hEq : X = h.choose := hroot (hS hX.1) h.choose_spec.1.1 hXr
        exact ih _ .pending (Or.inr (hEq ▸ viableTree_mono hS hX)) (fun h => (h rfl).elim)
      · exact ⟨⟨B, rfl, hB⟩, fun h => here B st hf _ hc h⟩
  unfold AC.walk
  dsimp only [Bool.false_eq_true, ite_false]
  refine walk _ ?_ _ (fun _ hx => hx.1) _ _ _ hStart.1 hStart.2
  split
  · exact Set.Subset.rfl
  · exact fun _ h => h.1

open Classical in
/-- Even a deadline retreat is below the viable witness of the original walk tip. -/
private theorem emitted_target_viable {sp : Goldilocks.AC.ACParams} (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) (hcoh : Coherent Φ.tree)
    (hF : Φ.F ∈ Φ.tree) (hBound : BoundTree Φ.tree) {self : Fin sp.n} {em : AC.Em sp}
    (hem : em ∈ (AC.tryHead sp A Φ t self).2) {a : HeadVote sp.n} (ha : em.msg = .head a) :
    ∃ B ∈ Φ.tree, B.root = a.target.root ∧ (B = Φ.F ∨ B ∈ Φ.viableTree Φ.tree) := by
  have hroot := hcoh.1
  have htip := (voter_tip_viable A Φ t hroot hF hBound).1
  unfold AC.tryHead at hem
  dsimp only at hem
  split at hem
  · cases hem
  generalize hw : AC.walk sp A Φ t false = w at hem htip
  obtain ⟨U, H, d⟩ := w
  dsimp only at hem htip
  split at hem
  · cases hem
  split at hem
  · cases hem
  rw [List.mem_singleton] at hem
  subst em
  cases ha
  have presentRoot (x : Node) (b : Bool) : (AC.present x b).root = x.root := by
    cases x
    rfl
  rw [relabel_root, presentRoot]
  obtain ⟨W, hWr, hW⟩ := htip
  have hWT : W ∈ Φ.tree := hW.elim (fun h => h ▸ hF) fun h => h.1
  split
  · exact ⟨W, hWT, hWr, hW⟩
  · cases hdeep : Confirmation.deepest Φ _ with
    | none => exact ⟨Φ.F, hF, rfl, Or.inl rfl⟩
    | some x =>
      obtain ⟨hFx, hxH, _⟩ := (Confirmation.deepest_spec hdeep).1
      obtain ⟨B, hB, hBr⟩ := root_of_extends ⟨Φ.F, hF, rfl⟩ hFx
      have hBx : x = ⟨B.root, x.status⟩ := by rw [hBr]
      rw [hBx] at hxH
      obtain ⟨D, hD, hDr, hBD⟩ := anc_of_extends hroot hB hxH
      obtain rfl : D = W := hroot hD hWT (hDr.trans hWr.symm)
      obtain ⟨F', hF', hF'r, hFB⟩ := anc_of_extends hroot hF hFx
      have hEq : F' = B := hroot hF' hB (hF'r.trans hBr.symm)
      subst F'
      refine ⟨B, hB, hBr, ?_⟩
      rcases hW with rfl | ⟨_, _, V, hV, hVv, hWV⟩
      · exact Or.inl (hBD.antisymm hcoh hFB)
      · exact Or.inr ⟨hB, hFB, V, hV, hVv, hBD.trans hWV⟩

open Classical in
/-- The walk records its own domain on the tally it pushes: every node of it is in `AC.domain`
over a selected set inside the frame tree. -/
private theorem walk_tally_domain {sp : Goldilocks.AC.ACParams} (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) {a' : Node} {d' : Node → Prop}
    (h : (AC.walk sp A Φ t false).1.tallies.head?.bind Tally.walkDomain = some (a', d')) :
    ∃ S ⊆ Φ.tree, ∀ y, d' y → AC.domain sp A Φ S y := by
  unfold AC.walk at h
  simp only [List.head?_cons, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨-, rfl⟩ := h
  refine ⟨_, ?_, fun y hy => hy.1⟩
  split
  · exact Set.Subset.rfl
  · exact fun _ h => h.1

open Classical in
/-- **An emitted FULL or EMPTY ballot has a viable line in its cast frame** (under the present
guard): a status the walk or its retreat chose is on a viable line (`voter_tip_viable`), and a
PENDING tip presented EMPTY is in the walk's recorded domain (the guard), hence resolved there. -/
private theorem emitted_resolved_viable_line {sp : Goldilocks.AC.ACParams} (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) (hcoh : Coherent Φ.tree) (hF : Φ.F ∈ Φ.tree)
    (hBound : BoundTree Φ.tree) {self : Fin sp.n} {em : AC.Em sp}
    (hem : em ∈ (AC.tryHead sp A Φ t self).2) {a : HeadVote sp.n} (ha : em.msg = .head a)
    (hf : a.target.status ≠ .pending) : CastViableLine Φ a.target := by
  have hroot := hcoh.1
  have htip := voter_tip_viable A Φ t hroot hF hBound
  have hwd : ∀ a' d', (AC.walk sp A Φ t false).1.tallies.head?.bind Tally.walkDomain =
      some (a', d') → ∃ S ⊆ Φ.tree, ∀ y, d' y → AC.domain sp A Φ S y :=
    fun _ _ h => walk_tally_domain A Φ t h
  have hanc : ∀ a' d', (AC.walk sp A Φ t false).1.tallies.head?.bind Tally.walkDomain =
      some (a', d') → a'.status ≠ .pending → CastViableLine Φ a' := by
    intro a' d' h hst
    unfold AC.walk at h
    simp only [List.head?_cons, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    generalize AC.unlock sp A Φ t _ _ = U at hst ⊢
    rcases AC.anchor_cases (sp := sp) (A := U) (Φ := Φ) (t := t) with he | ⟨l, hl, he⟩
    · rw [he] at hst ⊢; exact (hst rfl).elim
    · obtain ⟨_, _, _, _, _, _, _, hdom, -⟩ := AC.mem_live hl
      rw [← he] at hst ⊢
      exact castViableLine_of_resolved_domain hBound Set.Subset.rfl hst hdom
  unfold AC.tryHead at hem
  dsimp only at hem
  split at hem
  · cases hem
  generalize hw : AC.walk sp A Φ t false = w at hem htip hwd hanc
  obtain ⟨U, H, d⟩ := w
  dsimp only at hem htip hwd hanc
  split at hem
  · cases hem
  split at hem
  · cases hem
  rw [List.mem_singleton] at hem
  subst em
  cases ha
  have present_cases (x : Node) (b : Bool) (h : (AC.present x b).status ≠ .pending) :
      (x.status ≠ .pending ∧ AC.present x b = x) ∨
        (b = false ∧ AC.present x b = ⟨x.root, .empty⟩) := by
    cases x with
    | mk r st => cases st <;> cases b <;> simp [AC.present] at h ⊢
  dsimp only at hf ⊢
  have hnP := relabel_not_of_ne hf
  have hR := relabel_eq_of_ne hf
  rw [hR] at hf ⊢
  rcases present_cases _ _ hf with ⟨hx, hv⟩ | ⟨hb, hv⟩
  swap
  · -- a PENDING tip presented EMPTY: the guard put its EMPTY node in the walk's domain or
    -- made it the walk's anchor
    rw [hv]
    rw [hv] at hnP
    obtain ⟨a', d', hU, hd | hd⟩ := Classical.not_not.mp fun h => hnP ⟨rfl, h⟩
    · obtain ⟨S, hS, hdom⟩ := hwd a' d' hU
      exact castViableLine_of_resolved_domain hBound hS (by simp) (hdom _ hd)
    · exact hd ▸ hanc a' d' hU (by rw [hd]; simp)
  rw [hv]
  split <;> rename_i hready
  · exact htip.2 (by simpa only [ite_eq_left hready] using hx)
  · simp only [ite_eq_right hready] at hx
    cases hd : Confirmation.deepest Φ _ with
    | none => simp [hd] at hx
    | some x =>
      simp only [hd, Option.getD_some] at hx ⊢
      obtain ⟨hFx, hxH, _⟩ := (Confirmation.deepest_spec hd).1
      obtain ⟨B, hB, hBr, hFB⟩ := anc_of_extends hroot hF hFx
      obtain ⟨T, hTr, hT⟩ := htip.1
      have hTt := hT.elim (fun h => h ▸ hF) fun h => h.1
      by_cases hr : H.root = x.root
      · rcases root_or_slot_lt hroot hxH hB hBr with ⟨-, hp | heq⟩ | ⟨D, hD, hDr, hlt⟩
        · exact absurd hp hx
        · rw [heq]; exact htip.2 (heq ▸ hx)
        · obtain rfl := hroot hD hB (hDr.trans (hr.trans hBr.symm))
          exact (lt_irrefl _ hlt).elim
      · rcases hT with rfl | ⟨_, _, W, hW, hWV, hTW⟩
        · have he : x = ⟨B.root, x.status⟩ := by rw [hBr]
          rw [he] at hxH
          obtain ⟨D, hD, hDr, hBD⟩ := anc_of_extends hroot hB hxH
          obtain rfl := hroot hD hF (hDr.trans hTr.symm)
          exact (hr (hTr.symm.trans ((congrArg (fun B : Beacon sp.n => B.root)
            (hBD.antisymm hcoh hFB)).symm.trans hBr))).elim
        · have hx' : x = ⟨B.root, x.status⟩ := by rw [hBr]
          rw [hx'] at hxH
          obtain ⟨st, C, hC, hbind, hs, hCH⟩ := extends_child hroot hB hxH
            (fun he => hr (he.trans hBr))
          have hCT : Φ.Anc C T := by
            obtain ⟨D, hD, hDr, hCD⟩ := anc_of_extends hroot hC hCH
            exact hroot hD hTt (hDr.trans hTr.symm) ▸ hCD
          have hstep : RefinedEdge Φ x ⟨C.root, .pending⟩ := by
            refine ⟨B, hB, hBr, Or.inr ⟨rfl, C, hC, rfl, ?_⟩⟩
            rcases hs with hp | hs
            · exact absurd hp hx
            · rwa [hs]
          exact ⟨W, hW, hWV, Or.inr <| (Relation.ReflTransGen.single hstep).trans
            (extends_pending_of_anc_bound hBound (hCT.trans hTW))⟩

/-- A counted HEAD puts its honest target at the cast's floor, or below a viable
beacon in the actual replayed cast store. This only classifies the emitting store;
it does not assert delivery of the witness to a later reader. -/
theorem emitted_target_floor_or_viable (hclean : CleanRun r) {i : Nat}
    {a : HeadVote (Fintype.card V)} (ha : EmittedAt r a i)
    {Q : Beacon (Fintype.card V)} (hQ : Q ∈ HonestBlocks r) (hQr : Q.root = a.target.root) :
    ∃ p, p < (eventLog r (r.2.key a.signer) i).length ∧
      let st := fgBeforeCall r (r.2.key a.signer) i p
      Q = st.F ∨ ∃ W ∈ st.tree, st.IsViable W ∧ Anc (HonestBlocks r) Q W := by
  obtain ⟨q, hq, hqa, hhon⟩ := emittedAt_iff.mp ha
  have hv := hclean.1
  have hi := emittedAt_lt_length hv ha
  have ht := (tally_frame_retained r.2 (show r.2.ExecutionValid from hv) _ i hi q hq).1
  obtain ⟨p, e, ℓ, he, _, _, hfr⟩ := cast_call_store hv hq hqa
  let st := fgBeforeCall r (r.2.key a.signer) i p
  have hHon : r.2.point.HonestAt (r.2.key a.signer) (r.2.cutTime (i + 1)) := ht ▸ hhon
  have hsub : st.tree ⊆ HonestBlocks r := fgBeforeCall_honestBlocks hv hi hHon
  have hcoh := FGProjection.RunCuts.held_coherent r hv hclean.2
    (S := HonestBlocks r) fun _ ⟨z, k, _, _, _, _, _, h⟩ =>
      FGProjection.RunCuts.mem_heldBlocks.mpr ⟨z, k, h⟩
  have hfrcoh : Coherent q.frame.tree := by
    rw [hfr]
    constructor
    · exact AC.erase_injOn (reachable_fgBeforeCall (r := r) (r.2.key a.signer) i p)
    · rintro _ ⟨X, hX, rfl⟩ _ ⟨Y, hY, rfl⟩ hpar
      exact hcoh.2 X (hsub hX.1) Y (hsub hY.1) hpar
  obtain ⟨A, _, _, _, _, _, _, _, _, _, _, ⟨self, em, hem, hm⟩, _⟩ :=
    walkInput_of_head_cast r hv hq hqa
  have hBound : BoundTree q.frame.tree := by
    have hKeep := (tally_frame_retained r.2 hv (r.2.key a.signer) i hi q hq).2
    have hB := boundTree_erase
      (AC.nodeChain_iff.mp (Family.nodeChain_atCut r (r.2.key a.signer) (i + 1))).2.1
    exact boundTree_iff.mpr fun B hB' C hC => boundTree_iff.mp hB B (hKeep hB') C (hKeep hC)
  obtain ⟨B, hB, hBr, hvB⟩ := emitted_target_viable A q.frame q.time hfrcoh
    (cast_frame_F_mem r hv hq hqa) hBound hem hm
  rw [hfr] at hB hvB
  obtain ⟨B₀, hB₀, rfl⟩ := hB
  have hBQ : B₀ = Q := hcoh.1 (hsub hB₀.1) hQ (hBr.trans hQr.symm)
  subst B₀
  refine ⟨p, (List.getElem?_eq_some_iff.mp he).1, ?_⟩
  change Q = st.F ∨ ∃ W ∈ st.tree, st.IsViable W ∧ Anc (HonestBlocks r) Q W
  rcases hvB with h | ⟨_, _, W, _, hW, hQW⟩
  · have hF := (Store.cache_invariants _ _ _ _
      (reachable_fgBeforeCall (r := r) (r.2.key a.signer) i p)).1
    exact Or.inl (hcoh.1 hQ (hsub hF) (root_of_erase h))
  · obtain ⟨X, hX, rfl⟩ := hW
    have hcoh' : Set.InjOn (fun B => B.root) st.toFrame.tree := fun _ hY _ hZ h =>
      hcoh.1 (hsub hY.1) (hsub hZ.1) h
    obtain ⟨Y, hY, hYX, hQY⟩ := anc_of_anc_erase hcoh' hB₀ hQW
    have hEq : Y = X := hcoh.1 (hsub hY.1) (hsub hX.1) (root_of_erase hYX)
    subst Y
    exact Or.inr ⟨X, hX.1, hX.2.2, hQY.mono (fun _ h => hsub h.1)⟩

private theorem emitted_cast_witness (hh : CleanRun r) {i : Nat}
    {a : HeadVote (Fintype.card V)} (ha : EmittedAt r a i)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key a.signer) i)
    (hqa : q.emittedHead = some a)
    (hStatus : a.target.status ≠ .pending ∨ a.target.status ≠ .pending ∧
      ∃ aq dq, q.walkDomain = some (aq, dq) ∧ dq a.target) :
    ∃ p < (eventLog r (r.2.key a.signer) i).length,
      ∃ W ∈ (fgBeforeCall r (r.2.key a.signer) i p).tree,
        (fgBeforeCall r (r.2.key a.signer) i p).IsViable W ∧
        (W.root = a.target.root ∨ RunExtends r a.target ⟨W.root, .pending⟩) := by
  have hv := hh.1
  have hi := emittedAt_lt_length hv ha
  obtain ⟨q', hq', hqa', hHon⟩ := emittedAt_iff.mp ha
  have ht := (tally_frame_retained r.2 hv _ i hi q' hq').1
  have hHon' := ht ▸ hHon
  obtain ⟨p, _, _, hp, _, _, hfr⟩ := cast_call_store hv hq hqa
  have hKeep := (tally_frame_retained r.2 hv _ i hi q hq).2
  have hsub := store_subset_honestBlocks hv (Nat.succ_le_of_lt hi) hHon'
  have hBound := boundTree_erase
    (AC.nodeChain_iff.mp (Family.nodeChain_atCut r (r.2.key a.signer) (i + 1))).2.1
  obtain ⟨A, _, _, _, _, _, _, _, _, _, _, ⟨self, em, hem, hm⟩, _⟩ :=
    walkInput_of_head_cast r hv hq hqa
  obtain ⟨-, -, -, -, -, hInj, hF, -⟩ := castFrame_facts hv hq hqa
  have hBound' := boundTree_iff.mpr fun B hB C hC =>
    boundTree_iff.mp hBound B (hKeep hB) C (hKeep hC)
  have hLine : CastViableLine q.frame a.target := by
    rcases hStatus with hf | ⟨hst, aq, dq, hWalk, hdom⟩
    · have hcoh : Coherent q.frame.tree := by
        refine ⟨hInj, ?_⟩
        intro B hB C hC hpar
        obtain ⟨X, hX, rfl⟩ := hKeep hB
        obtain ⟨Y, hY, rfl⟩ := hKeep hC
        exact (honestBlocks_coherent hh).2 X (hsub hX) Y (hsub hY) hpar
      exact emitted_resolved_viable_line A q.frame q.time hcoh hF hBound' hem hm hf
    · obtain ⟨A', hA'⟩ := castState_of_tally hv hq hqa
      obtain ⟨S, hS, hdom'⟩ := domain_of_walkInput (castState_iff.mp hA').2.2.2.2.2.2.1
        hWalk hdom
      exact castViableLine_of_resolved_domain hBound' hS hst hdom'
  obtain ⟨W, _, hWV, hW⟩ := hLine
  rw [hfr] at hWV
  obtain ⟨X, ⟨hX, -, hXV⟩, rfl⟩ := hWV
  exact ⟨p, (List.getElem?_eq_some_iff.mp hp).1, X, hX, hXV,
    hW.elim Or.inl (fun h => Or.inr (runExtends_of_tally hv hi hHon' hq h))⟩

/-- An emitted FULL vote has a viable witness at its own root or on its FULL line. -/
theorem emitted_full_cast_witness (hh : CleanRun r) {i : Nat}
    {a : HeadVote (Fintype.card V)} (ha : EmittedAt r a i) (hf : a.target.status = .full)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key a.signer) i)
    (hqa : q.emittedHead = some a) :
    ∃ p < (eventLog r (r.2.key a.signer) i).length,
      ∃ W ∈ (fgBeforeCall r (r.2.key a.signer) i p).tree,
        (fgBeforeCall r (r.2.key a.signer) i p).IsViable W ∧
        (W.root = a.target.root ∨ RunExtends r a.target ⟨W.root, .pending⟩) :=
  emitted_cast_witness hh ha hq hqa (Or.inl (by simp [hf]))

/-- **An emitted FULL or EMPTY vote has a viable witness at its own root or on its status line**
(under the present guard, which keeps a presented EMPTY in the walk's domain). -/
theorem emitted_resolved_cast_witness (hh : CleanRun r) {i : Nat}
    {a : HeadVote (Fintype.card V)} (ha : EmittedAt r a i) (hst : a.target.status ≠ .pending)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key a.signer) i)
    (hqa : q.emittedHead = some a) :
    ∃ p < (eventLog r (r.2.key a.signer) i).length,
      ∃ W ∈ (fgBeforeCall r (r.2.key a.signer) i p).tree,
        (fgBeforeCall r (r.2.key a.signer) i p).IsViable W ∧
        (W.root = a.target.root ∨ RunExtends r a.target ⟨W.root, .pending⟩) :=
  emitted_cast_witness hh ha hq hqa (Or.inl hst)

/-- An emitted resolved vote in its recorded domain has a viable witness for that status. -/
theorem emitted_domain_cast_witness (hh : CleanRun r) {i : Nat}
    {a : HeadVote (Fintype.card V)} (ha : EmittedAt r a i) (hst : a.target.status ≠ .pending)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key a.signer) i)
    (hqa : q.emittedHead = some a) {aq : Node} {dq : Node → Prop}
    (hWalk : q.walkDomain = some (aq, dq)) (hd : dq a.target) :
    ∃ p < (eventLog r (r.2.key a.signer) i).length,
      ∃ W ∈ (fgBeforeCall r (r.2.key a.signer) i p).tree,
        (fgBeforeCall r (r.2.key a.signer) i p).IsViable W ∧
        (W.root = a.target.root ∨ RunExtends r a.target ⟨W.root, .pending⟩) :=
  emitted_cast_witness hh ha hq hqa (Or.inr ⟨hst, aq, dq, hWalk, hd⟩)

/-- A non-genesis witness in a logged store has an honest acceptance no later than
that event, including acceptance at an earlier call of the same event. -/
theorem callStore_accept_source (hv : (epbsSystem ep V).Valid r) {y : V} {i p : Nat}
    (hp : p < (eventLog r y i).length) (hy : r.2.point.HonestAt y (evtTime r i))
    {W : Beacon (Fintype.card V)} (hW : W ∈ (fgBeforeCall r y i p).tree) :
    W = (Family.params (Reads.atCut r y (i + 1))).toParams.genesisBlock
      (epbsAC (Family.params (Reads.atCut r y (i + 1)))).genesisPayload ∨
    ∃ k, r.2.point.HonestAt y (evtTime r k) ∧ AcceptAt r y k W ∧ evtTime r k ≤ evtTime r i := by
  have hi := (isCall_of_log_index hp).1
  rcases held_atCut_source y (i + 1) ((fgBeforeCall_tree_bounds y i p).2 hW) with hG |
    ⟨k, hk, ha⟩
  · exact Or.inl hG
  · have hki := Family.evtTime_le_evtTime hv (Nat.le_of_lt_succ hk) hi
    exact Or.inr ⟨k, fun hf => hy (r.2.point.faultyAt_mono hki hf), ha, hki⟩

/-- Even a HEAD that fell back to the cast floor has a viable descendant in
its replayed store: any witness of the maximum height lies above that floor. -/
theorem emitted_target_viable_descendant {lo hi : Time} {M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hwindow : FrameWindow r lo hi M top J)
    (hclean : CleanRun r) {i : Nat} {a : HeadVote (Fintype.card V)} (ha : EmittedAt r a i)
    (hy : r.2.point.HonestAt (r.2.key a.signer) (evtTime r i))
    (hl : lo ≤ evtTime r i) (hh : evtTime r i ≤ hi)
    (hmargin :
      ({v | r.2.point.HonestAt (r.2.key v) r.2.horizon} : Set (Fin (Fintype.card V)))ᶜ.ncard <
        2 * ((2 * Fintype.card V + 2) / 3) - Fintype.card V)
    {Q : Beacon (Fintype.card V)} (hQ : Q ∈ HonestBlocks r) (hQr : Q.root = a.target.root) :
    ∃ p, p < (eventLog r (r.2.key a.signer) i).length ∧
      let st := fgBeforeCall r (r.2.key a.signer) i p
      ∃ W ∈ st.tree, st.IsViable W ∧ Anc (HonestBlocks r) Q W := by
  obtain ⟨p, hp, hcase⟩ := emitted_target_floor_or_viable hclean ha hQ hQr
  refine ⟨p, hp, ?_⟩
  rcases hcase with hfloor | hviable
  · let st := fgBeforeCall r (r.2.key a.signer) i p
    have hr := reachable_fgBeforeCall (r := r) (r.2.key a.signer) i p
    obtain ⟨_, _, _, _, _, ⟨W, hW, hWh⟩, _⟩ := Store.cache_invariants _ _ _ st hr
    have hv : st.IsViable W := Store.isViable_of_hmax_le hWh.ge
    have hFW := floor_anc_of_frameWindow hwindow hclean hp hp hy hy hl hh hl hh hW hv hmargin
    exact ⟨W, hW, hv, hfloor ▸ hFW⟩
  · exact hviable

/-- The counted HEAD of a warm-window fast lock has a viable descendant in
its cast store, above the lock beacon. The cast's slot is no later than the
source call's slot, so a two-slot gap from the source also serves the cast. -/
theorem windowFastLock_viable_descendant {g lo hi : Time} {s₀ M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g) (hg : g ≤ slotStart r s₀)
    (hwindow : FrameWindow r lo hi M top J) (hlo : lo ≤ slotStart r s₀)
    (hmargin :
      ({v | r.2.point.HonestAt (r.2.key v) r.2.horizon} : Set (Fin (Fintype.card V)))ᶜ.ncard <
        2 * ((2 * Fintype.card V + 2) / 3) - Fintype.card V)
    {y : V} {j p : Nat} (hy : r.2.point.HonestAt y (evtTime r j))
    {e : LogEntry (Family.params (Reads.atCut r y j))} (he : (eventLog r y j)[p]? = some e)
    (hjw : slotStart r (s₀ + 2 * ep.k) ≤ evtTime r j) (hjhi : evtTime r j ≤ hi)
    {l : Lock} (hl : l ∈ e.acPre.locks) (hf : l.fast = true)
    (hs : (Family.params (Reads.atCut r y j)).slot (evtTime r j) ≤ l.slot + 2)
    {P : Beacon (Fintype.card V)} (hP : P ∈ HonestBlocks r) (hPr : P.root = l.target.root) :
    ∃ (a : HeadVote (Fintype.card V)) (i q : Nat) (W : Beacon (Fintype.card V)),
      EmittedAt r a i ∧ s₀ ≤ a.slot ∧
      a.slot ≤ (Family.params (Reads.atCut r y j)).slot (evtTime r j) ∧
      r.2.point.HonestAt (r.2.key a.signer) (evtTime r i) ∧
      q < (eventLog r (r.2.key a.signer) i).length ∧
      W ∈ (fgBeforeCall r (r.2.key a.signer) i q).tree ∧
      (fgBeforeCall r (r.2.key a.signer) i q).IsViable W ∧ Anc (HonestBlocks r) P W := by
  obtain ⟨a, i, Q, hij, ha, _, haw, hah, hQ, hQr, hPQ⟩ :=
    windowFastLock_ballotAbove hh hg hy he hjw hl hf hs hP hPr
  have hv := hh.1.1
  have hj := (isCall_of_log_index (List.getElem?_eq_some_iff.mp he).1).1
  have hi := emittedAt_lt_length hv ha
  have hijt := Family.evtTime_le_evtTime hv hij hj
  have hat := emittedAt_time hv ha
  have hia : r.2.point.HonestAt (r.2.key a.signer) (evtTime r i) := by
    intro hfault
    apply hah
    have hih : evtTime r i ≤ r.2.horizon := by
      rw [Family.evtTime_of (List.getElem?_eq_getElem hi)]
      exact (hv.in_horizon _ (List.getElem_mem hi)).2
    exact r.2.point.faultyAt_mono hih hfault
  have hmono : slotStart r s₀ ≤ slotStart r a.slot :=
    Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (by omega)) (by linarith [r.1.ΔAC_pos])
  have hj0 : 0 ≤ evtTime r j := by
    rw [Family.evtTime_of (List.getElem?_eq_getElem hj)]
    exact (hv.in_horizon _ (List.getElem_mem hj)).1
  have hsa : a.slot ≤ (Family.params (Reads.atCut r y j)).slot (evtTime r j) := by
    have hts := ProtocolBlocks.ts_le_iff_le_slot (Family.params (Reads.atCut r y j)) hj0 a.slot
    exact_mod_cast hts.mp (hat.1.trans hijt)
  obtain ⟨q, hq, W, hW, hWV, hQW⟩ := emitted_target_viable_descendant hwindow hh.1 ha hia
    (hlo.trans (hmono.trans hat.1)) (hijt.trans hjhi) hmargin hQ hQr
  exact ⟨a, i, q, W, ha, by omega, hsa, hia, hq, hW, hWV, hPQ.trans hQW⟩

/-- Genesis needs no release: every honest logged store's floor extends it. -/
private theorem genesis_anc_call_floor (hv : (epbsSystem ep V).Valid r) {x y : V} {i k q : Nat}
    (hq : q < (eventLog r y k).length) (hy : r.2.point.HonestAt y (evtTime r k)) :
    Anc (HonestBlocks r) ((Family.params (Reads.atCut r x i)).toParams.genesisBlock
      (epbsAC (Family.params (Reads.atCut r x i))).genesisPayload) (fgBeforeCall r y k q).F := by
  have hr := reachable_fgBeforeCall (r := r) y k q
  obtain ⟨hF, -⟩ := Store.cache_invariants _ _ _ _ hr
  exact ((Store.accepted_tree _ _ _ _ hr).2.2.2 _ hF).mono
    (fgBeforeCall_honestBlocks hv (isCall_of_log_index hq).1 hy)

/-- Relay the counted HEAD's viable witness from its own acceptance, not from
the lock writer. The consuming call can be in the slot after a regular writer. -/
theorem countedHead_floor_or_held_descendant {g b : Time} {s₀ N M : Nat} {top : Prop}
    {J P W : Beacon (Fintype.card V)} (hh : HealthyRun r g) (hnet : NetService r g b)
    (hwindow : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀) (hNb : slotStart r N + 2 * r.1.ΔAC ≤ b)
    {a : HeadVote (Fintype.card V)} {i p : Nat} (ha : EmittedAt r a i) (haw : s₀ ≤ a.slot)
    (hah : r.2.point.HonestAt (r.2.key a.signer) (evtTime r i))
    (hp : p < (eventLog r (r.2.key a.signer) i).length)
    (hW : W ∈ (fgBeforeCall r (r.2.key a.signer) i p).tree)
    (hV : (fgBeforeCall r (r.2.key a.signer) i p).IsViable W) (hPW : Anc (HonestBlocks r) P W)
    {w : V} {k q : Nat} (hq : q < (eventLog r w k).length) (hw : r.2.point.HonestAt w (evtTime r k))
    (hk : slotStart r (a.slot + 2) ≤ evtTime r k) (hkN : evtTime r k ≤ slotStart r N) :
    Anc (HonestBlocks r) P (fgBeforeCall r w k q).F ∨
      ∃ D ∈ (fgBeforeCall r w k q).tree, Anc (HonestBlocks r) P D ∧
        LineHeight r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J D := by
  rcases callStore_accept_source hh.1.1 hp hah hW with hgen | ⟨j, hj, hacc, hj'i⟩
  · exact Or.inl ((hgen ▸ hPW).trans (genesis_anc_call_floor hh.1.1 hq hw))
  exact Or.inr (held_lineHeight_descendant_of_window hh hnet hwindow hg hNb ha haw hp hW hV hPW
    ⟨_, j, hj, Or.inl hacc, hj'i⟩ hq hw hk hkN)

/-- At the later call, either the floor already covers the fast lock's beacon,
or the store holds a descendant carrying the window's line-height bound. -/
theorem windowFastLock_floor_or_held_descendant {g b : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g) (hnet : NetService r g b)
    (hwindow : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀) (hNb : slotStart r N + 2 * r.1.ΔAC ≤ b)
    {y : V} {j p : Nat} (hy : r.2.point.HonestAt y (evtTime r j))
    {e : LogEntry (Family.params (Reads.atCut r y j))} (he : (eventLog r y j)[p]? = some e)
    (hjw : slotStart r (s₀ + 2 * ep.k) ≤ evtTime r j)
    (hjhi : evtTime r j ≤ slotStart r N + 2 * r.1.ΔAC)
    {l : Lock} (hl : l ∈ e.acPre.locks) (hf : l.fast = true)
    (hs : (Family.params (Reads.atCut r y j)).slot (evtTime r j) ≤ l.slot + 2)
    {P : Beacon (Fintype.card V)} (hP : P ∈ HonestBlocks r) (hPr : P.root = l.target.root)
    {w : V} {k q : Nat} (hq : q < (eventLog r w k).length) (hw : r.2.point.HonestAt w (evtTime r k))
    (hk : slotStart r ((Family.params (Reads.atCut r y j)).slot (evtTime r j) + 2) ≤ evtTime r k)
    (hkN : evtTime r k ≤ slotStart r N) :
    Anc (HonestBlocks r) P (fgBeforeCall r w k q).F ∨
      ∃ D ∈ (fgBeforeCall r w k q).tree, Anc (HonestBlocks r) P D ∧
        LineHeight r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J D := by
  have hg₀ : g ≤ slotStart r s₀ := by linarith only [hg, le_max_left g 0, r.1.ΔAC_pos]
  have hmargin := horizon_faults_below_intersection (r := r) hh.2.2.2.1.1
  obtain ⟨a, i, p', W, ha, haw, has, hah, hp', hW, hV, hPW⟩ :=
    windowFastLock_viable_descendant hh hg₀ hwindow le_rfl hmargin hy he hjw hjhi hl hf hs hP hPr
  have hka : slotStart r (a.slot + 2) ≤ evtTime r k := by
    refine le_trans ?_ hk
    exact Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (by omega))
      (by linarith only [r.1.ΔAC_pos])
  exact countedHead_floor_or_held_descendant hh hnet hwindow hg hNb ha haw hah hp' hW hV hPW
    hq hw hka hkN

/-- A timely viable descendant puts the lock beacon itself in the proposer
domain's viable tree, unless the floor already covers the beacon. The witness
is only needed for viability; the walk need not choose that descendant. -/
theorem call_floor_or_viable_prefix {lo hi : Time} {M : Nat} {top : Prop}
    {J P D : Beacon (Fintype.card V)} (hwindow : FrameWindow r lo hi M top J)
    (hclean : CleanRun r) {w : V} {k q : Nat} (hq : q < (eventLog r w k).length)
    (hw : r.2.point.HonestAt w (evtTime r k)) (hklo : lo ≤ evtTime r k) (hkhi : evtTime r k ≤ hi)
    (hmargin :
      ({v | r.2.point.HonestAt (r.2.key v) r.2.horizon} : Set (Fin (Fintype.card V)))ᶜ.ncard <
        2 * ((2 * Fintype.card V + 2) / 3) - Fintype.card V)
    (hD : D ∈ (fgBeforeCall r w k q).tree) (hPD : Anc (HonestBlocks r) P D)
    (hline : LineHeight r lo hi M top J D) :
    let st := fgBeforeCall r w k q
    Anc (HonestBlocks r) P st.F ∨ P ∈ st.toFrame.viableTree st.toFrame.tree := by
  intro st
  obtain ⟨_, hFD, hFD', hDom⟩ :=
    fgAtCall_of_frameWindow hwindow hclean hline hmargin hq hw hklo hkhi hD
  have hr := reachable_fgBeforeCall (r := r) w k q
  have hcoh := FGProjection.RunCuts.held_coherent r hclean.1 hclean.2
    (S := HonestBlocks r) fun _ ⟨z, l, _, _, _, _, _, h⟩ =>
      FGProjection.RunCuts.mem_heldBlocks.mpr ⟨z, l, h⟩
  have hsub : st.tree ⊆ HonestBlocks r := fgBeforeCall_honestBlocks hclean.1
    (isCall_of_log_index hq).1 hw
  rcases hPD.total hcoh hFD with h | h
  · exact Or.inl h
  have hPD' : st.Anc P D := ProtocolBlocks.anc_of_anc_universe hr hcoh hsub hPD hD
  have hP : P ∈ st.tree := anc_mem_left hPD' hD
  have hFP : st.Anc st.F P := ProtocolBlocks.anc_of_anc_universe hr hcoh hsub h hP
  exact Or.inr (hDom st.toFrame.tree ⟨hD, hFD'⟩ P ⟨hP, hFP⟩ hFP hPD')

/-- A stored fast lock at an honest cut supplies a viable proposer prefix (or
lies below the proposer floor). The gap is from the lock's slot, regardless of
when it is written or observed. -/
theorem olderFastLock_floor_or_viable_prefix {g b : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g) (hnet : NetService r g b)
    (hb : b ≤ r.2.horizon)
    (hwindow : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀) (hNb : slotStart r N + 2 * r.1.ΔAC ≤ b)
    {l : Lock} {n : Nat} (hl : HonestFastLock r s₀ l n)
    {w : V} {k q : Nat} (hq : q < (eventLog r w k).length) (hw : r.2.point.HonestAt w (evtTime r k))
    (hbefore : r.2.cutTime n < evtTime r k)
    (hk : slotStart r (l.slot + 2) ≤ evtTime r k) (hkN : evtTime r k ≤ slotStart r N) :
    ∃ P ∈ HonestBlocks r, P.root = l.target.root ∧
      let st := fgBeforeCall r w k q
      Anc (HonestBlocks r) P st.F ∨ P ∈ st.toFrame.viableTree st.toFrame.tree := by
  let _ : Nonempty V := ⟨w⟩
  have hv := hh.1.1
  have hΔ := r.1.ΔAC_pos
  have hg₀ : g ≤ slotStart r s₀ := by linarith only [hg, le_max_left g 0, hΔ]
  have hF := committeeHonestHalf_of_healthy_gst hv hh.2.2 hg₀
  obtain ⟨⟨P, hP, hPr⟩, a, i, hin, ha, has, hla, hah, _⟩ :=
    refinedCountedBefore_of_run_horizon hv hF l n (jointLock_iff.mpr (Or.inl hl))
  have hmono : Monotone (slotStart r) := fun _ _ hab =>
    Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hab) (by linarith only [hΔ])
  obtain ⟨hn, _, _, _, _, hls⟩ := honestFastLock_iff.mp hl
  have haw := has.symm ▸ hls
  have hiN : evtTime r i ≤ slotStart r N :=
    (((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
      (i + 1) n (by omega) hn).trans (hbefore.le.trans hkN)
  have hia : r.2.point.HonestAt (r.2.key a.signer) (evtTime r i) :=
    fun hf => hah (r.2.point.faultyAt_mono (hiN.trans (by linarith only [hNb, hb, hΔ])) hf)
  obtain ⟨F, _, hpath⟩ := runExtends_iff.mp hla
  have htarget : l.target = ⟨P.root, l.target.status⟩ := by rw [hPr]
  rw [htarget] at hpath
  obtain ⟨B, hB, hBr, hPB⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, F, ∅⟩)
    (FGProjection.RunCuts.held_coherent r hv hh.1.2 honestBlocks_subset_held).1 hP hpath
  have hm := horizon_faults_below_intersection (r := r) hh.2.2.2.1.1
  obtain ⟨p, hp, W, hW, hWV, hBW⟩ := emitted_target_viable_descendant hwindow hh.1 ha hia
    ((hmono haw).trans (emittedAt_time hv ha).1) (by linarith only [hiN, hΔ]) hm hB hBr
  refine ⟨P, hP, hPr, ?_⟩
  rcases countedHead_floor_or_held_descendant hh hnet hwindow hg hNb ha haw hia hp hW hWV
    (hPB.trans hBW) hq hw (has.symm ▸ hk) hkN with hFloor | ⟨D, hD, hPD, hline⟩
  · exact Or.inl hFloor
  exact call_floor_or_viable_prefix hwindow hh.1 hq hw
    ((hmono (show s₀ ≤ l.slot + 2 by omega)).trans hk) (by linarith only [hkN, hΔ]) hm hD hPD hline

/-- The successful proposal returns the raw parent on the proposer's walked
line. It suffices that the walk passed the lock's PENDING beacon; its final
payload status and any further descent are immaterial. -/
theorem proposal_head_of_walk_prefix (hv : (epbsSystem ep V).Valid r)
    {w : V} {k q : Nat} (hw : r.2.point.HonestAt w (evtTime r k))
    {e : LogEntry (Family.params (Reads.atCut r w k))} (he : (eventLog r w k)[q]? = some e)
    {ℓ : ACLabel (epbsAC (Family.params (Reads.atCut r w k)))}
    (hfr : ℓ.frame = (fgBeforeCall r w k q).toFrame)
    {P : Beacon (Fintype.card V)} (hP : P ∈ ℓ.frame.tree) {d h}
    (hd : ((epbsAC (Family.params (Reads.atCut r w k))).proposal
      e.acPre ℓ.frame (evtTime r k)).2 = some (d, h))
    (hwalk : Extends (eraseFrame ℓ.frame) ⟨P.root, .pending⟩
      (AC.walk (Family.params (Reads.atCut r w k)) (eraseState e.acPre) (eraseFrame ℓ.frame)
        (evtTime r k) true).2.1) :
    ∃ D ∈ ℓ.frame.tree, eraseBlock D = d.head ∧ D ∈ HonestBlocks r ∧
      Anc (HonestBlocks r) P D := by
  classical
  let sp := Family.params (Reads.atCut r w k)
  let Φ := eraseFrame ℓ.frame
  let A := eraseState e.acPre
  let t := evtTime r k
  let x := (AC.walk sp A Φ t true).2.1
  have hr := reachable_fgBeforeCall (r := r) w k q
  have hroot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree := by
    change Set.InjOn (fun B : Beacon sp.n => B.root) (eraseFrame ℓ.frame).tree
    rw [hfr]
    exact AC.erase_injOn hr
  obtain ⟨E, hE, hEx, hPE⟩ := anc_of_extends hroot (B := eraseBlock P) ⟨P, hP, rfl⟩ hwalk
  have hhead : d.head = AC.beacon sp Φ x := by
    change (AC.proposal sp A Φ t).2 = _ at hd
    unfold AC.proposal at hd
    split at hd
    · simp at hd
    · exact (congrArg (fun u => u.1.head) (Option.some.inj hd)).symm
  have hraw : Set.InjOn (fun B : Beacon sp.n => B.root) ℓ.frame.tree := by
    rw [hfr]
    exact (Store.accepted_tree _ _ _ _ hr).2.1.1.mono fun _ h => h.1
  obtain ⟨D, hD, hDE, hPD⟩ := anc_of_anc_erase hraw hP hPE
  obtain ⟨hmem, hbr⟩ := AC.beacon_spec (sp := sp) (Φ := Φ) ⟨E, hE, hEx⟩
  have hsub : ℓ.frame.tree ⊆ HonestBlocks r := by
    have hq := (List.getElem?_eq_some_iff.mp he).1
    intro C hC
    exact fgBeforeCall_honestBlocks hv (isCall_of_log_index hq).1 hw (hfr ▸ hC).1
  exact ⟨D, hD, hDE.trans ((hroot hmem hE (hbr.trans hEx.symm)).symm.trans hhead.symm),
    hsub hD, hPD.mono hsub⟩

/-- The viable-prefix case of the warm fast-lock carry. These are the inputs
in the actual, unfrozen proposer view. A seed proposal on a different line
does not supply the directional votes. -/
def WindowProposerCover {sp : Goldilocks.AC.ACParams} (A : State sp.n) (Φ : Frame sp.n)
    (t : Time) (P : Beacon sp.n) (seats honest : Finset (Fin sp.n)) : Prop :=
  P.slot < sp.slot t ∧ honest ⊆ seats ∧ 2 * (seats \ honest).card < seats.card ∧
  sp.committeeSize ≤ 2 * honest.card ∧ (AC.views sp A Φ t true).participants ⊆ seats ∧
  (∀ k ∈ honest, ∃ a ∈ (AC.views sp A Φ t true).held,
    a.signer = k ∧ a ∈ (AC.views sp A Φ t true).support ∧
    Extends Φ ⟨P.root, .pending⟩ a.target ∧
    ∀ c ∈ (AC.views sp A Φ t true).held, c.signer = k → c = a) ∧
  (∀ l ∈ AC.live sp A Φ t, sp.slot t - 1 ≤ l.slot →
    Extends Φ ⟨P.root, .pending⟩ l.target ∨ Extends Φ l.target ⟨P.root, .pending⟩)

theorem windowProposerCover_iff {sp : Goldilocks.AC.ACParams} {A : State sp.n} {Φ : Frame sp.n}
    {t : Time} {P : Beacon sp.n} {seats honest : Finset (Fin sp.n)} :
    WindowProposerCover (sp := sp) A Φ t P seats honest ↔
      P.slot < sp.slot t ∧ honest ⊆ seats ∧ 2 * (seats \ honest).card < seats.card ∧
      sp.committeeSize ≤ 2 * honest.card ∧ (AC.views sp A Φ t true).participants ⊆ seats ∧
      (∀ k ∈ honest, ∃ a ∈ (AC.views sp A Φ t true).held,
        a.signer = k ∧ a ∈ (AC.views sp A Φ t true).support ∧
        Extends Φ ⟨P.root, .pending⟩ a.target ∧
        ∀ c ∈ (AC.views sp A Φ t true).held, c.signer = k → c = a) ∧
      (∀ l ∈ AC.live sp A Φ t, sp.slot t - 1 ≤ l.slot →
        Extends Φ ⟨P.root, .pending⟩ l.target ∨ Extends Φ l.target ⟨P.root, .pending⟩) := by rfl

/-- A prefix in the logged proposal frame is from a strictly earlier slot. -/
theorem proposal_prefix_slot_lt (hv : (epbsSystem ep V).Valid r)
    {w : V} {k q : Nat} {e : LogEntry (Family.params (Reads.atCut r w k))}
    (he : (eventLog r w k)[q]? = some e)
    {ℓ : ACLabel (epbsAC (Family.params (Reads.atCut r w k)))}
    (hc : e.cut = .ac ℓ) (hcall : ℓ.call = .proposal) {s : Nat}
    (hs : (Family.params (Reads.atCut r w k)).slot (evtTime r k) = s + 1)
    {P : Beacon (Fintype.card V)} (hP : P ∈ ℓ.frame.tree) :
    (eraseBlock P).slot < (Family.params (Reads.atCut r w k)).slot (evtTime r k) := by
  obtain ⟨hev, ht0, htm, -, hfr⟩ := proposal_call_read he hc hcall
  have ht : evtTime r k = 4 * r.1.ΔAC * (s + 1 : Nat) := by
    have h := ProtocolBlocks.slot_eq (Family.params (Reads.atCut r w k)) ht0.le
    rw [hs] at h
    change ((s + 1 : Nat) : Int) = evtTime r k / (4 * r.1.ΔAC) at h
    rw [h]
    exact (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero htm)).symm
  have hLS := (Family.lockSlot_proposalRead r hv ht hev).1
  have hPs := (AC.lockSlot_iff.mp hLS).1 P (hfr ▸ hP).1
  change P.slot < (Family.params (Reads.atCut r w k)).slot (evtTime r k)
  omega

/-- Every FULL ancestor of a PENDING prefix is ready in the logged pre-state:
its first edge is a held FULL-binding child. No terminal FULL case is needed. -/
private theorem call_pendingPrefix_fullReady (hv : (epbsSystem ep V).Valid r)
    {y : V} {j p : Nat} {e : LogEntry (Family.params (Reads.atCut r y j))}
    (he : (eventLog r y j)[p]? = some e)
    {ℓ : ACLabel (epbsAC (Family.params (Reads.atCut r y j)))} (hc : e.cut = .ac ℓ)
    (root : Nat) :
    ∀ X ∈ (eraseFrame ℓ.frame).tree, Extends (eraseFrame ℓ.frame) ⟨X.root, .full⟩ ⟨root, .pending⟩ →
      ReadyPayload X (eraseState e.acPre).holds (eraseState e.acPre).sampled id :=
  armed_call_ready hv he hc (a := ⟨root, .pending⟩) (by
    dsimp only
    intro h
    cases h)

private theorem proposal_head_of_viable_prefix (hv : (epbsSystem ep V).Valid r)
    {w : V} {k q : Nat} (hw : r.2.point.HonestAt w (evtTime r k))
    {e : LogEntry (Family.params (Reads.atCut r w k))} (he : (eventLog r w k)[q]? = some e)
    {ℓ : ACLabel (epbsAC (Family.params (Reads.atCut r w k)))}
    (hc : e.cut = .ac ℓ) (hfr : ℓ.frame = (fgBeforeCall r w k q).toFrame)
    {P : Beacon (Fintype.card V)} (hP : P ∈ ℓ.frame.viableTree ℓ.frame.tree) {d h}
    (hd : ((epbsAC (Family.params (Reads.atCut r w k))).proposal
      e.acPre ℓ.frame (evtTime r k)).2 = some (d, h))
    {seats honest : Finset (Fin (Fintype.card V))}
    (hcover : WindowProposerCover (sp := Family.params (Reads.atCut r w k)) (eraseState e.acPre)
      (eraseFrame ℓ.frame) (evtTime r k) (eraseBlock P) seats honest) :
    ∃ D ∈ ℓ.frame.tree, eraseBlock D = d.head ∧ D ∈ HonestBlocks r ∧
      Anc (HonestBlocks r) P D := by
  classical
  let sp := Family.params (Reads.atCut r w k)
  let Φ := eraseFrame ℓ.frame
  let A := eraseState e.acPre
  let t := evtTime r k
  have hr := reachable_fgBeforeCall (r := r) w k q
  have hΦ : Φ = eraseFrame (fgBeforeCall r w k q).toFrame := congrArg eraseFrame hfr
  have hTree : Φ.tree.Finite := hΦ.symm ▸ AC.erase_finite hr
  have hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree := hΦ.symm ▸ AC.erase_injOn hr
  have hF : Φ.F ∈ Φ.tree := hΦ.symm ▸ AC.erase_F_mem hr
  have hb : BoundTree (fgBeforeCall r w k q).tree := by
    have hN := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r w (k + 1))).2.1
    have hsub := (fgBeforeCall_tree_bounds (r := r) w k q).2
    exact boundTree_iff.mpr fun C hC B hB => boundTree_iff.mp hN C (hsub hC) B (hsub hB)
  have hfloor (x : Node) (hx : ∃ X ∈ Φ.tree, X.root = x.root) :
      Extends Φ ⟨Φ.F.root, .pending⟩ x := by
    rw [hΦ] at hx ⊢
    exact AC.erase_anchored hb x hx
  obtain ⟨hPm, hFP, B, hB, hBV, hPB⟩ := hP
  have hPv : eraseBlock P ∈ Φ.viableTree Φ.tree :=
    ⟨⟨P, hPm, rfl⟩, anc_erase hFP, eraseBlock B, ⟨B, hB, rfl⟩, ⟨B, hBV, rfl⟩, anc_erase hPB⟩
  obtain ⟨hslot, hsub, hmaj, hcommittee, hpart, hvotes, hlocks⟩ := hcover
  have hfull := call_pendingPrefix_fullReady hv he hc (eraseBlock P).root
  have hAnchor := proposer_anchor_of_directional_votes (sp := sp) (A := A) (t := t) hRoot
    (hfloor _ ⟨eraseBlock P, hPv.1, rfl⟩) honest hcommittee
    (fun s hs => by
      obtain ⟨a, ha, has, hsup, hPa, _⟩ := hvotes s hs
      exact ⟨a, hsup, ha, has, hPa⟩) hlocks
  have hpath := (proposer_walk_extends_sampled_viable_carrier (sp := sp) (A := A) (t := t)
    hTree hRoot hF hPv hslot hfloor hfull seats honest hsub hmaj hpart hvotes hAnchor).2
  have hx := walk_root_mem (sp := sp) A Φ t hF true
  obtain ⟨_, hxroot⟩ := AC.beacon_spec (sp := sp) hx
  change Extends Φ ⟨P.root, .pending⟩
    ⟨(AC.beacon sp Φ (AC.walk sp A Φ t true).2.1).root, (AC.walk sp A Φ t true).2.1.status⟩ at hpath
  rw [hxroot] at hpath
  exact proposal_head_of_walk_prefix hv hw he hfr hPm hd hpath

/-- Directional cover in the viable, non-finalized case of D1's older-lock
input. This uses the lock-slot gap, not the report carry's source-call gap. -/
def OlderFastProposerCover (r : (epbsSystem ep V).Run) (k : Nat)
    (Q : Beacon (Fintype.card V)) : Prop :=
  let w := r.2.key Q.proposer
  ∀ v n, n ≤ r.2.events.length → r.2.point.HonestAt v (r.2.cutTime n) →
    r.2.cutTime n < slotStart r Q.slot →
    ∀ l ∈ (Reads.atCut r v n).node.ac.locks, l.fast = true →
    Q.slot - (Family.params (Reads.atCut r v n)).k ≤ l.slot → l.slot + 2 ≤ Q.slot →
    ∀ P ∈ HonestBlocks r, P.root = l.target.root →
    ∀ (q : Nat) (e : LogEntry (Family.params (Reads.atCut r w k))) ℓ,
      (eventLog r w k)[q]? = some e → e.cut = .ac ℓ → ℓ.call = .proposal →
      ℓ.frame = (fgBeforeCall r w k q).toFrame →
      ¬ Anc (HonestBlocks r) P ℓ.frame.F → P ∈ ℓ.frame.viableTree ℓ.frame.tree →
      ∃ seats honest, WindowProposerCover (sp := Family.params (Reads.atCut r w k))
        (eraseState e.acPre) (eraseFrame ℓ.frame) (evtTime r k) (eraseBlock P) seats honest

theorem olderFastProposerCover_iff {k : Nat} {Q : Beacon (Fintype.card V)} :
    OlderFastProposerCover r k Q ↔
    let w := r.2.key Q.proposer
    ∀ v n, n ≤ r.2.events.length → r.2.point.HonestAt v (r.2.cutTime n) →
      r.2.cutTime n < slotStart r Q.slot →
      ∀ l ∈ (Reads.atCut r v n).node.ac.locks, l.fast = true →
      Q.slot - (Family.params (Reads.atCut r v n)).k ≤ l.slot → l.slot + 2 ≤ Q.slot →
      ∀ P ∈ HonestBlocks r, P.root = l.target.root →
      ∀ (q : Nat) (e : LogEntry (Family.params (Reads.atCut r w k))) ℓ,
        (eventLog r w k)[q]? = some e → e.cut = .ac ℓ → ℓ.call = .proposal →
        ℓ.frame = (fgBeforeCall r w k q).toFrame →
        ¬ Anc (HonestBlocks r) P ℓ.frame.F → P ∈ ℓ.frame.viableTree ℓ.frame.tree →
        ∃ seats honest, WindowProposerCover (sp := Family.params (Reads.atCut r w k))
          (eraseState e.acPre) (eraseFrame ℓ.frame) (evtTime r k) (eraseBlock P) seats honest :=
  Iff.rfl

/-- D1's exact beacon carry, conditional only on cover for a viable prefix
not already below the floor. No condition on the slot of the holding cut. -/
theorem olderFastBeaconCarry_of_proposerCover {g b : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g) (hnet : NetService r g b)
    (hb : b ≤ r.2.horizon)
    (hwindow : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀) (hNb : slotStart r N + 2 * r.1.ΔAC ≤ b)
    {k : Nat} {Q : Beacon (Fintype.card V)} (hQ : HonestProposal r k Q)
    (hwarm : s₀ + 2 * ep.k ≤ Q.slot) (hQN : Q.slot ≤ N)
    (cover : OlderFastProposerCover r k Q) : OlderFastBeaconCarry r Q := by
  rw [olderFastBeaconCarry_iff]
  intro v n hn hvn hbefore l hl hf hrecent hgap
  have hv := hh.1.1
  have hpos : 0 < Q.slot := by omega
  obtain ⟨q, e, ℓ, d, h, Pr, he, hcut, hcall, hd, hPr, hPrd, hparent, _⟩ :=
    proposal_parent_logged hQ.1 hpos
  have hk : evtTime r k = slotStart r Q.slot := by
    simp [evtTime, Model.Run.cutTime, hQ.1.1, Model.Event.time, slotStart]
  have hw : r.2.point.HonestAt (r.2.key Q.proposer) (evtTime r k) := fun hfault =>
    hQ.2 (r.2.faultyAt_mono (by rw [hk]; linarith only [r.1.ΔAC_pos]) hfault)
  have hmono : Monotone (slotStart r) := fun _ _ hab =>
    Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hab) (by linarith only [r.1.ΔAC_pos])
  change Q.slot - ep.k ≤ l.slot at hrecent
  have hlock := honestFastLock_iff.mpr ⟨hn, v, hvn, hl, hf, show s₀ ≤ l.slot by omega⟩
  have hq := (List.getElem?_eq_some_iff.mp he).1
  have hframe := acCall_frame_eq_replay he hcut
  obtain ⟨P, hP, hPrt, hside⟩ := olderFastLock_floor_or_viable_prefix hh hnet hb hwindow hg hNb
    hlock hq hw (hk.symm ▸ hbefore) (hk.symm ▸ hmono hgap) (hk.trans_le (hmono hQN))
  have hhead : ∃ D ∈ ℓ.frame.tree, eraseBlock D = d.head ∧ D ∈ HonestBlocks r ∧
      Anc (HonestBlocks r) P D := by
    by_cases hfloor : Anc (HonestBlocks r) P ℓ.frame.F
    · exact proposal_head_of_report_below_floor hv hw he hcut hframe hfloor hd
    rcases hside with hF | hV
    · exact (hfloor (hframe.symm ▸ hF)).elim
    have hV' : P ∈ ℓ.frame.viableTree ℓ.frame.tree := hframe.symm ▸ hV
    obtain ⟨seats, honest, hcover⟩ := cover v n hn hvn hbefore l hl hf hrecent hgap P hP hPrt
      q e ℓ he hcut hcall hframe hfloor hV'
    exact proposal_head_of_viable_prefix hv hw he hcut hframe hV' hd hcover
  obtain ⟨D, _, hDd, hDH, hPD⟩ := hhead
  have hPrH := fgBeforeCall_honestBlocks hv (isCall_of_log_index hq).1 hw hPr
  have hcoh := FGProjection.RunCuts.held_coherent r hv hh.1.2 honestBlocks_subset_held
  have hDPr := hcoh.1 hDH hPrH (congrArg (·.root) (hDd.trans hPrd.symm))
  exact ⟨P, hP, hPrt,
    hPD.tail ⟨hDH, honestProposal_mem_honestBlocks hv hh.1.2 hQ hpos, hDPr ▸ hparent⟩⟩

/-- Run-level supplier still needed for the non-finalized case. Its source is
an arbitrary warm stored fast lock, not necessarily below a unanimous honest proposal. -/
def WindowProposerCoverSupply (r : (epbsSystem ep V).Run) (g b : Time) (s₀ N M : Nat)
    (top : Prop) (J : Beacon (Fintype.card V)) : Prop :=
  HealthyRun r g → NetService r g b → CatchRun r g (2 * r.1.ΔAC) → b ≤ r.2.horizon →
  FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J →
  max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀ → slotStart r N + 2 * r.1.ΔAC ≤ b →
  ∀ y j (p : Nat) (e : LogEntry (Family.params (Reads.atCut r y j))),
  r.2.point.HonestAt y (evtTime r j) → (eventLog r y j)[p]? = some e →
  slotStart r (s₀ + 2 * ep.k) ≤ evtTime r j → evtTime r j ≤ slotStart r N + 2 * r.1.ΔAC →
  ∀ (l : Lock), l ∈ e.acPre.locks → l.fast →
  (Family.params (Reads.atCut r y j)).slot (evtTime r j) ≤ l.slot + 2 →
  ∀ P ∈ HonestBlocks r, P.root = l.target.root →
  ∀ w k q e' ℓ, r.2.point.HonestAt w (evtTime r k) →
  (eventLog r w k)[q]? = some e' → e'.cut = .ac ℓ → ℓ.call = .proposal →
  ℓ.frame = (fgBeforeCall r w k q).toFrame →
  ∀ d h, ((epbsAC (Family.params (Reads.atCut r w k))).proposal
    e'.acPre ℓ.frame (evtTime r k)).2 = some (d, h) →
  slotStart r ((Family.params (Reads.atCut r y j)).slot (evtTime r j) + 2) ≤ evtTime r k →
  evtTime r k ≤ slotStart r N → ¬ Anc (HonestBlocks r) P ℓ.frame.F →
  P ∈ ℓ.frame.viableTree ℓ.frame.tree →
  ∃ seats honest, WindowProposerCover (sp := Family.params (Reads.atCut r w k))
    (eraseState e'.acPre) (eraseFrame ℓ.frame) (evtTime r k) (eraseBlock P) seats honest

theorem windowProposerCoverSupply_iff {g b : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} : WindowProposerCoverSupply r g b s₀ N M top J ↔
  HealthyRun r g → NetService r g b → CatchRun r g (2 * r.1.ΔAC) → b ≤ r.2.horizon →
  FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J →
  max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀ → slotStart r N + 2 * r.1.ΔAC ≤ b →
  ∀ y j (p : Nat) (e : LogEntry (Family.params (Reads.atCut r y j))),
  r.2.point.HonestAt y (evtTime r j) → (eventLog r y j)[p]? = some e →
  slotStart r (s₀ + 2 * ep.k) ≤ evtTime r j → evtTime r j ≤ slotStart r N + 2 * r.1.ΔAC →
  ∀ (l : Lock), l ∈ e.acPre.locks → l.fast →
  (Family.params (Reads.atCut r y j)).slot (evtTime r j) ≤ l.slot + 2 →
  ∀ P ∈ HonestBlocks r, P.root = l.target.root →
  ∀ w k q e' ℓ, r.2.point.HonestAt w (evtTime r k) →
  (eventLog r w k)[q]? = some e' → e'.cut = .ac ℓ → ℓ.call = .proposal →
  ℓ.frame = (fgBeforeCall r w k q).toFrame →
  ∀ d h, ((epbsAC (Family.params (Reads.atCut r w k))).proposal
    e'.acPre ℓ.frame (evtTime r k)).2 = some (d, h) →
  slotStart r ((Family.params (Reads.atCut r y j)).slot (evtTime r j) + 2) ≤ evtTime r k →
  evtTime r k ≤ slotStart r N → ¬ Anc (HonestBlocks r) P ℓ.frame.F →
  P ∈ ℓ.frame.viableTree ℓ.frame.tree →
  ∃ seats honest, WindowProposerCover (sp := Family.params (Reads.atCut r w k))
    (eraseState e'.acPre) (eraseFrame ℓ.frame) (evtTime r k) (eraseBlock P) seats honest := by rfl

/-- The window carry follows from proposer's directional cover in its actual
logged frame. Neither the delivery nor the floor case needs that cover. -/
theorem windowFastCarry_of_proposerCover {g b : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (cover : WindowProposerCoverSupply r g b s₀ N M top J) :
    WindowFastCarry r g b s₀ N M top J := by
  apply windowFastCarry_of_stored
  intro hh hn hc hb hW hg hNb y j p e hy he hjw hjhi l hl hf hs P hP hPr
    w k q e' ℓ hw he' hcut hcall hfr d h hd hk hkN
  have hq := (List.getElem?_eq_some_iff.mp he').1
  by_cases hfloor : Anc (HonestBlocks r) P ℓ.frame.F
  · exact proposal_head_of_report_below_floor hh.1.1 hw he' hcut hfr hfloor hd
  rcases windowFastLock_floor_or_held_descendant hh hn hW hg hNb hy he hjw hjhi hl hf hs hP hPr
    hq hw hk hkN with hF | ⟨D, hD, hPD, hline⟩
  · exact (hfloor (hfr.symm ▸ hF)).elim
  have hmono : Monotone (slotStart r) := fun _ _ hab =>
    Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hab) (by linarith only [r.1.ΔAC_pos])
  have hj0 : 0 ≤ evtTime r j := by
    have hj := (isCall_of_log_index (List.getElem?_eq_some_iff.mp he).1).1
    rw [Family.evtTime_of (List.getElem?_eq_getElem hj)]
    exact (hh.1.1.in_horizon _ (List.getElem_mem hj)).1
  have hsj : s₀ ≤ (Family.params (Reads.atCut r y j)).slot (evtTime r j) := by
    have hts := ProtocolBlocks.ts_le_iff_le_slot (Family.params (Reads.atCut r y j)) hj0 s₀
    exact_mod_cast hts.mp ((hmono (show s₀ ≤ s₀ + 2 * ep.k by omega)).trans hjw)
  have hkl := (hmono (show s₀ ≤ (Family.params (Reads.atCut r y j)).slot (evtTime r j) + 2
    by omega)).trans hk
  have hkh : evtTime r k ≤ slotStart r N + 2 * r.1.ΔAC := by
    linarith only [hkN, r.1.ΔAC_pos]
  rcases call_floor_or_viable_prefix hW hh.1 hq hw hkl hkh
    (horizon_faults_below_intersection (r := r) hh.2.2.2.1.1) hD hPD hline with hF | hv
  · exact (hfloor (hfr.symm ▸ hF)).elim
  have hv' : P ∈ ℓ.frame.viableTree ℓ.frame.tree := hfr.symm ▸ hv
  obtain ⟨seats, honest, hcover⟩ := windowProposerCoverSupply_iff.mp cover
    hh hn hc hb hW hg hNb y j p e hy he hjw hjhi l hl hf hs
    P hP hPr w k q e' ℓ hw he' hcut hcall hfr d h hd hk hkN hfloor hv'
  exact proposal_head_of_viable_prefix hh.1.1 hw he' hcut hfr hv' hd hcover

/-- A logged same-slot live fast lock on `L` carries its line to any honest
proposal at least two slots later. The witness is a pre-call live lock, not
just a write to the stored locks or unanimity of that slot's HEADs. -/
theorem warmLine_of_windowFastCarry {g b : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (carry : WindowFastCarry r g b s₀ N M top J)
    (hh : HealthyRun r g) (hn : NetService r g b) (hc : CatchRun r g (2 * r.1.ΔAC))
    (hb : b ≤ r.2.horizon)
    (hW : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀) (hNb : slotStart r N + 2 * r.1.ΔAC ≤ b)
    {i k : Nat} {L Q : Beacon (Fintype.card V)} (hL : L ∈ HonestBlocks r)
    (hQ : HonestProposal r k Q) (hLwarm : s₀ + 2 * ep.k ≤ L.slot)
    (hgap : L.slot + 2 ≤ Q.slot) (hQN : Q.slot ≤ N)
    {y : V} {p : Nat} {e : LogEntry (Family.params (Reads.atCut r y i))}
    (hy : r.2.point.HonestAt y (evtTime r i)) (he : (eventLog r y i)[p]? = some e)
    (hi : slotStart r L.slot ≤ evtTime r i) (hi' : evtTime r i < slotStart r (L.slot + 1))
    {l : Lock} (hl : l ∈ AC.live (Family.params (Reads.atCut r y i)) (eraseState e.acPre)
      (eraseFrame (fgBeforeCall r y i p).toFrame) (evtTime r i))
    (hlfast : l.fast) (hlslot : l.slot = L.slot) (hlroot : L.root = l.target.root) :
    Anc (HonestBlocks r) L Q := by
  have hpos : 0 < Q.slot := by omega
  obtain ⟨q, e', ℓ, d, h, Pr, he', hcut, hcall, hd, hPr, hPrd, hparent, _⟩ :=
    proposal_parent_logged hQ.1 hpos
  have hk : evtTime r k = slotStart r Q.slot := by
    simp [evtTime, Model.Run.cutTime, hQ.1.1, Model.Event.time, slotStart]
  have hw : r.2.point.HonestAt (r.2.key Q.proposer) (evtTime r k) := fun hf =>
    hQ.2 (r.2.faultyAt_mono (by rw [hk]; linarith only [r.1.ΔAC_pos]) hf)
  have hmono : Monotone (slotStart r) := fun _ _ hab =>
    Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hab) (by linarith only [r.1.ΔAC_pos])
  have hislot : (Family.params (Reads.atCut r y i)).slot (evtTime r i) = L.slot :=
    ProtocolBlocks.slot_of_mem _ L.slot hi hi'
  have hiN := hi'.le.trans (hmono (show L.slot + 1 ≤ N by omega))
  have hPrH := fgBeforeCall_honestBlocks hh.1.1
    (isCall_of_log_index (List.getElem?_eq_some_iff.mp he').1).1 hw hPr
  obtain ⟨D, _, hDd, hDH, hLD⟩ := carry hh hn hc hb hW hg hNb y i p e hy he
    ((hmono hLwarm).trans hi) (by linarith only [hiN, r.1.ΔAC_pos])
    l hl hlfast (by rw [hislot, hlslot]; omega) L hL hlroot _ k q e' ℓ hw he' hcut hcall
    (acCall_frame_eq_replay he' hcut) d h hd (by rw [hislot, hk]; exact hmono hgap)
    (hk.trans_le (hmono hQN))
  have hcoh := FGProjection.RunCuts.held_coherent r hh.1.1 hh.1.2
    (S := HonestBlocks r) fun _ ⟨z, j, _, _, _, _, _, h⟩ =>
      FGProjection.RunCuts.mem_heldBlocks.mpr ⟨z, j, h⟩
  have hDPr := hcoh.1 hDH hPrH (congrArg (·.root) (hDd.trans hPrd.symm))
  exact hLD.tail ⟨hDH, honestProposal_mem_honestBlocks hh.1.1 hh.1.2 hQ hpos, hDPr ▸ hparent⟩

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
