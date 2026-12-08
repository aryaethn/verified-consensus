module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Relayed
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.ReadPoint
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Sleepy
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.Arming
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Persists
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.OutageReaderObligations
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlotRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LockWrite
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.FastLocks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockExpiry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.ProtocolBlocks.Lemmas.Outage.Window
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.OutageReaderRegular
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.OutageReaderHistoricalSlow
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.Timing
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayFrame
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.OutageReaderFloors
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.OutageReaderTiming
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LocalPath
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.PrefixSupply
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.TickRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LockLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.TargetSlot

/-! # The outage reader: the gate anchor

At a post-recovery reader's regular gate (the first entry `e` of its logged tick `j`), the gate
call's anchor is the deepest live clip of the pre-call stored locks, or the call frame's
finalized root. A live clip lies below its stored lock, so once every unexpired stored lock is
comparable with the source read `a`, every live clip is, and so is the anchor
(`gate_anchor_comparable_of_locks`, frame level). The stored locks of the gate's pre-call state
are the reader's locks at cut `j`, and run-level comparability moves into the call frame, which
is the reader's honest store at `j` (`outage_reader_gate_anchor_of_locks`). The run-level
comparability of the gate's unexpired stored locks with `a` (`hlocks`) follows from the producer
lines (`outage_gate_locks_compatible`): a lock of a slot before the restored label is a
historical, comparable through the reader's pre-stop row (slow) or the holder line (fast),
needing only the reader's honesty; a restored lock's writer is carried by its restored casts,
dispatched to the first-restored cast contract or the post-window carry
(`outage_restored_cast_of_dispatch`). -/

public section

namespace Consensus.EpbsGoldilocks.Correct

open Goldilocks Goldilocks.AC Consensus.ProtocolBlocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

/-- **The anchor is comparable with a node every unexpired stored lock is comparable with.** In
one frame, with `b` above the finalized root: every live lock is a stored unexpired lock rooted
in the frame, moved down to an ancestor (`AC.mem_live`), so it is comparable with `b`
(`comparable_of_extends`), and the anchor, a live target or the finalized root, is too
(`AC.anchor_comparable`). -/
theorem gate_anchor_comparable_of_locks {sp : ACParams} {A : State sp.n} {Φ : Frame sp.n}
    {t : Time} (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree) {b : Node}
    (hFb : Extends Φ ⟨Φ.F.root, .pending⟩ b)
    (hlocks : ∀ l ∈ A.locks, sp.slot t ≤ l.expiry → (∃ B ∈ Φ.tree, B.root = l.target.root) →
      Extends Φ b l.target ∨ Extends Φ l.target b) :
    Extends Φ b (AC.anchor sp A Φ t) ∨ Extends Φ (AC.anchor sp A Φ t) b := by
  refine AC.anchor_comparable hFb fun m hm => ?_
  obtain ⟨l, hl, hexp, hroot, -, -, -, -, hml⟩ := AC.mem_live hm
  exact comparable_of_extends hRoot (hlocks l hl hexp hroot) hml

/-- **The gate anchor, from the comparability of the gate's stored locks** (the second conjunct
of `OutageReaderCover`, with the named input `hlocks`): every lock the reader stores at cut `j`
that is unexpired at the gate is comparable with the source read `a` in the run. -/
theorem outage_reader_gate_anchor_of_locks {r : (epbsSystem ep V).Run} {T t : Time} {x y : V}
    {s j : Nat} {e : LogEntry (Family.params (Reads.atCut r y j))}
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y j)))}
    (clean : CleanRun r) (hy : ReadyRead ep r y t)
    (hjk : j < ((epbsSystem ep V).trace r).endCut t)
    (hev : r.2.events[j]? = some (.tick y (4 * r.1.ΔAC * s + 6 * r.1.ΔAC)))
    (he : (eventLog r y j)[0]? = some e) (hframe : ℓ.frame = Goldilocks.Node.frame
      (Reads.atCut r y j).node)
    (hlocks : ∀ l ∈ (Reads.atCut r y j).node.ac.locks,
      (Family.params (Reads.atCut r y j)).slot (evtTime r j) ≤ l.expiry →
      CompatibleNodes r (confirmedRead r x T) l.target) :
    let a := confirmedRead r x T
    let sp := Family.params (Reads.atCut r y j)
    let A := eraseState e.acPre
    let Φ := eraseFrame ℓ.frame
    Extends Φ ⟨Φ.F.root, .pending⟩ a →
      Extends Φ a (AC.anchor sp A Φ (evtTime r j)) ∨
        Extends Φ (AC.anchor sp A Φ (evtTime r j)) a := by
  intro a sp A Φ hFa
  have hv := clean.1
  -- the gate entry's pre-call state is the reader's state at `j`
  have haw : r.1.awake y (4 * r.1.ΔAC * s + 6 * r.1.ΔAC) = true :=
    hv.tick_awake _ _ (List.mem_of_getElem? hev)
  have hsel : r.2.ownKey y ∈ r.2.sel .localDuty := by
    rw [show r.2.sel .localDuty = Finset.univ from hv.selValid .localDuty]
    exact Finset.mem_univ _
  have hlog := eventLog_tick_first r y j _ hev haw hsel
  rw [List.head?_eq_getElem?, he] at hlog
  have hpre : e.acPre.locks = (Reads.atCut r y j).node.ac.locks := by
    rw [Option.some.inj hlog]; rfl
  -- the call frame is the reader's honest store at `j`
  have hjl : j ≤ r.2.events.length :=
    (List.getElem?_eq_some_iff.mp hev).1.le
  have hjt : r.2.cutTime j ≤ t :=
    ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono j _ hjk.le
      (Nat.findGreatest_le _) |>.trans (cutTime_endCut_le hv (by
        have := hy.1; linarith [r.1.ΔAC_pos]))
  have hyj : r.2.point.HonestAt y (r.2.cutTime j) := fun hf => hy.2.2.1 (r.2.faultyAt_mono hjt hf)
  set st := (Reads.atCut r y j).node.fg with hst
  have hr : st.Reachable (epbsAC (Family.params (Reads.atCut r y j))).genesisPayload :=
    (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y j)).1
  have hsub : st.tree ⊆ HonestBlocks r := store_subset_honestBlocks hv hjl hyj
  have hΦ : Φ = eraseFrame st.toFrame := by
    change eraseFrame ℓ.frame = _
    rw [hframe]; rfl
  have hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree := by
    rw [hΦ]; exact AC.erase_injOn hr
  have haΦ : ∃ B ∈ Φ.tree, B.root = a.root :=
    root_of_extends ⟨Φ.F, by rw [hΦ]; exact AC.erase_F_mem hr, rfl⟩ hFa
  refine gate_anchor_comparable_of_locks hRoot hFa fun l hl hexp hroot => ?_
  have hl' : l ∈ (Reads.atCut r y j).node.ac.locks := hpre ▸ hl
  rw [hΦ] at haΦ hroot ⊢
  rcases hlocks l hl' hexp with h | h
  · exact Or.inl (frame_extends_of_runExtends (honestBlocks_root_inj clean) hr hsub haΦ hroot h)
  · exact Or.inr (frame_extends_of_runExtends (honestBlocks_root_inj clean) hr hsub hroot haΦ h)

/-- **The source read's kernel and provenance.** The restricted prefix kernel through the stop
(`outagePrefixSupply`) and the case split of `PrefixKernel.readOrigin` for the source read
`a = confirmedRead x T`: `a` is at or below genesis, or it lies below a slotted origin by `T` of
a slot starting by `T` (directly, or through the finalized floor of the read). The origin is
moved to `b₀`, where the kernel compares it. -/
theorem outage_reader_source {r : (epbsSystem ep V).Run} {avail : PayloadId → Time → Prop}
    {T b₀ b₁ : Time} (clean : CleanRun r) (adm : Relayed r avail)
    (hout : OutagePolicy r T b₀ b₁) (hb : b₀ ≤ r.2.horizon) (pre : ACServiceBefore r b₀) {x : V}
    (hx : ReadyRead ep r x T) :
    PrefixKernel r b₀ ∧ (confirmedRead r x T = ⟨ep.genesisRoot, .pending⟩ ∨
      RunExtends r (confirmedRead r x T) ⟨ep.genesisRoot, .pending⟩ ∨
      ∃ σ P, OriginBy r b₀ σ P ∧ 4 * r.1.ΔAC * σ ≤ T ∧
        RunExtends r (confirmedRead r x T) P) := by
  obtain ⟨_, hlag, -, -⟩ := hout.1
  change T + ((4 * ep.k + 6 : Nat) : Time) * r.1.ΔAC ≤ b₀ at hlag
  have hTb : T ≤ b₀ := (le_add_of_nonneg_right (by positivity [r.1.ΔAC_pos])).trans hlag
  have kernel :=
    outagePrefixSupply_iff.mp outagePrefixSupply r avail T b₀ b₁ clean adm hout hb pre
  refine ⟨kernel, ?_⟩
  rcases kernel.readOrigin x T hTb hx with he | ⟨σ, P, ho, hs, ha⟩ |
      ⟨hf, he | ⟨σ, P, ho, hs, ha⟩⟩
  · exact Or.inl he
  · exact Or.inr (Or.inr ⟨σ, P, ho.mono hTb, hs, ha⟩)
  · exact Or.inr (Or.inl (he ▸ hf))
  · exact Or.inr (Or.inr ⟨σ, P, ho.mono hTb, hs, hf.trans ha⟩)

open Classical ProtocolBlocks in
/-- **A historical fast lock of an honest reader is comparable with the source read.** The fast
branch of `outage_historical_target_compatible` with the holder's readiness at `z` replaced by
honesty at the cut: the lock's writer and its retained ready supporter carry the comparison, so
the reader need not be a holder (a reader that restarted after the stop is not). -/
theorem outage_historical_fast_target_compatible {r : (epbsSystem ep V).Run}
    (clean : CleanRun r) {T b₀ b₁ : Time} (hout : OutagePolicy r T b₀ b₁)
    (hn : 0 < (Model.pubOf r.1).n) {a : Node} {y : V} {n : Nat} (hhon : HonestCut r y n) :
    let sp := clock ep (Model.pubOf r.1) hn
    let w := outageWinStart sp b₀ r.2.horizon
    let z := outageWinEnd sp b₁ r.2.horizon
    let η := (12 * (ep.k : Time) + 7) * r.1.ΔAC
    ∀ l : Lock, r.2.cutTime n ≤ z → l ∈ (Reads.atCut r y n).node.ac.locks → l.fast = true →
      T < sp.ts l.slot → w ≤ sp.ts l.slot →
      max 0 (z - η) ≤ sp.ts l.slot → sp.ts l.slot + sp.Δ ≤ z →
      OutageHolderLine (r := r) hn T b₀ b₁ a n →
      CompatibleNodes r a l.target := by
  intro sp w z η l hcut hl hf hT hw hlook hvote line
  have hv := clean.1
  obtain ⟨v, i, q, x, written, _, fast⟩ := lock_writer_atCut_fast hv hhon.1 hhon.2 hl
  obtain ⟨hin, hi, _, _, hslot, _, hconf, _⟩ := writtenBy_iff.mp written
  have hz : z ≤ r.2.horizon := outageWinEnd_le_horizon sp b₁ r.2.horizon
  have laws := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  have ht : evtTime r i ≤ z :=
    (laws.cutTime_mono (i + 1) n (Nat.succ_le_of_lt hin) hhon.1).trans hcut
  have hstart : max 0 (z - η) ≤ 4 * r.1.ΔAC * q.slot := hslot.symm ▸ hlook
  have hv' : 4 * r.1.ΔAC * q.slot + r.1.ΔAC ≤ z := hslot.symm ▸ hvote
  have cast {j : Nat} {b : HeadVote (Fintype.card V)} (hj : j ≤ i) (he : EmittedAt r b j)
      (hs : b.slot = q.slot) (hr : r.2.key b.signer ∈ (r.2.point.retain z).readyAt
        (max ((epbsSystem ep V).cDur (epbsContract ep) r) (η - 1)) z) :
      RunExtends r a b.target :=
    line.cast_extends (hj.trans_lt hin) he hr ((hs.trans hslot).symm ▸ hT)
      ((hs.trans hslot).symm ▸ hw) ((laws.cutTime_mono (j + 1) (i + 1)
        (Nat.succ_le_succ hj) (Nat.succ_le_of_lt hi)).trans ht)
  rcases Compat.confirms_iff.mp hconf with ⟨hk, _⟩ | ⟨hk, _⟩
  · exact outage_regular_fast_lock_compatible clean hout hz written fast hk hf hstart hv' ht
      (fun _ _ hj he hs hr => cast hj.le he hs hr)
  · obtain ⟨b, _, j, hj, hs, hr, he, hbelow⟩ :=
      outage_optimistic_writer_cast clean.1 hout hz written hk hstart hv' ht
    exact run_extends_total clean (cast hj he hs hr) hbelow

/-- The first-restored-cast contract specialized to one run and source read. -/
def OutageFirstCastAt (r : (epbsSystem ep V).Run) (T b₀ b₁ : Time) (x : V)
    (hn : 0 < (Model.pubOf r.1).n) : Prop :=
  let sp := clock ep (Model.pubOf r.1) hn
  let η := (12 * (ep.k : Time) + 7) * r.1.ΔAC
  let c := max ((epbsSystem ep V).cDur (epbsContract ep) r) (η - 1)
  let a := confirmedRead r x T
  ∀ (v : HeadVote (Fintype.card V)) (i : Nat) (d : Time), EmittedAt r v i →
    v.slot = outageRestoredLabel sp b₁ → evtTime r i ≤ d → d ≤ r.2.horizon →
    max 0 (d - η) ≤ outageWinStart sp b₀ r.2.horizon →
    max 0 (d - η) ≤ sp.ts v.slot → r.2.key v.signer ∈ (r.2.point.retain d).readyAt c d →
    OutageHolderLine (r := r) hn T b₀ b₁ a i → OutageLiveFastCompatible r a i →
    RunExtends r a v.target

theorem outageFirstCastAt_iff {r : (epbsSystem ep V).Run} {T b₀ b₁ x}
    {hn : 0 < (Model.pubOf r.1).n} : OutageFirstCastAt r T b₀ b₁ x hn ↔
    (let sp := clock ep (Model.pubOf r.1) hn
     let η := (12 * (ep.k : Time) + 7) * r.1.ΔAC
     let c := max ((epbsSystem ep V).cDur (epbsContract ep) r) (η - 1)
     let a := confirmedRead r x T
     ∀ (v : HeadVote (Fintype.card V)) (i : Nat) (d : Time), EmittedAt r v i →
       v.slot = outageRestoredLabel sp b₁ → evtTime r i ≤ d → d ≤ r.2.horizon →
       max 0 (d - η) ≤ outageWinStart sp b₀ r.2.horizon →
       max 0 (d - η) ≤ sp.ts v.slot → r.2.key v.signer ∈ (r.2.point.retain d).readyAt c d →
       OutageHolderLine (r := r) hn T b₀ b₁ a i → OutageLiveFastCompatible r a i →
       RunExtends r a v.target) := by rfl

open Classical in
/-- A restored cast extends the source by first/successor dispatch. The first regular gate
bounds the arming look-back, and the lines at the gate restrict to the cast's strict cut. -/
theorem outage_restored_cast_of_dispatch {r : (epbsSystem ep V).Run}
    {T b₀ b₁ : Time} {x : V} {cut : Nat}
    (clean : CleanRun r) (hout : OutagePolicy r T b₀ b₁)
    (hn : 0 < (Model.pubOf r.1).n) (first : OutageFirstCastAt r T b₀ b₁ x hn)
    (carry : ∀ (v : HeadVote (Fintype.card V)) (i : Nat), EmittedAt r v i →
      outageRestoredLabel (clock ep (Model.pubOf r.1) hn) b₁ < v.slot →
      RunExtends r (confirmedRead r x T) v.target)
    (line : OutageHolderLine (r := r) hn T b₀ b₁ (confirmedRead r x T) cut)
    (live : OutageLiveFastCompatible r (confirmedRead r x T) cut) :
    let η := (12 * (ep.k : Time) + 7) * r.1.ΔAC
    let c := max ((epbsSystem ep V).cDur (epbsContract ep) r) (η - 1)
    ∀ (v : HeadVote (Fintype.card V)) (i : Nat) (d : Time), EmittedAt r v i → i < cut →
      b₁ ≤ 4 * r.1.ΔAC * v.slot + r.1.ΔAC → evtTime r i ≤ d → d ≤ r.2.horizon →
      (v.slot = outageRestoredLabel (clock ep (Model.pubOf r.1) hn) b₁ →
        d ≤ 4 * r.1.ΔAC * v.slot + 6 * r.1.ΔAC) →
      max 0 (d - η) ≤ 4 * r.1.ΔAC * v.slot →
      r.2.key v.signer ∈ (r.2.point.retain d).readyAt c d →
      RunExtends r (confirmedRead r x T) v.target := by
  intro η c v i d hem hi hres hid hdh hgate hlook hready
  let sp := clock ep (Model.pubOf r.1) hn
  obtain ⟨hT, hlag, hstop, hbudget⟩ := hout.1
  change T + ((4 * ep.k + 6 : Nat) : Time) * r.1.ΔAC ≤ b₀ at hlag
  change b₁ ≤ b₀ + ((4 * ep.k - 5 : Nat) : Time) * r.1.ΔAC at hbudget
  have hk := ep.two_le_k
  push_cast [Nat.cast_sub (show 5 ≤ 4 * ep.k by omega)] at hlag hbudget
  obtain ⟨-, hmin⟩ := outageRestoredLabel_spec (sp := sp) hT hlag hstop hbudget
  have hle : outageRestoredLabel sp b₁ ≤ v.slot := hmin _ hres
  rcases hle.lt_or_eq with hlt | heq
  · exact carry v i hem hlt
  have hd := hgate heq.symm
  refine first v i d hem
    heq.symm hid hdh ?_ hlook hready
    (line.mono hi.le) (live.mono hi.le)
  apply first_restored_cast_arming_lookback hout hn clean.1.horizon_nonneg _ hdh
  change d ≤ 4 * r.1.ΔAC * (outageRestoredLabel sp b₁ : Int) + 6 * r.1.ΔAC
  rw [heq]; exact hd

open Classical in
/-- **The gate's stored locks are comparable with the source read, from the producer lines.**
Every lock the reader stores at its gate cut `j` and that is unexpired at the gate has slot
`σ ≥ s + 1 − k`. A lock of a slot before the restored label (`ts σ + Δ < b₁`) is historical:
a slow one through the reader's joined pre-stop row
(`outage_historical_slow_target_compatible_of_honest`), a fast one through retained casts and
the holder line (`outage_historical_fast_target_compatible`); both need only the reader's
honesty, not holder readiness (a reader that restarted after the stop is not a holder). A lock
of a restored slot has an honest writer read `q` confirming `x'` above the lock's target
(`lock_writer_atCut`): a regular `q` is comparable with `a` through its restored casts at its
gate `ts q.slot + 6Δ` (`restored_regular_writer_of_casts`); an optimistic `q`, read before
`ts q.slot + 2Δ`, has a retained ready supporter (`outage_optimistic_writer_cast`). Every such
cast is dispatched by slot (`outage_restored_cast_of_dispatch`): the first restored slot by
`OutageFirstRestoredCast`, a later one by `OutagePostWindowCarry`. -/
theorem outage_gate_locks_compatible {r : (epbsSystem ep V).Run}
    {avail : PayloadId → Time → Prop} {T b₀ b₁ t : Time} {x y : V} {s j σ : Nat} {P : Node}
    (clean : CleanRun r) (adm : Relayed r avail) (hout : OutagePolicy r T b₀ b₁)
    (hn : 0 < (Model.pubOf r.1).n) (pre : ACServiceBefore r b₀)
    (kernel : PrefixKernel r b₀) (origin : OriginBy r b₀ σ P)
    (below : RunExtends r (confirmedRead r x T) P) (hσT : 4 * r.1.ΔAC * σ ≤ T)
    (hy : ReadyRead ep r y t)
    (hrestore : b₁ ≤ 4 * r.1.ΔAC * s + r.1.ΔAC)
    (hjk : j < ((epbsSystem ep V).trace r).endCut t)
    (hev : r.2.events[j]? = some (.tick y (4 * r.1.ΔAC * s + 6 * r.1.ΔAC)))
    (hfloor : CompatibleNodes r (confirmedRead r x T)
      ⟨(Reads.atCut r y j).node.fg.F.root, .pending⟩)
    (line : OutageHolderLine (r := r) hn T b₀ b₁ (confirmedRead r x T) j)
    (post : PostStopService r b₁)
    (live : OutageLiveFastCompatible r (confirmedRead r x T) j)
    (first : OutageFirstCastAt r T b₀ b₁ x hn)
    (carry : ∀ (v : HeadVote (Fintype.card V)) (i : Nat), EmittedAt r v i →
      outageRestoredLabel (clock ep (Model.pubOf r.1) hn) b₁ < v.slot →
      RunExtends r (confirmedRead r x T) v.target) :
    ∀ l ∈ (Reads.atCut r y j).node.ac.locks,
      (Family.params (Reads.atCut r y j)).slot (evtTime r j) ≤ l.expiry →
      CompatibleNodes r (confirmedRead r x T) l.target := by
  intro l hl hexp
  have hv := clean.1
  have hΔ := r.1.ΔAC_pos
  have hk2 := ep.two_le_k
  obtain ⟨-, hlag, hstop, hbudget⟩ := hout.1
  change T + ((4 * ep.k + 6 : Nat) : Time) * r.1.ΔAC ≤ b₀ at hlag
  change b₁ ≤ b₀ + ((4 * ep.k - 5 : Nat) : Time) * r.1.ΔAC at hbudget
  push_cast [Nat.cast_sub (show 5 ≤ 4 * ep.k by omega)] at hlag hbudget
  have hjl : j < r.2.events.length := (List.getElem?_eq_some_iff.mp hev).1
  have hjt : evtTime r j = 4 * r.1.ΔAC * s + 6 * r.1.ΔAC := by
    simp only [evtTime, Model.Run.cutTime, hev, Model.Event.time]
  have hhor : 4 * r.1.ΔAC * s + 6 * r.1.ΔAC ≤ r.2.horizon :=
    (hv.in_horizon _ (List.mem_of_getElem? hev)).2
  have hmono := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
  have hcj : r.2.cutTime j ≤ evtTime r j := hmono j (j + 1) (Nat.le_succ j) hjl
  have hyj : r.2.point.HonestAt y (r.2.cutTime j) := fun hf => hy.2.2.1 (r.2.faultyAt_mono
    ((hmono j _ hjk.le (Nat.findGreatest_le _)).trans (cutTime_endCut_le hv (by
      have := hy.1; linarith))) hf)
  -- the lock's slot: `s + 1 ≤ σ + k` and `σ ≤ s + 1`
  have hslot : (Family.params (Reads.atCut r y j)).slot (evtTime r j) = s + 1 := by
    rw [hjt]
    apply ProtocolBlocks.slot_of_mem _ (s + 1)
    · change 4 * r.1.ΔAC * ((s + 1 : Nat) : Int) ≤ 4 * r.1.ΔAC * s + 6 * r.1.ΔAC
      push_cast; linarith
    · change 4 * r.1.ΔAC * s + 6 * r.1.ΔAC < 4 * r.1.ΔAC * ((s + 1 + 1 : Nat) : Int)
      push_cast; linarith
  have hσk : s + 1 ≤ l.slot + ep.k := by
    have h1 := Family.lockExpiry_atCut r y j l hl
    have h2 : (Family.params (Reads.atCut r y j)).k = ep.k := rfl
    rw [hslot] at hexp; omega
  have hσlo : 4 * r.1.ΔAC * (s : Int) + 4 * r.1.ΔAC ≤
      4 * r.1.ΔAC * (l.slot : Int) + 4 * r.1.ΔAC * (ep.k : Int) := by
    have : ((s + 1 : Nat) : Int) ≤ ((l.slot + ep.k : Nat) : Int) := by exact_mod_cast hσk
    push_cast at this; nlinarith
  have hσ0 : (0 : Time) ≤ 4 * r.1.ΔAC * l.slot := by positivity
  have hband : T < 4 * r.1.ΔAC * l.slot := by nlinarith
  let sp := clock ep (Model.pubOf r.1) hn
  have hzeq : ProtocolBlocks.outageWinEnd sp b₁ r.2.horizon =
      min (b₁ + (4 * (ep.k : Time) + 6) * r.1.ΔAC) r.2.horizon := by
    rw [ProtocolBlocks.outageWinEnd_eq]; rfl
  have hweq : ProtocolBlocks.outageWinStart sp b₀ r.2.horizon =
      min (max 0 (b₀ - (4 * (ep.k : Time) + 6) * r.1.ΔAC)) r.2.horizon := by
    rw [ProtocolBlocks.outageWinStart_eq]; rfl
  have hkpos : (0 : Time) ≤ (ep.k : Time) * r.1.ΔAC := by positivity
  by_cases hhist : 4 * r.1.ΔAC * l.slot + r.1.ΔAC < b₁
  · -- a historical lock: slow through the reader's pre-stop row, fast through the holder line
    have hbhor : b₁ ≤ r.2.horizon := by linarith
    have hzle : ProtocolBlocks.outageWinEnd sp b₁ r.2.horizon ≤
        b₁ + (4 * (ep.k : Time) + 6) * r.1.ΔAC := hzeq ▸ min_le_left _ _
    have hzge : ∀ u, u ≤ b₁ + (4 * (ep.k : Time) + 6) * r.1.ΔAC → u ≤ r.2.horizon →
        u ≤ ProtocolBlocks.outageWinEnd sp b₁ r.2.horizon := fun u h1 h2 => hzeq ▸ le_min h1 h2
    have hsl : (s : Int) + 1 ≤ l.slot + ep.k := by exact_mod_cast hσk
    have hgate : 4 * r.1.ΔAC * s + 6 * r.1.ΔAC ≤ b₁ + (4 * (ep.k : Time) + 6) * r.1.ΔAC := by
      nlinarith
    have hjz : r.2.cutTime j ≤ ProtocolBlocks.outageWinEnd sp b₁ r.2.horizon :=
      hcj.trans (hjt ▸ hzge _ hgate hhor)
    cases hf : l.fast
    · exact outage_historical_slow_target_compatible_of_honest clean adm hout hn pre kernel origin
        below hσT j l ⟨hjl.le, hyj⟩ hjz hl hf hband hhist hfloor
    exact outage_historical_fast_target_compatible clean hout hn ⟨hjl.le, hyj⟩ l hjz hl hf hband
      (by
        change ProtocolBlocks.outageWinStart sp b₀ r.2.horizon ≤ 4 * r.1.ΔAC * l.slot
        rw [hweq]
        exact (min_le_left _ _).trans (max_le hσ0 (by nlinarith)))
      (max_le hσ0 (by
        change ProtocolBlocks.outageWinEnd sp b₁ r.2.horizon -
          (12 * (ep.k : Time) + 7) * r.1.ΔAC ≤ 4 * r.1.ΔAC * l.slot
        nlinarith))
      (hzge _ (by change 4 * r.1.ΔAC * (l.slot : Int) + r.1.ΔAC ≤ _; nlinarith)
        (by change 4 * r.1.ΔAC * (l.slot : Int) + r.1.ΔAC ≤ _; linarith))
      line
  push Not at hhist
  -- a restored lock: the writer
  have hσs : l.slot < s + 2 := lock_slot_lt_of_cut hv hjl.le (by
    change r.2.cutTime j < 4 * r.1.ΔAC * ((s + 2 : Nat) : Int)
    push_cast; linarith) hl
  have hσhi : 4 * r.1.ΔAC * (l.slot : Int) ≤ 4 * r.1.ΔAC * (s : Int) + 4 * r.1.ΔAC := by
    have : ((l.slot : Nat) : Int) ≤ ((s + 1 : Nat) : Int) := by
      exact_mod_cast (by omega : l.slot ≤ s + 1)
    push_cast at this; nlinarith
  obtain ⟨v₁, i₀, q, x', hW, -⟩ := lock_writer_atCut hv hjl.le hyj hl
  obtain ⟨hi₀j, hi₀l, hh₁, hq, hqs, -, hc, hlx⟩ := writtenBy_iff.mp hW
  have hcomb : CompatibleNodes r (confirmedRead r x T) x' →
      CompatibleNodes r (confirmedRead r x T) l.target := by
    rintro (h | h)
    · exact run_extends_total clean h hlx
    · exact Or.inr (hlx.trans h)
  have hi₀t : evtTime r i₀ ≤ 4 * r.1.ΔAC * s + 6 * r.1.ΔAC :=
    hjt ▸ evtTime_mono hv hi₀j.le hjl
  have dispatch := outage_restored_cast_of_dispatch clean hout hn first carry line live
  have hqrest : b₁ ≤ 4 * r.1.ΔAC * q.slot + r.1.ΔAC := hqs ▸ hhist
  have hqt : q.time = evtTime r i₀ := (tally_frame_retained r.2 hv v₁ i₀ hi₀l q hq).1
  rcases Compat.confirms_iff.mp hc with ⟨hk, -⟩ | ⟨hk, -⟩
  · -- a regular writer: its gate `d = ts q.slot + 6Δ` and the restored casts below it
    obtain ⟨-, -, -, -, A, reg, -⟩ := Family.regular_event hv v₁ hq hk
    have hphase := (AC.regTally_iff.mp reg).1
    change q.time = 4 * r.1.ΔAC * (q.slot + 1 : Nat) + 2 * r.1.ΔAC at hphase
    push_cast at hphase
    have hd : evtTime r i₀ = 4 * r.1.ΔAC * q.slot + 6 * r.1.ΔAC := by
      rw [← hqt, hphase]; ring
    have hdh : evtTime r i₀ ≤ r.2.horizon := hi₀t.trans hhor
    have hs1 : 1 ≤ q.slot := by
      by_contra! h0
      have : q.slot = 0 := by omega
      rw [this] at hqrest
      push_cast at hqrest
      nlinarith
    refine hcomb (restored_regular_writer_of_casts clean hout post hs1 hh₁ hq hk hc hqrest ?_)
    intro b i hem hbs hid hR
    have hbt := (emittedAt_time hv hem).2
    change evtTime r i ≤ 4 * r.1.ΔAC * b.slot + r.1.ΔAC at hbt
    rw [hbs] at hbt
    have hii₀ : i < i₀ := by
      by_contra! hle
      have := evtTime_mono hv hle (emittedAt_lt_length hv hem)
      linarith
    exact dispatch b i (evtTime r i₀) hem (hii₀.trans hi₀j) (hbs ▸ hqrest) hid hdh
      (fun _ => by rw [hd, hbs]) (by
        refine max_le (by positivity) ?_
        rw [hd, hbs]
        have hkpos : (0 : Time) ≤ (ep.k : Time) * r.1.ΔAC := by positivity
        nlinarith) hR
  -- an optimistic writer: a retained ready supporter above the lock's target
  have hopt := (EpbsGoldilocks.AC.optTally_iff.mp (Family.optimistic_event hv v₁ hq hk)).2.1
  change q.time < 4 * r.1.ΔAC * q.slot + 2 * r.1.ΔAC at hopt
  set D := max (evtTime r i₀) (4 * r.1.ΔAC * l.slot + r.1.ΔAC) with hD
  have hDhi : D ≤ 4 * r.1.ΔAC * s + 6 * r.1.ΔAC := max_le hi₀t (by linarith)
  have hlook : max 0 (D - (12 * (ep.k : Time) + 7) * r.1.ΔAC) ≤ 4 * r.1.ΔAC * l.slot := by
    refine max_le hσ0 ?_
    nlinarith
  obtain ⟨b, -, j', hj', hbs, hR, hem, hlb⟩ :=
    outage_optimistic_writer_cast hv hout (hDhi.trans hhor) hW hk (hqs ▸ hlook)
      (hqs ▸ le_max_right _ _) (le_max_left _ _)
  have hbsl : b.slot = l.slot := hbs.trans hqs
  have hgate : D ≤ 4 * r.1.ΔAC * b.slot + 6 * r.1.ΔAC := by
    rw [hbsl]
    refine max_le ?_ (by linarith)
    rw [← hqt, ← hqs]; linarith
  exact run_extends_total clean (dispatch b j' D hem (hj'.trans_lt hi₀j) (hbsl ▸ hhist)
    ((evtTime_mono hv hj' hi₀l).trans (le_max_left _ _)) (hDhi.trans hhor)
    (fun _ => hgate) (hbsl ▸ hlook) hR) hlb

/-- **The gate anchor from the producer lines** (`outage_reader_gate_anchor_of_locks` with
`hlocks` from `outage_gate_locks_compatible`; the gate's floor comparability is the anchor's own
premise `Φ.F ⪯ a`, moved to the run). The reader `y` need not be a holder: it is only
`ReadyRead` at `t`. -/
theorem outage_reader_gate_anchor_of_lines {r : (epbsSystem ep V).Run}
    {avail : PayloadId → Time → Prop} {T b₀ b₁ t : Time} {x y : V} {s j σ : Nat} {P : Node}
    {e : LogEntry (Family.params (Reads.atCut r y j))}
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y j)))}
    (clean : CleanRun r) (adm : Relayed r avail) (hout : OutagePolicy r T b₀ b₁)
    (hn : 0 < (Model.pubOf r.1).n) (pre : ACServiceBefore r b₀)
    (kernel : PrefixKernel r b₀) (origin : OriginBy r b₀ σ P)
    (below : RunExtends r (confirmedRead r x T) P) (hσT : 4 * r.1.ΔAC * σ ≤ T)
    (hy : ReadyRead ep r y t) (hrestore : b₁ ≤ 4 * r.1.ΔAC * s + r.1.ΔAC)
    (hjk : j < ((epbsSystem ep V).trace r).endCut t)
    (hev : r.2.events[j]? = some (.tick y (4 * r.1.ΔAC * s + 6 * r.1.ΔAC)))
    (he : (eventLog r y j)[0]? = some e)
    (hframe : ℓ.frame = Goldilocks.Node.frame (Reads.atCut r y j).node)
    (line : OutageHolderLine (r := r) hn T b₀ b₁ (confirmedRead r x T) j)
    (post : PostStopService r b₁)
    (live : OutageLiveFastCompatible r (confirmedRead r x T) j)
    (first : OutageFirstCastAt r T b₀ b₁ x hn)
    (carry : ∀ (v : HeadVote (Fintype.card V)) (i : Nat), EmittedAt r v i →
      outageRestoredLabel (clock ep (Model.pubOf r.1) hn) b₁ < v.slot →
      RunExtends r (confirmedRead r x T) v.target) :
    let a := confirmedRead r x T
    let sp := Family.params (Reads.atCut r y j)
    let A := eraseState e.acPre
    let Φ := eraseFrame ℓ.frame
    Extends Φ ⟨Φ.F.root, .pending⟩ a →
      Extends Φ a (AC.anchor sp A Φ (evtTime r j)) ∨
        Extends Φ (AC.anchor sp A Φ (evtTime r j)) a := by
  intro a sp A Φ hFa
  have hv := clean.1
  have hjl : j ≤ r.2.events.length := (List.getElem?_eq_some_iff.mp hev).1.le
  have hmono := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
  have hyj : r.2.point.HonestAt y (r.2.cutTime j) := fun hf => hy.2.2.1 (r.2.faultyAt_mono
    ((hmono j _ hjk.le (Nat.findGreatest_le _)).trans (cutTime_endCut_le hv (by
      have := hy.1; linarith [r.1.ΔAC_pos]))) hf)
  have hsub := store_subset_honestBlocks hv hjl hyj
  have hfloor : CompatibleNodes r a ⟨(Reads.atCut r y j).node.fg.F.root, .pending⟩ := by
    have hΦ : Φ = eraseFrame (Goldilocks.Node.frame (Reads.atCut r y j).node) := by
      change eraseFrame ℓ.frame = _; rw [hframe]
    rw [hΦ] at hFa
    have hF : (Reads.atCut r y j).node.fg.F ∈ HonestBlocks r := hsub
      (Goldilocks.Store.cache_invariants _ _ _ _
        (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y j)).1).1
    have htree : (Goldilocks.Node.frame (Reads.atCut r y j).node).tree ⊆ HonestBlocks r :=
      fun _ h => hsub h.1
    exact Or.inr ⟨_, hF, extends_of_erase htree hFa⟩
  exact outage_reader_gate_anchor_of_locks clean hy hjk hev he hframe
    (outage_gate_locks_compatible clean adm hout hn pre kernel origin below hσT hy hrestore hjk
      hev hfloor line post live first carry) hFa

open Classical in
/-- The restored reader's actual regular result covers the source, unless the
finalized floor already does. Count retained holders at the gate's own deadline. -/
theorem outage_reader_gate_cover_of_lines {r : (epbsSystem ep V).Run}
    {avail : PayloadId → Time → Prop} {T b₀ b₁ t : Time} {x y : V} {s j : Nat}
    {e : LogEntry (Family.params (Reads.atCut r y j))}
    {ℓ : ACLabel (epbsAC (Family.params (Reads.atCut r y j)))}
    (clean : CleanRun r) (adm : Relayed r avail) (hout : OutagePolicy r T b₀ b₁)
    (post : PostStopService r b₁) (hy : ReadyRead ep r y t)
    (hrestore : b₁ ≤ 4 * r.1.ΔAC * s + r.1.ΔAC)
    (hdt : 4 * r.1.ΔAC * s + 6 * r.1.ΔAC ≤ t)
    (hev : r.2.events[j]? = some (.tick y (4 * r.1.ΔAC * s + 6 * r.1.ΔAC)))
    (he : (eventLog r y j)[0]? = some e) (hcut : e.cut = .ac ℓ)
    (hframe : ℓ.frame = Goldilocks.Node.frame (Reads.atCut r y j).node)
    (haw : r.2.point.AwakeOnClosed y (4 * r.1.ΔAC * s) (4 * r.1.ΔAC * s + 6 * r.1.ΔAC))
    (hn : 0 < (Model.pubOf r.1).n)
    (floor : CompatibleNodes r (confirmedRead r x T) ⟨(Reads.atCut r y j).node.fg.F.root, .pending⟩)
    (line : OutageHolderLine (r := r) hn T b₀ b₁ (confirmedRead r x T) j)
    (live : OutageLiveFastCompatible r (confirmedRead r x T) j)
    (first : OutageFirstCastAt r T b₀ b₁ x hn)
    (carry : ∀ (v : HeadVote (Fintype.card V)) (i : Nat), EmittedAt r v i →
      outageRestoredLabel (clock ep (Model.pubOf r.1) hn) b₁ < v.slot →
      RunExtends r (confirmedRead r x T) v.target) :
    let a := confirmedRead r x T
    let sp := Family.params (Reads.atCut r y j)
    let A := eraseState e.acPre
    let Φ := eraseFrame ℓ.frame
    RunExtends r a ⟨(Reads.atCut r y j).node.fg.F.root, .pending⟩ ∨
      ∃ x', Confirmation.getConfirmation Φ s { A.headView Φ s ⊤ with
        support := (A.headView Φ s (.of (sp.ts s + 2 * sp.Δ))).support } = some x' ∧
        Extends Φ a x' := by
  intro a sp A Φ
  let d : Time := 4 * r.1.ΔAC * s + 6 * r.1.ΔAC
  let η := (12 * (ep.k : Time) + 7) * r.1.ΔAC
  let c := max ((epbsSystem ep V).cDur (epbsContract ep) r) (η - 1)
  let R := (r.2.point.retain d).readyAt c d
  let K := r.2.sel (.c1 s)
  let H := K.filter fun k => r.2.key k ∈ R
  let B := K.filter fun k => r.2.key k ∈
    ((r.2.point.retain d).awakeIn (max 0 (d - η)) d \ R) ∪ r.2.point.faultyAt d
  have hv := clean.1
  have hΔ := r.1.ΔAC_pos
  have hj := (List.getElem?_eq_some_iff.mp hev).1
  have hd : evtTime r j = d := Family.evtTime_of hev
  have hdh : d ≤ r.2.horizon := (hv.in_horizon _ (List.mem_of_getElem? hev)).2
  have hlook : max 0 (d - η) ≤ sp.ts s := by
    change max 0 (d - η) ≤ 4 * r.1.ΔAC * (s : Int)
    apply max_le (by positivity)
    dsimp only [d, η]
    nlinarith [mul_nonneg (show (0 : Time) ≤ ep.k by positivity) hΔ.le]
  have hhon : r.2.point.HonestAt y (evtTime r j) := by
    rw [hd]; exact fun hf => hy.2.2.1 (r.2.point.faultyAt_mono hdt hf)
  have hc := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
    j (j + 1) (Nat.le_succ j) hj
  have hphase : d = sp.ts (s + 1 : Nat) + 2 * sp.Δ := by
    change 4 * r.1.ΔAC * s + 6 * r.1.ΔAC = 4 * r.1.ΔAC * ↑(s + 1) + 2 * r.1.ΔAC
    push_cast; ring
  have hslot : sp.slot d = s + 1 := by
    apply slot_of_mem sp (s + 1) <;> rw [hphase]
    · linarith [sp.toParams.hΔ]
    · simp only [Goldilocks.AC.ACParams.ts]
      push_cast; linarith [sp.toParams.hΔ]
  have hjoin : AC.joined sp (eraseState (Reads.atCut r y j).node.ac) d := by
    unfold AC.joined
    rw [hslot, show ((s + 1 : Nat) : Int) - 1 = s by omega]
    exact restart_le_of_awake_tick hv hev haw
  obtain ⟨e', he', hh, _, hhead, henv⟩ := tick_consumes r hv hev hjoin
  have heq : e' = e := Option.some.inj (he'.symm.trans he)
  subst e'
  have hne : K.Nonempty := by
    have hcard := hv.selValid (.c1 s)
    change K.card = min ep.headSeats (Fintype.card V) at hcard
    exact Finset.card_pos.mp (hcard ▸ lt_min ep.headSeats_pos hn)
  have hcount : B.card < H.card := (outage_vote_signer_counts hout s d hdh hne
    ⟨hlook.trans (by change 4 * r.1.ΔAC * s ≤ _; linarith), by dsimp [d]; linarith⟩).1
  have backed : ∀ v ∈ (A.headView Φ s ⊤).held,
      v.slot = s ∧ (Reads.atCut r y j).node.ac.heads.counts v := by
    intro v hv'
    obtain ⟨u, hvu, hvs⟩ := AC.mem_headView_held (A := A) (Φ := Φ) (cut := ⊤) hv'
    exact ⟨hvs, Or.inl (List.mem_map.mpr ⟨(v, u), hh ▸ hvu, rfl⟩)⟩
  have hstart : max 0 (d - η) ≤ 4 * r.1.ΔAC * s := hlook
  have hparts := (outage_declaration_signers hv hj.le backed hstart (hc.trans_eq hd)).1
  have hs : 1 ≤ s := by
    obtain ⟨hT, hlag, hstop, hbudget⟩ := hout.1
    change T + ((4 * ep.k + 6 : Nat) : Time) * r.1.ΔAC ≤ b₀ at hlag
    by_contra! h
    have hz : s = 0 := by omega
    subst s
    push_cast at hlag hrestore
    nlinarith [mul_nonneg (show (0 : Time) ≤ ep.k by positivity) hΔ.le]
  refine restored_gate_cover_or_result_of_holder_casts hv clean.2 adm post hev haw hrestore he hcut
    ⟨hj.le, fun hf => hhon (r.2.point.faultyAt_mono hc hf)⟩ hhon floor hcount
    (fun k hk hf => (Finset.mem_filter.mp (Finset.mem_filter.mp hk).2).2.1
      (by simpa only [EnvPoint.retain] using r.2.point.faultyAt_mono (hc.trans_eq hd) hf))
    hparts hhead (fun Q hQ P hP => henv P ⟨Q, hframe ▸ hQ, hP⟩) ?_
  intro k hk
  obtain ⟨i, v, hvk, hvs, hem, htime⟩ := restored_gate_holder_cast hv hs (k := k)
    (Finset.mem_filter.mp hk).1 hdh (Finset.mem_filter.mp hk).2
  have hil := emittedAt_lt_length hv hem
  have hij : i < j := by
    by_contra! h
    have hm := evtTime_mono hv h hil
    rw [hd] at hm
    dsimp only [d] at hm
    linarith
  have htime' : evtTime r i ≤ d := htime.trans (by dsimp [d]; linarith)
  have carryCast := outage_restored_cast_of_dispatch clean hout hn first carry line live
    v i d hem hij (hvs ▸ hrestore) htime' hdh (fun _ => hvs ▸ le_rfl)
    (hvs ▸ hstart) (hvk ▸ (Finset.mem_filter.mp hk).2)
  obtain ⟨q, hq, hvq, hhonv⟩ := emittedAt_iff.mp hem
  have hcast : HonestCut r (r.2.key v.signer) (i + 1) :=
    ⟨hil, (tally_frame_retained r.2 hv _ i hil q hq).1 ▸ hhonv⟩
  have targetSlot := honestTargetSlot_iff.mp (honestTargetSlot_of_run hv clean.2) v i hem
  obtain ⟨Q, hQ, hQr⟩ := emitted_target_held hv hq hvq
  exact ⟨i, v, q, hvk, hvs, hq, hvq, hcast.2, carryCast,
    ⟨Q, hQ, hQr, (targetSlot Q (honestBlocks_of_cut hv hcast hQ) hQr).1⟩,
    fun D hD hr hs => (targetSlot D (honestBlocks_of_cut hv hcast hD) hr).2 hs⟩

/-- Gate cover and anchor at the actual awake regular gate of a slotted source.
Both proofs consume the producer lines at the pre-call cut. -/
theorem outage_reader_gate_of_lines {r : (epbsSystem ep V).Run}
    {avail : PayloadId → Time → Prop} {T b₀ b₁ t : Time} {x y : V} {s j σ : Nat} {P : Node}
    {e : LogEntry (Family.params (Reads.atCut r y j))}
    {ℓ : ACLabel (epbsAC (Family.params (Reads.atCut r y j)))}
    (clean : CleanRun r) (adm : Relayed r avail) (hout : OutagePolicy r T b₀ b₁)
    (pre : ACServiceBefore r b₀) (post : PostStopService r b₁) (kernel : PrefixKernel r b₀)
    (origin : OriginBy r b₀ σ P) (below : RunExtends r (confirmedRead r x T) P)
    (hσT : 4 * r.1.ΔAC * σ ≤ T) (hx : ReadyRead ep r x T) (hy : ReadyRead ep r y t)
    (ht : b₁ + 9 * r.1.ΔAC ≤ t)
    (hrestore : b₁ ≤ 4 * r.1.ΔAC * s + r.1.ΔAC) (hdt : 4 * r.1.ΔAC * s + 6 * r.1.ΔAC ≤ t)
    (hjk : j < ((epbsSystem ep V).trace r).endCut t)
    (hev : r.2.events[j]? = some (.tick y (4 * r.1.ΔAC * s + 6 * r.1.ΔAC)))
    (he : (eventLog r y j)[0]? = some e) (hcut : e.cut = .ac ℓ)
    (hframe : ℓ.frame = Goldilocks.Node.frame (Reads.atCut r y j).node)
    (haw : r.2.point.AwakeOnClosed y (4 * r.1.ΔAC * s) (4 * r.1.ΔAC * s + 6 * r.1.ΔAC))
    (first : OutageFirstCastAt r T b₀ b₁ x (Fintype.card_pos_iff.mpr ⟨x⟩))
    (joint :
      let hn : 0 < (Model.pubOf r.1).n := Fintype.card_pos_iff.mpr ⟨x⟩
      let sp := clock ep (Model.pubOf r.1) hn
      let j₁ := outageRestoredLabel sp b₁
      let a := confirmedRead r x T
      (∀ (v : HeadVote (Fintype.card V)) (i : Nat), EmittedAt r v i →
        (j₁ < v.slot ∨ v.slot = j₁ ∧ r.2.point.AwakeOnClosed (r.2.key v.signer)
          (outageWinStart sp b₀ r.2.horizon) (evtTime r i)) → RunExtends r a v.target) ∧
      (∀ n ≤ r.2.events.length,
        OutageHolderLine (r := r) hn T b₀ b₁ a n ∧ OutageLiveFastCompatible r a n ∧
        (∀ y, HonestCut r y n →
          let L := Reads.atCut r y n
          let Φ := Goldilocks.Node.frame L.node
          ∀ l ∈ L.node.ac.locks, (Family.params L).slot L.time ≤ l.expiry →
            (∃ B ∈ Φ.tree, B.root = l.target.root) → CompatibleNodes r a l.target))) :
    let a := confirmedRead r x T
    let sp := Family.params (Reads.atCut r y j)
    let A := eraseState e.acPre
    let Φ := eraseFrame ℓ.frame
    (RunExtends r a ⟨(Reads.atCut r y j).node.fg.F.root, .pending⟩ ∨
      ∃ x', Confirmation.getConfirmation Φ s { A.headView Φ s ⊤ with
        support := (A.headView Φ s (.of (sp.ts s + 2 * sp.Δ))).support } = some x' ∧
        Extends Φ a x') ∧
    (Extends Φ ⟨Φ.F.root, .pending⟩ a →
      Extends Φ a (AC.anchor sp A Φ (evtTime r j)) ∨
        Extends Φ (AC.anchor sp A Φ (evtTime r j)) a) := by
  have hn : 0 < (Model.pubOf r.1).n := Fintype.card_pos_iff.mpr ⟨x⟩
  have carry (v : HeadVote (Fintype.card V)) (i : Nat) (hem : EmittedAt r v i)
      (hlt : outageRestoredLabel (clock ep (Model.pubOf r.1) hn) b₁ < v.slot) :=
    joint.1 v i hem (Or.inl hlt)
  obtain ⟨line, live, _⟩ := joint.2 j (List.getElem?_eq_some_iff.mp hev).1.le
  have floor := outage_reader_floors r clean adm hout pre post hx ht hy
    (joint.2 _ (Nat.findGreatest_le _)).2.1 j hjk.le
  exact ⟨outage_reader_gate_cover_of_lines clean adm hout post hy hrestore hdt
    hev he hcut hframe haw hn floor line live first carry,
   outage_reader_gate_anchor_of_lines clean adm hout hn pre kernel origin below hσT hy hrestore hjk
    hev he hframe line post live first carry⟩

end Consensus.EpbsGoldilocks.Correct

end
