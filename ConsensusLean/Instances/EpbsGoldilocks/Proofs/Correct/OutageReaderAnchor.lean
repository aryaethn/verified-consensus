module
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

/-! # The outage reader: the gate anchor

At a post-recovery reader's regular gate (the first entry `e` of its logged tick `j`), the gate
call's anchor is the deepest live clip of the pre-call stored locks, or the call frame's
finalized root. A live clip lies below its stored lock, so once every unexpired stored lock is
comparable with the source read `a`, every live clip is, and so is the anchor
(`gate_anchor_comparable_of_locks`, frame level). The stored locks of the gate's pre-call state
are the reader's locks at cut `j`, and run-level comparability moves into the call frame, which
is the reader's honest store at `j` (`outage_reader_gate_anchor_of_locks`). The run-level
comparability of the gate's unexpired stored locks with `a` is the named input. -/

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

end Consensus.EpbsGoldilocks.Correct

end
