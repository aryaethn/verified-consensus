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
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Persists
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlotRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LockWrite
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.FastLocks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockExpiry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.ProtocolBlocks.Lemmas.Outage.Window

/-! # The outage reader: the gate anchor

At a post-recovery reader's regular gate (the first entry `e` of its logged tick `j`), the gate
call's anchor is the deepest live clip of the pre-call stored locks, or the call frame's
finalized root. A live clip lies below its stored lock, so once every unexpired stored lock is
comparable with the source read `a`, every live clip is, and so is the anchor
(`gate_anchor_comparable_of_locks`, frame level). The stored locks of the gate's pre-call state
are the reader's locks at cut `j`, and run-level comparability moves into the call frame, which
is the reader's honest store at `j` (`outage_reader_gate_anchor_of_locks`). The run-level
comparability of the gate's unexpired stored locks with `a` (`hlocks`) follows from the producer
lines (`outage_gate_locks_compatible`): the regular-result comparability for a regular writer,
and for an optimistic writer a retained ready supporter (`outage_optimistic_writer_cast`) under
the restored cast line or the in-window holder line (`OutageHolderLine`). -/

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

open Classical in
/-- **The gate's stored locks are comparable with the source read, from the producer lines.**
Every lock the reader stores at its gate cut `j` and that is unexpired at the gate has slot
`σ ≥ s + 1 − k` and an honest writer read `q` confirming `x'` above the lock's target
(`lock_writer_atCut`). A regular `q`: `x'` is comparable with `a` (`hreg`, the regular-result
comparability). An optimistic `q`: a retained ready supporter of `q` extends the lock's target
(`outage_optimistic_writer_cast`), and `a` is below that ballot's target: through the restored
cast line (`hrest`) at the deadline `max (writer time) (ts σ + Δ)` when `b₁ ≤ ts σ + Δ`, else
through the in-window holder line (`line`) at the window end. -/
theorem outage_gate_locks_compatible {r : (epbsSystem ep V).Run} {T b₀ b₁ t : Time} {x y : V}
    {s j : Nat} (clean : CleanRun r) (hout : OutagePolicy r T b₀ b₁)
    (hn : 0 < (Model.pubOf r.1).n) (hy : ReadyRead ep r y t)
    (hrestore : b₁ ≤ 4 * r.1.ΔAC * s + r.1.ΔAC)
    (hjk : j < ((epbsSystem ep V).trace r).endCut t)
    (hev : r.2.events[j]? = some (.tick y (4 * r.1.ΔAC * s + 6 * r.1.ΔAC)))
    (hreg : ∀ (v₁ : V) (j₁ : Nat) (q : Tally (Fintype.card V)) (x' : Node),
      j₁ < r.2.events.length → r.2.point.HonestAt v₁ (r.2.cutTime (j₁ + 1)) →
      q ∈ Reads.talliesAt r v₁ j₁ → q.kind = .regular →
      Compat.Confirms (Family.params (Reads.atCut r v₁ j₁)) q x' →
      T < 4 * r.1.ΔAC * q.slot → CompatibleNodes r (confirmedRead r x T) x')
    (line : OutageHolderLine (r := r) hn T b₀ b₁ (confirmedRead r x T) j)
    (hrest : ∀ (v : HeadVote (Fintype.card V)) (i : Nat) (d : Time), EmittedAt r v i →
      b₁ ≤ 4 * r.1.ΔAC * v.slot + r.1.ΔAC → evtTime r i ≤ d → d ≤ r.2.horizon →
      max 0 (d - (12 * (ep.k : Time) + 7) * r.1.ΔAC) ≤ 4 * r.1.ΔAC * v.slot →
      r.2.key v.signer ∈ (r.2.point.retain d).readyAt
        (max ((epbsSystem ep V).cDur (epbsContract ep) r)
          ((12 * (ep.k : Time) + 7) * r.1.ΔAC - 1)) d →
      RunExtends r (confirmedRead r x T) v.target) :
    ∀ l ∈ (Reads.atCut r y j).node.ac.locks,
      (Family.params (Reads.atCut r y j)).slot (evtTime r j) ≤ l.expiry →
      CompatibleNodes r (confirmedRead r x T) l.target := by
  intro l hl hexp
  have hv := clean.1
  have hΔ := r.1.ΔAC_pos
  have hk2 := ep.two_le_k
  obtain ⟨-, hlag, hstop, -⟩ := hout.1
  change T + ((4 * ep.k + 6 : Nat) : Time) * r.1.ΔAC ≤ b₀ at hlag
  push_cast at hlag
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
  have hσs : l.slot < s + 2 := lock_slot_lt_of_cut hv hjl.le (by
    change r.2.cutTime j < 4 * r.1.ΔAC * ((s + 2 : Nat) : Int)
    push_cast; linarith) hl
  have hσlo : 4 * r.1.ΔAC * (s : Int) + 4 * r.1.ΔAC ≤
      4 * r.1.ΔAC * (l.slot : Int) + 4 * r.1.ΔAC * (ep.k : Int) := by
    have : ((s + 1 : Nat) : Int) ≤ ((l.slot + ep.k : Nat) : Int) := by exact_mod_cast hσk
    push_cast at this; nlinarith
  have hσhi : 4 * r.1.ΔAC * (l.slot : Int) ≤ 4 * r.1.ΔAC * (s : Int) + 4 * r.1.ΔAC := by
    have : ((l.slot : Nat) : Int) ≤ ((s + 1 : Nat) : Int) := by
      exact_mod_cast (by omega : l.slot ≤ s + 1)
    push_cast at this; nlinarith
  have hσ0 : (0 : Time) ≤ 4 * r.1.ΔAC * l.slot := by positivity
  have hband : T < 4 * r.1.ΔAC * l.slot := by nlinarith
  -- the writer
  obtain ⟨v₁, i₀, q, x', hW, -⟩ := lock_writer_atCut hv hjl.le hyj hl
  obtain ⟨hi₀j, hi₀l, hh₁, hq, hqs, -, hc, hlx⟩ := writtenBy_iff.mp hW
  have hcomb : CompatibleNodes r (confirmedRead r x T) x' →
      CompatibleNodes r (confirmedRead r x T) l.target := by
    rintro (h | h)
    · exact run_extends_total clean h hlx
    · exact Or.inr (hlx.trans h)
  have hi₀t : evtTime r i₀ ≤ 4 * r.1.ΔAC * s + 6 * r.1.ΔAC :=
    hjt ▸ evtTime_mono hv hi₀j.le hjl
  rcases Compat.confirms_iff.mp hc with ⟨hk, -⟩ | ⟨hk, -⟩
  · exact hcomb (hreg v₁ i₀ q x' hi₀l hh₁ hq hk hc (hqs ▸ hband))
  -- an optimistic writer: a retained ready supporter above the lock's target
  have hab : ∀ (b : HeadVote (Fintype.card V)), b.slot = q.slot →
      RunExtends r l.target b.target → RunExtends r (confirmedRead r x T) b.target →
      CompatibleNodes r (confirmedRead r x T) l.target :=
    fun b _ hlb hab => run_extends_total clean hab hlb
  by_cases hcase : b₁ ≤ 4 * r.1.ΔAC * l.slot + r.1.ΔAC
  · -- restored slot: the restored cast line at the writer's deadline
    set D := max (evtTime r i₀) (4 * r.1.ΔAC * l.slot + r.1.ΔAC) with hD
    have hDhi : D ≤ 4 * r.1.ΔAC * s + 6 * r.1.ΔAC := max_le hi₀t (by linarith)
    have hlook : max 0 (D - (12 * (ep.k : Time) + 7) * r.1.ΔAC) ≤ 4 * r.1.ΔAC * l.slot := by
      refine max_le hσ0 ?_
      have : (0 : Time) ≤ (ep.k : Time) * r.1.ΔAC := by positivity
      nlinarith
    obtain ⟨b, -, j', hj', hbs, hR, hem, hlb⟩ :=
      outage_optimistic_writer_cast hv hout (hDhi.trans hhor) hW hk (hqs ▸ hlook)
        (hqs ▸ le_max_right _ _) (le_max_left _ _)
    have hbsl : b.slot = l.slot := hbs.trans hqs
    exact hab b hbs hlb (hrest b j' D hem (hbsl ▸ hcase)
      ((evtTime_mono hv hj' hi₀l).trans (le_max_left _ _)) (hDhi.trans hhor) (hbsl ▸ hlook) hR)
  · -- a slot before the restored label: the in-window holder line at the window end
    push Not at hcase
    let sp := clock ep (Model.pubOf r.1) hn
    have hzeq : ProtocolBlocks.outageWinEnd sp b₁ r.2.horizon =
        min (b₁ + (4 * (ep.k : Time) + 6) * r.1.ΔAC) r.2.horizon := by
      rw [ProtocolBlocks.outageWinEnd_eq]; rfl
    have hweq : ProtocolBlocks.outageWinStart sp b₀ r.2.horizon =
        min (max 0 (b₀ - (4 * (ep.k : Time) + 6) * r.1.ΔAC)) r.2.horizon := by
      rw [ProtocolBlocks.outageWinStart_eq]; rfl
    have hzle : ProtocolBlocks.outageWinEnd sp b₁ r.2.horizon ≤
        b₁ + (4 * (ep.k : Time) + 6) * r.1.ΔAC := hzeq ▸ min_le_left _ _
    have hzhor : ProtocolBlocks.outageWinEnd sp b₁ r.2.horizon ≤ r.2.horizon :=
      ProtocolBlocks.outageWinEnd_le_horizon _ _ _
    have hbhor : b₁ ≤ r.2.horizon := by linarith
    have hzge : ∀ u, u ≤ b₁ + (4 * (ep.k : Time) + 6) * r.1.ΔAC → u ≤ r.2.horizon →
        u ≤ ProtocolBlocks.outageWinEnd sp b₁ r.2.horizon := fun u h1 h2 => hzeq ▸ le_min h1 h2
    have hkpos : (0 : Time) ≤ (ep.k : Time) * r.1.ΔAC := by positivity
    have hi₀z : evtTime r i₀ ≤ ProtocolBlocks.outageWinEnd sp b₁ r.2.horizon :=
      hzge _ (by nlinarith) (hi₀t.trans hhor)
    have hlook : max 0 (ProtocolBlocks.outageWinEnd sp b₁ r.2.horizon -
        (12 * (ep.k : Time) + 7) * r.1.ΔAC) ≤ 4 * r.1.ΔAC * l.slot :=
      max_le hσ0 (by nlinarith)
    have hσz : 4 * r.1.ΔAC * l.slot + r.1.ΔAC ≤ ProtocolBlocks.outageWinEnd sp b₁ r.2.horizon :=
      hzge _ (by nlinarith) (by linarith)
    obtain ⟨b, -, j', hj', hbs, hR, hem, hlb⟩ :=
      outage_optimistic_writer_cast hv hout hzhor hW hk (hqs ▸ hlook) (hqs ▸ hσz) hi₀z
    have hbsl : b.slot = l.slot := hbs.trans hqs
    have hw : ProtocolBlocks.outageWinStart sp b₀ r.2.horizon ≤ sp.ts b.slot := by
      rw [hweq]
      refine (min_le_left _ _).trans (max_le ?_ ?_)
      · change (0 : Time) ≤ 4 * r.1.ΔAC * b.slot; rw [hbsl]; exact hσ0
      · change b₀ - (4 * (ep.k : Time) + 6) * r.1.ΔAC ≤ 4 * r.1.ΔAC * b.slot
        rw [hbsl]; nlinarith
    exact hab b hbs hlb (line.cast_extends (by omega) hem hR
      (by change T < 4 * r.1.ΔAC * b.slot; rw [hbsl]; exact hband) hw
      ((evtTime_mono hv hj' hi₀l).trans hi₀z))

/-- **The gate anchor from the producer lines** (`outage_reader_gate_anchor_of_locks` with
`hlocks` from `outage_gate_locks_compatible`): the regular-result comparability `hreg`, the
in-window holder line through the gate cut `line`, and the restored cast line `hrest`. -/
theorem outage_reader_gate_anchor_of_lines {r : (epbsSystem ep V).Run} {T b₀ b₁ t : Time}
    {x y : V} {s j : Nat} {e : LogEntry (Family.params (Reads.atCut r y j))}
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y j)))}
    (clean : CleanRun r) (hout : OutagePolicy r T b₀ b₁) (hn : 0 < (Model.pubOf r.1).n)
    (hy : ReadyRead ep r y t) (hrestore : b₁ ≤ 4 * r.1.ΔAC * s + r.1.ΔAC)
    (hjk : j < ((epbsSystem ep V).trace r).endCut t)
    (hev : r.2.events[j]? = some (.tick y (4 * r.1.ΔAC * s + 6 * r.1.ΔAC)))
    (he : (eventLog r y j)[0]? = some e)
    (hframe : ℓ.frame = Goldilocks.Node.frame (Reads.atCut r y j).node)
    (hreg : ∀ (v₁ : V) (j₁ : Nat) (q : Tally (Fintype.card V)) (x' : Node),
      j₁ < r.2.events.length → r.2.point.HonestAt v₁ (r.2.cutTime (j₁ + 1)) →
      q ∈ Reads.talliesAt r v₁ j₁ → q.kind = .regular →
      Compat.Confirms (Family.params (Reads.atCut r v₁ j₁)) q x' →
      T < 4 * r.1.ΔAC * q.slot → CompatibleNodes r (confirmedRead r x T) x')
    (line : OutageHolderLine (r := r) hn T b₀ b₁ (confirmedRead r x T) j)
    (hrest : ∀ (v : HeadVote (Fintype.card V)) (i : Nat) (d : Time), EmittedAt r v i →
      b₁ ≤ 4 * r.1.ΔAC * v.slot + r.1.ΔAC → evtTime r i ≤ d → d ≤ r.2.horizon →
      max 0 (d - (12 * (ep.k : Time) + 7) * r.1.ΔAC) ≤ 4 * r.1.ΔAC * v.slot →
      r.2.key v.signer ∈ (r.2.point.retain d).readyAt
        (max ((epbsSystem ep V).cDur (epbsContract ep) r)
          ((12 * (ep.k : Time) + 7) * r.1.ΔAC - 1)) d →
      RunExtends r (confirmedRead r x T) v.target) :
    let a := confirmedRead r x T
    let sp := Family.params (Reads.atCut r y j)
    let A := eraseState e.acPre
    let Φ := eraseFrame ℓ.frame
    Extends Φ ⟨Φ.F.root, .pending⟩ a →
      Extends Φ a (AC.anchor sp A Φ (evtTime r j)) ∨
        Extends Φ (AC.anchor sp A Φ (evtTime r j)) a :=
  outage_reader_gate_anchor_of_locks clean hy hjk hev he hframe
    (outage_gate_locks_compatible clean hout hn hy hrestore hjk hev hreg line hrest)

end Consensus.EpbsGoldilocks.Correct

end
