module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Relayed
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.OutageReaderHistoricalSlow
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SlowCarry
import ConsensusLean.ProtocolBlocks.Lemmas.Outage.CoverLabel
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.OutagePreStopRow
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordTransport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.RegularTallyNative
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.Arming
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.Timing
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.TallyIndex
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Persists
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.Outage.Window
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LocalPath
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.RestartSince
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.AnchorCompare

public section

namespace Consensus.EpbsGoldilocks.Correct

open Goldilocks Goldilocks.AC ProtocolBlocks

/-- Compare a fresh interior slow target using a pre-stop-served row of its
creation window. The current row comes from the actual writing tally; older
rows are the certificates required by `AC.slow_regular_saved`, in that same
call's frame. The floor input is from before the writer, not its output. -/
theorem outage_interior_slow_writer_compatible
    {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}
    {avail : PayloadId → Time → Prop} (clean : CleanRun r) (adm : Relayed r avail)
    {T b₀ b₁ : Time} (hout : OutagePolicy r T b₀ b₁) (hn : 0 < (Model.pubOf r.1).n)
    (pre : ACServiceBefore r b₀) (kernel : PrefixKernel r b₀) {σ : Nat} {a P : Node}
    (origin : OriginBy r b₀ σ P) (below : RunExtends r a P)
    (sourceStart : 4 * r.1.ΔAC * σ ≤ T)
    {y : V} {i : Nat} {l : Lock} {q : Tally (Fintype.card V)} {x : Node}
    (written : WrittenBy r l (i + 1) y i q x) (regular : q.kind = .regular)
    (afterStop : b₀ < evtTime r i)
    (beforeRestore : 4 * r.1.ΔAC * q.slot + r.1.ΔAC < b₁)
    (floor : CompatibleNodes r a ⟨(Reads.atCut r y i).node.fg.F.root, .pending⟩)
    {e : LogEntry (Family.params (Reads.atCut r y i))}
    {ℓ : ACLabel (epbsAC (Family.params (Reads.atCut r y i)))}
    (entry : (eventLog r y i)[0]? = some e) (call : e.cut = .ac ℓ)
    (_tally : q ∈ tallyDelta e) (frame : q.frame = eraseFrame ℓ.frame)
    (saved : ∀ m : Nat, (q.slot : Int) - ep.k < m → m < q.slot →
      ∃ u, e.acPre.saved m = some u ∧ Extends q.frame l.target u) :
    CompatibleNodes r a l.target := by
  have hv := clean.1
  have hnc := clean.2
  have hΔ := r.1.ΔAC_pos
  have hk2 := ep.two_le_k
  let sp := clock ep (Model.pubOf r.1) hn
  obtain ⟨hT0, hlag, hstop, hbudget⟩ := hout.1
  change T + ((4 * ep.k + 6 : Nat) : Time) * r.1.ΔAC ≤ b₀ at hlag
  change b₁ ≤ b₀ + ((4 * ep.k - 5 : Nat) : Time) * r.1.ΔAC at hbudget
  push_cast [Nat.cast_sub (show 5 ≤ 4 * ep.k by omega)] at hlag hbudget
  obtain ⟨-, hil, hHi, hq, hqs, -, hconf, hlx⟩ := writtenBy_iff.mp written
  -- the writer's event is the row's regular gate `ts(q.slot) + 6Δ`
  obtain ⟨t, s', hev, -, hslot, hphase, hqe⟩ := regularTally_native
    (by simpa only [tallyDelta_eq] using (mem_talliesAt_iff hv (y := y) (j := i) (q := q)))
    (fun {_} he' {_} hc' => eventLog_ac_step r hv he' hc') hq regular
  have hs' : s' = q.slot := by rw [hqe]
  subst hs'
  have hti : evtTime r i = t := evtTime_of_getElem hev
  have hg : t = 4 * r.1.ΔAC * q.slot + 6 * r.1.ΔAC := by
    rw [hslot] at hphase
    rw [hphase]
    change 4 * r.1.ΔAC * ((q.slot + 1 : Nat) : Int) + 2 * r.1.ΔAC = _
    push_cast; ring
  -- the outage window end bounds every row read up to the writer
  have hiz : ∀ j ≤ i, evtTime r j ≤ outageWinEnd sp b₁ r.2.horizon := by
    intro j hj
    have hji := Family.evtTime_le_evtTime hv hj hil
    have hth : t ≤ r.2.horizon := (hv.in_horizon _ (List.mem_of_getElem? hev)).2
    rw [hti] at hji
    rw [outageWinEnd_eq]
    refine le_min ?_ (hji.trans hth)
    change evtTime r j ≤ b₁ + (4 * (ep.k : Time) + 6) * r.1.ΔAC
    have hkpos : (0 : Time) ≤ (ep.k : Time) * r.1.ΔAC := by positivity
    rw [hg] at hji
    linarith
  -- the cover label: the last row whose early support cut is by the stop
  set M := coverLabel sp b₀ with hM
  have hkpos : (0 : Time) ≤ (ep.k : Time) * r.1.ΔAC := by positivity
  obtain ⟨hMlo, hMhi⟩ := coverLabel_gates (sp := sp) (b₀ := b₀) (by
    change 2 * r.1.ΔAC ≤ b₀; nlinarith)
  obtain ⟨hσM, -⟩ := armed_label_lt (sp := sp) (σ := σ) hT0 (by
    change T + (4 * (ep.k : Time) + 6) * r.1.ΔAC ≤ b₀; exact hlag) sourceStart
  change 4 * r.1.ΔAC * (M : Int) + 2 * r.1.ΔAC ≤ b₀ at hMlo
  change b₀ < 4 * r.1.ΔAC * (M : Int) + 6 * r.1.ΔAC at hMhi
  rw [hti, hg] at afterStop
  have hσq : σ < q.slot := by
    by_contra h
    push Not at h
    have : (q.slot : Int) ≤ σ := by exact_mod_cast h
    nlinarith
  have hfirst : q.slot + 1 ≤ M + ep.k := by
    by_contra h
    push Not at h
    have h' : ((M : Int) + ep.k) ≤ q.slot := by omega
    nlinarith
  have hHonI : HonestCut r y i :=
    ⟨hil.le, fun hf => hHi (r.2.faultyAt_mono (cutTime_le hv (Nat.le_succ i) hil) hf)⟩
  rcases le_or_gt q.slot M with hqM | hMq
  · -- the current row: the writing read itself is pre-stop
    have hmcut : 4 * r.1.ΔAC * (q.slot : Int) + 2 * r.1.ΔAC ≤ b₀ := by
      have : (q.slot : Int) ≤ M := by exact_mod_cast hqM
      nlinarith
    have hget : Confirmation.getConfirmation q.frame q.slot q.heads = some x := by
      rcases Compat.confirms_iff.mp hconf with ⟨-, h⟩ | ⟨ho, -⟩
      · exact h
      · rw [regular] at ho; cases ho
    have hRead : RegularRead r y i q q.slot x :=
      regularRead_iff.mpr ⟨hil, hHi, hq, regular, rfl, hget⟩
    have hax := outage_pre_stop_row_above clean adm hout hn pre kernel origin below hRead hσq
      hmcut (hiz i le_rfl) floor
    exact run_extends_total clean hax hlx
  · -- an older row: the cover label's saved result before the call
    obtain ⟨u, hu, hlu⟩ := saved M (by omega) hMq
    have hcall : ℓ.call = .tick := by
      have haw : r.1.awake y t = true := hv.tick_awake _ _ (List.mem_of_getElem? hev)
      have hsel : r.2.ownKey y ∈ r.2.sel .localDuty := by
        rw [show r.2.sel .localDuty = Finset.univ from hv.selValid .localDuty]
        exact Finset.mem_univ _
      have hlog := eventLog_tick_first r y i t hev haw hsel
      rw [List.head?_eq_getElem?, entry] at hlog
      have he := congrArg LogEntry.cut (Option.some.inj hlog)
      rw [call] at he
      cases he
      rfl
    obtain ⟨t', -, hpre, -⟩ := tick_entry_native (List.mem_of_getElem? entry) call hcall
    have hsat : (Reads.atCut r y i).node.ac.saved M = some u := by
      rw [hpre] at hu
      exact hu
    obtain ⟨j, hji, q', hRead⟩ := regularRead_of_savedRow hv hil.le hHonI.2 hsat
    have hFji := finalized_pending_runExtends hv hnc hji.le hHonI
    have hcmpj : CompatibleNodes r a ⟨(Reads.atCut r y j).node.fg.F.root, .pending⟩ := by
      rcases floor with h | h
      · exact run_extends_total clean h hFji
      · exact Or.inr (runExtends_trans hFji h)
    have hσM' : σ < M := by omega
    have hau := outage_pre_stop_row_above clean adm hout hn pre kernel origin below hRead hσM'
      hMlo (hiz j hji.le) hcmpj
    have hlu' : RunExtends r l.target u := runExtends_of_tally hv hil hHi hq hlu
    exact run_extends_total clean hau hlu'

end Consensus.EpbsGoldilocks.Correct

end
