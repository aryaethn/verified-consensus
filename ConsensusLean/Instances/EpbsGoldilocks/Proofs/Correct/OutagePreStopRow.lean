module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Relayed
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Persists
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Invariant
public import ConsensusLean.ProtocolBlocks.Lemmas.Outage.Window
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LocalPath
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.RegularTallyNative
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.RestartSince
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.Arming
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.TallyIndex
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordTransport
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SlowCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.AnchorCompare
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.Timing
import ConsensusLean.ProtocolBlocks.Lemmas.Outage.CoverLabel
/-! # A pre-stop regular row is above the outage source read

An honest regular read of a row `m` after the source label `σ`, whose early support cut
`ts m + 2Δ` is by the stop `b₀` and whose gate is by the outage window end, confirms a node above
the source read `a`, provided the reader's finalized floor at the read is comparable with `a`
(`outage_pre_stop_row_above`). The reader was joined at the read, so it has been awake since
`ts m` (`awake_since_of_restarts`); the pre-stop gate result then extends `a`
(`outage_prefix_gate_result_of_awake`). This is the row step of
`outage_historical_slow_target_compatible_of_honest` for an arbitrary regular read. -/

public section

namespace Consensus.EpbsGoldilocks.Correct

open Goldilocks Goldilocks.AC Consensus.ProtocolBlocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

open Classical in
/-- **A pre-stop regular row is above the source read.** -/
theorem outage_pre_stop_row_above {r : (epbsSystem ep V).Run}
    {avail : PayloadId → Time → Prop} (clean : CleanRun r) (adm : Relayed r avail)
    {T b₀ b₁ : Time} (hout : OutagePolicy r T b₀ b₁) (hn : 0 < (Model.pubOf r.1).n)
    (pre : ACServiceBefore r b₀) {σ : Nat} {a P : Node}
    (kernel : PrefixKernel r b₀) (origin : OriginBy r b₀ σ P) (below : RunExtends r a P)
    {y : V} {i m : Nat} {q : Tally (Fintype.card V)} {x : Node}
    (hRead : RegularRead r y i q m x) (hσm : σ < m)
    (hmcut : 4 * r.1.ΔAC * (m : Int) + 2 * r.1.ΔAC ≤ b₀)
    (hiz : evtTime r i ≤ outageWinEnd (clock ep (Model.pubOf r.1) hn) b₁ r.2.horizon)
    (hcmpi : CompatibleNodes r a ⟨(Reads.atCut r y i).node.fg.F.root, .pending⟩) :
    RunExtends r a x := by
  let sp := clock ep (Model.pubOf r.1) hn
  let η := (12 * (ep.k : Time) + 7) * r.1.ΔAC
  have hv := clean.1
  have hΔ := r.1.ΔAC_pos
  obtain ⟨hil, hHi, hq, hk, hqs, hconf⟩ := regularRead_iff.mp hRead
  obtain ⟨t, s', hev, hjoin, hslot, hphase, hqe⟩ := regularTally_native
    (by simpa only [tallyDelta_eq] using (mem_talliesAt_iff hv (y := y) (j := i) (q := q)))
    (fun {_} he' {_} hc' => eventLog_ac_step r hv he' hc') hq hk
  have hs' : s' = m := by rw [← hqs, hqe]
  subst hs'
  have hti : evtTime r i = t := evtTime_of_getElem hev
  have hg : t = 4 * r.1.ΔAC * s' + 6 * r.1.ΔAC := by
    rw [hslot] at hphase
    rw [hphase]
    change 4 * r.1.ΔAC * ((s' + 1 : Nat) : Int) + 2 * r.1.ΔAC = _
    push_cast; ring
  have hhon (u : Time) (hu : u ≤ evtTime r i) : r.2.point.HonestAt y u := fun hf =>
    hHi (r.2.faultyAt_mono hu hf)
  have hHi' : HonestCut r y i := ⟨by omega, hhon _ (cutTime_le hv (Nat.le_succ i) hil)⟩
  have haw : r.1.awake y t = true := hv.tick_awake _ _ (List.mem_of_getElem? hev)
  have hsel : r.2.ownKey y ∈ r.2.sel .localDuty := by
    rw [show r.2.sel .localDuty = Finset.univ from hv.selValid .localDuty]
    exact Finset.mem_univ _
  let nd := r.2.stateBefore i y
  let L' := (Model.protoOf (epbsFamily ep) r.1).clock nd.st t (Model.mempool r.2.inbox y t)
  let f := Goldilocks.Node.frame L'.node
  let zz := (epbsAC (Family.params L')).onTick L'.key L'.node.ac f t
  have hlog : (eventLog r y i)[0]? =
      some ⟨.duty (.tick t), .ac ⟨.tick, f, zz.2⟩, L'.node.ac, zz.1⟩ := by
    rw [← List.head?_eq_getElem?]
    exact eventLog_tick_first r y i t hev haw hsel
  have hjoin' : AC.joined (Family.params L') (eraseState L'.node.ac) t := hjoin
  have hslot' : (Family.params L').slot t = s' + 1 := hslot
  have hphase' : t = (Family.params L').ts ↑(s' + 1) + 2 * (Family.params L').Δ := by
    rw [hg]; change _ = 4 * r.1.ΔAC * ((s' + 1 : Nat) : Int) + 2 * r.1.ΔAC; push_cast; ring
  obtain ⟨hlk, -, -⟩ := AC.tick_keeps_regular L'.key hjoin' hslot' hphase' (Φ := eraseFrame f)
  obtain ⟨qr, hqr, hqrs⟩ :=
    AC.tick_reads_regular_head L'.key hjoin' hslot' hphase' (Φ := eraseFrame f)
  -- joined at the read: no restart since `ts m`, so awake since then
  have hm0 : (0 : Time) ≤ 4 * r.1.ΔAC * (s' : Int) := by positivity
  have since := awake_since_of_restarts hv hev hm0 fun k hk u hu => by
    have h1 := le_restartTime_atCut hv y i k hk u hu
    have h2 : (Reads.atCut r y i).node.ac.restartTime ≤
        ((4 * r.1.ΔAC * (s' : Int) : Time) : WithBot Time) := by
      have hj : (L'.node.ac.restartTime) ≤ _ := hjoin'
      rw [hslot'] at hj
      exact hj.trans_eq (by
        congr 1; change 4 * r.1.ΔAC * (((s' + 1 : Nat) : Int) - 1) = _; push_cast; ring)
    exact WithBot.coe_le_coe.mp (h1.trans h2)
  have hev' : r.2.events[i]? = some (.tick y (4 * r.1.ΔAC * s' + 6 * r.1.ΔAC)) := hg ▸ hev
  have hprev : max 0 (evtTime r i - η) ≤ sp.ts (s' - 1 : Nat) := by
    have hcast : ((s' - 1 : Nat) : Time) = (s' : Time) - 1 := by
      exact_mod_cast (show ((s' - 1 : Nat) : Int) = (s' : Int) - 1 by omega)
    apply max_le (by change 0 ≤ 4 * r.1.ΔAC * ↑(s' - 1); positivity)
    change evtTime r i - (12 * (ep.k : Time) + 7) * r.1.ΔAC ≤ 4 * r.1.ΔAC * ↑(s' - 1)
    rw [hcast, hti, hg]
    have hk : (2 : Time) ≤ ep.k := by exact_mod_cast ep.two_le_k
    nlinarith [mul_nonneg (sub_nonneg.mpr hk) hΔ.le]
  have hFx : RunExtends r ⟨(Reads.atCut r y i).node.fg.F.root, .pending⟩ x := by
    rw [hqe] at hconf
    obtain ⟨B, ⟨B₀, hB₀, rfl⟩, -, hBr, -⟩ := (Confirmation.deepest_spec hconf).1.1
    exact runExtends_of_honestCut hv hHi'
      ((rawFrame_wellFormed r y i).2.2.2 x ⟨B₀, hB₀, hBr⟩)
  rcases outage_prefix_gate_result_of_awake clean adm hout hn pre kernel origin below hσm hlog
      rfl rfl hev' hcmpi (fun v hvs => by
        rw [hti]; exact ⟨_, rfl, hjoin', Or.inl ⟨qr, hqr, hqrs.trans hvs.symm⟩⟩)
      (fun B hB P hP => by
        rw [hti]; exact ⟨_, rfl, hjoin', Or.inl (List.ne_nil_of_mem hqr), B, hB, hP⟩)
      hm0 le_rfl hmcut le_rfl hiz hprev since.1 (hti ▸ since.2) hhon
      (by rw [hti]; exact hlk) with
    hf | ⟨x', -, hresult, hax', -, -⟩
  · exact runExtends_trans hf hFx
  · have hxx : x' = x := by
      rw [hqe] at hconf
      exact Option.some.inj (hresult.symm.trans hconf)
    subst hxx
    have htree : f.tree ⊆ HonestBlocks r := fun _ h =>
      store_subset_honestBlocks hv hHi'.1 hHi'.2 h.1
    have hfloor : f.F ∈ HonestBlocks r :=
      store_subset_honestBlocks hv hHi'.1 hHi'.2 (Store.cache_invariants _ _ _ _
        (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y i)).1).1
    exact ⟨f.F, hfloor, extends_of_erase htree hax'⟩

end Consensus.EpbsGoldilocks.Correct

end
