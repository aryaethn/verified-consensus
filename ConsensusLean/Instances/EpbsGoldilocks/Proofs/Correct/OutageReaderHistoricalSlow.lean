module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Relayed
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Persists
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SlowCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LocalPath
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.AnchorCompare
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordTransport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.RegularTallyNative
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.RestartSince
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.Arming
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.Timing
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.TallyIndex
import ConsensusLean.ProtocolBlocks.Lemmas.Outage.CoverLabel
import ConsensusLean.ProtocolBlocks.Lemmas.Outage.Window
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # The outage reader: historical slow lock targets

A slow lock held by an outage holder `y`, of a slot `σ_l` before the restored label, lies below
each of `y`'s regular results in its creation window (`slowLock_window_reads`). The window
contains a row `m` whose early support cut `ts m + 2Δ` is by the stop `b₀`: the latest such row
is the cover label, and the window's first row `σ_l − k + 1` already has its cut before `b₀`,
since `ts σ_l + Δ < b₁ ≤ b₀ + (4k − 5)Δ`. At that pre-stop gate the holder's result is above the
source read `a` (`outage_prefix_gate_result`), or `a` is below the gate's finalized block, which
is below the result. So `a` and the lock target are both below one result, hence comparable
(`outage_historical_slow_target_compatible`). -/

public section

namespace Consensus.EpbsGoldilocks.Correct

open Goldilocks Goldilocks.AC Consensus.ProtocolBlocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

open Classical in
/-- **A historical slow lock target of an outage holder is comparable with the source read.** -/
theorem outage_historical_slow_target_compatible {r : (epbsSystem ep V).Run}
    {avail : PayloadId → Time → Prop} (clean : CleanRun r) (adm : Relayed r avail)
    {T b₀ b₁ : Time} (hout : OutagePolicy r T b₀ b₁) (hn : 0 < (Model.pubOf r.1).n)
    (pre : ACServiceBefore r b₀) {σ : Nat} {a P : Node} {y : V}
    (kernel : PrefixKernel r b₀) (origin : OriginBy r b₀ σ P) (below : RunExtends r a P) :
    let sp := clock ep (Model.pubOf r.1) hn
    let w := outageWinStart sp b₀ r.2.horizon
    let z := outageWinEnd sp b₁ r.2.horizon
    let η := (12 * (ep.k : Time) + 7) * r.1.ΔAC
    let c := max ((epbsSystem ep V).cDur (epbsContract ep) r) (η - 1)
    sp.ts σ ≤ T → y ∈ (r.2.point.retain z).readyAt c z →
    ∀ n (l : Lock), n ≤ r.2.events.length → r.2.cutTime n ≤ z →
      l ∈ (Reads.atCut r y n).node.ac.locks → l.fast = false →
      T < sp.ts l.slot → w ≤ sp.ts l.slot → sp.ts l.slot + sp.Δ < b₁ →
      CompatibleNodes r a ⟨(Reads.atCut r y n).node.fg.F.root, .pending⟩ →
      CompatibleNodes r a l.target := by
  intro sp w z η c hσ hy n l hn' hnz hl hslow hT hw hb hcmp
  have hv := clean.1
  have hnc := clean.2
  have hΔ := r.1.ΔAC_pos
  have hk2 := ep.two_le_k
  obtain ⟨hT0, hlag, hstop, hbudget⟩ := hout.1
  change T + ((4 * ep.k + 6 : Nat) : Time) * r.1.ΔAC ≤ b₀ at hlag
  change b₁ ≤ b₀ + ((4 * ep.k - 5 : Nat) : Time) * r.1.ΔAC at hbudget
  push_cast [Nat.cast_sub (show 5 ≤ 4 * ep.k by omega)] at hlag hbudget
  obtain ⟨awake, honest⟩ := outage_holder_window hout hn hv.horizon_nonneg hy
  have hHon : HonestCut r y n := ⟨hn', honest _ hnz⟩
  -- the pre-stop row of the lock's window
  set M := coverLabel sp b₀ with hM
  have hkpos : (0 : Time) ≤ (ep.k : Time) * r.1.ΔAC := by positivity
  obtain ⟨hMlo, hMhi⟩ := coverLabel_gates (sp := sp) (b₀ := b₀) (by
    change 2 * r.1.ΔAC ≤ b₀; nlinarith)
  obtain ⟨hσM, -⟩ := armed_label_lt (sp := sp) (σ := σ) hT0 (by
    change T + (4 * (ep.k : Time) + 6) * r.1.ΔAC ≤ b₀; exact hlag) hσ
  change 4 * r.1.ΔAC * (M : Int) + 2 * r.1.ΔAC ≤ b₀ at hMlo
  change b₀ < 4 * r.1.ΔAC * (M : Int) + 6 * r.1.ΔAC at hMhi
  change 4 * r.1.ΔAC * (σ : Int) ≤ T at hσ
  change T < 4 * r.1.ΔAC * (l.slot : Int) at hT
  change 4 * r.1.ΔAC * (l.slot : Int) + r.1.ΔAC < b₁ at hb
  have hσl : σ < l.slot := by
    by_contra h
    push Not at h
    have : (l.slot : Int) ≤ σ := by exact_mod_cast h
    nlinarith
  -- the window's first row is before the cover label
  have hfirst : l.slot + 1 ≤ M + ep.k := by
    by_contra h
    push Not at h
    have h' : ((M : Int) + ep.k) ≤ l.slot := by omega
    nlinarith
  set m := min l.slot M with hmdef
  have hml : m ≤ l.slot := min_le_left _ _
  have hmM : m ≤ M := min_le_right _ _
  have hmlo : (l.slot : Int) - ep.k < m := by
    rcases min_choice l.slot M with h | h <;> rw [hmdef, h] <;> omega
  have hσm : σ < m := by
    rcases min_choice l.slot M with h | h <;> rw [hmdef, h] <;> omega
  have hmcut : 4 * r.1.ΔAC * (m : Int) + 2 * r.1.ΔAC ≤ b₀ := by
    have : (m : Int) ≤ M := by exact_mod_cast hmM
    nlinarith
  have hwm : w ≤ 4 * r.1.ΔAC * (m : Int) := by
    rcases min_choice l.slot M with h | h
    · rw [hmdef, h]; exact hw
    · rw [hmdef, h]
      change outageWinStart sp b₀ r.2.horizon ≤ _
      rw [outageWinStart_eq]
      refine (min_le_left _ _).trans (max_le (by positivity) ?_)
      change b₀ - (4 * (ep.k : Time) + 6) * r.1.ΔAC ≤ _
      nlinarith
  -- the holder's regular result of row `m` is above the lock target
  obtain ⟨i, hin, q, x, hRead, hlx⟩ :=
    slowLock_window_reads hv hn' hHon.2 hl hslow hmlo hml
  obtain ⟨hil, hHi, hq, hk, hqs, hconf⟩ := regularRead_iff.mp hRead
  obtain ⟨t, s', hev, hjoin, hslot, hphase, hqe⟩ := regularTally_native
    (by simpa only [tallyDelta_eq] using (mem_talliesAt_iff hv (y := y) (j := i) (q := q)))
    (fun {_} he' {_} hc' => eventLog_ac_step r hv he' hc') hq hk
  have hs' : s' = m := by rw [← hqs, hqe]
  subst hs'
  have hti : evtTime r i = t := evtTime_of_getElem hev
  have hg : t = 4 * r.1.ΔAC * m + 6 * r.1.ΔAC := by
    rw [hslot] at hphase
    rw [hphase]
    change 4 * r.1.ΔAC * ((m + 1 : Nat) : Int) + 2 * r.1.ΔAC = _
    push_cast; ring
  -- the gate entry of row `m`
  have hiz : evtTime r i ≤ z := (cutTime_le hv hin hn').trans hnz
  have hHi' : HonestCut r y i := ⟨by omega, honest _
    ((cutTime_le hv (Nat.le_succ i) hil).trans hiz)⟩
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
  have hslot' : (Family.params L').slot t = m + 1 := hslot
  have hphase' : t = (Family.params L').ts ↑(m + 1) + 2 * (Family.params L').Δ := by
    rw [hg]; change _ = 4 * r.1.ΔAC * ((m + 1 : Nat) : Int) + 2 * r.1.ΔAC; push_cast; ring
  obtain ⟨hlk, -, -⟩ := AC.tick_keeps_regular L'.key hjoin' hslot' hphase' (Φ := eraseFrame f)
  obtain ⟨qr, hqr, hqrs⟩ :=
    AC.tick_reads_regular_head L'.key hjoin' hslot' hphase' (Φ := eraseFrame f)
  -- the gate's floor is comparable with `a`
  have hFin := finalized_pending_runExtends hv hnc hin.le hHon
  have hcmpi : CompatibleNodes r a ⟨(Reads.atCut r y i).node.fg.F.root, .pending⟩ := by
    rcases hcmp with h | h
    · exact run_extends_total clean h hFin
    · exact Or.inr (runExtends_trans hFin h)
  have hev' : r.2.events[i]? = some (.tick y (4 * r.1.ΔAC * m + 6 * r.1.ΔAC)) := hg ▸ hev
  have hprev : max 0 (evtTime r i - η) ≤ sp.ts (m - 1 : Nat) := by
    have hcast : ((m - 1 : Nat) : Time) = (m : Time) - 1 := by
      exact_mod_cast (show ((m - 1 : Nat) : Int) = (m : Int) - 1 by omega)
    apply max_le (by change 0 ≤ 4 * r.1.ΔAC * ↑(m - 1); positivity)
    change evtTime r i - (12 * (ep.k : Time) + 7) * r.1.ΔAC ≤ 4 * r.1.ΔAC * ↑(m - 1)
    rw [hcast, hti, hg]
    have hk : (2 : Time) ≤ ep.k := by exact_mod_cast ep.two_le_k
    nlinarith [mul_nonneg (sub_nonneg.mpr hk) hΔ.le]
  -- the holder's result at the gate is above `a`
  have hax : RunExtends r a x := by
    have hFx : RunExtends r ⟨(Reads.atCut r y i).node.fg.F.root, .pending⟩ x := by
      rw [hqe] at hconf
      obtain ⟨B, ⟨B₀, hB₀, rfl⟩, -, hBr, -⟩ := (Confirmation.deepest_spec hconf).1.1
      exact runExtends_of_honestCut hv hHi'
        ((rawFrame_wellFormed r y i).2.2.2 x ⟨B₀, hB₀, hBr⟩)
    rcases outage_prefix_gate_result clean adm hout hn pre kernel origin below hσm hlog rfl rfl
        hev' hcmpi (fun v hvs => by
          rw [hti]; exact ⟨_, rfl, hjoin', Or.inl ⟨qr, hqr, hqrs.trans hvs.symm⟩⟩)
        (fun B hB P hP => by
          rw [hti]; exact ⟨_, rfl, hjoin', Or.inl (List.ne_nil_of_mem hqr), B, hB, hP⟩)
        hwm hmcut le_rfl hiz hprev hy (by rw [hti]; exact hlk) with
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
  exact run_extends_total clean hax hlx

open Classical in
/-- **A historical slow lock target of an honest reader is comparable with the source read.**
The reader need not be a holder (it may have restarted after the stop): its regular read of the
pre-stop row `m` was joined, so it has not restarted since `ts m` and has been awake since then
(`awake_since_of_restarts`), which is all the pre-stop gate result needs
(`outage_prefix_gate_result_of_awake`). -/
theorem outage_historical_slow_target_compatible_of_honest {r : (epbsSystem ep V).Run}
    {avail : PayloadId → Time → Prop} (clean : CleanRun r) (adm : Relayed r avail)
    {T b₀ b₁ : Time} (hout : OutagePolicy r T b₀ b₁) (hn : 0 < (Model.pubOf r.1).n)
    (pre : ACServiceBefore r b₀) {σ : Nat} {a P : Node} {y : V}
    (kernel : PrefixKernel r b₀) (origin : OriginBy r b₀ σ P) (below : RunExtends r a P) :
    let sp := clock ep (Model.pubOf r.1) hn
    let z := outageWinEnd sp b₁ r.2.horizon
    sp.ts σ ≤ T → ∀ n (l : Lock), HonestCut r y n → r.2.cutTime n ≤ z →
      l ∈ (Reads.atCut r y n).node.ac.locks → l.fast = false →
      T < sp.ts l.slot → sp.ts l.slot + sp.Δ < b₁ →
      CompatibleNodes r a ⟨(Reads.atCut r y n).node.fg.F.root, .pending⟩ →
      CompatibleNodes r a l.target := by
  intro sp z hσ n l hHon hnz hl hslow hT hb hcmp
  let η := (12 * (ep.k : Time) + 7) * r.1.ΔAC
  have hv := clean.1
  have hnc := clean.2
  have hΔ := r.1.ΔAC_pos
  have hk2 := ep.two_le_k
  obtain ⟨hT0, hlag, hstop, hbudget⟩ := hout.1
  change T + ((4 * ep.k + 6 : Nat) : Time) * r.1.ΔAC ≤ b₀ at hlag
  change b₁ ≤ b₀ + ((4 * ep.k - 5 : Nat) : Time) * r.1.ΔAC at hbudget
  push_cast [Nat.cast_sub (show 5 ≤ 4 * ep.k by omega)] at hlag hbudget
  have hn' := hHon.1
  -- the pre-stop row of the lock's window
  set M := coverLabel sp b₀ with hM
  have hkpos : (0 : Time) ≤ (ep.k : Time) * r.1.ΔAC := by positivity
  obtain ⟨hMlo, hMhi⟩ := coverLabel_gates (sp := sp) (b₀ := b₀) (by
    change 2 * r.1.ΔAC ≤ b₀; nlinarith)
  obtain ⟨hσM, -⟩ := armed_label_lt (sp := sp) (σ := σ) hT0 (by
    change T + (4 * (ep.k : Time) + 6) * r.1.ΔAC ≤ b₀; exact hlag) hσ
  change 4 * r.1.ΔAC * (M : Int) + 2 * r.1.ΔAC ≤ b₀ at hMlo
  change b₀ < 4 * r.1.ΔAC * (M : Int) + 6 * r.1.ΔAC at hMhi
  change 4 * r.1.ΔAC * (σ : Int) ≤ T at hσ
  change T < 4 * r.1.ΔAC * (l.slot : Int) at hT
  change 4 * r.1.ΔAC * (l.slot : Int) + r.1.ΔAC < b₁ at hb
  have hσl : σ < l.slot := by
    by_contra h
    push Not at h
    have : (l.slot : Int) ≤ σ := by exact_mod_cast h
    nlinarith
  -- the window's first row is before the cover label
  have hfirst : l.slot + 1 ≤ M + ep.k := by
    by_contra h
    push Not at h
    have h' : ((M : Int) + ep.k) ≤ l.slot := by omega
    nlinarith
  set m := min l.slot M with hmdef
  have hml : m ≤ l.slot := min_le_left _ _
  have hmM : m ≤ M := min_le_right _ _
  have hmlo : (l.slot : Int) - ep.k < m := by
    rcases min_choice l.slot M with h | h <;> rw [hmdef, h] <;> omega
  have hσm : σ < m := by
    rcases min_choice l.slot M with h | h <;> rw [hmdef, h] <;> omega
  have hmcut : 4 * r.1.ΔAC * (m : Int) + 2 * r.1.ΔAC ≤ b₀ := by
    have : (m : Int) ≤ M := by exact_mod_cast hmM
    nlinarith
  -- the holder's regular result of row `m` is above the lock target
  obtain ⟨i, hin, q, x, hRead, hlx⟩ :=
    slowLock_window_reads hv hn' hHon.2 hl hslow hmlo hml
  obtain ⟨hil, hHi, hq, hk, hqs, hconf⟩ := regularRead_iff.mp hRead
  obtain ⟨t, s', hev, hjoin, hslot, hphase, hqe⟩ := regularTally_native
    (by simpa only [tallyDelta_eq] using (mem_talliesAt_iff hv (y := y) (j := i) (q := q)))
    (fun {_} he' {_} hc' => eventLog_ac_step r hv he' hc') hq hk
  have hs' : s' = m := by rw [← hqs, hqe]
  subst hs'
  have hti : evtTime r i = t := evtTime_of_getElem hev
  have hg : t = 4 * r.1.ΔAC * m + 6 * r.1.ΔAC := by
    rw [hslot] at hphase
    rw [hphase]
    change 4 * r.1.ΔAC * ((m + 1 : Nat) : Int) + 2 * r.1.ΔAC = _
    push_cast; ring
  -- the gate entry of row `m`
  have hiz : evtTime r i ≤ z := (cutTime_le hv hin hn').trans hnz
  have hhon (u : Time) (hu : u ≤ evtTime r i) : r.2.point.HonestAt y u := fun hf =>
    hHon.2 (r.2.faultyAt_mono (hu.trans (cutTime_le hv hin hn')) hf)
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
  have hslot' : (Family.params L').slot t = m + 1 := hslot
  have hphase' : t = (Family.params L').ts ↑(m + 1) + 2 * (Family.params L').Δ := by
    rw [hg]; change _ = 4 * r.1.ΔAC * ((m + 1 : Nat) : Int) + 2 * r.1.ΔAC; push_cast; ring
  obtain ⟨hlk, -, -⟩ := AC.tick_keeps_regular L'.key hjoin' hslot' hphase' (Φ := eraseFrame f)
  obtain ⟨qr, hqr, hqrs⟩ :=
    AC.tick_reads_regular_head L'.key hjoin' hslot' hphase' (Φ := eraseFrame f)
  -- joined at the read: no restart since `ts m`, so awake since then
  have hm0 : (0 : Time) ≤ 4 * r.1.ΔAC * (m : Int) := by positivity
  have since := awake_since_of_restarts hv hev hm0 fun k hk u hu => by
    have h1 := le_restartTime_atCut hv y i k hk u hu
    have h2 : (Reads.atCut r y i).node.ac.restartTime ≤
        ((4 * r.1.ΔAC * (m : Int) : Time) : WithBot Time) := by
      have hj : (L'.node.ac.restartTime) ≤ _ := hjoin'
      rw [hslot'] at hj
      exact hj.trans_eq (by
        congr 1; change 4 * r.1.ΔAC * (((m + 1 : Nat) : Int) - 1) = _; push_cast; ring)
    exact WithBot.coe_le_coe.mp (h1.trans h2)
  -- the gate's floor is comparable with `a`
  have hFin := finalized_pending_runExtends hv hnc hin.le hHon
  have hcmpi : CompatibleNodes r a ⟨(Reads.atCut r y i).node.fg.F.root, .pending⟩ := by
    rcases hcmp with h | h
    · exact run_extends_total clean h hFin
    · exact Or.inr (runExtends_trans hFin h)
  have hev' : r.2.events[i]? = some (.tick y (4 * r.1.ΔAC * m + 6 * r.1.ΔAC)) := hg ▸ hev
  have hprev : max 0 (evtTime r i - η) ≤ sp.ts (m - 1 : Nat) := by
    have hcast : ((m - 1 : Nat) : Time) = (m : Time) - 1 := by
      exact_mod_cast (show ((m - 1 : Nat) : Int) = (m : Int) - 1 by omega)
    apply max_le (by change 0 ≤ 4 * r.1.ΔAC * ↑(m - 1); positivity)
    change evtTime r i - (12 * (ep.k : Time) + 7) * r.1.ΔAC ≤ 4 * r.1.ΔAC * ↑(m - 1)
    rw [hcast, hti, hg]
    have hk : (2 : Time) ≤ ep.k := by exact_mod_cast ep.two_le_k
    nlinarith [mul_nonneg (sub_nonneg.mpr hk) hΔ.le]
  -- the holder's result at the gate is above `a`
  have hax : RunExtends r a x := by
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
  exact run_extends_total clean hax hlx

end Consensus.EpbsGoldilocks.Correct

end
