module
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Persists
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SlowCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.RegularTallyNative
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.PrefixSupply
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.HeadEmitted
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.TallyIndex
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.OutageInteriorSlow
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.OutageReaderRegular
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.OutageReaderTiming
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith

public section

namespace Consensus.EpbsGoldilocks.Correct

open Goldilocks ProtocolBlocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

open Classical in
/-- The restored cast line and the three strict-cut lines are proved together at a
non-genesis origin, and then restricted to the source read below that origin. -/
theorem outage_post_window_carry_and_lines {r : (epbsSystem ep V).Run} {avail T b₀ b₁ x}
    (clean : CleanRun r) (adm : Admissible ep r avail) (hout : OutagePolicy r T b₀ b₁)
    (pre : ACServiceBefore r b₀) (post : PostStopService r b₁) (hx : ReadyRead ep r x T)
    (kernel : PrefixKernel r b₀) {σ : Nat} {P : Node}
    (origin : OriginBy r b₀ σ P) (sourceStart : 4 * r.1.ΔAC * σ ≤ T)
    (below : RunExtends r (confirmedRead r x T) P) (nonGenesis : P.root ≠ ep.genesisRoot) :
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
          (∃ B ∈ Φ.tree, B.root = l.target.root) → CompatibleNodes r a l.target)) := by
  intro hn sp j₁ a
  let w := outageWinStart sp b₀ r.2.horizon
  let z := outageWinEnd sp b₁ r.2.horizon
  let good (v : HeadVote (Fintype.card V)) (i : Nat) := j₁ < v.slot ∨ v.slot = j₁ ∧
    r.2.point.AwakeOnClosed (r.2.key v.signer) w (evtTime r i)
  have hv := clean.1
  have laws := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  obtain ⟨_, _, _, _, hp, _, _, hPv⟩ := outage_origin_supporter hv hout pre origin
  have genesis := genesis_le_of_emitted_target hv (emittedAt_of_honestHeadAt hv hp) hPv
  have self : RunExtends r P P := by
    obtain ⟨B, hB, _⟩ := genesis
    exact ⟨B, hB, .refl⟩
  obtain ⟨hT, hlag, _, _⟩ := hout.1
  have hb₀ : 0 ≤ b₀ := hT.trans ((le_add_of_nonneg_right
    (mul_nonneg (Nat.cast_nonneg _) r.1.ΔAC_pos.le)).trans hlag)
  obtain ⟨hσ, cover, expires, _⟩ := outage_restored_window hout hn
  change (∀ s : Nat, sp.ts s ≤ T → s + ep.k < coverLabel sp b₀) at hσ
  change coverLabel sp b₀ < j₁ at cover
  have gate := outage_restored_gate_le_winEnd hout hn
  change 4 * r.1.ΔAC * j₁ + 6 * r.1.ΔAC ≤ b₁ + (4 * (ep.k : Time) + 6) * r.1.ΔAC at gate
  obtain ⟨_, lag, stopOrder, budget⟩ := hout.1
  change T + ((4 * ep.k + 6 : Nat) : Time) * r.1.ΔAC ≤ b₀ at lag
  change b₁ ≤ b₀ + ((4 * ep.k - 5 : Nat) : Time) * r.1.ΔAC at budget
  have hk := ep.two_le_k
  push_cast [Nat.cast_sub (show 5 ≤ 4 * ep.k by omega)] at lag budget
  have prefixCast {v : HeadVote (Fintype.card V)} {i : Nat} (hem : EmittedAt r v i)
      (stop : evtTime r i ≤ b₀) (hs : σ < v.slot) : RunExtends r P v.target := by
    obtain ⟨q, hq, hvq, hh⟩ := emittedAt_iff.mp hem
    obtain ⟨p, hp⟩ := honestHeadAt_of_recorded hv hq hvq hh
    exact kernel.voteLine σ P origin _ i p v hp stop hs
  have arm {v : HeadVote (Fintype.card V)} {i : Nat} (hem : EmittedAt r v i)
      (hs : v.slot ≤ j₁) (stop : b₀ < evtTime r i) (hz : evtTime r i ≤ z)
      (awake : r.2.point.AwakeOnClosed (r.2.key v.signer) w (evtTime r i))
      (honest : ∀ u ≤ evtTime r i, r.2.point.HonestAt (r.2.key v.signer) u)
      (line : OutageHolderLine (r := r) hn T b₀ b₁ P i)
      (fast : OutageLiveFastCompatible r P i) : RunExtends r P v.target :=
    outage_holder_cast_of_writer clean hout hn kernel origin self sourceStart genesis line
      (fun _ hk => fast.mono hk) hem hz
      (outage_holder_writer_of_window clean adm hout hn pre kernel origin self sourceStart genesis
        nonGenesis line (fun _ hk => fast.mono hk) hem stop (hs.trans expires) hz awake honest)
  have stepLate (n : Nat)
      (prev : ∀ i < n, ∀ v, EmittedAt r v i → good v i → RunExtends r P v.target)
      (line : OutageHolderLine (r := r) hn T b₀ b₁ P n) (fast : OutageLiveFastCompatible r P n)
      (atCut : ∀ y, HonestCut r y n → ∀ l ∈ (Reads.atCut r y n).node.ac.locks,
        CompatibleNodes r P l.target)
      (stored : ∀ y i, i < n → HonestCut r y (i + 1) →
        ∀ (p : Nat) (e : LogEntry (Family.params (Reads.atCut r y i))),
          (eventLog r y i)[p]? = some e → ∀ l ∈ e.acPre.locks,
          CompatibleNodes r P l.target)
      (v : HeadVote (Fintype.card V)) (he : EmittedAt r v n) (slot : j₁ < v.slot) :
      RunExtends r P v.target := by
    sorry
  let writers (n : Nat) : Prop :=
    ∀ {y i l q u}, b₀ < evtTime r i → WrittenBy r l n y i q u → FastWriter r l y i q →
      (q.kind = .optimistic → l.fast = true) → True →
      ∀ (p : Nat) (e : LogEntry (Family.params (Reads.atCut r y i)))
        (ℓ : ACLabel (epbsAC (Family.params (Reads.atCut r y i)))),
        (eventLog r y i)[p]? = some e → e.cut = .ac ℓ → q ∈ tallyDelta e →
        q.frame = eraseFrame ℓ.frame → l ∈ e.acPost.locks →
        (∀ k ∈ e.acPre.locks, True → CompatibleNodes r P k.target) → CompatibleNodes r P l.target
  have slowStep (n : Nat)
      (cast : ∀ i < n + 1, ∀ v, EmittedAt r v i → good v i → RunExtends r P v.target)
      {y : V} {l : Lock} {q : Tally (Fintype.card V)} {u : Node}
      (written : WrittenBy r l (n + 1) y n q u) (regular : q.kind = .regular)
      (restored : b₁ ≤ 4 * r.1.ΔAC * q.slot + r.1.ΔAC) : CompatibleNodes r P l.target := by
    obtain ⟨_, hn', hy, hq, _, _, hcf, path⟩ := writtenBy_iff.mp written
    have hfirst : j₁ ≤ q.slot :=
      (outageRestoredLabel_spec (sp := sp) hT lag stopOrder budget).2 _ restored
    have hs : 1 ≤ q.slot := by omega
    have cmp := restored_regular_writer_of_casts (a := P) clean hout post hs hy hq regular
      hcf restored
    obtain ⟨_, _, _, _, _, hReg, _⟩ := Family.regular_event hv y hq regular
    have hstamp := (tally_frame_retained r.2 hv y n hn' q hq).1
    change q.time = evtTime r n at hstamp
    have hphase := (AC.regTally_iff.mp hReg).1
    have hd : evtTime r n = 4 * r.1.ΔAC * q.slot + 6 * r.1.ΔAC := by
      rw [← hstamp, hphase]
      change 4 * r.1.ΔAC * ((q.slot + 1 : Nat) : Int) + 2 * r.1.ΔAC = _
      push_cast; ring
    have hPx : CompatibleNodes r P u := cmp (by
      intro b i hem hslot htime hR
      obtain ⟨Q, hQ, hQb, _⟩ := emittedAt_iff.mp hem
      have hend := (head_cast_sends hv hQ hQb).2.2.2
      rw [hslot] at hend
      have hi : i < n :=
        lt_of_evtTime_lt hv (emittedAt_lt_length hv hem) (by linarith [r.1.ΔAC_pos])
      rcases hfirst.lt_or_eq with late | first
      · exact cast i (hi.trans (Nat.lt_succ_self n)) b hem (Or.inl (hslot ▸ late))
      · rw [← first] at hd
        have haw := outage_holder_awake_at_endpoint (b₀ := b₀) hn
          (d := evtTime r n) (y := r.2.key b.signer)
        have hlook : max 0 (evtTime r n - (12 * (ep.k : Time) + 7) * r.1.ΔAC) ≤ w := by
          rw [show w = outageWinStart sp b₀ r.2.horizon from rfl, outageWinStart_eq]
          apply le_min
          · apply max_le_max le_rfl
            change evtTime r n - (12 * (ep.k : Time) + 7) * r.1.ΔAC ≤
              b₀ - (4 * (ep.k : Time) + 6) * r.1.ΔAC
            have hk' : (2 : Time) ≤ ep.k := by exact_mod_cast hk
            have hΔ := r.1.ΔAC_pos
            nlinarith only [hd, gate, budget, mul_nonneg (sub_nonneg.mpr hk') hΔ.le, hΔ]
          · have hor := laws.cutTime_le_horizon (n + 1) (Nat.succ_le_of_lt hn')
            change evtTime r n ≤ r.2.horizon at hor
            exact max_le hv.horizon_nonneg ((sub_le_self _ (mul_nonneg (by positivity)
              r.1.ΔAC_pos.le)).trans hor)
        exact cast i (hi.trans (Nat.lt_succ_self n)) b hem (Or.inr ⟨hslot.trans first.symm,
          fun t hwt hti => (haw hlook hR).1 t hwt (hti.trans htime)⟩))
    exact hPx.elim (fun h => run_extends_total clean h path) (fun h => Or.inr (path.trans h))
  have all (n : Nat) :
      (∀ i < n, ∀ v, EmittedAt r v i → good v i → RunExtends r P v.target) ∧
      OutageHolderLine (r := r) hn T b₀ b₁ P n ∧ writers n := by
    induction n with
    | zero =>
      refine ⟨fun i hi => (Nat.not_lt_zero i hi).elim,
        outageHolderLine_iff.mpr (fun i hi => (Nat.not_lt_zero i hi).elim), ?_⟩
      intro y i l q u _ hw
      exact (Nat.not_lt_zero i (writtenBy_iff.mp hw).1).elim
    | succ n ih =>
      obtain ⟨prev, holder, prevWriters⟩ := ih
      obtain ⟨atCut, stored⟩ := outage_stored_of_writers clean kernel origin self genesis hb₀
        (fun _ => True) prevWriters
      have fast := outage_live_fast_of_entry_locks (a := P) (cut := n) clean
        (fun y i hi hy p e he l hl _ => stored y i hi hy p e he l hl trivial)
      have cast (v : HeadVote (Fintype.card V)) (hem : EmittedAt r v n) (hg : good v n) :
          RunExtends r P v.target := by
        rcases hg with h | ⟨hslot, awake⟩
        · exact stepLate n prev holder fast (fun y hy l hl => atCut y n le_rfl hy l hl trivial)
            (fun y i hi hy p e he l hl => stored y i hi hy p e he l hl trivial) v hem h
        have hσv : σ < v.slot := by
          have h := hσ σ sourceStart
          omega
        rcases le_or_gt (evtTime r n) b₀ with stop | stop
        · exact prefixCast hem stop hσv
        obtain ⟨q, hq, hvq, hh⟩ := emittedAt_iff.mp hem
        obtain ⟨_, ht, _, hend⟩ := head_cast_sends hv hq hvq
        have hΔ := r.1.ΔAC_pos
        have hz : evtTime r n ≤ z := by
          rw [show z = outageWinEnd sp b₁ r.2.horizon from rfl, outageWinEnd_eq]
          refine le_min ?_ (laws.cutTime_le_horizon (n + 1)
            (Nat.succ_le_of_lt (emittedAt_lt_length hv hem)))
          rw [hslot] at hend
          change evtTime r n ≤ b₁ + (4 * (ep.k : Time) + 6) * r.1.ΔAC
          linarith
        exact arm hem hslot.le stop hz awake
          (fun u hu hf => (ht ▸ hh) (r.2.point.faultyAt_mono hu hf)) holder fast
      have casts : ∀ i < n + 1, ∀ v, EmittedAt r v i → good v i → RunExtends r P v.target := by
        intro i hi v hem hg
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
        · exact prev i h v hem hg
        · exact cast v hem hg
      have holders : OutageHolderLine (r := r) hn T b₀ b₁ P (n + 1) := by
        apply outageHolderLine_iff.mpr
        intro i hi v hem hR later hw hz
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
        · exact holder.cast_extends h hem hR later hw hz
        by_cases hvslot : j₁ < v.slot
        · exact cast v hem (Or.inl hvslot)
        rcases le_or_gt (evtTime r i) b₀ with stop | stop
        · have hs : σ < v.slot := by
            by_contra! h
            exact later.not_ge (((ts_le_iff sp).2 (by exact_mod_cast h)).trans sourceStart)
          exact prefixCast hem stop hs
        obtain ⟨awake, honest⟩ := outage_holder_window hout hn hv.horizon_nonneg hR
        exact arm hem (Nat.le_of_not_gt hvslot) stop hz
          (fun u hu hi => awake u hu (hi.trans hz)) (fun u hu => honest u (hu.trans hz)) holder fast
      refine ⟨casts, holders, ?_⟩
      intro y i l q u stop written wf opt _ p e ℓ he hc hq hfr hl ihCall
      by_cases hf : l.fast = true
      swap
      · obtain ⟨hi, hil, hy, qmem, qslot, hp, hconf, hpath⟩ := writtenBy_iff.mp written
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi' | rfl
        · exact prevWriters stop (writtenBy_iff.mpr ⟨hi', hil, hy, qmem, qslot, hp, hconf, hpath⟩)
            wf opt trivial p e ℓ he hc hq hfr hl ihCall
        have reg : q.kind = .regular := ((Compat.confirms_iff.mp hconf).resolve_right
          (fun h => hf (opt h.1))).1
        rcases le_or_gt b₁ (4 * r.1.ΔAC * q.slot + r.1.ΔAC) with restored | interior
        · exact slowStep i casts written reg restored
        obtain ⟨selfKey, replay⟩ := eventLog_ac_step r hv (List.mem_of_getElem? he) hc
        have hnr : ℓ.call ≠ .restart := by
          intro h
          rw [h] at replay
          have eq := (congrArg (fun z => z.1.tallies) replay).symm
          change e.acPost.tallies = e.acPre.tallies at eq
          rw [tallyDelta_eq, eq, Nat.sub_self, List.take_zero] at hq
          cases hq
        obtain ⟨qs, hqs, hreg⟩ := AC.regular_step e.acPre ℓ.frame (evtTime r i) selfKey ℓ.call hnr
        rw [replay] at hqs
        have hq' := hq
        rw [tallyDelta_eq, hqs, List.length_append, Nat.add_sub_cancel, List.take_left] at hq'
        obtain ⟨htick, htime, hReg⟩ := hreg q hq' reg
        obtain ⟨rfl, _⟩ := eventLog_tick_index he hc htick
        obtain ⟨phase, joined, _⟩ := AC.regTally_iff.mp hReg
        rw [htime] at phase joined
        let cp := Family.params (Reads.atCut r y i)
        have hs : cp.slot (evtTime r i) = q.slot + 1 := by
          apply ProtocolBlocks.slot_of_mem
          · rw [phase]
            have hd : 0 < cp.Δ := r.1.ΔAC_pos
            linarith
          · rw [phase]
            change 4 * r.1.ΔAC * ↑(q.slot + 1) + 2 * r.1.ΔAC <
              4 * r.1.ΔAC * ↑(q.slot + 1 + 1)
            push_cast
            linarith [r.1.ΔAC_pos]
        have hl' : l ∈ (AC.regular cp (eraseState e.acPre) (eraseFrame ℓ.frame)
            (evtTime r i) q.slot).locks := by
          have heq := (AC.tick_keeps_regular (A := eraseState e.acPre) (Φ := eraseFrame ℓ.frame)
            selfKey joined hs phase).1
          rw [htick] at replay
          have hlk := congrArg (fun z => z.1.locks) replay
          change (AC.tick cp (eraseState e.acPre) (eraseFrame ℓ.frame)
            (evtTime r i) selfKey).1.locks = e.acPost.locks at hlk
          exact (heq.symm.trans hlk).symm ▸ hl
        rcases AC.slow_regular_saved hl' (Bool.eq_false_iff.mpr hf) with h | h | h
        · exact ihCall l h trivial
        · obtain ⟨k, hk, _, _, _, _, _, _, path⟩ := AC.mem_live h
          rcases ihCall k hk trivial with cmp | cmp
          · exact run_extends_total clean cmp (runExtends_of_tally hv hil hy qmem (hfr ▸ path))
          · exact Or.inr ((runExtends_of_tally hv hil hy qmem (hfr ▸ path)).trans cmp)
        have floor := outage_finalized_compatible clean hout he hc ⟨hil, hy⟩ genesis fast
        obtain ⟨_, _, _, hNative⟩ := tick_entry_native (List.mem_of_getElem? he) hc htick
        rw [hNative] at floor
        refine outage_interior_slow_writer_compatible clean adm hout hn pre kernel origin self
          sourceStart written reg stop interior floor he hc hq hfr ?_
        intro m hlo hhi
        obtain ⟨v, hsave, hvPath⟩ := h.2.2.2 m hlo (by exact_mod_cast hhi)
        exact ⟨v, hsave, hfr ▸ hvPath⟩
      obtain ⟨hi, hil, _, _, _, _, _, _⟩ := writtenBy_iff.mp written
      rcases le_or_gt (evtTime r i) z with inWindow | late
      · refine outage_window_fast_writer_compatible clean hout stop written wf hf inWindow ?_
        intro later hw k hki b hbs hR hem
        exact holders.cast_extends (hki.trans_lt hi) hem hR (hbs ▸ later) (hbs ▸ hw)
          ((evtTime_mono hv hki hil).trans inWindow)
      · exact outage_late_fast_writer_compatible clean hout hn written wf hf stop gate late
          (fun k hk b hem hslot => casts k (hk.trans_lt hi) b hem (Or.inl hslot))
  refine ⟨fun v i hem hg => below.trans ((all (i + 1)).1 i (Nat.lt_succ_self i) v hem hg), ?_⟩
  intro n _
  obtain ⟨_, holder, writerLine⟩ := all n
  obtain ⟨atCut, stored⟩ := outage_stored_of_writers clean kernel origin self genesis hb₀
    (fun _ => True) writerLine
  have weaken {u : Node} (h : CompatibleNodes r P u) : CompatibleNodes r a u :=
    h.elim (fun h => Or.inl (below.trans h)) (fun h => run_extends_total clean below h)
  refine ⟨outageHolderLine_iff.mpr (fun i hi v he hR later hw hz =>
    below.trans (holder.cast_extends hi he hR later hw hz)), ?_, ?_⟩
  · exact outage_live_fast_of_entry_locks clean
      (fun y i hi hy p e he l hl _ => weaken (stored y i hi hy p e he l hl trivial))
  · intro y hy L Φ l hl _ _
    exact weaken (atCut y n le_rfl hy l hl trivial)

end Consensus.EpbsGoldilocks.Correct

end
