module
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Run.Growing.Goldilocks
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Compose.Run
public import ConsensusLean.ProtocolBlocks.Lemmas.Growing.Compose.UpTo
public import ConsensusLean.ProtocolBlocks.Lemmas.Growing.Compose.Retention
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Trees

public section

/-! # Retention: the prefix of a growing-fault run is a static run

A validator honest at `d` was honest at every earlier time (`Growing.LocalRun.antitone`), so on
the prefix `tr.upTo d` (`Trace.upTo`: the cuts after `d` stutter, nobody is awake after `d`) the
validators of `H d` obey every law of a run with the constant honest set `H d`
(`Growing.GoldilocksRun.upTo`). The state of a node before a cut whose earlier cuts are all at
times `≤ d` is the same in the prefix (`Trace.upTo_state`); every call, event and wake of the
prefix is one of the run at a time `≤ d`. With `SyncOnAt.upTo` and `NoCollRun.upTo`, a static
statement whose conclusion is about nodes honest at `d`, read at cuts up to `d`, applies to a
growing-fault run unchanged.

The static sleepy and healthy premises are not retained: `SleepyRun (H d)` would charge every slot
point with the faults of `d` (the terminal budget), and `HealthyRun` is infinite. -/

namespace Consensus.Goldilocks

variable {P : Params}

namespace Growing

open AC (ACParams Payload)

variable {sp : ACParams} {proposer : Nat → Fin sp.n}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp}

/-- Restriction preserves the selected law and original event/origin suppliers.
Origin cuts preceding a retained call coincide with the original trace's cuts. -/
theorem GoldilocksRunWith.upTo {law : OnBlockLaw sp.toParams (Payload sp.n)}
    {labels : RunTrace.EventLabels (goldilocksNode sp)}
    {ini : Fin sp.n → (goldilocksNode sp).State}
    {ownOrigin : Fin sp.n → Nat → (goldilocksNode sp).Blk → Prop}
    (h : Growing.GoldilocksRunWith law labels proposer dg H tr ini ownOrigin)
    {d : Time} (hd : 0 ≤ d) :
    Consensus.Goldilocks.GoldilocksRunWith law labels proposer dg (H d) (tr.upTo d) ini ownOrigin :=
  { toLocalRun := h.toLocalRun.upTo hd
    genesis_root_ok := h.genesis_root_ok
    vstart := h.vstart }

/-- A selected-law store invariant holds at every honest held-state observation. -/
theorem _root_.Consensus.Goldilocks.Healing.Growing.fg_reachable_atWith
    {law : OnBlockLaw sp.toParams (Payload sp.n)}
    {labels : RunTrace.EventLabels (goldilocksNode sp)}
    {ini : Fin sp.n → (goldilocksNode sp).State}
    {ownOrigin : Fin sp.n → Nat → (goldilocksNode sp).Blk → Prop}
    (hrun : Growing.GoldilocksRunWith law labels proposer dg H tr ini ownOrigin)
    {y : Fin sp.n} {i : Nat} {t : Time} (ht : 0 ≤ t)
    (hle : ∀ k < i, tr.time k ≤ t) (hy : y ∈ H t) :
    law.reachable (goldilocksNode sp).genesisPayload (tr.state y i).fg := by
  have h := Compose.fg_reachableWith (hrun.upTo ht).toLocalRun hy i
  rwa [Trace.upTo_state tr y hle] at h

/-- **Retention.** The prefix through `d` of a run under growing faults is a static run for the
validators honest at `d` (`0 ≤ d`: they were honest at the start), from the same starts. -/
theorem GoldilocksRun.upTo {ini : Fin sp.n → (goldilocksNode sp).State}
    (h : Growing.GoldilocksRun proposer dg H tr ini) {d : Time} (hd : 0 ≤ d) :
    Consensus.Goldilocks.GoldilocksRun proposer dg (H d) (tr.upTo d) ini := by
  have hm := h.time_mono
  have anti : ∀ {t}, t ≤ d → H d ⊆ H t := fun ht => h.antitone ht
  refine
    { init := fun y hy => h.init y (anti hd hy)
      grouped := fun y hy i c hc => ?_
      cutLaw := fun y hy i c hc => ?_
      wire := fun y hy j t e he => ?_
      proposerCredential := fun y hy j t B hB => ?_
      time_nonneg := h.time_nonneg
      time_mono := hm
      finite := fun T => (h.finite T).subset fun i ⟨hl, hT⟩ => ⟨fun hn => hl (by
        simp [Trace.upTo_label, hn]), hT⟩
      phase_order := fun y hy y' hy' j j' t e e' he he' hjj hop => ?_
      tick_public := fun y hy j t ht => ?_
      tick_unique := fun y hy j j' t ht ht' => ?_
      tick_of_awake := fun y hy t ht hp ha => ?_
      awake_in_horizon := fun y hy t ha => ?_
      awake_of_call := fun y hy i hc => ?_
      restart_of_sleep := fun y hy i u hc hu hui hs hb => ?_
      restart_at_wake := fun y hy u v hu huv hs hv => ?_
      sleep_of_restart := fun y hy i hr => ?_
      block_unforgeable := fun y hy i B hB hp => ?_
      att_unforgeable := fun y hy i a ha hv => ?_
      msg_unforgeable := fun y hy i m hc hs => ?_
      vstart := h.vstart
      genesis_root_ok := h.genesis_root_ok }
  · obtain ⟨hid, hc⟩ := (Trace.upTo_callAt _).mp hc
    obtain ⟨j, e, hg⟩ := h.grouped y i c hc (anti hid hy)
    exact ⟨j, e, RunTrace.upTo_inGroup hm hid hg⟩
  · obtain ⟨hid, hc⟩ := (Trace.upTo_callAt _).mp hc
    rw [RunTrace.upTo_state_of_le hm hid]
    exact h.cutLaw y i c hc (anti hid hy)
  · obtain ⟨htd, he⟩ := (RunTrace.upTo_groupAt hm).mp he
    exact h.wire y j t e (anti htd hy) he
  · obtain ⟨htd, hB⟩ := (RunTrace.upTo_groupAt hm).mp hB
    exact h.proposerCredential y j t B (anti htd hy) hB
  · obtain ⟨htd, he⟩ := (RunTrace.upTo_groupAt hm).mp he
    obtain ⟨-, he'⟩ := (RunTrace.upTo_groupAt hm).mp he'
    exact h.phase_order y y' j j' t e e' (anti htd hy) (anti htd hy') he he' hjj
      (hop.imp_right fun hn hp => hn (RunTrace.upTo_ownPublicationAt hm htd hp))
  · obtain ⟨htd, ht⟩ := (RunTrace.upTo_tickAt hm).mp ht
    exact h.tick_public y j t (anti htd hy) ht
  · obtain ⟨htd, ht⟩ := (RunTrace.upTo_tickAt hm).mp ht
    obtain ⟨-, ht'⟩ := (RunTrace.upTo_tickAt hm).mp ht'
    exact h.tick_unique y j j' t (anti htd hy) ht ht'
  · obtain ⟨ha, htd⟩ := ha
    obtain ⟨j, hj⟩ := h.tick_of_awake y t (anti htd hy) ht hp ha
    exact ⟨j, (RunTrace.upTo_tickAt hm).mpr ⟨htd, hj⟩⟩
  · obtain ⟨ha, htd⟩ := ha
    exact RunTrace.upTo_inHorizon htd (h.awake_in_horizon y t (anti htd hy) ha)
  · obtain ⟨hid, hc⟩ := (RunTrace.upTo_isCall _).mp hc
    exact ⟨h.awake_of_call y i (anti hid hy) hc, hid⟩
  · obtain ⟨hid, hc⟩ := (RunTrace.upTo_isCall _).mp hc
    refine (RunTrace.upTo_restartAt _).mpr ⟨hid, h.restart_of_sleep y i u (anti hid hy) hc hu hui
      (fun ha => hs ⟨ha, hui.le.trans hid⟩) fun j hj hcj => hb j hj ?_⟩
    exact (RunTrace.upTo_isCall _).mpr ⟨(hm hj.le).trans hid, hcj⟩
  · obtain ⟨hv, hvd⟩ := hv
    obtain ⟨k, hk, huk, hkv⟩ := h.restart_at_wake y u v (anti hvd hy) hu huv
      (fun ha => hs ⟨ha, huv.le.trans hvd⟩) hv
    exact ⟨k, (RunTrace.upTo_restartAt _).mpr ⟨hkv.trans hvd, hk⟩, huk, hkv⟩
  · obtain ⟨hid, hr⟩ := (RunTrace.upTo_restartAt _).mp hr
    obtain ⟨u, hu, hui, hs, hb⟩ := h.sleep_of_restart y i (anti hid hy) hr
    refine ⟨u, hu, hui, fun ha => hs ha.1, fun j hj hcj => hb j hj ?_⟩
    exact ((RunTrace.upTo_isCall _).mp hcj).2
  · obtain ⟨hid, hB⟩ := (RunTrace.upTo_blockCallAt _).mp hB
    obtain ⟨j, hji, hj⟩ := h.block_unforgeable y i B (anti hid hy) hB (anti hid hp)
    exact ⟨j, hji, (RunTrace.upTo_ownBlockAt _).mpr ⟨(hm hji).trans hid, hj⟩⟩
  · have hid : tr.time i ≤ d := by
      rcases ha with ha | ⟨B, hB, _⟩
      exacts [((RunTrace.upTo_attCallAt _).mp ha).1, ((RunTrace.upTo_blockCallAt _).mp hB).1]
    have ha' : tr.AttCallAt y i a ∨ ∃ B, tr.BlockCallAt y i B ∧ a ∈ B.fgPayload := by
      rcases ha with ha | ⟨B, hB, haB⟩
      exacts [Or.inl ((RunTrace.upTo_attCallAt _).mp ha).2,
        Or.inr ⟨B, ((RunTrace.upTo_blockCallAt _).mp hB).2, haB⟩]
    obtain ⟨j, hji, hj⟩ := h.att_unforgeable y i a (anti hid hy) ha' (anti hid hv)
    exact ⟨j, hji, (RunTrace.upTo_signAt _).mpr ⟨(hm hji.le).trans hid, hj⟩⟩
  · obtain ⟨hid, hc⟩ := (RunTrace.upTo_msgCallAt _).mp hc
    obtain ⟨j, hji, hj⟩ := h.msg_unforgeable y i m (anti hid hy) hc (anti hid hs)
    exact ⟨j, hji, (RunTrace.upTo_emitAt _).mpr ⟨(hm hji.le).trans hid, hj⟩⟩

/-- **Reachability at a held-state observation**, not necessarily the time of cut `i`: the FG state
of a reader honest at `t ≥ 0`, before a cut whose earlier cuts are at or before `t`, is reachable.
It is the static reachability on the prefix through `t`. -/
theorem _root_.Consensus.Goldilocks.Healing.Growing.fg_reachable_at
    {ini : Fin sp.n → (goldilocksNode sp).State}
    (hrun : Growing.GoldilocksRun proposer dg H tr ini) {y : Fin sp.n} {i : Nat} {t : Time}
    (ht : 0 ≤ t) (hle : ∀ k < i, tr.time k ≤ t) (hy : y ∈ H t) :
    (tr.state y i).fg.Reachable (goldilocksNode sp).genesisPayload := by
  have h := Compose.fg_reachable (hrun.upTo ht).toLocalRun hy i
  rwa [Trace.upTo_state tr y hle] at h

end Growing

end Consensus.Goldilocks

end
