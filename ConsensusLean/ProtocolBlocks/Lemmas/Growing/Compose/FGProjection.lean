module
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.Store.Growing
public import ConsensusLean.ProtocolBlocks.Lemmas.Growing.Compose.Trees
public import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.FGProjection

public section

/-! # FG projection at each honesty horizon -/

namespace Consensus.Goldilocks.Compose.Growing

/-- Restriction keeps actual-cut duty evidence for the same retained validators. -/
theorem _root_.Consensus.Goldilocks.Compose.FGDuties.upTo
    {P : Params} {A : NodeAC P} {law : OnBlockLaw P A.Payload}
    {labels : RunTrace.EventLabels A} {H : Set (Fin P.n)} {tr : RunTrace A}
    (h : FGDuties law labels H tr) (hm : Monotone tr.time) (d : Time) :
    FGDuties law labels H (tr.upTo d) := by
  refine
    { attest_tick := fun y hy i src signed hc => ?_
      own_first := fun y hy i B hc hp ht k hk ℓ hck => ?_
      attest_order := fun y hy j src signed hc i ℓ hij hci ht => ?_
      own_payload := fun y hy i B hc hp ht a ha => ?_ }
  · obtain ⟨hid, hc⟩ := (Trace.upTo_callAt _).mp hc
    obtain ⟨j, hj⟩ := h.attest_tick y hy i src signed hc
    exact ⟨j, RunTrace.upTo_tickAtWith.mpr ⟨hid, hj⟩⟩
  · exact h.own_first y hy i B ((Trace.upTo_callAt _).mp hc).2 hp ht k hk ℓ
      ((Trace.upTo_callAt _).mp hck).2
  · exact h.attest_order y hy j src signed ((Trace.upTo_callAt _).mp hc).2 i ℓ hij
      ((Trace.upTo_callAt _).mp hci).2 ht
  · obtain ⟨hid, hc⟩ := (Trace.upTo_callAt _).mp hc
    rw [RunTrace.upTo_state_of_le hm hid]
    exact h.own_payload y hy i B hc hp ht a ha

/-- Actual proposal witnesses keep their original proposal and admission indices in a prefix. -/
theorem _root_.Consensus.Goldilocks.Compose.OwnProposalAt.upTo
    {P : Params} {A : NodeAC P} {dg : Digest (List (FG.Att P.n)) A.Payload}
    {tr : RunTrace A} {y : Fin P.n} {q k : Nat} {B : A.Blk}
    (h : OwnProposalAt dg tr y q k B) (hm : Monotone tr.time) {d : Time}
    (hd : tr.time k ≤ d) : OwnProposalAt dg (tr.upTo d) y q k B := by
  obtain ⟨ℓ, hc, hcall, hframe, hqk, hb, ht, hfg, data, pay, hp, hB⟩ :=
    (ownProposalAt_iff dg tr y q k B).mp h
  have hqd : tr.time q ≤ d := (hm hqk.le).trans hd
  apply (ownProposalAt_iff dg (tr.upTo d) y q k B).mpr
  refine ⟨ℓ, (Trace.upTo_callAt _).mpr ⟨hqd, hc⟩, hcall, ?_, hqk,
    (Trace.upTo_callAt _).mpr ⟨hd, hb⟩, ht, ?_, data, pay, ?_, ?_⟩
  all_goals simpa only [RunTrace.upTo_state_of_le hm hqd,
    RunTrace.upTo_state_of_le hm hd] using ‹_›

/-- Admission provenance restricts without moving the accepted cut. -/
theorem _root_.Consensus.Goldilocks.Compose.OwnProposalAdmission.upTo
    {P : Params} {A : NodeAC P} {dg : Digest (List (FG.Att P.n)) A.Payload}
    {H : Set (Fin P.n)} {tr : RunTrace A} (h : OwnProposalAdmission dg H tr)
    (hm : Monotone tr.time) (d : Time) : OwnProposalAdmission dg H (tr.upTo d) := by
  rw [ownProposalAdmission_iff] at h ⊢
  intro y hy k B hc hp ht
  obtain ⟨hd, hc⟩ := (Trace.upTo_callAt _).mp hc
  obtain ⟨q, hq⟩ := h y hy k B hc hp ht
  exact ⟨q, hq.upTo hm hd⟩

/-- A prefix retains signing provenance at the actual preceding AC cut. -/
theorem _root_.Consensus.Goldilocks.Compose.AttestSources.upTo
    {P : Params} {A : NodeAC P} {H : Set (Fin P.n)} {tr : RunTrace A}
    (h : AttestSources H tr) (hm : Monotone tr.time) (d : Time) :
    AttestSources H (tr.upTo d) := by
  rw [attestSources_iff] at h ⊢
  intro y hy j C a hc
  obtain ⟨hd, hc⟩ := (Trace.upTo_callAt _).mp hc
  obtain ⟨q, hj, ℓ, hq, hcall, ht, hsrc, hfg⟩ := h y hy j C a hc
  have hqd : tr.time q ≤ d := ht.le.trans hd
  refine ⟨q, hj, ℓ, (Trace.upTo_callAt _).mpr ⟨hqd, hq⟩, hcall, ht, ?_, ?_⟩
  · simpa only [RunTrace.upTo_state_of_le hm hqd, Trace.upTo_time] using hsrc
  · simpa only [RunTrace.upTo_state_of_le hm hqd,
      RunTrace.upTo_state_of_le hm hd] using hfg

/-- Growing-fault projection from retained duty suppliers and the native coherent universe. -/
theorem fg_projectionWith {P : Params} {A : NodeAC P}
    {law : OnBlockLaw P A.Payload} {labels : RunTrace.EventLabels A}
    {dg : Digest (List (FG.Att P.n)) A.Payload} {H : Time → Set (Fin P.n)}
    {sg : A.Msg → Fin P.n} {tr : RunTrace A} {proposer : Nat → Fin P.n}
    {ini : Fin P.n → A.State} {ownOrigin : Fin P.n → Nat → A.Blk → Prop}
    (h : Consensus.Goldilocks.Growing.LocalRunWith law labels proposer dg H sg tr ini ownOrigin)
    (duties : ∀ d, 0 ≤ d → FGDuties law labels (H d) (tr.upTo d))
    (coherent : Coherent (tr.HonestBlocksAt H)) :
    Consensus.Goldilocks.Growing.FGLocalRunWith law A.genesisPayload H
      (tr.HonestBlocksAt H) tr.projFG := by
  have retained (d : Time) (hd : 0 ≤ d) := Compose.fg_projectionWith
    (h.upTo hd) (duties d hd)
    (coherent.mono (RunTrace.honestBlocks_upTo_subset h.time_mono hd))
  have call {y i ℓ} (hc : tr.projFG.CallAt y i ℓ) :
      (tr.upTo (tr.time i)).projFG.CallAt y i ℓ := by
    rw [RunTrace.upTo_projFG]
    exact (Trace.upTo_callAt _).mpr ⟨le_rfl, hc⟩
  refine
    { antitone := h.antitone
      coherent := coherent
      init := fun y hy => ?_
      exec := fun i ℓ hl hy => ?_
      tree_subset := fun y i t ht hb hy X hX => ?_
      time_nonneg := h.time_nonneg
      time_mono := h.time_mono
      attest_public := fun y i src signed hy hc =>
        (retained _ (h.time_nonneg i)).attest_public y hy i src signed (call hc)
      own_first := fun y i B hy hc hp ht k hk ℓ hck => ?_
      attest_order := fun y j src signed hy hc i ℓ hij hci ht => ?_
      own_payload := fun y i B hy hc hp ht a ha => ?_
      unforgeable := fun y i a hy hc hv => ?_ }
  · change ((tr.init y).fg, (tr.init y).record) = _
    rw [h.init y hy]
    rfl
  · have he := (retained _ (h.time_nonneg i)).exec i ℓ (call ⟨rfl, hl⟩).2 hy
    rw [RunTrace.upTo_projFG, Trace.upTo_node, Trace.upTo_post] at he
    rw [Trace.upTo_state tr.projFG (tr.projFG.node i) (i := i)
      (fun k hk => h.time_mono hk.le)] at he
    exact he
  · have hp := Compose.projFG_stateWith (h.upTo ht) hy i
    rw [RunTrace.upTo_projFG, Trace.upTo_state tr.projFG y hb,
      Trace.upTo_state tr y hb] at hp
    exact ⟨y, i, t, ht, hb, hy, by simpa only [FGTrace.store, hp] using hX⟩
  · apply (retained _ (h.time_nonneg i)).own_first y hy i B (call hc) hp ht k hk ℓ
    rw [RunTrace.upTo_projFG]
    exact (Trace.upTo_callAt _).mpr ⟨h.time_mono hk.le, hck⟩
  · apply (retained _ (h.time_nonneg j)).attest_order y hy j src signed (call hc) i ℓ hij
      (by rw [RunTrace.upTo_projFG]; exact (Trace.upTo_callAt _).mpr ⟨h.time_mono hij.le, hci⟩) ht
  · have hp' := (retained _ (h.time_nonneg i)).own_payload y hy i B (call hc) hp ht a ha
    simpa only [FGTrace.store, RunTrace.upTo_projFG,
      Trace.upTo_state tr.projFG y (fun k hk => h.time_mono hk.le)] using hp'
  · have hc' : (tr.upTo (tr.time i)).projFG.ProcessAt y i a := by
      obtain ⟨ℓ, hc, ha⟩ := hc
      exact ⟨ℓ, call hc, ha⟩
    obtain ⟨j, hji, src, hj⟩ := (retained _ (h.time_nonneg i)).unforgeable y hy i a hc' hv
    rw [RunTrace.upTo_projFG] at hj
    exact ⟨j, hji, src, ((Trace.upTo_callAt _).mp hj).2⟩

/-- The FG projection obeys each law at the caller's own honesty horizon. -/
theorem fg_projection_from_viability (P : Params) (A : NodeAC P)
    (dg : Digest (List (FG.Att P.n)) A.Payload) (H : Time → Set (Fin P.n))
    (sg : A.Msg → Fin P.n) (tr : RunTrace A) (proposer : Nat → Fin P.n)
    {ini : Fin P.n → A.State} {V : HeadViability P.n (List (FG.Att P.n)) A.Payload A.State A.Msg}
    (hq : ∀ y, ({ A with initial := ini y } : NodeAC P).Requirements V)
    (hg : (P.genesisBlock A.genesisPayload).RootOk dg)
    (h : Consensus.Goldilocks.Growing.LocalRun proposer dg H sg tr ini)
    (hnc : NoCollRun dg tr) :
    Consensus.Goldilocks.Growing.FGLocalRun A.genesisPayload H (tr.HonestBlocksAt H)
      tr.projFG := by
  have retained (i : Nat) := Compose.fg_projection_from_viability
    (fun y _ => hq y) hg (h.upTo (h.time_nonneg i)) (hnc.upTo _)
  have call {y i ℓ} (hc : tr.projFG.CallAt y i ℓ) :
      (tr.upTo (tr.time i)).projFG.CallAt y i ℓ := by
    rw [RunTrace.upTo_projFG]
    exact (Trace.upTo_callAt _).mpr ⟨le_rfl, hc⟩
  refine
    { antitone := h.antitone
      coherent := honest_blocks_coherent_local h hnc
      init := fun y hy => ?_
      exec := fun i ℓ hl hy => ?_
      tree_subset := fun y i t ht hb hy X hX => ?_
      time_nonneg := h.time_nonneg
      time_mono := h.time_mono
      attest_public := fun y i src signed hy hc =>
        (retained i).attest_public y hy i src signed (call hc)
      own_first := fun y i B hy hc hp ht k hk ℓ hck => ?_
      attest_order := fun y j src signed hy hc i ℓ hij hci ht => ?_
      own_payload := fun y i B hy hc hp ht a ha => ?_
      unforgeable := fun y i a hy hc hv => ?_ }
  · change ((tr.init y).fg, (tr.init y).record) = _
    rw [h.init y hy]
    rfl
  · have he := (retained i).exec i ℓ (call ⟨rfl, hl⟩).2 hy
    rw [RunTrace.upTo_projFG, Trace.upTo_node, Trace.upTo_post] at he
    rw [Trace.upTo_state tr.projFG (tr.projFG.node i) (i := i)
      (fun k hk => h.time_mono hk.le)] at he
    exact he
  · have hs := Trace.upTo_state tr.projFG y hb
    have hs' := Trace.upTo_state tr y hb
    have hp := Compose.projFG_state (h.upTo ht) hy i
    rw [RunTrace.upTo_projFG, hs, hs'] at hp
    exact ⟨y, i, t, ht, hb, hy, by simpa only [FGTrace.store, hp] using hX⟩
  · apply (retained i).own_first y hy i B (call hc) hp ht k hk ℓ
    rw [RunTrace.upTo_projFG]
    exact (Trace.upTo_callAt _).mpr ⟨h.time_mono hk.le, hck⟩
  · apply (retained j).attest_order y hy j src signed (call hc) i ℓ hij
      (by rw [RunTrace.upTo_projFG]; exact (Trace.upTo_callAt _).mpr ⟨h.time_mono hij.le, hci⟩) ht
  · have hp' := (retained i).own_payload y hy i B (call hc) hp ht a ha
    simpa only [FGTrace.store, RunTrace.upTo_projFG,
      Trace.upTo_state tr.projFG y (fun k hk => h.time_mono hk.le)] using hp'
  · have hc' : (tr.upTo (tr.time i)).projFG.ProcessAt y i a := by
      obtain ⟨ℓ, hc, ha⟩ := hc
      exact ⟨ℓ, call hc, ha⟩
    obtain ⟨j, hji, src, hj⟩ := (retained i).unforgeable y hy i a hc' hv
    rw [RunTrace.upTo_projFG] at hj
    exact ⟨j, hji, src, ((Trace.upTo_callAt _).mp hj).2⟩

end Consensus.Goldilocks.Compose.Growing

end
