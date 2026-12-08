module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.HealedSources
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlotRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CommitteeHalf
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PoolSeats
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.EmitOnce
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.SelectionTally
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.TallyIndex
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # Confirmations of one slot are comparable after the reset

`SameSlotConfirmationsComparable` (HealedSources) under `DrainedAt`, for confirmation events
after `g + 6Δ`. Each confirmation event is a recorded tally of its slot `m` at the event: a
regular tally read at `ts(m+1) + 2Δ`, or an optimistic tally read in `[ts(m), ts(m) + 2Δ)`. Two of
them meet in a counted ballot above both outputs, as for the same-slot lock writers
(SameSlotRun.lean): two regular majorities through the relay (`regularReads_comparable_of_relayed`),
a relayed optimistic quorum and a regular majority (`quorum_meets_majority`), two optimistic
quorums in a seat honest at the horizon (`quorums_share_ballot`, X4's `same_slot_impossible`).
Every comparison is of nodes, at the refined level; none goes through a payload status split.
Stock compares lock writers the same way (Goldilocks/Lemmas/Growing/AC/Transfer.lean). -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **The timing of a recorded read**: a regular read of slot `s` is at `ts(s+1) + 2Δ`, with its
ballots pooled after the event; an optimistic one is in `[ts(s), ts(s) + 2Δ)`. -/
theorem tallyRead_timing (hv : (epbsSystem ep V).Valid r) {v : V} {i : Nat}
    (hi : i < r.2.events.length) {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v i) :
    (q.kind = .regular →
      evtTime r i = 4 * r.1.ΔAC * q.slot + 6 * r.1.ΔAC ∧ ReadPooled r v i q) ∧
    (q.kind = .optimistic →
      4 * r.1.ΔAC * q.slot ≤ evtTime r i ∧ evtTime r i < 4 * r.1.ΔAC * q.slot + 2 * r.1.ΔAC) := by
  have hqt : q.time = evtTime r i := (tally_frame_retained r.2 hv v i hi q hq).1
  refine ⟨fun hk => ?_, fun hk => ?_⟩
  · obtain ⟨-, -, -, -, A, hReg, -, hPool, -, -⟩ := Family.regular_event hv v hq hk
    obtain ⟨htime, -, -, hSupport, hHeld, -⟩ := AC.regTally_iff.mp hReg
    refine ⟨?_, readPooled_iff.mpr fun a ha => ?_⟩
    · change q.time = 4 * r.1.ΔAC * ((q.slot + 1 : Nat) : Int) + 2 * r.1.ΔAC at htime
      push_cast at htime
      linarith
    · rcases Finset.mem_union.mp ha with ha | ha
      · obtain ⟨t, ht, hs⟩ := hHeld a ha
        exact ⟨hs, t, hPool _ ht⟩
      · obtain ⟨t, -, ht, hs⟩ := hSupport a ha
        exact ⟨hs, t, hPool _ ht⟩
  · obtain ⟨hslot, hlt, -⟩ := AC.optTally_iff.mp (Family.optimistic_event hv v hq hk)
    have ht0 : 0 ≤ evtTime r i := by
      rw [Family.evtTime_of (List.getElem?_eq_getElem hi)]
      exact (hv.in_horizon _ (List.getElem_mem hi)).1
    rw [hqt] at hslot hlt
    have hle := (ProtocolBlocks.ts_le_iff_le_slot (Family.params (Reads.atCut r v i)) ht0
      (q.slot : Int)).mpr (by exact_mod_cast hslot.le)
    exact ⟨hle, hlt⟩

/-- **A confirmation event is a recorded read of its slot**: a tally of slot `m` at the event,
confirming the output (`tallyRead_timing` gives its time). -/
theorem ConfirmedEventAt.read (hv : (epbsSystem ep V).Valid r) {v : V} {i p m : Nat}
    {x : Node} (h : ConfirmedEventAt r v i p x m) :
    i < r.2.events.length ∧ ∃ q ∈ Reads.talliesAt r v i, q.slot = m ∧
      Compat.Confirms (Family.params (Reads.atCut r v i)) q x := by
  obtain ⟨en, he, ℓ, hc, hcase⟩ := confirmedEventAt_iff.mp h
  have hi : i < r.2.events.length := by
    by_contra! h
    simp [eventLog, List.getElem?_eq_none h] at he
  rcases hcase with hreg | ⟨hm, U, hU, hsel⟩
  · obtain ⟨q, hq, hk, hqm, hx⟩ := hreg
    exact ⟨hi, q, (mem_talliesAt_iff hv).mpr ⟨p, en, he, by rw [tallyDelta_eq]; exact hq⟩, hqm,
      Compat.confirms_iff.mpr (Or.inl ⟨hk, hx⟩)⟩
  · have hw := selection_tally_at_call hv he hc hU hsel
    dsimp only at hw
    exact ⟨hi, _, (mem_talliesAt_iff hv).mpr ⟨p, en, he, by rw [tallyDelta_eq]; exact hw⟩, hm,
      Compat.confirms_iff.mpr (Or.inr ⟨rfl, _, _, hsel⟩)⟩

/-- The output of a regular read confirmation, as `RegularRead`. -/
theorem regularRead_of_confirms {v : V} {i : Nat} (hi : i < r.2.events.length)
    (hon : r.2.point.HonestAt v (evtTime r i)) {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r v i) (hk : q.kind = .regular) {m : Nat} (hqm : q.slot = m)
    {x : Node} (hc : Compat.Confirms (Family.params (Reads.atCut r v i)) q x) :
    RegularRead r v i q m x := by
  refine regularRead_iff.mpr ⟨hi, hon, hq, hk, hqm, ?_⟩
  rcases Compat.confirms_iff.mp hc with ⟨-, h⟩ | ⟨hk', -⟩
  · exact hqm ▸ h
  · rw [hk] at hk'; cases hk'

set_option backward.isDefEq.respectTransparency false in
/-- **An optimistic and a regular confirmation of one slot are comparable**: the optimistic
quorum, relayed to the regular read, meets its majority in a counted ballot above both
(SameSlotRun's `optimistic_regular_comparable`, with the optimistic supporters' pooling from the
event). -/
private theorem optimistic_regular_confirmations (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z : Time} (hO : OptimisticRelayed r g z)
    {v₁ v₂ : V} {i₁ i₂ m : Nat} {q₁ q₂ : Tally (Fintype.card V)} {x₁ x₂ : Node}
    (hi₁ : i₁ < r.2.events.length) (hon₁ : r.2.point.HonestAt v₁ (evtTime r i₁))
    (hq₁ : q₁ ∈ Reads.talliesAt r v₁ i₁) (hqm₁ : q₁.slot = m) (hk₁ : q₁.kind = .optimistic)
    (hc₁ : Compat.Confirms (Family.params (Reads.atCut r v₁ i₁)) q₁ x₁)
    (hi₂ : i₂ < r.2.events.length) (hon₂ : r.2.point.HonestAt v₂ (evtTime r i₂))
    (hq₂ : q₂ ∈ Reads.talliesAt r v₂ i₂) (hqm₂ : q₂.slot = m) (hk₂ : q₂.kind = .regular)
    (hp₂ : ReadPooled r v₂ i₂ q₂)
    (hc₂ : Compat.Confirms (Family.params (Reads.atCut r v₂ i₂)) q₂ x₂)
    (hg : g ≤ 4 * r.1.ΔAC * m) (hsz : 4 * r.1.ΔAC * m + 3 * r.1.ΔAC ≤ z) :
    NodesComparable r x₁ x₂ := by
  classical
  obtain ⟨hX, hXs⟩ := optimistic_quorum hk₁ hc₁
  have hr₂ := regularRead_of_confirms hi₂ hon₂ hq₂ hk₂ hqm₂ hc₂
  have hpart : q₂.heads.participants.card ≤ min (Fintype.card V) ep.headSeats := by
    have hsub : q₂.heads.participants ⊆ r.2.sel (.c1 q₂.slot) := by
      intro k hk
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hk
      exact hp₂.seated hv b (Finset.mem_union_left _ hb)
    have hcard := hv.selValid (.c1 q₂.slot)
    change (r.2.sel (.c1 q₂.slot)).card = min ep.headSeats (Fintype.card V) at hcard
    rw [min_comm, ← hcard]
    exact Finset.card_le_card hsub
  have hmaj : q₂.heads.participants.card < 2 * q₂.heads.score (Extends q₂.frame x₂) := by
    rcases Compat.confirms_iff.mp hc₂ with ⟨-, h⟩ | ⟨hk', -⟩
    · exact (Confirmation.deepest_spec h).1.2
    · rw [hk₂] at hk'; cases hk'
  obtain ⟨b, -, hb₁, hb₂⟩ := quorum_meets_majority q₂.heads (optimisticSupporters q₁ x₁)
    (Extends q₁.frame x₁ ·) (Extends q₂.frame x₂ ·) _ (fun b hb => (hXs b hb).2)
    (fun b hb => optimisticRelayed_iff.mp hO _ _ _ _ _ _ _ _ hi₁ hon₁ hq₁ hk₁ hqm₁ hr₂ hg hsz b
      (hXs b hb).1) hX hpart hmaj
  exact nodesComparable_of_common hv hnc (runExtends_of_tally hv hi₁ hon₁ hq₁ hb₁)
    (runExtends_of_tally hv hi₂ hon₂ hq₂ hb₂)

set_option backward.isDefEq.respectTransparency false in
/-- **Two optimistic confirmations of one slot are comparable** (X4's `same_slot_impossible`):
their three-quarter quorums meet in a seat honest at the horizon, whose single ballot is above
both outputs (SameSlotRun's `optimistic_optimistic_comparable`, with the supporters' pooling from
the event). -/
private theorem optimistic_optimistic_confirmations (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {m : Nat} (hF : CommitteeHonestHalf r m)
    (hH : 4 * r.1.ΔAC * m ≤ r.2.horizon)
    {v₁ v₂ : V} {i₁ i₂ : Nat} {q₁ q₂ : Tally (Fintype.card V)} {x₁ x₂ : Node}
    (hi₁ : i₁ < r.2.events.length) (hon₁ : r.2.point.HonestAt v₁ (evtTime r i₁))
    (hq₁ : q₁ ∈ Reads.talliesAt r v₁ i₁) (hqm₁ : q₁.slot = m) (hk₁ : q₁.kind = .optimistic)
    (hc₁ : Compat.Confirms (Family.params (Reads.atCut r v₁ i₁)) q₁ x₁)
    (hi₂ : i₂ < r.2.events.length) (hon₂ : r.2.point.HonestAt v₂ (evtTime r i₂))
    (hq₂ : q₂ ∈ Reads.talliesAt r v₂ i₂) (hqm₂ : q₂.slot = m) (hk₂ : q₂.kind = .optimistic)
    (hc₂ : Compat.Confirms (Family.params (Reads.atCut r v₂ i₂)) q₂ x₂) :
    NodesComparable r x₁ x₂ := by
  classical
  obtain ⟨hX, hXs⟩ := optimistic_quorum hk₁ hc₁
  obtain ⟨hY, hYs⟩ := optimistic_quorum hk₂ hc₂
  set C := r.2.sel (.c1 m)
  set F := C.filter fun k => ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon
  have laws := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  have pool : ∀ {v i} {q : Tally (Fintype.card V)}, i < r.2.events.length →
      q ∈ Reads.talliesAt r v i → q.kind = .optimistic → q.slot = m →
      ∀ a ∈ q.heads.support, a.slot = m ∧ a.signer ∈ C ∧
        (r.2.point.HonestAt (r.2.key a.signer) r.2.horizon → ∃ j, EmittedAt r a j) := by
    intro v i q hi hq hk hqm a ha
    obtain ⟨-, -, hpool⟩ := AC.optTally_iff.mp (Family.optimistic_event hv v hq hk)
    obtain ⟨u, hu, has⟩ := hpool a ha
    have hseat := (Compat.seated_iff.mp (Compat.seated_atCut hv v (i + 1))).2 (a, u) hu
    change a.signer ∈ r.2.sel (.c1 a.slot) at hseat
    refine ⟨has.trans hqm, by rwa [has, hqm] at hseat, fun hah => ?_⟩
    obtain ⟨j, -, he⟩ := pool_ballot_emitted hv (Nat.succ_le_of_lt hi) hu
      fun hf => hah (r.2.faultyAt_mono (laws.cutTime_le_horizon (i + 1) hi) hf)
    exact ⟨j, he⟩
  have hcard := hv.selValid (.c1 m)
  change C.card = min ep.headSeats (Fintype.card V) at hcard
  obtain ⟨b, hb₁, hb₂⟩ := quorums_share_ballot (optimisticSupporters q₁ x₁)
    (optimisticSupporters q₂ x₂) (Extends q₁.frame x₁ ·) (Extends q₂.frame x₂ ·) C F _
    (fun b hb => (hXs b hb).2) (fun b hb => (hYs b hb).2)
    (fun k hk => by
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hk
      exact (pool hi₁ hq₁ hk₁ hqm₁ b (hXs b hb).1).2.1)
    (fun k hk => by
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hk
      exact (pool hi₂ hq₂ hk₂ hqm₂ b (hYs b hb).1).2.1)
    (by rw [hcard, min_comm])
    (by
      rw [Finset.inter_eq_right.mpr (Finset.filter_subset _ _)]
      exact committeeHonestHalf_iff.mp hF m le_rfl hH)
    hX hY
    (fun a ha b hb hab haF => by
      obtain ⟨has, haC, hae⟩ := pool hi₁ hq₁ hk₁ hqm₁ a (hXs a ha).1
      obtain ⟨hbs, -, hbe⟩ := pool hi₂ hq₂ hk₂ hqm₂ b (hYs b hb).1
      have hah : r.2.point.HonestAt (r.2.key a.signer) r.2.horizon := by
        by_contra h
        exact haF (Finset.mem_filter.mpr ⟨haC, h⟩)
      obtain ⟨ja, hea⟩ := hae hah
      obtain ⟨jb, heb⟩ := hbe (hab ▸ hah)
      exact honestEmitsOnce_iff.mp (honestEmitsOnce_of_run hv) a b ja jb hea heb hab
        (has.trans hbs.symm))
  exact nodesComparable_of_common hv hnc (runExtends_of_tally hv hi₁ hon₁ hq₁ hb₁)
    (runExtends_of_tally hv hi₂ hon₂ hq₂ hb₂)

set_option backward.isDefEq.respectTransparency false in
/-- **Two honest reads of one slot `m ≥ ts⁻¹(g)` by `z` confirm comparable nodes.** Each read is a
recorded tally of slot `m` at an event by `z` of a node honest at it; a regular one is at
`ts(m+1) + 2Δ ≤ z`, after the relay deadline `ts(m) + 3Δ`, and an optimistic one at or after
`ts(m)`, before the horizon. -/
theorem sameSlotReads_comparable (hv : (epbsSystem ep V).Valid r) [Nonempty V]
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z) {m : Nat} (hg : g ≤ 4 * r.1.ΔAC * m)
    {v₁ v₂ : V} {i₁ i₂ : Nat} {q₁ q₂ : Tally (Fintype.card V)} {x₁ x₂ : Node}
    (hi₁ : i₁ < r.2.events.length) (hon₁ : r.2.point.HonestAt v₁ (evtTime r i₁))
    (hq₁ : q₁ ∈ Reads.talliesAt r v₁ i₁) (hqm₁ : q₁.slot = m)
    (hc₁ : Compat.Confirms (Family.params (Reads.atCut r v₁ i₁)) q₁ x₁)
    (hz₁ : evtTime r i₁ ≤ z)
    (hi₂ : i₂ < r.2.events.length) (hon₂ : r.2.point.HonestAt v₂ (evtTime r i₂))
    (hq₂ : q₂ ∈ Reads.talliesAt r v₂ i₂) (hqm₂ : q₂.slot = m)
    (hc₂ : Compat.Confirms (Family.params (Reads.atCut r v₂ i₂)) q₂ x₂)
    (hz₂ : evtTime r i₂ ≤ z) :
    NodesComparable r x₁ x₂ := by
  have hΔ := r.1.ΔAC_pos
  have hnet : NetService r g z := hD.2.2.2.1.1
  have hzH : z ≤ r.2.horizon := hD.2.2.2.2.2
  have hO := optimisticRelayed_of_netService hv hnet
  have kind : ∀ {L : Family.Local ep (Model.pubOf r.1)} {q : Tally (Fintype.card V)} {x : Node},
      Compat.Confirms (Family.params L) q x → q.kind = .regular ∨ q.kind = .optimistic := by
    intro L q x hc
    rcases Compat.confirms_iff.mp hc with ⟨h, -⟩ | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr h
  have T₁ := tallyRead_timing hv hi₁ hq₁
  have T₂ := tallyRead_timing hv hi₂ hq₂
  rw [hqm₁] at T₁
  rw [hqm₂] at T₂
  rcases kind hc₁ with hk₁ | hk₁ <;> rcases kind hc₂ with hk₂ | hk₂
  · obtain ⟨ht₁, -⟩ := T₁.1 hk₁
    exact regularReads_comparable_of_relayed hv hnc (regularRelayed_of_netService hv hnet)
      (regularRead_of_confirms hi₁ hon₁ hq₁ hk₁ hqm₁ hc₁)
      (regularRead_of_confirms hi₂ hon₂ hq₂ hk₂ hqm₂ hc₂) hg (by linarith)
  · obtain ⟨ht₁, hp₁⟩ := T₁.1 hk₁
    exact nodesComparable_iff.mpr (nodesComparable_iff.mp (optimistic_regular_confirmations hv
      hnc hO hi₂ hon₂ hq₂ hqm₂ hk₂ hc₂ hi₁ hon₁ hq₁ hqm₁ hk₁ hp₁ hc₁ hg (by linarith))).symm
  · obtain ⟨ht₂, hp₂⟩ := T₂.1 hk₂
    exact optimistic_regular_confirmations hv hnc hO hi₁ hon₁ hq₁ hqm₁ hk₁ hc₁ hi₂ hon₂ hq₂
      hqm₂ hk₂ hp₂ hc₂ hg (by linarith)
  · obtain ⟨hl₁, -⟩ := T₁.2 hk₁
    exact optimistic_optimistic_confirmations hv hnc
      (committeeHonestHalf_of_healthy_gst hv hD.2.2.1 hg) (by linarith) hi₁ hon₁ hq₁ hqm₁ hk₁
      hc₁ hi₂ hon₂ hq₂ hqm₂ hk₂ hc₂

/-- A confirmation event after `g + 6Δ` is of a slot `m` with `g ≤ ts(m)`. -/
theorem ConfirmedEventAt.gst_le (hv : (epbsSystem ep V).Valid r) {g b : Time}
    (hb : g + 6 * r.1.ΔAC ≤ b) {v : V} {i p m : Nat} {x : Node}
    (h : ConfirmedEventAt r v i p x m) (hbi : b < evtTime r i) : g ≤ 4 * r.1.ΔAC * m := by
  obtain ⟨hi, q, hq, hqm, hc⟩ := h.read hv
  have T := tallyRead_timing hv hi hq
  rw [hqm] at T
  rcases Compat.confirms_iff.mp hc with ⟨hk, -⟩ | ⟨hk, -⟩
  · linarith [(T.1 hk).1]
  · linarith [(T.2 hk).2, r.1.ΔAC_pos]

/-- **Confirmations of one slot after `g + 6Δ` are comparable under `DrainedAt`**, for any
premise `P` (it is not used): `sameSlotReads_comparable` on their recorded reads. -/
theorem sameSlotConfirmationsComparable_of_drained (hv : (epbsSystem ep V).Valid r)
    [Nonempty V] (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z b : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z) (hb : g + 6 * r.1.ΔAC ≤ b) (P : Node → Nat → Prop) :
    SameSlotConfirmationsComparable r b z P := by
  refine sameSlotConfirmationsComparable_iff.mpr
    fun v₁ i₁ p₁ x₁ v₂ i₂ p₂ x₂ m h₁ h₂ hb₁ hz₁ hon₁ _ _ hz₂ hon₂ _ => ?_
  obtain ⟨hi₁, q₁, hq₁, hqm₁, hc₁⟩ := h₁.read hv
  obtain ⟨hi₂, q₂, hq₂, hqm₂, hc₂⟩ := h₂.read hv
  exact sameSlotReads_comparable hv hnc hD (h₁.gst_le hv hb hb₁) hi₁ hon₁ hq₁ hqm₁ hc₁ hz₁
    hi₂ hon₂ hq₂ hqm₂ hc₂ hz₂

end Consensus.EpbsGoldilocks

end
