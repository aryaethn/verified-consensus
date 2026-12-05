module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.ReadPoint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Retained
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Walk
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.WalkViews
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.BuilderRelease
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PoolSeats
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordCovers
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.OutageCallDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LedgerPrefix
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.Arming
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.Timing
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ProposerTally
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.EmitOnce
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.HeadEntries
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.Outage.Window

public section

namespace Consensus.EpbsGoldilocks.Correct

open Goldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

open Classical in
/-- A declaration backed by the actual pool counts only holders or opponents in the
outage band. For a non-opponent, every held name is its honest cast: the alternative
pair backing would contradict uniqueness of honest emissions. -/
private theorem outage_declaration_signers {r : (epbsSystem ep V).Run} {T b₀ b₁ : Time}
    (hv : (epbsSystem ep V).Valid r) (hout : OutagePolicy r T b₀ b₁)
    (hn : 0 < (Model.pubOf r.1).n) {y : V} {i s : Nat}
    (hi : i ≤ r.2.events.length) {D : Declaration (Fintype.card V) Node}
    (backed : ∀ a ∈ D.held, a.slot = s ∧ (Reads.atCut r y i).node.ac.heads.counts a) :
    let sp := clock ep (Model.pubOf r.1) hn
    let w := ProtocolBlocks.outageWinStart sp b₀ r.2.horizon
    let z := ProtocolBlocks.outageWinEnd sp b₁ r.2.horizon
    let η := (12 * (ep.k : Time) + 7) * r.1.ΔAC
    let c := max ((epbsSystem ep V).cDur (epbsContract ep) r) (η - 1)
    let R := (r.2.point.retain z).readyAt c z
    let O := ((r.2.point.retain z).awakeIn (max 0 (z - η)) z \ R) ∪ r.2.point.faultyAt z
    let K := r.2.sel (.c1 s)
    let H := K.filter fun k => r.2.key k ∈ R
    let B := K.filter fun k => r.2.key k ∈ O
    w ≤ sp.ts s → r.2.cutTime i ≤ z →
    D.participants ⊆ H ∪ B ∧ ∀ a ∈ D.held, a.signer ∉ B → ∃ j < i, EmittedAt r a j := by
  intro sp w z η c R O K H B hws hiz
  let pool := (Reads.atCut r y i).node.ac.heads
  have emit {a : HeadVote (Fintype.card V)} {u : Time} (ha : (a, u) ∈ pool)
      (honest : r.2.point.HonestAt (r.2.key a.signer) (r.2.cutTime i)) :
      ∃ j < i, EmittedAt r a j := pool_ballot_emitted hv hi ha honest
  have seats {a : HeadVote (Fintype.card V)} {u : Time} (ha : (a, u) ∈ pool)
      (hs : a.slot = s) : a.signer ∈ K := by
    change a.signer ∈ r.2.sel (.c1 s)
    rw [← hs]
    exact (Compat.seated_iff.mp (Compat.seated_atCut hv y i)).2 _ ha
  have classify {a : HeadVote (Fintype.card V)} {u : Time} (ha : (a, u) ∈ pool)
      (hs : a.slot = s) : a.signer ∈ H ∪ B := by
    have hseat := seats ha hs
    by_cases hf : r.2.key a.signer ∈ r.2.point.faultyAt z
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hseat, Finset.mem_union_right _ hf⟩)
    obtain ⟨j, hji, hj⟩ := emit ha (fun h => hf (r.2.point.faultyAt_mono hiz h))
    obtain ⟨q, hq, hqa, _⟩ := emittedAt_iff.mp hj
    have ht := (head_cast_sends hv hq hqa).2.2.1
    have hcast : Family.Sends r (r.2.key a.signer) j := by
      obtain ⟨qs, hqs, hqs'⟩ := Family.tallies_event hv (r.2.key a.signer) j
      unfold Reads.talliesAt at hq
      simp only [hqs, List.length_append, Nat.add_sub_cancel, List.take_left,
        List.mem_reverse] at hq
      obtain ⟨⟨e, he, ℓ, hℓ, em, hem, hmsg⟩, _⟩ := hqs' q hq a hqa
      exact Family.sends_of_entry he fun h =>
        Family.Silent.head h a (Family.headEntry_iff.mpr ⟨ℓ, hℓ, Or.inr ⟨em, hem, hmsg⟩⟩)
    have haw : r.1.awake (r.2.key a.signer) (evtTime r j) = true := by
      obtain ⟨t, h | ⟨o, h⟩⟩ := Family.sends_iff.mp hcast
      · rw [Family.evtTime_of h]
        exact hv.tick_awake _ _ (List.mem_of_getElem? h)
      · rw [Family.evtTime_of h]
        exact hv.deliver_awake _ _ _ (List.mem_of_getElem? h)
    have hm := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
    have hjz : evtTime r j ≤ z := (hm.cutTime_mono (j + 1) i (by omega) hi).trans hiz
    have hwj : w ≤ evtTime r j := hws.trans (hs ▸ ht)
    have hcls := outage_caster_classified hout hn hv.horizon_nonneg hwj hjz haw
    rcases Finset.mem_union.mp hcls with hh | hb
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hseat, hh⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hseat, hb⟩)
  have witness {a : HeadVote (Fintype.card V)} (ha : a ∈ pool.map Prod.fst) :
      ∃ u, (a, u) ∈ pool := by
    obtain ⟨⟨_, u⟩, hu, rfl⟩ := List.mem_map.mp ha
    exact ⟨u, hu⟩
  have parts : D.participants ⊆ H ∪ B := by
    intro k hk
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨hs, hc⟩ := backed a ha
    rcases hc with h | ⟨_, h, _, _, _, hvs, _, hvk, _⟩
    · obtain ⟨_, hu⟩ := witness h
      exact classify hu hs
    · obtain ⟨_, hu⟩ := witness h
      exact hvk ▸ classify hu (hvs.trans hs)
  refine ⟨parts, fun a ha hB => ?_⟩
  have hin := (Finset.mem_union.mp (parts (Finset.mem_image_of_mem _ ha))).resolve_right hB
  have hwake := outage_holder_window hout hn hv.horizon_nonneg (Finset.mem_filter.mp hin).2
  have honest := hwake.2 _ hiz
  rcases (backed a ha).2 with h | ⟨v, hb, v', hb', hne, hvs, hvs', hvk, hvk'⟩
  · obtain ⟨_, hu⟩ := witness h
    exact emit hu honest
  · obtain ⟨_, hu⟩ := witness hb
    obtain ⟨_, hu'⟩ := witness hb'
    obtain ⟨j, _, hj⟩ := emit hu (hvk.symm ▸ honest)
    obtain ⟨j', _, hj'⟩ := emit hu' (hvk'.symm ▸ honest)
    exact (hne ((honestEmitsOnce_iff.mp (honestEmitsOnce_of_run hv)) v v' j j' hj hj'
      (hvk.trans hvk'.symm) (hvs.trans hvs'.symm))).elim

open Classical in
/-- A sub-half unlock count at a real pool cut follows from compatibility of the
resolved non-opponent casts. No non-equivocation premise on the declaration is needed. -/
private theorem outage_unlock_count {r : (epbsSystem ep V).Run} {T b₀ b₁ : Time}
    (hv : (epbsSystem ep V).Valid r) (hout : OutagePolicy r T b₀ b₁)
    (hn : 0 < (Model.pubOf r.1).n) {y : V} {i s : Nat}
    (hi : i ≤ r.2.events.length) {D : Declaration (Fintype.card V) Node}
    {Φ : Frame (Fintype.card V)} {a : Node}
    (backed : ∀ v ∈ D.held, v.slot = s ∧ (Reads.atCut r y i).node.ac.heads.counts v)
    (support : D.support ⊆ D.held) :
    let sp := clock ep (Model.pubOf r.1) hn
    let w := ProtocolBlocks.outageWinStart sp b₀ r.2.horizon
    let z := ProtocolBlocks.outageWinEnd sp b₁ r.2.horizon
    let η := (12 * (ep.k : Time) + 7) * r.1.ΔAC
    let c := max ((epbsSystem ep V).cDur (epbsContract ep) r) (η - 1)
    let R := (r.2.point.retain z).readyAt c z
    let O := ((r.2.point.retain z).awakeIn (max 0 (z - η)) z \ R) ∪ r.2.point.faultyAt z
    let B := (r.2.sel (.c1 s)).filter fun k => r.2.key k ∈ O
    w ≤ sp.ts s → sp.ts s + sp.Δ ≤ z → r.2.cutTime i ≤ z →
    (∀ v ∈ D.support, v.signer ∉ B → ∀ j < i, EmittedAt r v j →
      Extends Φ a v.target ∨ Extends Φ v.target a) →
    2 * (D.participants.filter fun k =>
      1 < (D.held.filter fun v => v.signer = k).card ∨ ∃ v ∈ D.support, v.signer = k ∧
        ¬ Extends Φ a v.target ∧ ¬ Extends Φ v.target a).card < sp.committeeSize := by
  intro sp w z η c R O B hws hvz hiz hcompat
  have hcard := hv.selValid (.c1 s)
  change (r.2.sel (.c1 s)).card = min ep.headSeats (Fintype.card V) at hcard
  have hne : (r.2.sel (.c1 s)).Nonempty := Finset.card_pos.mp (hcard ▸
    lt_min ep.headSeats_pos hn)
  have hl : max 0 (z - η) ≤ w :=
    (outage_window_start_le (r := r) hout hn hv.horizon_nonneg)
  have hΔ : sp.Δ ≥ 0 := r.1.ΔAC_pos.le
  have hvw : max 0 (z - η) ≤ sp.ts s + sp.Δ :=
    (hl.trans hws).trans (le_add_of_nonneg_right hΔ)
  have hc := (outage_vote_signer_counts hout s z
    (ProtocolBlocks.outageWinEnd_le_horizon sp b₁ r.2.horizon) hne ⟨hvw, hvz⟩).2
  have emit := (outage_declaration_signers hv hout hn hi backed hws hiz).2
  refine AC.unlock_count_lt_of_holders (sp := sp) (opponents := B) ?_ ?_ ?_
  · change 2 * B.card < min (Fintype.card V) ep.headSeats
    rw [min_comm, ← hcard]
    exact hc
  · intro k _ hB v hv' v' hv'' hk hk'
    obtain ⟨j, _, hj⟩ := emit v hv' (hk ▸ hB)
    obtain ⟨j', _, hj'⟩ := emit v' hv'' (hk' ▸ hB)
    exact (honestEmitsOnce_iff.mp (honestEmitsOnce_of_run hv)) v v' j j' hj hj'
      (hk.trans hk'.symm) ((backed v hv').1.trans (backed v' hv'').1.symm)
  · intro k _ hB v hs hk
    obtain ⟨j, hji, hj⟩ := emit v (support hs) (hk ▸ hB)
    exact hcompat v hs (hk ▸ hB) j hji hj

open Classical in
/-- Bound the previous-batch conflicts of the actual call input, even if the
attempt emits no HEAD. A previous-batch vote cannot originate in this event. -/
private theorem outage_call_unlock_count {r : (epbsSystem ep V).Run} {T b₀ b₁ : Time}
    (hv : (epbsSystem ep V).Valid r) (hout : OutagePolicy r T b₀ b₁)
    {y : V} {j p : Nat}
    {e : LogEntry (Family.params (Reads.atCut r y j))}
    {ℓ : ACLabel (epbsAC (Family.params (Reads.atCut r y j)))} {A : State (Fintype.card V)}
    (he : (eventLog r y j)[p]? = some e) (hℓ : e.cut = .ac ℓ)
    (hinput : (A = eraseState e.acPre ∧ ℓ.call ≠ .restart) ∨ ∃ self,
      AC.tryHead (Family.params (Reads.atCut r y j)) A (eraseFrame ℓ.frame) (evtTime r j) self =
        (e.acPost, ℓ.emits)) {a : Node} :
    let sp := Family.params (Reads.atCut r y j)
    let t := evtTime r j
    let s := sp.slot t - 1
    let Φ := eraseFrame ℓ.frame
    let w := ProtocolBlocks.outageWinStart sp b₀ r.2.horizon
    let z := ProtocolBlocks.outageWinEnd sp b₁ r.2.horizon
    let η := (12 * (ep.k : Time) + 7) * r.1.ΔAC
    let c := max ((epbsSystem ep V).cDur (epbsContract ep) r) (η - 1)
    let R := (r.2.point.retain z).readyAt c z
    let O := ((r.2.point.retain z).awakeIn (max 0 (z - η)) z \ R) ∪ r.2.point.faultyAt z
    let B := (r.2.sel (.c1 s)).filter fun k => r.2.key k ∈ O
    let D := AC.views sp A Φ t false
    w ≤ sp.ts s → t ≤ z →
    (∀ v ∈ D.support, v.signer ∉ B → ∀ i < j, EmittedAt r v i →
      Extends Φ a v.target ∨ Extends Φ v.target a) →
    2 * (D.participants.filter fun k =>
      1 < (D.held.filter fun v => v.signer = k).card ∨ ∃ v ∈ D.support, v.signer = k ∧
        ¬ Extends Φ a v.target ∧ ¬ Extends Φ v.target a).card < sp.committeeSize := by
  intro sp t s Φ w z η c R O B D hw hz hcompat
  have hn : 0 < (Model.pubOf r.1).n := Fintype.card_pos_iff.mpr ⟨y⟩
  by_cases hs : sp.slot t = 0
  · have hD₀ : D.held = ∅ := by simp [D, AC.views, hs]
    simpa [Declaration.participants, hD₀, sp, clock] using lt_min hn ep.headSeats_pos
  have hj := (isCall_of_log_index (r := r) (List.getElem?_eq_some_iff.mp he).1).1
  have hem := List.mem_of_getElem? he
  have hmono : A.heads ⊆ e.acPost.heads := by
    rcases hinput with ⟨rfl, hc⟩ | ⟨self, hstep⟩
    · obtain ⟨self, hstep⟩ := eventLog_ac_step r hv hem hℓ
      have h := (AC.headStep_step e.acPre ℓ.frame (evtTime r j) self ℓ.call hc).1
      rw [hstep] at h
      exact fun x hx => (AC.headStep_iff.mp h).1 x hx
    · change AC.tryHead sp A Φ t self = (e.acPost, ℓ.emits) at hstep
      have h := (AC.headStep_tryHead A Φ t self).1
      rw [hstep] at h
      exact fun x hx => (AC.headStep_iff.mp h).1 x hx
  have sub : A.heads.map Prod.fst ⊆
      (Reads.atCut r y (j + 1)).node.ac.heads.map Prod.fst := by
    intro v hp
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
    exact List.mem_map.mpr ⟨x, entry_heads_cut hv y hem x (hmono hx), rfl⟩
  have backed : ∀ v ∈ D.held, v.slot = s ∧ (Reads.atCut r y (j + 1)).node.ac.heads.counts v := by
    intro v hv'
    obtain ⟨hslot, hcount⟩ := AC.views_held_counts hv'
    refine ⟨hslot, ?_⟩
    rcases hcount with h | ⟨v₁, h₁, v₂, h₂, hrest⟩
    · exact Or.inl (sub h)
    · exact Or.inr ⟨v₁, sub h₁, v₂, sub h₂, hrest⟩
  have support : D.support ⊆ D.held := by
    have merge {base : Declaration (Fintype.card V) Node}
        (hb : base.support ⊆ base.held) (ds : List (Declaration (Fintype.card V) Node))
        (va res : HeadVote (Fintype.card V) → Prop) (b : Nat) :
        (base.merge b ds va res).support ⊆ (base.merge b ds va res).held := by
      let _ : DecidableEq Node := Classical.decEq _
      unfold Declaration.merge
      induction ds generalizing base with
      | nil => exact hb
      | cons d ds ih =>
        apply ih
        intro v hv'
        rcases Finset.mem_union.mp hv' with hv' | hv'
        · exact Finset.mem_union_left _ (hb hv')
        · exact Finset.mem_union_right _ (Finset.mem_inter.mp (Finset.mem_filter.mp hv').1).1
    unfold D AC.views
    simp only [hs, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
    apply merge
    exact Finset.filter_subset _ _
  have hlaw := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  have h0 : 0 ≤ t := hlaw.cutTime_mono 0 (j + 1) (Nat.zero_le _) (Nat.succ_le_of_lt hj)
  have hbefore : sp.ts s + sp.Δ < t := by
    have hts := (ProtocolBlocks.ts_le_iff_le_slot sp h0 (sp.slot t)).2 le_rfl
    have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
    change 4 * r.1.ΔAC * (sp.slot t : Int) ≤ t at hts
    have hstep : (s : Int) + 1 = (sp.slot t : Int) := by dsimp [s]; omega
    change 4 * r.1.ΔAC * (s : Int) + r.1.ΔAC < t
    rw [← hstep, mul_add, mul_one] at hts
    linarith
  refine outage_unlock_count (Φ := Φ) (a := a) hv hout hn (Nat.succ_le_of_lt hj)
    backed support hw (hbefore.le.trans hz) hz ?_
  intro v hv' hB i hi hem
  have hlt : i < j := by
    have hne : i ≠ j := by
      intro hij
      have hhi := (emittedAt_time hv hem).2
      rw [hij, (backed v (support hv')).1] at hhi
      exact hbefore.not_ge hhi
    omega
  exact hcompat v hv' hB i hlt hem

open Classical in
/-- The lock carries across the indexed call, including an attempt that did not
vote. The surrounding induction supplies compatibility of earlier holder votes
in the call's frame and domain membership before the call. -/
private theorem outage_logged_lock_carry {r : (epbsSystem ep V).Run} {T b₀ b₁ : Time}
    (hv : (epbsSystem ep V).Valid r) (hout : OutagePolicy r T b₀ b₁)
    {y : V} {j p : Nat} {e : LogEntry (Family.params (Reads.atCut r y j))}
    {ℓ : ACLabel (epbsAC (Family.params (Reads.atCut r y j)))}
    (he : (eventLog r y j)[p]? = some e) (hℓ : e.cut = .ac ℓ) {a : Node} {l : Lock} :
    let sp := Family.params (Reads.atCut r y j)
    let t := evtTime r j
    let s := sp.slot t - 1
    let Φ := eraseFrame ℓ.frame
    let w := ProtocolBlocks.outageWinStart sp b₀ r.2.horizon
    let z := ProtocolBlocks.outageWinEnd sp b₁ r.2.horizon
    let η := (12 * (ep.k : Time) + 7) * r.1.ΔAC
    let c := max ((epbsSystem ep V).cDur (epbsContract ep) r) (η - 1)
    let R := (r.2.point.retain z).readyAt c z
    let O := ((r.2.point.retain z).awakeIn (max 0 (z - η)) z \ R) ∪ r.2.point.faultyAt z
    let B := (r.2.sel (.c1 s)).filter fun k => r.2.key k ∈ O
    w ≤ sp.ts s → t ≤ z →
    (∀ U : State sp.n, (U = eraseState e.acPre ∨ ∃ self,
      AC.tryHead sp U Φ t self = (e.acPost, ℓ.emits)) → ∀ v ∈ (AC.views sp U Φ t false).support,
      v.signer ∉ B → ∀ i < j, EmittedAt r v i →
      Extends Φ a v.target ∨ Extends Φ v.target a) →
    Φ.tree.Finite → Set.InjOn (fun C : Beacon sp.n => C.root) Φ.tree →
    Φ.F ∈ Φ.tree → Extends Φ ⟨Φ.F.root, .pending⟩ a →
    AC.domain sp (eraseState e.acPre) Φ Φ.tree a →
    l ∈ e.acPre.locks → sp.slot t ≤ l.expiry → Extends Φ a l.target →
    ∃ x, Extends Φ a x ∧ {l with target := x} ∈ e.acPost.locks := by
  intro sp t s Φ w z η c R O B hw hz hcompat hTree hRoot hF hFa hDomain hl hExpiry hal
  obtain ⟨self, hr⟩ := eventLog_ac_step r hv (List.mem_of_getElem? he) hℓ
  have h := AC.step_keeps_armed_lock (pre := e.acPre) (Ψ := ℓ.frame) (t := t) self ℓ.call
    hTree hRoot hF hFa hDomain hl hExpiry hal ?_
  · rw [hr] at h
    exact h
  · intro U hU
    have hinput : (U = eraseState e.acPre ∧ ℓ.call ≠ .restart) ∨ ∃ k,
        AC.tryHead sp U Φ t k = (e.acPost, ℓ.emits) := by
      rcases hU with ⟨hA, ht, _⟩ | heq
      · exact Or.inl ⟨hA, fun h => by rw [ht] at h; cases h⟩
      · exact Or.inr ⟨self, heq.trans hr⟩
    exact outage_call_unlock_count hv hout he hℓ hinput hw hz
      (hcompat U (hinput.imp And.left id))

/-- The replayed call's domain can use the outer lock induction through the
pre-event cut, even when the call sees newly accepted FG blocks. -/
private theorem outage_domain_of_earlier_locks {r : (epbsSystem ep V).Run} {T b₀ b₁ : Time}
    (clean : CleanRun r) (hout : OutagePolicy r T b₀ b₁)
    {y : V} {j p : Nat} {e : LogEntry (Family.params (Reads.atCut r y j))}
    {ℓ : ACLabel (epbsAC (Family.params (Reads.atCut r y j)))}
    (he : (eventLog r y j)[p]? = some e) (hℓ : e.cut = .ac ℓ)
    (hj : HonestCut r y (j + 1)) {a x : Node} {P W : Beacon (Fintype.card V)}
    (locks : OutageLiveFastCompatible r a j) :
    let st := fgBeforeCall r y j p
    let A := eraseState e.acPre
    let Φ := eraseFrame ℓ.frame
    P ∈ st.tree → P.root = a.root → W ∈ st.tree → W.root = x.root → st.Anc st.F W → st.Anc W P →
    (∀ B ∈ Φ.tree, Extends Φ ⟨B.root, .full⟩ x → ReadyPayload B A.holds A.sampled id) →
    (x.status ≠ .pending → W ∈ st.toFrame.viableHeads ∨
      ∃ C ∈ st.tree, ChildBinds (eraseBlock W) (eraseBlock C) x.status ∧ st.Anc C P) →
    ∀ b, Extends Φ b x → AC.domain (Family.params (Reads.atCut r y j)) A Φ Φ.tree b := by
  intro st A Φ hP hPr hW hWr hFW hWP hReady hTop
  exact outage_domain_on_line_at_call clean hout he hℓ hj hP hPr hW hWr hFW hWP
    (fun _ hY _ hr hh => outage_replayed_row_pending_compatible clean hj.1 locks hY hr hh)
    hReady hTop

private theorem confirmed_path_atCut (r : (epbsSystem ep V).Run) (v : V) (i : Nat) :
    let L := Reads.atCut r v i
    let Φ := Goldilocks.Node.frame L.node
    Extends Φ ⟨Φ.F.root, .pending⟩ (confirmedReadAtCut r v i) ∧
      ((confirmedReadAtCut r v i).status = .full →
        Extends Φ (confirmedReadAtCut r v i) (headReadAtCut r v i)) := by
  intro L Φ
  let good := fun x => Extends Φ ⟨Φ.F.root, .pending⟩ x ∧
    Extends Φ x L.node.ac.latestConfirmed ∧ Extends Φ x (headReadAtCut r v i)
  change Extends Φ ⟨Φ.F.root, .pending⟩ ((Confirmation.deepest Φ good).getD _) ∧
    (((Confirmation.deepest Φ good).getD _).status = .full →
      Extends Φ ((Confirmation.deepest Φ good).getD _) (headReadAtCut r v i))
  cases h : Confirmation.deepest Φ good with
  | none => exact ⟨.refl, fun hf => by cases hf⟩
  | some x =>
    have hx := (Confirmation.deepest_spec h).1
    exact ⟨hx.1, fun _ => hx.2.2⟩

private theorem confirmed_full_envelope (r : (epbsSystem ep V).Run) (v : V) (i : Nat)
    {B : Beacon (Fintype.card V)}
    (hB : B ∈ (Reads.atCut r v i).node.ac.blocks.map Prod.fst)
    (hc : confirmedReadAtCut r v i = ⟨B.root, .full⟩) :
    ∃ e, (Reads.atCut r v i).node.ac.holds e ∧ e.Binds B id := by
  let L := Reads.atCut r v i
  let Φ := Goldilocks.Node.frame L.node
  have hr := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r v i)).1
  have hcoh := (Store.accepted_tree _ _ _ _ hr).2.1.1
  have inj : Set.InjOn (fun C : Beacon (Fintype.card V) => C.root) Φ.tree :=
    fun _ hX _ hY he => hcoh hX.1 hY.1 he
  have hF : Φ.F ∈ Φ.tree := ⟨(Store.cache_invariants _ _ _ _ hr).1, .refl⟩
  obtain ⟨hpath, hhead⟩ := confirmed_path_atCut r v i
  obtain ⟨X, hX, hXr⟩ := root_of_extends ⟨Φ.F, hF, rfl⟩ hpath
  rw [hc] at hXr
  obtain ⟨Y, hY, rfl⟩ := Family.retained_header_in_store r v i hB
  have he : Y = X := hcoh hY hX.1 hXr.symm
  subst Y
  have hp := hhead (congrArg (·.status) hc)
  rw [hc] at hp
  change Extends Φ ⟨X.root, .full⟩ (headReadAtCut r v i) at hp
  by_cases hs : (headReadAtCut r v i).root = X.root
  · have eq : headReadAtCut r v i = ⟨X.root, .full⟩ := by
      rcases hp.cases_head with eq | ⟨d, hd, hrest⟩
      · exact eq.symm
      · obtain ⟨C, hC, hCr, hsplit | ⟨_, D, hD, hDr, hb⟩⟩ := hd
        · cases hsplit.1
        · have hs' := slot_le_of_extends inj hrest hD hDr
          obtain ⟨E, hE, hEr, hle⟩ := hs'
          have hEX := inj hE hX (hEr.trans hs)
          have hCX := inj hC hX hCr
          rw [hCX] at hb
          rw [hEX] at hle
          exact (hb.2.1.not_ge hle).elim
    have eq' : AC.outputHead (Family.params L) L.node.ac Φ L.time = ⟨X.root, .full⟩ := eq
    have hdom := outputHead_full_in_domain (Family.params L) L.node.ac Φ L.time
      (congrArg (·.status) eq')
    rw [eq'] at hdom
    obtain ⟨C, hC, hCr, hstat | ⟨hready, _⟩⟩ := hdom
    · cases hstat
    · obtain rfl := inj hC.1 hX hCr
      obtain ⟨e, he, hb, _⟩ := hready rfl
      exact ⟨e, he, hb⟩
  · obtain ⟨st, D, hD, hb, hst, _⟩ := extends_child inj hX hp hs
    have eq : Status.full = st := hst.resolve_left (by decide)
    exact full_parent_envelope_atCut r v i (B := X) (C := D) hX.1 hD.1 (eq.symm ▸ hb)

/-- Compare the actual confirmed ledgers, including a terminal FULL payload, at
honest cuts linked by run-wide refined ancestry. -/
theorem confirmed_ledger_prefix {r : (epbsSystem ep V).Run}
    (hv : (epbsSystem ep V).Valid r) (clean : ¬ (epbsSystem ep V).Excuse r)
    {v w : V} {i j : Nat} (hi : HonestCut r v i) (hj : HonestCut r w j)
    (h : RunExtends r (confirmedReadAtCut r v i) (confirmedReadAtCut r w j)) :
    Family.out (Reads.atCut r v i) .confirmed <+: Family.out (Reads.atCut r w j) .confirmed := by
  let a := confirmedReadAtCut r v i
  let b := confirmedReadAtCut r w j
  have rootHeld (z : V) (k : Nat) : ∃ C ∈ (Reads.atCut r z k).node.fg.tree,
      C.root = (confirmedReadAtCut r z k).root := by
    let Φ := Goldilocks.Node.frame (Reads.atCut r z k).node
    have hr := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r z k)).1
    have hF : Φ.F ∈ Φ.tree := ⟨(Store.cache_invariants _ _ _ _ hr).1, .refl⟩
    obtain ⟨C, hC, hCr⟩ := root_of_extends ⟨Φ.F, hF, rfl⟩ (confirmed_path_atCut r z k).1
    exact ⟨C, hC.1, hCr⟩
  have hb := rootHeld w j
  have he := run_extends_in_heldTree hv clean hj h hb
  obtain ⟨A, hA, hAr⟩ := rootHeld v i
  obtain ⟨D, hD, hDr⟩ := hb
  have hD' : ∃ C ∈ eraseBlock '' (Reads.atCut r w j).node.fg.tree, C.root = b.root :=
    ⟨eraseBlock D, ⟨D, hD, rfl⟩, hDr⟩
  obtain ⟨_, ⟨E, hE, rfl⟩, hEr⟩ := root_of_extends_left hD' he
  have hAE := honestBlocks_same_header hv clean (honestBlocks_of_cut hv hi hA)
    (honestBlocks_of_cut hv hj hE) (hAr.trans hEr.symm)
  rw [out_eq_canonical r v i .confirmed a rfl (fun _ => confirmed_full_envelope r v i),
      out_eq_canonical r w j .confirmed b rfl (fun _ => confirmed_full_envelope r w j)]
  refine compare_retained_ledgers r v w i j (eraseBlock_mem_retained r v i hA)
    (hAE ▸ eraseBlock_mem_retained r w j hE) hAr ?_ he
  intro B hB hBw p hp
  obtain ⟨P, hP, hPr, hPlt⟩ := retained_parent r v i hB hp
  obtain ⟨Q, hQ, hQr, _⟩ := retained_parent r w j hBw hp
  have hpq := honestBlocks_same_header hv clean (honestBlocks_of_cut hv hi hP)
    (honestBlocks_of_cut hv hj hQ) (hPr.trans hQr.symm)
  exact ⟨eraseBlock P, eraseBlock_mem_retained r v i hP,
    hpq ▸ eraseBlock_mem_retained r w j hQ, hPr, hPlt⟩

/-- The restored regular call leaves the record above the protected node, even
when a compatible anchor vetoes the selected result. -/
theorem restored_gate_record_extends {r : (epbsSystem ep V).Run}
    {y : V} {i s : Nat} {t : Time} {a x : Node}
    {e : LogEntry (Family.params (Reads.atCut r y i))}
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y i)))}
    (hlocks : e.acPre.locks = (Reads.atCut r y i).node.ac.locks)
    (hrecord : e.acPre.latestConfirmed = (Reads.atCut r y i).node.ac.latestConfirmed)
    (hframe : ℓ.frame = Goldilocks.Node.frame (Reads.atCut r y i).node) :
    let sp := Family.params (Reads.atCut r y i)
    let A := eraseState e.acPre
    let Φ := eraseFrame ℓ.frame
    e.acPost.latestConfirmed = (AC.regular sp A Φ t s).latestConfirmed →
    Confirmation.getConfirmation Φ s { A.headView Φ s ⊤ with
      support := (A.headView Φ s (.of (sp.ts s + 2 * sp.Δ))).support } = some x →
    Extends Φ a x → Extends Φ ⟨Φ.F.root, .pending⟩ a →
    (Extends Φ a (AC.anchor sp A Φ t) ∨ Extends Φ (AC.anchor sp A Φ t) a) →
    Extends Φ a e.acPost.latestConfirmed := by
  intro sp A Φ hpost hresult hax hFa hAnchor
  rw [hpost]
  apply AC.regular_record_extends_of_cover hresult hax hFa hAnchor
  change ∀ l ∈ e.acPre.locks, (∃ B ∈ (eraseFrame ℓ.frame).tree, B.root = l.target.root) →
    Extends (eraseFrame ℓ.frame) a l.target → Extends (eraseFrame ℓ.frame) a e.acPre.latestConfirmed
  rw [hlocks, hrecord, hframe]
  exact recordCovers_atCut (r := r) (v := y) (k := i) (x := a)

private theorem honest_endCut {r : (epbsSystem ep V).Run} {v : V} {t : Time}
    (h : ReadyRead ep r v t) : HonestCut r v (((epbsSystem ep V).trace r).endCut t) := by
  change Nat.findGreatest (fun i => r.2.cutTime i ≤ t) r.2.events.length ≤ r.2.events.length ∧ _
  refine ⟨Nat.findGreatest_le _, fun hf => h.2.2.1 (r.2.faultyAt_mono ?_ hf)⟩
  exact Nat.findGreatest_spec (P := fun i => r.2.cutTime i ≤ t) (Nat.zero_le _)
    (by simpa only [Model.Run.cutTime] using h.1)

/-- The outage read point protects the actual L0 stable ledger. -/
theorem persists_of_outageReadPoint (service : RegimeService ep V)
    (outage : OutageReadPoint ep V) : Persists ep V := by
  intro g hg T b₀ b₁ r hv hout
  change epbsSchema.output .stable = some g at hg
  have hg' : Output.confirmed = g := Option.some.inj hg
  subst g
  change (epbsSystem ep V).Valid r ∧ (∃ avail, Admissible ep r avail) at hv
  change OutagePolicy r T b₀ b₁ at hout
  obtain ⟨hv, avail, havail⟩ := hv
  by_cases hx : (epbsSystem ep V).Excuse r
  · exact Or.inr hx
  refine Or.inl ?_
  intro x hxT t ht hth y hyt
  change b₁ + 9 * r.1.ΔAC ≤ t at ht
  change t ≤ r.2.horizon at hth
  have hTt : T ≤ t := calc
    T ≤ T + ((epbsContract ep).params.lag : Time) * r.1.ΔAC := by
      exact le_add_of_nonneg_right (Int.mul_nonneg (Int.natCast_nonneg _) r.1.ΔAC_pos.le)
    _ ≤ b₀ := hout.1.2.1
    _ ≤ b₁ := hout.1.2.2.1
    _ ≤ b₁ + 9 * r.1.ΔAC := by
      exact le_add_of_nonneg_right (Int.mul_nonneg (by decide) r.1.ΔAC_pos.le)
    _ ≤ t := ht
  have hsource : ReadyRead ep r x T := ⟨hout.1.1, hTt.trans hth, hxT⟩
  have hreader : ReadyRead ep r y t := ⟨hout.1.1.trans hTt, hth, hyt⟩
  obtain ⟨hpre, hpost⟩ := service.outage r T b₀ b₁ hv hx ⟨avail, havail⟩ hout
  exact confirmed_ledger_prefix hv hx (honest_endCut hsource) (honest_endCut hreader)
    (outage.protection r avail T b₀ b₁ hv hx havail hout hpre hpost x hsource t ht y hreader)

end Consensus.EpbsGoldilocks.Correct

end
