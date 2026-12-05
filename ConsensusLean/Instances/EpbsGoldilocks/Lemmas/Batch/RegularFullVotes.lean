module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.ReaderLocks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.RegularSupport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PoolSeats
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.EmitOnce
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.TargetSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlot
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # The FULL batch votes in a reader's regular view (B1 of conjunct 4)

At an honest reader's regular tally of slot `s + 1`, for the candidate `⟨b, FULL⟩` of the honest
proposal `b` at slot `s` (`regularView_full`): the seats of slot `s + 1` and their horizon-honest
part satisfy the batch-vote conjuncts of `onChain_of_regular_above_chain`, with each honest seat's
held, early-supported ballot above `⟨b, FULL⟩` in the run (`PromptHeads`, `runExtends_of_tally`).
The view's membership is `regular_read_supports_honest_cast`, as in `regularView_batch`. -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

open Classical in
/-- **The FULL batch votes in a reader's regular view.** In a drained run with the Healthy batch
premise (denominator 3) for `⟨b, FULL⟩` at slot `b.slot + 1`, GST at or before `ts(b.slot + 1)`
and the freeze `ts(b.slot + 1) + 3Δ` within the service horizon, let an honest reader record a
regular tally `q₂` of slot `b.slot + 1` at event `i₂`, with its finalized block after the event
below `b`. Then every horizon-honest seat of slot `b.slot + 1` has in `q₂`'s view exactly one held
ballot, early-supported and above `⟨b, FULL⟩` in the run. -/
theorem regularView_full (hv : (epbsSystem ep V).Valid r) (hnc : ¬ (epbsSystem ep V).Excuse r)
    {g aR : Time} {u : Nat} {z : Time} (hD : DrainedAt ep r g aR u z)
    {b : Beacon (Fintype.card V)} (hbH : b ∈ HonestBlocks r)
    {full : Option (Beacon (Fintype.card V))}
    (hB : HealthyBatch ep r (b.slot + 1) 3 ⟨b.root, .full⟩ full)
    (hH : 4 * r.1.ΔAC * (b.slot + 1 : Nat) + 2 * r.1.ΔAC ≤ r.2.horizon)
    (hg : g ≤ 4 * r.1.ΔAC * (b.slot + 1 : Nat))
    (hdz : 4 * r.1.ΔAC * (b.slot + 1 : Nat) + 3 * r.1.ΔAC ≤ z)
    {v : V} {i₂ : Nat} {q₂ : Tally (Fintype.card V)} (hq₂ : q₂ ∈ Reads.talliesAt r v i₂)
    (hk₂ : q₂.kind = .regular) (hs₂ : q₂.slot = b.slot + 1)
    (hh₂ : r.2.point.HonestAt v (r.2.cutTime (i₂ + 1)))
    (hFB : Goldilocks.Anc (HonestBlocks r) (Reads.atCut r v (i₂ + 1)).node.fg.F b) :
    let seats := r.2.sel (.c1 (b.slot + 1))
    let H := seats.filter fun k => r.2.point.HonestAt (r.2.key k) r.2.horizon
    H ⊆ seats ∧ seats.card = min (Fintype.card V) ep.headSeats ∧
      3 * (seats \ H).card < seats.card ∧ q₂.heads.participants ⊆ seats ∧
      ∀ k ∈ H, ∃ a ∈ q₂.heads.held, a.signer = k ∧ a ∈ q₂.heads.support ∧
        RunExtends r ⟨b.root, .full⟩ a.target ∧ ∀ a' ∈ q₂.heads.held, a'.signer = k → a' = a := by
  intro seats H
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hcoh := heldBlocks_coherent hv hnc
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    hcoh.1.mono honestBlocks_subset_held
  -- the reader's regular tally reads its pool
  obtain ⟨hl₂, -, -, -, A₂, hR, -, hA₂U, -, -⟩ := Family.regular_event hv v hq₂ hk₂
  obtain ⟨-, -, -, -, hheld, -⟩ := AC.regTally_iff.mp hR
  have hpool : ∀ a ∈ q₂.heads.held, ∃ u, (a, u) ∈ (Reads.atCut r v (i₂ + 1)).node.ac.heads :=
    fun a ha => by
      obtain ⟨u, hu, -⟩ := hheld a ha
      exact ⟨u, hA₂U _ hu⟩
  have hcard : seats.card = min (Fintype.card V) ep.headSeats := by
    have h := (show r.2.ExecutionValid from hv).selValid (.c1 (b.slot + 1))
    change seats.card = min ep.headSeats (Fintype.card V) at h
    rw [h, min_comm]
  refine ⟨Finset.filter_subset _ _, hcard, ?_, ?_, ?_⟩
  · -- the faulty seats are fewer than a third
    have hF := hB.2.1
    change 3 * ((seats.map r.2.key.toEmbedding) ∩ r.2.point.faultyAt r.2.horizon).card <
      (seats.map r.2.key.toEmbedding).card at hF
    have hsd : seats \ H = seats.filter fun k => r.2.key k ∈ r.2.point.faultyAt r.2.horizon := by
      ext k
      simp only [H, Finset.mem_sdiff, Finset.mem_filter]
      constructor
      · rintro ⟨hk, hn⟩
        exact ⟨hk, by by_contra hf; exact hn ⟨hk, hf⟩⟩
      · rintro ⟨hk, hf⟩
        exact ⟨hk, fun h => h.2 hf⟩
    have hm : (seats.map r.2.key.toEmbedding) ∩ r.2.point.faultyAt r.2.horizon =
        (seats.filter fun k => r.2.key k ∈ r.2.point.faultyAt r.2.horizon).map
          r.2.key.toEmbedding := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_map, Finset.mem_filter, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨⟨k, hk, rfl⟩, hf⟩; exact ⟨k, ⟨hk, hf⟩, rfl⟩
      · rintro ⟨k, ⟨hk, hf⟩, rfl⟩; exact ⟨⟨k, hk, rfl⟩, hf⟩
    rw [hm, Finset.card_map, Finset.card_map] at hF
    rw [hsd]
    exact hF
  · -- participants are seated
    intro k hk
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨u, hu⟩ := hpool a ha
    obtain ⟨-, -, hs⟩ := hheld a ha
    have := (Compat.seated_iff.mp (Compat.seated_atCut hv v (i₂ + 1))).2 _ hu
    change a.signer ∈ r.2.sel (.c1 a.slot) at this
    rwa [hs, hs₂] at this
  · intro k hk
    obtain ⟨hks, hkh⟩ := Finset.mem_filter.mp hk
    -- the seat's prompt HEAD
    have honT : r.2.point.HonestAt (r.2.key k) (4 * r.1.ΔAC * (b.slot + 1 : Nat) + 2 * r.1.ΔAC) :=
      fun hf => hkh (r.2.point.faultyAt_mono hH hf)
    obtain ⟨i, u, o, a, -, hu, -, -, -, -, hka, has, q, hq, -, hem, hqu, hext, -⟩ :=
      hB.2.2 k hks honT
    have huH : u ≤ r.2.horizon := by linarith
    have hax : r.2.point.HonestAt (r.2.key a.signer) q.time := by
      rw [hka, hqu]; exact fun hf => hkh (r.2.point.faultyAt_mono huH hf)
    have haE : EmittedAt r a i := emittedAt_iff.mpr ⟨q, hka ▸ hq, hem, hax⟩
    obtain ⟨e, he, het⟩ := cast_event r hv (hka ▸ hq) hem
    have hil : i < r.2.events.length := (List.getElem?_eq_some_iff.mp he).1
    have hcut : r.2.cutTime (i + 1) = q.time := by simpa only [Model.Run.cutTime, he] using het
    have hRun : RunExtends r ⟨b.root, .full⟩ a.target :=
      runExtends_of_tally hv hil (hcut ▸ hax) (hka ▸ hq) hext
    -- the target's block is above `b`, of slot at most the ballot's
    obtain ⟨T, hT, hTr⟩ := emitted_target_held hv (hka ▸ hq) hem
    have hTH : T ∈ HonestBlocks r :=
      store_subset_honestBlocks hv (Nat.succ_le_of_lt hil) (hcut ▸ hax) hT
    obtain ⟨R, -, hΓ⟩ := runExtends_iff.mp hRun
    obtain ⟨C, hC, hCr, hbC⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, R, ∅⟩) hinj hbH hΓ
    have hBT : ∀ B ∈ HonestBlocks r, B.root = a.target.root → B = T :=
      fun B hB' hBr => hinj hB' hTH (hBr.trans hTr.symm)
    have hCT : C = T := hBT C hC hCr
    have hTs : T.slot ≤ a.slot := castCut_slot_le hv (hka ▸ hq) hem T hT
    have huniq : ∀ a' ∈ q₂.heads.held, a'.signer = k → a'.slot = a.slot → a' = a := by
      intro a' ha' hs' hsl'
      obtain ⟨u', hu'⟩ := hpool a' ha'
      have hcH : r.2.cutTime (i₂ + 1) ≤ r.2.horizon := by
        obtain ⟨e, he⟩ : ∃ e, r.2.events[i₂]? = some e :=
          ⟨_, List.getElem?_eq_getElem hl₂⟩
        have hc : r.2.cutTime (i₂ + 1) = e.time := by simp only [Model.Run.cutTime, he]
        rw [hc]
        exact ((show r.2.ExecutionValid from hv).in_horizon e (List.mem_of_getElem? he)).2
      have hk' : r.2.point.HonestAt (r.2.key a'.signer) (r.2.cutTime (i₂ + 1)) := by
        rw [hs']
        exact fun hf => hkh (r.2.point.faultyAt_mono hcH hf)
      obtain ⟨j', -, hE'⟩ := pool_ballot_emitted hv hl₂ hu' hk'
      exact honestEmitsOnce_iff.mp (honestEmitsOnce_of_run hv) a' a j' i hE' haE
        (hs'.trans hka.symm) hsl'
    rcases regular_read_supports_honest_cast hv hnc hD.2.2.2.1.1 (hka ▸ hq) hem hax has hg hq₂ hk₂
      hs₂ hh₂ hdz (fun B hB' hBr => by rw [hBT B hB' hBr, ← hCT]; exact hFB.trans hbC)
      (fun B hB' hBr => by
        rw [hBT B hB' hBr]
        exact ⟨hTs, fun hsl => emitted_target_pending hv haE hT hTr hsl⟩) with
      ⟨hah, has2⟩ | ⟨a₁, h₁, a₂, h₂, h12, h1, -, hs1, -, hsl1, -⟩
    · refine ⟨a, hah, hka, has2, hRun, fun a' ha' hs' => huniq a' ha' hs' ?_⟩
      obtain ⟨-, -, hsl'⟩ := hheld a' ha'
      rw [hsl', hs₂, has]
    · exact absurd (huniq a₁ h₁ (hs1.trans hka) hsl1) h1

end Consensus.EpbsGoldilocks

end
