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
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # The batch votes in a reader's regular view (B1 of conjunct 1)

At an honest reader's regular tally of the candidate's slot `s` (`regularView_batch`): the seats of
slot `s`'s committee, with the seats honest at the horizon a more-than-two-thirds part
(`HeadFaultBound s 3`), cover the view's participants (`seated_atCut`), and every such seat has in
the view exactly one held ballot, early-supported, naming `⟨b, PENDING⟩`: its prompt HEAD
(`PromptHeads`, `healthyBallot_root`, `emitted_target_pending`) reaches the reader's regular read
(`regular_read_supports_honest_cast`), and any other held ballot of the seat would be a second
honest emission of the slot (`pool_ballot_emitted`, `honestEmitsOnce_of_run`). -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

open Classical in
/-- **The batch votes in a reader's regular view.** In a drained run with the Healthy batch
premise (denominator 3) for `⟨b, PENDING⟩` at `s = b.slot`, GST at or before `ts(s)` and the
freeze `ts(s) + 3Δ` within the service horizon, let an honest reader `v` record a regular tally
`q₂` of slot `s` at event `i₂`, with its finalized block after the event below `b` (`hFB`). Then
the seats of slot `s` and their horizon-honest part `H` satisfy the batch-vote conjuncts of
`onChain_of_regular_chain` on `q₂`'s views. -/
theorem regularView_batch (hv : (epbsSystem ep V).Valid r) (hnc : ¬ (epbsSystem ep V).Excuse r)
    {g aR : Time} {u : Nat} {z : Time} (hD : DrainedAt ep r g aR u z)
    {b : Beacon (Fintype.card V)} (hbH : b ∈ HonestBlocks r)
    {full : Option (Beacon (Fintype.card V))}
    (hB : HealthyBatch ep r b.slot 3 ⟨b.root, .pending⟩ full)
    (hH : 4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC ≤ r.2.horizon)
    (hFrame : ∀ (w : V) i, ∀ q ∈ Reads.talliesAt r w i, q.kind = .voter →
      (∃ a : HeadVote (Fintype.card V), q.emittedHead = some a ∧ a.slot = b.slot ∧
        Extends q.frame ⟨b.root, .pending⟩ a.target) →
      r.2.point.HonestAt w q.time →
      (∀ B ∈ q.frame.tree, 4 * r.1.ΔAC * B.slot ≤ q.time) ∧
        Set.InjOn (fun C : Beacon (Fintype.card V) => C.root) q.frame.tree ∧ b ∈ q.frame.tree)
    (hg : g ≤ 4 * r.1.ΔAC * b.slot) (hdz : 4 * r.1.ΔAC * b.slot + 3 * r.1.ΔAC ≤ z)
    {v : V} {i₂ : Nat} {q₂ : Tally (Fintype.card V)} (hq₂ : q₂ ∈ Reads.talliesAt r v i₂)
    (hk₂ : q₂.kind = .regular) (hs₂ : q₂.slot = b.slot)
    (hh₂ : r.2.point.HonestAt v (r.2.cutTime (i₂ + 1)))
    (hFB : Goldilocks.Anc (HonestBlocks r) (Reads.atCut r v (i₂ + 1)).node.fg.F b) :
    let seats := r.2.sel (.c1 b.slot)
    let H := seats.filter fun k => r.2.point.HonestAt (r.2.key k) r.2.horizon
    H ⊆ seats ∧ seats.card = min (Fintype.card V) ep.headSeats ∧
      3 * (seats \ H).card < seats.card ∧ q₂.heads.participants ⊆ seats ∧
      ∀ k ∈ H, ∃ a ∈ q₂.heads.held, a.signer = k ∧ a ∈ q₂.heads.support ∧
        a.target = ⟨b.root, .pending⟩ ∧ ∀ a' ∈ q₂.heads.held, a'.signer = k → a' = a := by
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
    have h := (show r.2.ExecutionValid from hv).selValid (.c1 b.slot)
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
    have honT : r.2.point.HonestAt (r.2.key k) (4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC) :=
      fun hf => hkh (r.2.point.faultyAt_mono hH hf)
    obtain ⟨i, u, o, a, -, hu, -, -, -, -, hka, has, q, hq, -, hem, hqu, -, -⟩ :=
      hB.2.2 k hks honT
    have haH : r.2.point.HonestAt (r.2.key a.signer) r.2.horizon := hka ▸ hkh
    have huH : u ≤ r.2.horizon := by linarith
    have haE : EmittedAt r a i := by
      refine emittedAt_iff.mpr ⟨q, hka ▸ hq, hem, ?_⟩
      rw [hka, hqu]
      exact fun hf => hkh (r.2.point.faultyAt_mono huH hf)
    have hroot := healthyBallot_root hv hB hH hFrame haE haH (hka ▸ hks) has
    obtain ⟨T, hT, hTr⟩ := emitted_target_held hv (hka ▸ hq) hem
    have hTb : T = b := (heldBlocks_coherent hv hnc).1
      (FGProjection.RunCuts.mem_heldBlocks.mpr ⟨_, _, hT⟩) (honestBlocks_subset_held hbH)
      (hTr.trans hroot)
    have hpend := emitted_target_pending hv haE hT hTr (by rw [hTb, has])
    have htgt : a.target = ⟨b.root, .pending⟩ := by
      cases hct : a.target with
      | mk tr ts =>
        rw [hct] at hroot hpend
        change tr = b.root at hroot
        change ts = .pending at hpend
        rw [hroot, hpend]
    have hBb : ∀ B ∈ HonestBlocks r, B.root = a.target.root → B = b :=
      fun B hB' hBr => hinj hB' hbH (hBr.trans hroot)
    have hax : r.2.point.HonestAt (r.2.key a.signer) q.time := by
      rw [hka, hqu]; exact fun hf => hkh (r.2.point.faultyAt_mono huH hf)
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
      hs₂ hh₂ hdz (fun B hB' hBr => by rw [hBb B hB' hBr]; exact hFB)
      (fun B hB' hBr => by
        rw [hBb B hB' hBr]
        exact ⟨has.ge, fun _ => by rw [htgt]⟩) with
      ⟨hah, has2⟩ | ⟨a₁, h₁, a₂, h₂, h12, h1, -, hs1, -, hsl1, -⟩
    · refine ⟨a, hah, hka, has2, htgt, fun a' ha' hs' => huniq a' ha' hs' ?_⟩
      obtain ⟨-, -, hsl'⟩ := hheld a' ha'
      rw [hsl', hs₂, has]
    · exact absurd (huniq a₁ h₁ (hs1.trans hka) hsl1) h1

end Consensus.EpbsGoldilocks

end
