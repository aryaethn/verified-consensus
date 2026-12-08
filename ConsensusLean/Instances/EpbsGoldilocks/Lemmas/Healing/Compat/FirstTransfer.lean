module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointLocks
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastVoterCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.EmitOnce
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PoolSeats
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Votes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.RegularTallyNative
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.TallyIndex
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ProposerTally
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.TargetSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.RefinedAncestry
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # The first transfer's same-slot locks

`FirstTransferLocks` (JointLocks.lean), stock's `hm` at the first transfer
(Goldilocks/Lemmas/Growing/AC/Transfer.lean:170-196): at an honest HEAD of the slot after a
carried fast lock's, every pre-cast lock of the carried lock's slot is refined-comparable with
`⟨P, PENDING⟩`. A new lock of that slot would come from a read of that slot in the cast event,
which the timing excludes (an optimistic read of slot `s` is before `ts s + 2Δ`, a regular one at
`ts (s + 1) + 2Δ`, the cast in `[ts (s + 1), ts (s + 1) + Δ]`). An old lock moved down to an
ancestor was written by an optimistic read whose three-quarter quorum meets the carried lock's
writer (`firstTransfer_sameSlot_common`). Stock intersects the optimistic quorum with the
carried lock's fast-counted signers and identifies their votes by pool synchrony
(`writer_pool`); here the shared seat's ballots meet in the cast's views: a regular writer holds
every ballot held there or sees its signer equivocate, and an honest seat holds one ballot
there. -/

public section

namespace Consensus.EpbsGoldilocks

open Family FGProjection.RunCuts

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-! ### The first transfer's same-slot locks -/

/-- A read's score set: its signers with one held ballot, supported and satisfying `p`. -/
private theorem score_set {n : Nat} (R : Declaration n Node) (p : Node → Prop) :
    ∃ S : Finset (Fin n), R.score p ≤ S.card ∧
      ∀ k ∈ S, ∃ a ∈ R.held, a.signer = k ∧ a ∈ R.support ∧ p a.target ∧
        ∀ b ∈ R.held, b.signer = k → b = a := by
  classical
  let S := R.participants.filter fun k =>
    let own := R.held.filter fun a => a.signer = k
    if 1 < own.card then false = true else ∃ a ∈ own, a ∈ R.support ∧ p a.target
  refine ⟨S, ?_, fun k hk => ?_⟩
  · unfold Declaration.score
    apply Finset.card_le_card
    intro k hk
    simp only [S, Finset.mem_filter] at hk ⊢
    exact hk
  have hs := (Finset.mem_filter.mp hk).2
  dsimp only at hs
  split at hs
  · cases hs
  rename_i hsize
  obtain ⟨a, haOwn, hSa, hpa⟩ := hs
  obtain ⟨ha, rfl⟩ := Finset.mem_filter.mp haOwn
  exact ⟨a, ha, rfl, hSa, hpa, fun b hb hba => Finset.card_le_one.mp (Nat.le_of_not_gt hsize)
    b (Finset.mem_filter.mpr ⟨hb, hba⟩) a (Finset.mem_filter.mpr ⟨ha, rfl⟩)⟩

/-- Half and three quarters of a committee intersect. -/
private theorem inter_half_quorum {N C : Nat} (sel S O : Finset (Fin N)) (hsel : sel.card = C)
    (hS : S ⊆ sel) (hO : O ⊆ sel) (hC : 0 < C) (hh : C ≤ 2 * S.card) (hq : 3 * C ≤ 4 * O.card) :
    ∃ k ∈ S, k ∈ O := by
  have hI := Finset.card_inter_add_card_union S O
  have hU := Finset.card_le_card (Finset.union_subset hS hO)
  obtain ⟨k, hk⟩ := Finset.card_pos.mp (show 0 < (S ∩ O).card by omega)
  exact ⟨k, (Finset.mem_inter.mp hk).1, (Finset.mem_inter.mp hk).2⟩

/-- Two three-quarter quorums of a committee share a member outside a set of fewer than half. -/
private theorem inter_two_quorums {N C : Nat} (sel O₁ O₂ F : Finset (Fin N))
    (hsel : sel.card = C) (h₁ : O₁ ⊆ sel) (h₂ : O₂ ⊆ sel) (hq₁ : 3 * C ≤ 4 * O₁.card)
    (hq₂ : 3 * C ≤ 4 * O₂.card) (hF : 2 * F.card < C) : ∃ k ∈ O₁, k ∈ O₂ ∧ k ∉ F := by
  have hI := Finset.card_inter_add_card_union O₁ O₂
  have hU := Finset.card_le_card (Finset.union_subset h₁ h₂)
  by_contra hne
  push Not at hne
  have := Finset.card_le_card (show O₁ ∩ O₂ ⊆ F from fun k hk =>
    hne k (Finset.mem_inter.mp hk).1 (Finset.mem_inter.mp hk).2)
  omega

/-- **A same-slot lock of the voter meets the carried lock** (stock's `hm` at the first transfer,
Goldilocks/Lemmas/Growing/AC/Transfer.lean:170-196). At an honest HEAD `a` of slot
`l.slot + 1` cast by `z`, a lock `l₀` of `l`'s slot held by the voter at the cut before the cast
was written by an optimistic read (a regular read of `l.slot` happens after the cast), whose
three-quarter quorum of supporters meets the carried fast lock's writer: a regular writer's score
set at its fast node (at least half the committee), or an optimistic writer's three-quarter
quorum, in a seat honest at the horizon (`CommitteeHonestHalf`). The shared seat's ballots of the
two reads are one ballot, relayed to the cast's views (`optSupporter_relayed`): a regular writer
holds every ballot held there or sees its signer equivocate (`regularRead_holds_castView`), and an
honest seat holds one ballot there. That ballot's target is above `⟨P, PENDING⟩` and above
`l₀`'s target. -/
theorem firstTransfer_sameSlot_common (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR : Time} {u : Nat} {z : Time}
    (hD : DrainedAt ep r g aR u z) {σ : Nat} (hCH : CommitteeHonestHalf r σ)
    (hgσ : g ≤ 4 * r.1.ΔAC * σ) {l : Lock} {n : Nat} (hσl : σ ≤ l.slot)
    (hnl : n ≤ r.2.events.length) (hnz : r.2.cutTime n ≤ z)
    {v₀ : V} {j' : Nat} {q' : Tally (Fintype.card V)} {x : Node}
    (hW : WrittenBy r l n v₀ j' q' x) (hFW : FastWriter r l v₀ j' q') (hlfast : l.fast = true)
    {P : Beacon (Fintype.card V)} (hP : P ∈ HonestBlocks r) (hPr : P.root = l.target.root)
    {a : HeadVote (Fintype.card V)} {j : Nat} (ha : EmittedAt r a j)
    (hjz : r.2.cutTime (j + 1) ≤ z) (hls : a.slot = l.slot + 1)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key a.signer) j)
    (hqa : q.emittedHead = some a) (hqh : r.2.point.HonestAt (r.2.key a.signer) q.time)
    {l₀ : Lock} (hl₀ : l₀ ∈ (Reads.atCut r (r.2.key a.signer) j).node.ac.locks)
    (hl₀s : l₀.slot = l.slot) :
    ∃ d : Node, RunExtends r ⟨P.root, .pending⟩ d ∧ RunExtends r l₀.target d := by
  classical
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hnet : NetService r g z := hD.2.2.2.1.1
  have hzH : z ≤ r.2.horizon := hD.2.2.2.2.2
  have hjl1 : j + 1 ≤ r.2.events.length := emittedAt_lt_length hv ha
  obtain ⟨-, hct, hlo, hhi⟩ := head_cast_sends hv hq hqa
  have hvh : r.2.point.HonestAt (r.2.key a.signer) (r.2.cutTime (j + 1)) := by
    change r.2.point.HonestAt (r.2.key a.signer) (evtTime r j)
    rw [hct]
    exact hqh
  have hvj : r.2.point.HonestAt (r.2.key a.signer) (r.2.cutTime j) := fun hf =>
    hvh (r.2.point.faultyAt_mono (cutTime_le hv (Nat.le_succ j) hjl1) hf)
  obtain ⟨w₀, j₀, q₀, x₀, hW₀, -, -⟩ := lock_writer_atCut_fast hv (by omega) hvj hl₀
  obtain ⟨hj₀j, hj₀l, hw₀, hq₀, hq₀s, hRP₀, hconf₀, hl₀x⟩ := writtenBy_iff.mp hW₀
  obtain ⟨hj'n, hj'l, hv₀, hq', hq's, hRP, hconf, hlx⟩ := writtenBy_iff.mp hW
  have ha1 : 1 ≤ a.slot := by omega
  have hqs : q'.slot = a.slot - 1 := by omega
  have hq₀s' : q₀.slot = a.slot - 1 := by omega
  have hg : g ≤ 4 * r.1.ΔAC * (a.slot - 1 : Nat) :=
    hgσ.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast (show σ ≤ a.slot - 1 by omega))
      (by linarith))
  -- the voter's lock was written by an optimistic read: a regular read of its slot is after
  -- the cast
  have hko₀ : q₀.kind = .optimistic := by
    rcases Compat.confirms_iff.mp hconf₀ with ⟨hkr, -⟩ | ⟨hko, -⟩
    · exfalso
      obtain ⟨-, -, -, -, A₂, hR, -⟩ := Family.regular_event hv w₀ hq₀ hkr
      have htime := (AC.regTally_iff.mp hR).1
      change q₀.time = 4 * r.1.ΔAC * ((q₀.slot + 1 : Nat) : Int) + 2 * r.1.ΔAC at htime
      have ht₀ := (tally_frame_retained r.2 (show r.2.ExecutionValid from hv) w₀ j₀ hj₀l q₀
        hq₀).1
      have hle : r.2.cutTime (j₀ + 1) ≤ r.2.cutTime (j + 1) := cutTime_le hv (by omega) hjl1
      have hsl : q₀.slot + 1 = a.slot := by omega
      rw [hsl] at htime
      change r.2.cutTime (j + 1) ≤ _ at hhi
      linarith
    · exact hko
  obtain ⟨hquo₀, hsupp₀⟩ := optimistic_quorum hko₀ hconf₀
  -- the cast's views
  obtain ⟨A', hA'⟩ := castState_of_tally hv hq hqa
  obtain ⟨⟨hLH, -, -, -⟩, -, has, -, -, -, -, hAH, -⟩ := castState_iff.mp hA'
  have hs0 : (params (Reads.atCut r (r.2.key a.signer) j)).slot q.time ≠ 0 := by
    rw [← has]; omega
  have hF : Goldilocks.AC.freeze (params (Reads.atCut r (r.2.key a.signer) j))
      ((params (Reads.atCut r (r.2.key a.signer) j)).slot q.time) =
      4 * r.1.ΔAC * (a.slot - 1 : Nat) + 3 * r.1.ΔAC := by
    rw [← has]
    unfold Goldilocks.AC.freeze
    rw [show ((a.slot : Nat) : Int) - 1 = ((a.slot - 1 : Nat) : Int) by omega]
    rfl
  have held_of_pooled : ∀ c : HeadVote (Fintype.card V), c.slot = a.slot - 1 →
      (∃ u, u < 4 * r.1.ΔAC * (a.slot - 1 : Nat) + 3 * r.1.ΔAC ∧
        (c, u) ∈ (Reads.atCut r (r.2.key a.signer) j).node.ac.heads) →
      c ∈ (AC.views (params (Reads.atCut r (r.2.key a.signer) j)) A' q.frame q.time
        false).held := by
    intro c hcs ⟨u, hu, hm⟩
    exact views_held_of_frozen hs0 (by rw [hcs, has]) ⟨u, hF ▸ hu, hLH hm⟩
  -- an honest optimistic read's supporter is held in the views, or its seat holds two ballots
  have relay : ∀ (v' : V) (i : Nat) (Q' : Tally (Fintype.card V)), i < r.2.events.length →
      r.2.point.HonestAt v' (r.2.cutTime (i + 1)) → Q' ∈ Reads.talliesAt r v' i →
      Q'.kind = .optimistic → Q'.slot = a.slot - 1 → ∀ c ∈ Q'.heads.support,
      c ∈ (AC.views (params (Reads.atCut r (r.2.key a.signer) j)) A' q.frame q.time
        false).held ∨ ∃ d₁ d₂ : HeadVote (Fintype.card V), d₁ ≠ d₂ ∧
        d₁ ∈ (AC.views (params (Reads.atCut r (r.2.key a.signer) j)) A' q.frame q.time
          false).held ∧
        d₂ ∈ (AC.views (params (Reads.atCut r (r.2.key a.signer) j)) A' q.frame q.time
          false).held ∧ d₁.signer = c.signer ∧ d₂.signer = c.signer := by
    intro v' i Q' hi hv' hQ' hk hQs c hc
    obtain ⟨hcs, hrel⟩ := optSupporter_relayed hv hnet ha hjz hi hv' hQ' hk hQs ha1 hg hc
    rcases hrel with hpool | ⟨c₁, c₂, h12, -, -, hk1, hk2, hs1, hs2, hp1, hp2⟩
    · exact Or.inl (held_of_pooled c hcs hpool)
    · exact Or.inr ⟨c₁, c₂, h12, held_of_pooled c₁ (hs1.trans hcs) hp1,
        held_of_pooled c₂ (hs2.trans hcs) hp2, hk1, hk2⟩
  -- the committee
  have hcard : (r.2.sel (.c1 (a.slot - 1))).card = min (Fintype.card V) ep.headSeats := by
    have h := (show r.2.ExecutionValid from hv).selValid (.c1 (a.slot - 1))
    change (r.2.sel (.c1 (a.slot - 1))).card = min ep.headSeats (Fintype.card V) at h
    rw [h, min_comm]
  have hta := (emittedAt_time hv ha).1
  have hhalf := committeeHonestHalf_iff.mp hCH (a.slot - 1) (by omega) (by
    have h1 : ((a.slot - 1 : Nat) : Int) = (a.slot : Int) - 1 := by omega
    rw [h1]; linarith)
  have hO₀ : (optimisticSupporters q₀ x₀).image Ballot.signer ⊆ r.2.sel (.c1 (a.slot - 1)) := by
    intro k hk
    obtain ⟨c, hcm, rfl⟩ := Finset.mem_image.mp hk
    have h := hRP₀.seated hv c (Finset.mem_union_right _ (hsupp₀ c hcm).1)
    rwa [hq₀s'] at h
  -- a shared ballot of the two reads
  obtain ⟨c, hcl, hc₀⟩ : ∃ c : HeadVote (Fintype.card V),
      RunExtends r l.target c.target ∧ RunExtends r x₀ c.target := by
    rcases Compat.confirms_iff.mp hconf with ⟨hkreg, -⟩ | ⟨hkopt, -⟩
    · -- a regular writer: its score set at the fast node meets the optimistic quorum
      obtain ⟨f, x', hlf, hfx, hc', hCf, -, -⟩ := fastWriter_iff.mp hFW hkreg hlfast
      have hgc : Confirmation.getConfirmation q'.frame q'.slot q'.heads = some x' := by
        rcases Compat.confirms_iff.mp hc' with ⟨-, h⟩ | ⟨h, -⟩
        · exact h
        · rw [hkreg] at h; cases h
      have hRR : RegularRead r v₀ j' q' l.slot x' :=
        regularRead_iff.mpr ⟨hj'l, hv₀, hq', hkreg, hq's, hq's ▸ hgc⟩
      have hj'z : evtTime r j' ≤ z :=
        (cutTime_le hv (Nat.succ_le_of_lt hj'n) hnl).trans hnz
      have hg' : g ≤ 4 * r.1.ΔAC * l.slot :=
        hgσ.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hσl) (by linarith))
      have hMR := regularRead_holds_castView hv hD (A := A') (w := q) hRR hj'z hg' ha hls has hAH
      obtain ⟨Sf, hSf, hSfm⟩ := score_set q'.heads (Extends q'.frame f)
      have hSfsel : Sf ⊆ r.2.sel (.c1 (a.slot - 1)) := by
        intro k hk
        obtain ⟨b, hb, rfl, -⟩ := hSfm k hk
        have h := hRP.seated hv b (Finset.mem_union_left _ hb)
        rwa [hqs] at h
      have hCf' : min (Fintype.card V) ep.headSeats ≤
          2 * q'.heads.score (Extends q'.frame f) := hCf
      obtain ⟨k, hkS, hkO⟩ := inter_half_quorum _ Sf _ hcard hSfsel hO₀ (by omega) (by omega)
        hquo₀
      obtain ⟨b, hb, hbk, -, hbf, hbu⟩ := hSfm k hkS
      obtain ⟨c₀, hc₀m, hc₀k⟩ := Finset.mem_image.mp hkO
      have toR : ∀ d ∈ (AC.views (params (Reads.atCut r (r.2.key a.signer) j)) A' q.frame q.time
          false).held, d.signer = k → d = b := by
        intro d hd hdk
        rcases holdsOrEquivocates_iff.mp (hMR d hd) with h | ⟨a₁, ha₁, a₂, ha₂, h12, -, -, hs1,
          hs2, -, -⟩
        · exact hbu d h hdk
        · exact absurd ((hbu a₁ ha₁ (hs1.trans hdk)).trans (hbu a₂ ha₂ (hs2.trans hdk)).symm) h12
      have hc₀b : c₀ = b := by
        rcases relay w₀ j₀ q₀ hj₀l hw₀ hq₀ hko₀ hq₀s' c₀ (hsupp₀ c₀ hc₀m).1 with
          h | ⟨d₁, d₂, h12, hd₁, hd₂, hs1, hs2⟩
        · exact toR c₀ h hc₀k
        · exact absurd ((toR d₁ hd₁ (hs1.trans hc₀k)).trans
            (toR d₂ hd₂ (hs2.trans hc₀k)).symm) h12
      exact ⟨b, runExtends_trans hlf (runExtends_of_tally hv hj'l hv₀ hq' hbf),
        hc₀b ▸ runExtends_of_tally hv hj₀l hw₀ hq₀ (hsupp₀ c₀ hc₀m).2⟩
    · -- an optimistic writer: the two quorums share a seat honest at the horizon
      obtain ⟨hquo, hsupp⟩ := optimistic_quorum hkopt hconf
      have hOl : (optimisticSupporters q' x).image Ballot.signer ⊆
          r.2.sel (.c1 (a.slot - 1)) := by
        intro k hk
        obtain ⟨c, hcm, rfl⟩ := Finset.mem_image.mp hk
        have h := hRP.seated hv c (Finset.mem_union_right _ (hsupp c hcm).1)
        rwa [hqs] at h
      obtain ⟨k, hk1, hk2, hkF⟩ := inter_two_quorums _ _ _ _ hcard hOl hO₀ hquo hquo₀ hhalf
      obtain ⟨c₁, hc₁m, rfl⟩ := Finset.mem_image.mp hk1
      obtain ⟨c₂, hc₂m, hc₂k⟩ := Finset.mem_image.mp hk2
      have hkh : r.2.point.HonestAt (r.2.key c₁.signer) r.2.horizon := by
        by_contra h
        exact hkF (Finset.mem_filter.mpr ⟨hOl hk1, h⟩)
      have inM : ∀ c : HeadVote (Fintype.card V), c.signer = c₁.signer →
          (c ∈ (AC.views (params (Reads.atCut r (r.2.key a.signer) j)) A' q.frame q.time
            false).held ∨ ∃ d₁ d₂ : HeadVote (Fintype.card V), d₁ ≠ d₂ ∧
            d₁ ∈ (AC.views (params (Reads.atCut r (r.2.key a.signer) j)) A' q.frame q.time
              false).held ∧
            d₂ ∈ (AC.views (params (Reads.atCut r (r.2.key a.signer) j)) A' q.frame q.time
              false).held ∧ d₁.signer = c.signer ∧ d₂.signer = c.signer) →
          c ∈ (AC.views (params (Reads.atCut r (r.2.key a.signer) j)) A' q.frame q.time
            false).held := by
        intro c hcs h
        rcases h with h | ⟨d₁, d₂, h12, hd₁, hd₂, hs1, hs2⟩
        · exact h
        · exact (h12 (views_honest_unique hv ha hA' hd₁ hd₂ (hs2.trans hs1.symm)
            (by rw [hs1, hcs]; exact hkh)).symm).elim
      have h1M := inM c₁ rfl (relay v₀ j' q' hj'l hv₀ hq' hkopt hqs c₁ (hsupp c₁ hc₁m).1)
      have h2M := inM c₂ hc₂k (relay w₀ j₀ q₀ hj₀l hw₀ hq₀ hko₀ hq₀s' c₂ (hsupp₀ c₂ hc₂m).1)
      have he : c₂ = c₁ := views_honest_unique hv ha hA' h1M h2M hc₂k hkh
      exact ⟨c₁, runExtends_trans hlx (runExtends_of_tally hv hj'l hv₀ hq' (hsupp c₁ hc₁m).2),
        he ▸ runExtends_of_tally hv hj₀l hw₀ hq₀ (hsupp₀ c₂ hc₂m).2⟩
  refine ⟨c.target, ?_, runExtends_trans hl₀x hc₀⟩
  have h := runExtends_pending_of_anc (honestChildBinds hv hnc) hP
    (Relation.ReflTransGen.refl : Goldilocks.Anc (HonestBlocks r) P P) l.target.status
  rw [hPr] at h ⊢
  exact runExtends_trans h hcl

/-- **`FirstTransferLocks` from the carried locks' writers**, under the committee bound from `σ`
in a drained run: each carried lock is fast with a writing read (`WrittenBy`, `FastWriter`). An
old same-slot lock meets the carried lock's writer (`firstTransfer_sameSlot_common`), so both
are below a common node; no read of the carried lock's slot happens in the cast event. -/
theorem firstTransferLocks_of_writers (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR : Time} {u : Nat} {z : Time}
    (hD : DrainedAt ep r g aR u z) {σ : Nat} (hCH : CommitteeHonestHalf r σ)
    (hgσ : g ≤ 4 * r.1.ΔAC * σ) {Q : Lock → Nat → Prop} (hσ : ∀ l n, Q l n → σ ≤ l.slot)
    (hQn : ∀ l n, Q l n → n ≤ r.2.events.length ∧ r.2.cutTime n ≤ z)
    (hW : ∀ l n, Q l n → l.fast = true ∧
      ∃ v j q x, WrittenBy r l n v j q x ∧ FastWriter r l v j q) :
    FirstTransferLocks r z Q := by
  refine firstTransferLocks_iff.mpr ?_
  intro l n hl P hP hPr a j ha hjz hls _ _ _ _ q hq hqa hqh A _ _ hlocks l' hl' hsl'
  obtain ⟨hlfast, v₀, j', q', x, hWr, hFW⟩ := hW l n hl
  obtain ⟨hnl, hnz⟩ := hQn l n hl
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hjl1 : j + 1 ≤ r.2.events.length := emittedAt_lt_length hv ha
  obtain ⟨-, hct, hlo, hhi⟩ := head_cast_sends hv hq hqa
  have hvh : r.2.point.HonestAt (r.2.key a.signer) (r.2.cutTime (j + 1)) := by
    change r.2.point.HonestAt (r.2.key a.signer) (evtTime r j)
    rw [hct]
    exact hqh
  have hsubH := store_subset_honestBlocks hv hjl1 hvh
  have toRun : ∀ {x y : Node}, LocalExtends (Reads.atCut r (r.2.key a.signer) (j + 1)) x y →
      RunExtends r x y :=
    fun hxy => runExtends_of_local hsubH (hsubH (Goldilocks.Store.cache_invariants _ _ _ _
      (AC.nodeChain_iff.mp (Family.nodeChain_atCut r _ (j + 1))).1).1) hxy
  rcases hlocks l' hl' with ⟨l₀, hl₀, hs₀, -, -, hx₀⟩ | ⟨q'', hq'', hqs'', -, ⟨x'', hc'', -⟩, -⟩
  · obtain ⟨d, hPd, hl₀d⟩ := firstTransfer_sameSlot_common hv hnc hD hCH hgσ (hσ l n hl) hnl hnz
      hWr hFW hlfast hP hPr ha hjz hls hq hqa hqh hl₀ (hs₀.trans hsl')
    exact nodesComparable_of_common hv hnc hPd (runExtends_trans (toRun hx₀) hl₀d)
  · -- a read of the carried lock's slot is not in the cast event
    exfalso
    have ht := (tally_frame_retained r.2 (show r.2.ExecutionValid from hv) _ j (by omega) q''
      hq'').1
    have hsl : q''.slot + 1 = a.slot := by omega
    change r.2.cutTime (j + 1) ≤ _ at hhi
    change _ ≤ r.2.cutTime (j + 1) at hlo
    rcases Compat.confirms_iff.mp hc'' with ⟨hkr, -⟩ | ⟨hko, -⟩
    · obtain ⟨-, -, -, -, A₂, hR, -⟩ := Family.regular_event hv _ hq'' hkr
      have htime := (AC.regTally_iff.mp hR).1
      change q''.time = 4 * r.1.ΔAC * ((q''.slot + 1 : Nat) : Int) + 2 * r.1.ΔAC at htime
      rw [hsl] at htime
      linarith
    · obtain ⟨-, htime, -⟩ := AC.optTally_iff.mp (optimistic_event hv _ hq'' hko)
      have h1 : r.2.cutTime (j + 1) < 4 * r.1.ΔAC * (q''.slot : Nat) + 2 * r.1.ΔAC := by
        rw [← ht]; exact htime
      have h2 : ((a.slot : Nat) : Int) = ((q''.slot : Nat) : Int) + 1 := by omega
      rw [h2] at hlo
      linarith

/-- **`FirstTransferLocks` for the high joint locks held by `z`** in a drained run, with
`σ = slot(g) + 3` and the committee bound from `σ` (`firstTransferLocks_of_writers` with
`jointLock_writer_fast`). -/
theorem firstTransferLocks_high (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR : Time} {u : Nat} {z : Time}
    (hD : DrainedAt ep r g aR u z)
    (hF : CommitteeHonestHalf r ((g / (4 * r.1.ΔAC)).toNat + 3)) :
    FirstTransferLocks r z (fun l n =>
      HighLock r ((g / (4 * r.1.ΔAC)).toNat + 3) (resetHeight r g) l n ∧
        n ≤ r.2.events.length ∧ r.2.cutTime n ≤ z) := by
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  refine firstTransferLocks_of_writers hv hnc hD hF (g_le_floor g _ (by linarith))
    (fun _ _ h => jointLock_slot_ge (highLock_iff.mp h.1).1) (fun _ _ h => h.2)
    (fun l n h => ?_)
  have hJ := (highLock_iff.mp h.1).1
  obtain ⟨v, j, q, x, hWr, -, hFW⟩ := jointLock_writer_fast hv hJ
  refine ⟨?_, v, j, q, x, hWr, hFW⟩
  rcases jointLock_iff.mp hJ with h | ⟨_, _, _, _, _, _, _, _, _, _, _, hf, _⟩
  · obtain ⟨-, -, -, -, hf, -⟩ := honestFastLock_iff.mp h
    exact hf
  · exact hf

/-- **`JointCarryStep` from the attestation rows** (`jointCarryStep_of_rows` with
`firstTransferLocks_high`). -/
theorem jointCarryStep_of_rowSources (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g : Time}
    (hRows : ∀ aR u z, DrainedAt ep r g aR u z →
      CommitteeHonestHalf r ((g / (4 * r.1.ΔAC)).toNat + 3) → CastRowSources r g z
        (fun l n => HighLock r ((g / (4 * r.1.ΔAC)).toNat + 3) (resetHeight r g) l n ∧
          n ≤ r.2.events.length ∧ r.2.cutTime n ≤ z)) :
    JointCarryStep r (resetHeight r g) ((g / (4 * r.1.ΔAC)).toNat + 3) g :=
  jointCarryStep_of_rows hv hnc hRows fun _ _ _ hD hF => firstTransferLocks_high hv hnc hD hF

end Consensus.EpbsGoldilocks

end
