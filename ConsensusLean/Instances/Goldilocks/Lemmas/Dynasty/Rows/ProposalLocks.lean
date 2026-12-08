module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.ProposalOrigin
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedVoteCalls
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedLocalFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.Coherence
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.UnanimousStep
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Native proposal chronology and stored locks

Slot-start votes follow the selected proposer's actual proposal call. An earlier
optimistic selection therefore contains only validators faulty at the proposal
cut, contradicting its committee budget. The stock AC kernels then bound the
stored lock labels and compare high locks with the preceding unanimous batch.
-/

namespace Consensus.Goldilocks.Dynasty
open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)
open Consensus.Goldilocks.Dynasty.Simulation
variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

/-- Every native slot-start vote strictly follows that slot's actual proposal call. -/
theorem projected_slot_vote_after_proposal (hv : rho.ExecutionValid)
    (proposer : Nat → Fin (Fintype.card V))
    (dg : Digest (List (FG.Att (Fintype.card V))) (AC.Payload (Fintype.card V)))
    {p y : Fin (Fintype.card V)} {i j s : Nat}
    {lp l : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    {em : AC.Em (S.params (pubOf E) hn) (List (FG.Att (Fintype.card V)))}
    (hc : (projectedTrace S epochOf rho hn).projAC.CallAt p i lp)
    (hp : lp.call = .proposal)
    (hti : (projectedTrace S epochOf rho hn).time i = (S.params (pubOf E) hn).ts s)
    (hcj : AC.CastAt (projectedTrace S epochOf rho hn).projAC y j l em)
    (htj : (projectedTrace S epochOf rho hn).time j = (S.params (pubOf E) hn).ts s) :
    i < j := by
  by_contra! hji
  have hcp := hc
  rw [projectedTrace_projAC] at hcp
  have hcj' := hcj
  rw [projectedTrace_projAC] at hcj'
  have htip : (nativeACTrace S epochOf rho hn).time i = (S.params (pubOf E) hn).ts s := by
    rw [nativeACTrace_time_eq, ← projectedTrace_time]
    exact hti
  have htjp : (nativeACTrace S epochOf rho hn).time j = (S.params (pubOf E) hn).ts s := by
    rw [nativeACTrace_time_eq, ← projectedTrace_time]
    exact htj
  obtain ⟨b, t, hb, hbi, hib, hbt⟩ :=
    nativeACTrace_proposal_tick_origin S epochOf rho hn hv hcp hp
  have hts : t = (S.params (pubOf E) hn).ts s := hbt.symm.trans htip
  rw [hts] at hb
  obtain ⟨a, r, hs, he, hsel, hr⟩ :=
    nativeACTrace_proposal_scheduled S epochOf rho hn hv hcp hp
  have hrs : r = s := by
    have ht := hr.symm.trans htip
    have hΔ := (S.params (pubOf E) hn).toParams.hΔ
    change 4 * (S.params (pubOf E) hn).Δ * (r : Int) =
      4 * (S.params (pubOf E) hn).Δ * (s : Int) at ht
    exact_mod_cast mul_left_cancel₀ (mul_pos (by decide) hΔ).ne' ht
  subst r
  obtain ⟨g, tag, hg⟩ := projectedTrace_grouped S epochOf rho hn hv proposer dg
    (Compose.projAC_callAt.mp hcj.1)
  rw [htj] at hg
  have hpublic : (S.params (pubOf E) hn).toParams.IsPublic
      ((S.params (pubOf E) hn).ts s) := by
    exact ⟨4 * (s : Int), by simp only [AC.ACParams.ts]; ring⟩
  obtain ⟨a, off, ea, ha, hga, hta, hphase, hlen⟩ := nativeTrace_group_phase S epochOf rho hn
    (projectedTrace S epochOf rho hn) (projectedTrace_node S epochOf rho hn)
    (projectedTrace_time S epochOf rho hn) (projectedTrace_event S epochOf rho hn)
    (projectedTrace_pos S epochOf rho hn) (projectedTrace_label S epochOf rho hn)
    proposer dg hv hpublic hg.1
  have hab : a ≤ b := by
    by_contra! h
    have hm := nativeCutMap_mono S epochOf rho hn (Nat.succ_le_of_lt h)
    change nativeCutMap S epochOf rho hn (b + 1) ≤ nativeCutMap S epochOf rho hn a at hm
    have hgj : g ≤ j := hg.2.1
    omega
  have hph : tag.phase ≤ 1 := by
    rw [← hphase]
    rcases hab.lt_or_eq with h | rfl
    · have ho := NodeAsChainShape.CanonicalTrace.keyLe_of_lt rho hv ha hb h
      rcases ho with ho | ⟨_, ho⟩
      · change ea.time < (S.params (pubOf E) hn).ts s at ho
        rw [hta] at ho
        exact (lt_irrefl _ ho).elim
      · exact ho
    · cases ha.symm.trans hb
      exact le_rfl
  obtain ⟨B, a, hblock, _, hysel, _, _⟩ :=
    nativeACTrace_slot_vote_in_early_group S epochOf rho hn hv proposer dg hcj' htjp hg hph
  have hyp : y = p := by
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (proposer_selection_card S epochOf rho hn hv s)
    rw [hw, Finset.mem_singleton] at hysel hsel
    exact hysel.trans hsel.symm
  subst y
  exact (not_lt_of_ge hji) (projected_proposal_before_block S epochOf rho hn hv hcj.1 hc hp
    (htj.trans hti.symm) ⟨B, hblock⟩)

/-- No historically honest native optimistic write precedes its slot's proposal. -/
theorem projected_proposal_no_optimistic (hv : rho.ExecutionValid)
    (proposer : Nat → Fin (Fintype.card V))
    (dg : Digest (List (FG.Att (Fintype.card V))) (AC.Payload (Fintype.card V)))
    {H : Time → Set (Fin (Fintype.card V))} {acini}
    (hac : AC.Growing.ACRun proposer (projectedTrace S epochOf rho hn).projAC H
      ((projectedTrace S epochOf rho hn).HonestBlocksAt H) acini)
    {K : AC.CommitteeDict (Fintype.card V)}
    (hPK : AC.CommitteePAt K (projectedTrace S epochOf rho hn).projAC H)
    {p : Fin (Fintype.card V)} {i s : Nat}
    {lp : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (hc : (projectedTrace S epochOf rho hn).projAC.CallAt p i lp)
    (hp : lp.call = .proposal)
    (hti : (projectedTrace S epochOf rho hn).time i = (S.params (pubOf E) hn).ts s)
    (hf : 2 * (K.committee s ∩ (H ((projectedTrace S epochOf rho hn).time i))ᶜ).ncard <
      (S.params (pubOf E) hn).committeeSize) :
    ∀ x k, x ∈ H ((projectedTrace S epochOf rho hn).time k) → k < i → ∀ C CV,
      ¬ AC.OptimisticLockAt (projectedTrace S epochOf rho hn).projAC x k s C CV := by
  intro x k hx hki C CV hop
  have hr := hac.upTo (hac.localRun.time_nonneg k)
  obtain ⟨ell, A, hpt, hslot, hsel, hCV⟩ := hop
  have h34 := AC.optimisticSelect_pass hsel
  rw [hslot] at h34
  have hnoH : AC.optimisticVoters (S.params (pubOf E) hn) A ell.frame s C ⊆
      (H ((projectedTrace S epochOf rho hn).time i))ᶜ := by
    rintro u ⟨v, hvp, rfl, _⟩ hu
    have hxu : v.val ∈ H ((projectedTrace S epochOf rho hn).time k) :=
      hac.localRun.antitone (hac.localRun.time_mono hki.le) hu
    obtain ⟨hvs, j, hjk, e, hvote, he⟩ := AC.optimisticPoint_pool_voteU hr.toU hx
      ((AC.upTo_optimisticPoint hac.localRun.time_mono).mpr ⟨le_rfl, hpt⟩) hvp hxu
    obtain ⟨hjt, hvote⟩ := AC.upTo_voteAt.mp hvote
    obtain ⟨ellj, hcj⟩ := hvote
    have hy : v.val ∈ H ((projectedTrace S epochOf rho hn).time j) :=
      hac.localRun.antitone hjt hxu
    have hrj := hac.upTo (hac.localRun.time_nonneg j)
    have hslj := (AC.castAt_specU hrj.localRun.toU hy
      (AC.upTo_castAt.mpr ⟨le_rfl, hcj⟩)).2.1.symm.trans
      ((congrArg AC.Vote.slot he).trans hvs)
    change (S.params (pubOf E) hn).slot ((projectedTrace S epochOf rho hn).time j) = s at hslj
    have htj : (projectedTrace S epochOf rho hn).time j = (S.params (pubOf E) hn).ts s := by
      apply le_antisymm
      · exact (hac.localRun.time_mono (hjk.trans hki.le)).trans hti.le
      · exact (AC.ts_le_iff_le_slot _ (hac.localRun.time_nonneg j) _).mpr
          (by change (s : Int) ≤ ((S.params (pubOf E) hn).slot
                ((projectedTrace S epochOf rho hn).time j) : Int)
              rw [hslj])
    have hij := projected_slot_vote_after_proposal S epochOf rho hn hv proposer dg hc hp hti hcj htj
    omega
  have hsub : AC.optimisticVoters (S.params (pubOf E) hn) A ell.frame s C ⊆
      K.committee s ∩ (H ((projectedTrace S epochOf rho hn).time i))ᶜ := by
    intro u hu
    refine ⟨?_, hnoH hu⟩
    obtain ⟨v, hv, rfl, _⟩ := hu
    exact hPK.2 x k ell A hx hpt s v hv
  have := Set.ncard_le_ncard hsub (Set.toFinite _)
  omega

/-- Native proposal chronology discharges the no-optimistic lock-label premise. -/
theorem projected_proposal_locks_slot (hv : rho.ExecutionValid)
    (proposer : Nat → Fin (Fintype.card V))
    (dg : Digest (List (FG.Att (Fintype.card V))) (AC.Payload (Fintype.card V)))
    {H : Time → Set (Fin (Fintype.card V))} {acini}
    (hac : AC.Growing.ACRun proposer (projectedTrace S epochOf rho hn).projAC H
      ((projectedTrace S epochOf rho hn).HonestBlocksAt H) acini)
    {K : AC.CommitteeDict (Fintype.card V)}
    (hPK : AC.CommitteePAt K (projectedTrace S epochOf rho hn).projAC H)
    {p : Fin (Fintype.card V)} {i s : Nat}
    (hh : p ∈ H ((projectedTrace S epochOf rho hn).time i))
    {lp : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (hc : (projectedTrace S epochOf rho hn).projAC.CallAt p i lp)
    (hp : lp.call = .proposal)
    (hti : (projectedTrace S epochOf rho hn).time i = (S.params (pubOf E) hn).ts s)
    (hf : 2 * (K.committee s ∩ (H ((projectedTrace S epochOf rho hn).time i))ᶜ).ncard <
      (S.params (pubOf E) hn).committeeSize) :
    ∀ l ∈ ((projectedTrace S epochOf rho hn).projAC.state p i).locks, l.slot < s := by
  apply Healing.Growing.UnanimousStep.proposal_locks_slot_atWith hac hh hti
  intro k hki C CV
  exact projected_proposal_no_optimistic S epochOf rho hn hv proposer dg hac hPK hc hp hti hf p k
    (hac.localRun.antitone (hac.localRun.time_mono hki.le) hh) hki C CV

/-- A preceding unanimous batch controls native proposal high locks without a chronology premise. -/
theorem projected_proposal_high_locks_compatible (hv : rho.ExecutionValid)
    (proposer : Nat → Fin (Fintype.card V))
    (dg : Digest (List (FG.Att (Fintype.card V))) (AC.Payload (Fintype.card V)))
    {H : Time → Set (Fin (Fintype.card V))} {acini}
    (hac : AC.Growing.ACRun proposer (projectedTrace S epochOf rho hn).projAC H
      ((projectedTrace S epochOf rho hn).HonestBlocksAt H) acini)
    {K : AC.CommitteeDict (Fintype.card V)}
    (hPK : AC.CommitteePAt K (projectedTrace S epochOf rho hn).projAC H)
    {p : Fin (Fintype.card V)} {i m : Nat}
    (hh : p ∈ H ((projectedTrace S epochOf rho hn).time i))
    {lp : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (hc : (projectedTrace S epochOf rho hn).projAC.CallAt p i lp)
    (hp : lp.call = .proposal)
    (hti : (projectedTrace S epochOf rho hn).time i = (S.params (pubOf E) hn).ts (m + 1 : Nat))
    (hf : 2 * (K.committee m ∩ (H ((projectedTrace S epochOf rho hn).time i))ᶜ).ncard <
      (S.params (pubOf E) hn).committeeSize)
    (hf1 : 2 * (K.committee (m + 1) ∩ (H ((projectedTrace S epochOf rho hn).time i))ᶜ).ncard <
      (S.params (pubOf E) hn).committeeSize)
    {X : AC.Blk (Fintype.card V) (List (FG.Att (Fintype.card V)))}
    (hG : ∀ x j e, x ∈ H ((projectedTrace S epochOf rho hn).time j) →
      AC.VoteAt (projectedTrace S epochOf rho hn).projAC x j e →
      (projectedTrace S epochOf rho hn).time j ≤ (projectedTrace S epochOf rho hn).time i →
      e.msg.slot = m → AC.VoteExtends ((projectedTrace S epochOf rho hn).HonestBlocksAt
          H) e.msg X) :
    AC.HighLocksCompatible ((projectedTrace S epochOf rho hn).HonestBlocksAt H)
      ((projectedTrace S epochOf rho hn).projAC.state p i) ((projectedTrace S epochOf rho hn).time
          i) m X := by
  apply Healing.Growing.UnanimousStep.proposal_high_locks_compatible_atWith hac hPK hh hti
    ?_ hf hG
  intro k hki C CV
  exact projected_proposal_no_optimistic S epochOf rho hn hv proposer dg hac hPK hc hp hti hf1 p k
    (hac.localRun.antitone (hac.localRun.time_mono hki.le) hh) hki C CV

end Consensus.Goldilocks.Dynasty
end
