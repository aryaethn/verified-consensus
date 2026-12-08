module
public import ConsensusLeanTest.EpbsGoldilocks.G5Rejection.Counterexample
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ProposerTally
public import ConsensusLeanTest.EpbsGoldilocks.MultiNode.WaitingNode
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Economics

@[expose] public section

/-! # ePBS Goldilocks M2 (lane W2): premise bundles

Joint satisfiability of the premises of the economic and availability claims, one bundle per
claim, and the exact blocking conjunct where a bundle cannot exist.

* `laterProposal_premises_force_avail`: **the replaced G5(b) s+2 statement was vacuous.**
  Validity, `Admissible`, the proposal, the honest proposer's tally, a viable `B` and
  `dom ⟨B, FULL⟩` already imply `avail (payloadId B) t`, so the premise `¬ avail (payloadId B) t`
  of that statement contradicts the others (`laterProposal_premises_unsat`):
  FULL in the recorded domain needs the proposer's own sample, `SampleSound` makes it available
  at its receipt and `ServiceR` keeps it available to the proposal time.
* `g5a_bundle`: the premises of G5(a) (`ConfirmedFullAncestorsAvailable`) hold together in the run
  `G5Rejection.R3` with the four-clause `Admissible`, for the availability `avail5a` of `B`'s
  payload from the receipt of its envelope on. The confirmed FULL edge is imported through FG. -/

namespace Consensus.EpbsGoldilocks.MultiNode.Bundles

open Goldilocks Model

section Later

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

/-- The conjuncts of G5(b) (s+2) other than the unavailability premise already imply
availability of `B`'s payload at the proposal time. The premises `dom ⟨B, EMPTY⟩`, `¬ Extends`,
the held-vote, fault-bound and honest-vote premises are not needed. -/
theorem laterProposal_premises_force_avail (r : (epbsSystem ep V).Run)
    (avail : PayloadId → Time → Prop) (hv : (epbsSystem ep V).Valid r)
    (hAdm : Admissible ep r avail) (i : Nat) (B C : Beacon (Fintype.card V))
    (hC : Proposed ep r i C) (hslot : B.slot + 2 ≤ C.slot)
    (q : Tally (Fintype.card V)) (hq : q ∈ Reads.talliesAt r (r.2.key C.proposer) i)
    (hk : q.kind = .proposer) (anchor : Node) (dom : Node → Prop)
    (hd : q.walkDomain = some (anchor, dom))
    (honest : r.2.point.HonestAt (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot))
    (hB : B ∈ q.frame.viableTree q.frame.tree) (hf : dom ⟨B.root, .full⟩) :
    avail (payloadId B) (4 * r.1.ΔAC * C.slot) := by
  obtain ⟨τ, hτ⟩ := proposed_domain_sample hC (by omega) q hq hk anchor dom hd hB hf
  exact proposal_sample_available hv hC hAdm.relayed honest hτ

/-- **The replaced G5(b) (s+2) statement had jointly unsatisfiable premises.** No run,
availability, proposal, tally and beacon meet every one of them: the blocking conjunct is
`¬ avail (payloadId B) t` against `dom ⟨B, FULL⟩` (`laterProposal_premises_force_avail`). -/
theorem laterProposal_premises_unsat : ¬ ∃ (r : (epbsSystem ep V).Run)
    (avail : PayloadId → Time → Prop) (i : Nat) (B C : Beacon (Fintype.card V))
    (q : Tally (Fintype.card V)) (anchor : Node) (dom : Node → Prop),
    (epbsSystem ep V).Valid r ∧ ¬ (epbsSystem ep V).Excuse r ∧ Admissible ep r avail ∧
    Proposed ep r i C ∧ B.slot + 2 ≤ C.slot ∧
    q ∈ Reads.talliesAt r (r.2.key C.proposer) i ∧ q.kind = .proposer ∧
    q.walkDomain = some (anchor, dom) ∧
    r.2.point.HonestAt (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot) ∧
    B ∈ q.frame.viableTree q.frame.tree ∧ dom ⟨B.root, .full⟩ ∧ dom ⟨B.root, .empty⟩ ∧
    ¬ avail (payloadId B) (4 * r.1.ΔAC * C.slot) := by
  rintro ⟨r, avail, i, B, C, q, anchor, dom, hv, -, hAdm, hC, hslot, hq, hk, hd, honest, hB, hf,
    -, hna⟩
  exact hna (laterProposal_premises_force_avail r avail hv hAdm i B C hC hslot q hq hk anchor dom
    hd honest hB hf)

end Later

section G5a

open G5Rejection

/-- `B`'s payload is available from the receipt of its envelope at `16`. -/
def avail5a (b : PayloadId) (t : Time) : Prop := b = oId ∧ 16 ≤ t

theorem payloadId_bB : payloadId bB = oId := rfl

theorem obs_cut (i : Nat) :
    ∀ e ∈ (run3.stateBefore i 0).st.node.ac.observations, e = (oId, 16) := by
  rcases i with _ | _ | _ | i
  · intro e he; cases he
  · rw [sb1, Function.update_self, inv_L1.obs]; intro e he; cases he
  · rw [tinv2.1.obs]; intro e he; cases he
  · rw [sb_late, inv3.obs]; intro e he; exact List.mem_singleton.1 he

theorem sampleSound5a : SampleSound R3 avail5a := by
  intro v i _ hh b τ hs
  obtain rfl : v = 0 := honest_eq_zero hh
  have := obs_cut i _ hs
  simp only [Prod.mk.injEq] at this
  obtain ⟨rfl, rfl⟩ := this
  exact ⟨rfl, le_rfl⟩

theorem serviceR5a : ServiceR R3 avail5a := by
  refine ⟨?_, fun _ _ _ h htu _ => ⟨h.1, h.2.trans htu⟩, ?_⟩
  · intro v B P o t _ _ _ hrel hm _
    rcases releases_fwd hrel with h | ⟨_, h | ⟨_, h⟩⟩ <;>
      exact absurd (h.symm.trans hm) (by intro h; cases h)
  · intro B P e₀ t v w _ ha _
    dsimp only
    intro _ _ hd _ _
    exfalso
    have h16 := ha.2
    have hH : run3.horizon = 16 := rfl
    have hΔ : env3.ΔAC = 1 := rfl
    rw [hH, hΔ] at hd
    have hm : t ≤ max t w := le_max_left _ _
    generalize max t w = a at hd hm
    change (16 : Int) ≤ t at h16
    split at hd
    · change a + 1 ≤ (16 : Int) at hd
      exact Int.lt_irrefl 16 (lt_of_le_of_lt (h16.trans hm) (Int.lt_of_add_one_le hd))
    · rename_i hlt
      change ¬ e₀ < a + 1 at hlt
      change e₀ + 1 ≤ (16 : Int) at hd
      exact Int.lt_irrefl 16 (lt_of_le_of_lt (h16.trans hm) (lt_of_lt_of_le
        (Int.lt_add_one_iff.2 le_rfl) ((not_lt.1 hlt).trans (le_of_lt (Int.lt_of_add_one_le hd)))))

theorem admissible5a : Admissible ep3 R3 avail5a := by
  refine ⟨?_, ?_, serviceR5a, sampleSound5a⟩
  · intro v i _ q hq; rw [talliesAt_nil] at hq; cases hq
  · intro v i _ q hq; rw [talliesAt_nil] at hq; cases hq

/-- **G5(a) bundle.** A valid run without excuse, an availability satisfying all four clauses of
`Admissible`, and an honest awake read at `16` whose confirmed chain holds `(B, FULL)`. The
conclusion `avail (payloadId B) 16` holds as well. -/
theorem g5a_bundle : (epbsSystem ep3 V3).Valid R3 ∧ ¬ (epbsSystem ep3 V3).Excuse R3 ∧
    Admissible ep3 R3 avail5a ∧ HonestRead R3 0 16 ∧ OnChain ep3 R3 .confirmed 0 16 bB .full ∧
    avail5a (payloadId bB) 16 :=
  ⟨run3_valid, run3_noExcuse, admissible5a, honestRead3, onChain3, rfl, le_rfl⟩

end G5a

section G2

open Waiting

theorem BW_slot : BW.slot = 1 := rfl
theorem BW_bid : BW.acPayload.bid = bidW := rfl
theorem BW_proposer : BW.proposer = k0 := rfl

theorem not_disclosed_head (a : HeadVote NW) : ¬ Disclosed epW RW (.head a) := by
  rintro ⟨v, t, o, hro, x, hx, hm, -⟩
  rcases hro with ⟨i, -, ho⟩ | ⟨i, he⟩
  · exact released_noHead ho x hx a hm
  · have hi : i < 3 := (List.getElem?_eq_some_iff.1 he).1
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · cases he
    · cases he
    · rw [ev2] at he
      simp only [Option.some.injEq, Event.deliver.injEq] at he
      obtain ⟨-, rfl, -⟩ := he
      rw [List.mem_singleton.1 hx] at hm
      cases hm

/-- **G2 bundle.** Every premise of `WaitingNoReleaseNoCharge` holds for the run `RW` and the
faulty proposer's beacon `BW` on the honest waiting builder's bid. -/
theorem g2_bundle :
    let r := RW
    let B := BW
    let Δ := r.1.ΔAC
    let deadline : Time := 4*Δ*B.slot+Δ
    let cutoff := deadline+min Δ (epW.builderDelay : Time)
    let v := r.2.key B.acPayload.bid.builder
    let n := (r.2.sel (.c1 B.slot)).card
    let f := (((r.2.sel (.c1 B.slot)).map r.2.key.toEmbedding) ∩ r.2.faultyAt deadline).card
    (epbsSystem epW VW).Valid r ∧ ¬ (epbsSystem epW VW).Excuse r ∧ WireProposal epW r B ∧
      Consensus.EpbsGoldilocks.Waiting epW r B ∧ HeadKeysErased epW r B.slot deadline ∧ 5*f < n ∧
      TimelyIngress epW r B v deadline cutoff ∧
      (∀ i < r.2.events.length, ∀ q ∈ Reads.releaseChecksAt r v i,
        q.time ≤ cutoff → q.slot = B.slot → q.root = B.root → q.signers.card < releaseCount n) := by
  intro r B Δ deadline cutoff v n f
  refine ⟨runW_valid, runW_noExcuse, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨1, 2, oItemP, Or.inr ⟨2, ev2⟩, oItem, List.mem_singleton_self _, itW, rfl, rfl, rfl⟩
  · refine ⟨by decide, rfl, ⟨1, 2, oBid, Or.inl ⟨1, Or.inl ev1, ?_⟩, oBid,
      List.mem_singleton_self _, rfl, rfl⟩, rfl, ?_⟩
    · rw [releasesAt_eq, ite_eq_left rfl]
      exact (tick_step _ q_clock).2.1
    · change (1 : VW) ∉ ({0} : Finset VW); decide
  · intro a _ _ hd; exact absurd hd (not_disclosed_head a)
  · decide
  · intro a _ _ _ o τ _ hrel hb
    exact absurd ⟨_, _, o, Or.inl hrel, hb⟩ (not_disclosed_head a)
  · intro i _ q hq
    have hv : v = 1 := rfl
    unfold Reads.releaseChecksAt Reads.atCut at hq
    rw [hv] at hq
    change q ∈ (((runW.stateBefore (i + 1) 1).st.releaseChecks).take _).reverse at hq
    rw [checks_nil] at hq
    simp at hq

end G2

end Consensus.EpbsGoldilocks.MultiNode.Bundles

end
