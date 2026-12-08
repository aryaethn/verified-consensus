module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalAnchors
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Generic.Obligations
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalWarmParent
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.Quorum
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.SelectedAnchorStep
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.ACRun
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalRegime
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedRetention
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.Completeness
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.Geometry
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedDriven
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.MicroAuthentication
import ConsensusLean.Lemmas.Tactic.Linarith
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.FG.Execution

/-! # Assembly of the final query's anchor window

The finality anchors are proposed by the designated proposer of their slot,
still honest one delay after it, and span at most the timeout. A block below
the duty head of a later anchor's proposal call is its honest ancestor, and the
later anchor's acceptance gives the anchor step. -/

public section
namespace Consensus.Goldilocks.Dynasty.FinalProgress
open Shape Goldilocks.AsChainShape Blocks
open Consensus.Goldilocks.Dynasty.Simulation
variable {S : Setup} {A : ContractAssumptions S} {V : Type} [Fintype V] [DecidableEq V]
  {cfg : AsChainShape.AdapterConfig V} {M : Valset.Policy (Valset.Slot V)}

set_option backward.isDefEq.respectTransparency false in
/-- A positive duty slot with an honest ready designated proposer and publication slack before
the reader cut has an accepted own proposal of that slot, by its designated proposer, which stays
honest one delay after the slot start and releases it at the slot start. -/
theorem final_designated_own_released {cap : Capability} (Q : HealthyQueryAt S A V cfg M cap)
    {s : Nat} (hs : 0 < s)
    (hb : Q.grid.slotTime s + Q.params.Δ ≤ Q.deadline)
    (hd : HonestReadyIn Q.run.2.point Q.run.2.key (fun s => Q.run.2.sel (.proposer s)) s
      Q.duration (Q.grid.slotTime s) Q.run.1.ΔAC) :
    ∃ B q,
      Compose.OwnProposalAt (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot)
        Q.trace B.proposer q (q + 1) B ∧
      B.slot = s ∧
      Q.trace.time (q + 1) = Q.params.toParams.slotTime B.slot ∧
      Regimes.Growing.ReadyAt Q.trace Q.keys Q.duration B.proposer
        (Q.trace.time (q + 1)) ∧
      Q.trace.AcceptAt B.proposer (q + 1) B ∧
      Generic.HonestProposal Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})
        (NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn)
        B.slot B.proposer (q + 1) B ∧
      Q.run.2.releases (Q.run.2.key B.proposer) (blockObj Q.params B) (Q.params.ts B.slot) := by
  classical
  obtain ⟨hnon, hr⟩ := hd
  let y := (Q.run.2.sel (.proposer s)).min' hnon
  have hy : y ∈ Q.run.2.sel (.proposer s) := Finset.min'_mem _ hnon
  have hdes : y = NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn s := by
    rw [NodeAsChainShape.CanonicalTrace.runProposer_eq]
    simp only [y, hnon, dite_true]
  have hτ : Q.grid.slotTime s = Q.params.toParams.slotTime s := by
    change (_ : Time) * (4 * Q.run.1.ΔAC) = 4 * Q.run.1.ΔAC * _
    ring
  have hbd : Q.grid.slotTime s + Q.params.Δ ≤ Q.run.2.horizon := hb.trans Q.deadline_bounded
  obtain ⟨B, q, ho, hslot, hp, ht, hready, hpos, hrel⟩ := final_duty_own_released Q hs
    ((le_add_of_nonneg_right Q.params.toParams.hΔ.le).trans hbd) hy (hr y hy).1
  have hcall := ((Compose.ownProposalAt_iff _ _ _ _ _ _).mp ho).choose_spec.2.2.2.2.1
  have hacc : Q.trace.AcceptAt B.proposer (q + 1) B := hp ▸ hcall
  have hprop : Q.trace.ProposesAt B.proposer (q + 1) B :=
    ⟨⟨⟨true, hacc⟩, hpos⟩, rfl, by rwa [hslot]⟩
  have hhon : Q.run.2.key y ∉ Q.run.2.faultyAt (Q.params.toParams.slotTime s + Q.params.Δ) := by
    have h := (hr y hy).2
    change Q.run.2.key y ∉ Q.run.2.faultyAt
      (min (Q.grid.slotTime _ + Q.run.1.ΔAC) Q.run.2.horizon) at h
    rw [min_eq_left hbd] at h
    rwa [hτ] at h
  refine ⟨B, q, hp ▸ ho, hslot, ?_, hp ▸ hready, hacc, ⟨?_, ?_, hprop, rfl⟩, ?_⟩
  · rw [ht, hslot]
  · rw [hslot, hp]
    exact hhon
  · rw [hslot, hp]
    exact hdes
  · rw [hp, hslot]
    exact hrel

set_option backward.isDefEq.respectTransparency false in
/-- A positive duty slot with an honest ready designated proposer has an accepted own
proposal of that slot (`final_designated_own_released` without the release). -/
theorem final_designated_own {cap : Capability} (Q : HealthyQueryAt S A V cfg M cap)
    {s : Nat} (hs : 0 < s)
    (hb : Q.grid.slotTime s + Q.params.Δ ≤ Q.deadline)
    (hd : HonestReadyIn Q.run.2.point Q.run.2.key (fun s => Q.run.2.sel (.proposer s)) s
      Q.duration (Q.grid.slotTime s) Q.run.1.ΔAC) :
    ∃ B q,
      Compose.OwnProposalAt (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot)
        Q.trace B.proposer q (q + 1) B ∧
      B.slot = s ∧
      Q.trace.time (q + 1) = Q.params.toParams.slotTime B.slot ∧
      Regimes.Growing.ReadyAt Q.trace Q.keys Q.duration B.proposer
        (Q.trace.time (q + 1)) ∧
      Q.trace.AcceptAt B.proposer (q + 1) B ∧
      Generic.HonestProposal Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})
        (NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn)
        B.slot B.proposer (q + 1) B := by
  obtain ⟨B, q, ho, hslot, ht, hready, hacc, hprop, -⟩ := final_designated_own_released Q hs hb hd
  exact ⟨B, q, ho, hslot, ht, hready, hacc, hprop⟩

set_option backward.isDefEq.respectTransparency false in
/-- Four accepted finality anchors at the given duty slots, the shape of
`final_window_duties` at `start`, each proposed by its slot's designated
proposer, which stays honest one delay after the slot start and releases it at the slot start. -/
theorem final_four_designated_released_of_duties (Q : FinalQueryAt S A V cfg M) {start : Nat}
    (hd : ∀ a : Fin 4,
      let s := start + a.val * A.finalSlots
      0 < s ∧ Q.query < Q.grid.slotTime s ∧
      Q.grid.slotTime s + Q.params.Δ ≤ Q.deadline ∧
      HonestReadyIn Q.run.2.point Q.run.2.key (fun s => Q.run.2.sel (.proposer s)) s
        Q.duration (Q.grid.slotTime s) Q.run.1.ΔAC) :
    ∃ (B : Fin 4 → Blk Q.params) (q : Fin 4 → Nat),
      StrictMono (fun a => q a + 1) ∧ ∀ a,
        Compose.OwnProposalAt (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot)
          Q.trace (B a).proposer (q a) (q a + 1) (B a) ∧
        (B a).slot = start + a.val * A.finalSlots ∧ 0 < (B a).slot ∧
        Q.query < Q.trace.time (q a + 1) ∧
        Q.trace.time (q a + 1) + Q.params.Δ ≤ Q.deadline ∧
        Q.trace.time (q a + 1) = Q.params.toParams.slotTime (B a).slot ∧
        Regimes.Growing.ReadyAt Q.trace Q.keys Q.duration (B a).proposer
          (Q.trace.time (q a + 1)) ∧
        Q.trace.AcceptAt (B a).proposer (q a + 1) (B a) ∧
        Generic.HonestProposal Q.trace
          (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})
          (NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn)
          (B a).slot (B a).proposer (q a + 1) (B a) ∧
        Q.run.2.releases (Q.run.2.key (B a).proposer) (blockObj Q.params (B a))
          (Q.params.ts (B a).slot) := by
  classical
  have one (a : Fin 4) : ∃ B q,
      Compose.OwnProposalAt (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot)
        Q.trace B.proposer q (q + 1) B ∧
      B.slot = start + a.val * A.finalSlots ∧ 0 < B.slot ∧
      Q.query < Q.trace.time (q + 1) ∧
      Q.trace.time (q + 1) + Q.params.Δ ≤ Q.deadline ∧
      Q.trace.time (q + 1) = Q.params.toParams.slotTime B.slot ∧
      Regimes.Growing.ReadyAt Q.trace Q.keys Q.duration B.proposer
        (Q.trace.time (q + 1)) ∧
      Q.trace.AcceptAt B.proposer (q + 1) B ∧
      Generic.HonestProposal Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})
        (NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn)
        B.slot B.proposer (q + 1) B ∧
      Q.run.2.releases (Q.run.2.key B.proposer) (blockObj Q.params B) (Q.params.ts B.slot) := by
    obtain ⟨hs, hf, hb, hr⟩ := hd a
    obtain ⟨B, q, ho, hslot, ht, hready, hacc, hprop, hrel⟩ :=
      final_designated_own_released Q.toHealthyQueryAt hs hb hr
    have hτ : Q.grid.slotTime (start + a.val * A.finalSlots) =
        Q.params.toParams.slotTime (start + a.val * A.finalSlots) := by
      change (_ : Time) * (4 * Q.run.1.ΔAC) = 4 * Q.run.1.ΔAC * _
      ring
    refine ⟨B, q, ho, hslot, hslot ▸ hs, ?_, ?_, ht, hready, hacc, hprop, hrel⟩
    · rwa [ht, hslot, ← hτ]
    · rwa [ht, hslot, ← hτ]
  choose B q h using one
  refine ⟨B, q, ?_, h⟩
  intro a b hab
  have hg : 0 < A.finalSlots := by
    have := A.two_le_fgSlots
    simp only [ContractAssumptions.finalSlots, ContractAssumptions.fgDelay]
    omega
  have hs : (B a).slot < (B b).slot := by
    rw [(h a).2.1, (h b).2.1]
    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hab hg) _
  have ht : Q.trace.time (q a + 1) < Q.trace.time (q b + 1) := by
    rw [(h a).2.2.2.2.2.1, (h b).2.2.2.2.2.1]
    change 4 * Q.run.1.ΔAC * ((B a).slot : Time) <
      4 * Q.run.1.ΔAC * ((B b).slot : Time)
    exact mul_lt_mul_of_pos_left (by exact_mod_cast hs) (by linarith [Q.run.1.ΔAC_pos])
  by_contra hn
  rw [projectedTrace_time, projectedTrace_time] at ht
  exact (not_lt_of_ge (nativeTrace_time_mono S
    (fun n => (cfg.policies M n).toFGPolicy) Q.run.2 Q.hn Q.valid
      (Nat.le_of_not_gt hn))) ht

set_option backward.isDefEq.respectTransparency false in
/-- Four accepted finality anchors at the given duty slots
(`final_four_designated_released_of_duties` without the releases). -/
theorem final_four_designated_of_duties (Q : FinalQueryAt S A V cfg M) {start : Nat}
    (hd : ∀ a : Fin 4,
      let s := start + a.val * A.finalSlots
      0 < s ∧ Q.query < Q.grid.slotTime s ∧
      Q.grid.slotTime s + Q.params.Δ ≤ Q.deadline ∧
      HonestReadyIn Q.run.2.point Q.run.2.key (fun s => Q.run.2.sel (.proposer s)) s
        Q.duration (Q.grid.slotTime s) Q.run.1.ΔAC) :
    ∃ (B : Fin 4 → Blk Q.params) (q : Fin 4 → Nat),
      StrictMono (fun a => q a + 1) ∧ ∀ a,
        Compose.OwnProposalAt (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot)
          Q.trace (B a).proposer (q a) (q a + 1) (B a) ∧
        (B a).slot = start + a.val * A.finalSlots ∧ 0 < (B a).slot ∧
        Q.query < Q.trace.time (q a + 1) ∧
        Q.trace.time (q a + 1) + Q.params.Δ ≤ Q.deadline ∧
        Q.trace.time (q a + 1) = Q.params.toParams.slotTime (B a).slot ∧
        Regimes.Growing.ReadyAt Q.trace Q.keys Q.duration (B a).proposer
          (Q.trace.time (q a + 1)) ∧
        Q.trace.AcceptAt (B a).proposer (q a + 1) (B a) ∧
        Generic.HonestProposal Q.trace
          (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})
          (NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn)
          (B a).slot (B a).proposer (q a + 1) (B a) := by
  obtain ⟨B, q, hmono, h⟩ := final_four_designated_released_of_duties Q hd
  exact ⟨B, q, hmono, fun a =>
    let ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, _⟩ := h a
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩⟩

set_option backward.isDefEq.respectTransparency false in
/-- Four accepted finality anchors at the final gap, each proposed by its slot's
designated proposer, which stays honest one delay after the slot start. -/
theorem final_four_designated (Q : FinalQueryAt S A V cfg M) :
    ∃ (start : Nat) (B : Fin 4 → Blk Q.params) (q : Fin 4 → Nat),
      StrictMono (fun a => q a + 1) ∧ ∀ a,
        Compose.OwnProposalAt (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot)
          Q.trace (B a).proposer (q a) (q a + 1) (B a) ∧
        (B a).slot = start + a.val * A.finalSlots ∧ 0 < (B a).slot ∧
        Q.query < Q.trace.time (q a + 1) ∧
        Q.trace.time (q a + 1) + Q.params.Δ ≤ Q.deadline ∧
        Q.trace.time (q a + 1) = Q.params.toParams.slotTime (B a).slot ∧
        Regimes.Growing.ReadyAt Q.trace Q.keys Q.duration (B a).proposer
          (Q.trace.time (q a + 1)) ∧
        Q.trace.AcceptAt (B a).proposer (q a + 1) (B a) ∧
        Generic.HonestProposal Q.trace
          (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})
          (NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn)
          (B a).slot (B a).proposer (q a + 1) (B a) := by
  obtain ⟨start, hd⟩ := final_window_duties Q
  exact ⟨start, final_four_designated_of_duties Q hd⟩

/-- The final anchors span at most the timeout `δt` slots. -/
theorem final_anchor_span {start : Nat} :
    start + 3 * A.finalSlots ≤ start + S.δt := by
  have h : 3 * A.finalSlots ≤ S.δt := A.timeout
  omega

/-- A post-drain high origin above `B` that the later proposal call passes
places `B` below the call's duty head. -/
theorem duty_head_of_cover (Q : FinalQueryAt S A V cfg M)
    {x : Nat} {p : Fin (Fintype.card V)} {kX : Nat} {B X : Blk Q.params}
    (hpX : Generic.HonestProposal Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})
      (NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn) x p kX X)
    (hcut : Q.params.ts x ≤ Q.deadline)
    {a : Time} (hR : Healing.drainTime Q.params a ≤ Q.params.ts x)
    (hpass : ∀ {p : Fin (Fintype.card V)} {i u : Nat},
      Q.run.2.key p ∉ Q.run.2.faultyAt (Q.trace.time i) →
      Healing.drainTime Q.params a ≤ Q.params.ts u →
      ∀ {ell : ACLabel (goldilocksNode Q.params)}
        {d : DutyHead (Fintype.card V) (List (FG.Att (Fintype.card V)))
          (AC.Payload (Fintype.card V))} {pay : AC.Payload (Fintype.card V)},
      Q.trace.projAC.CallAt p i ell → ell.call = .proposal →
      (AC.acProposal Q.params (Q.trace.projAC.state p i) ell.frame
        (Q.trace.time i)).2 = some (d, pay) →
      Q.trace.time i = Q.params.ts u → Q.trace.time i ≤ Q.deadline →
      ∀ O, (∃ x r l, Healing.Growing.HighOrigin Q.trace
          (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst x r l O ∧
          Q.trace.time r < Q.params.ts u) →
        Anc (Q.trace.HonestBlocksAt (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}))
          O d.head)
    (hcover : ∃ z r l O, Healing.Growing.HighOrigin Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst z r l O ∧
      Q.trace.time r < Q.params.ts x ∧
      Anc (Q.trace.HonestBlocksAt (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) B O) :
    ∀ {i ell} {d : DutyHead (Fintype.card V) (List (FG.Att (Fintype.card V)))
        (AC.Payload (Fintype.card V))} {pay},
      Q.trace.projAC.CallAt (NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn x)
        i ell → ell.call = .proposal →
      (AC.acProposal Q.params (Q.trace.projAC.state
        (NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn x) i) ell.frame
        (Q.trace.time i)).2 = some (d, pay) → Q.trace.time i = Q.params.ts x →
      Anc (Q.trace.HonestBlocksAt
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) B d.head := by
  intro i ell d pay hc hcall hd hti
  obtain ⟨z, r, l, O, hO, hr, hBO⟩ := hcover
  have hpi : Q.run.2.key (NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn x) ∉
      Q.run.2.faultyAt (Q.trace.time i) := by
    rw [← hpX.designated, hti]
    intro hf
    apply hpX.honest
    exact Q.run.2.faultyAt_mono
      (by change Q.params.ts x ≤ Q.params.toParams.slotTime x + Q.params.Δ
          rw [Q.params.slotTime_eq]
          exact le_add_of_nonneg_right Q.params.toParams.hΔ.le) hf
  exact hBO.trans (hpass hpi hR hc hcall hd hti (hti ▸ hcut) O ⟨z, r, l, hO, hr⟩)

set_option backward.isDefEq.respectTransparency false in
/-- A block below the duty head of a later honest proposal's own proposal call
is an honest ancestor of that proposal: the parent is the duty head, held by
the proposer at the acceptance pre-state. -/
theorem final_anc_of_duty_head (Q : FinalQueryAt S A V cfg M)
    {x : Nat} {p : Fin (Fintype.card V)} {kX q : Nat} {B X : Blk Q.params}
    (hpX : Generic.HonestProposal Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})
      (NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn) x p kX X)
    (ho : Compose.OwnProposalAt (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot)
      Q.trace p q (q + 1) X)
    (ht : Q.trace.time (q + 1) = Q.params.ts x) (hcut : Q.params.ts x ≤ Q.deadline)
    {a : Time} (hR : Healing.drainTime Q.params a ≤ Q.params.ts x)
    (hpass : ∀ {p : Fin (Fintype.card V)} {i u : Nat},
      Q.run.2.key p ∉ Q.run.2.faultyAt (Q.trace.time i) →
      Healing.drainTime Q.params a ≤ Q.params.ts u →
      ∀ {ell : ACLabel (goldilocksNode Q.params)}
        {d : DutyHead (Fintype.card V) (List (FG.Att (Fintype.card V)))
          (AC.Payload (Fintype.card V))} {pay : AC.Payload (Fintype.card V)},
      Q.trace.projAC.CallAt p i ell → ell.call = .proposal →
      (AC.acProposal Q.params (Q.trace.projAC.state p i) ell.frame
        (Q.trace.time i)).2 = some (d, pay) →
      Q.trace.time i = Q.params.ts u → Q.trace.time i ≤ Q.deadline →
      ∀ O, (∃ x r l, Healing.Growing.HighOrigin Q.trace
          (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst x r l O ∧
          Q.trace.time r < Q.params.ts u) →
        Anc (Q.trace.HonestBlocksAt (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}))
          O d.head)
    (hcover : ∃ z r l O, Healing.Growing.HighOrigin Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst z r l O ∧
      Q.trace.time r < Q.params.ts x ∧
      Anc (Q.trace.HonestBlocksAt (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) B O) :
    Anc (Q.trace.HonestBlocksAt
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) B X := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have hr := projectedTrace_acRun S policy Q.run.2 Q.hn Q.valid rfl Q.noCollision
  have hp : Q.run.2.key p ∉ Q.run.2.faultyAt (Q.trace.time (q + 1)) := by
    rw [ht]
    intro hf
    apply hpX.honest
    exact Q.run.2.faultyAt_mono
      (by change Q.params.ts x ≤ Q.params.toParams.slotTime x + Q.params.Δ
          rw [Q.params.slotTime_eq]
          exact le_add_of_nonneg_right Q.params.toParams.hΔ.le) hf
  obtain ⟨_, _, _, _, _, hacc, htime, _⟩ := (Compose.ownProposalAt_iff _ _ _ _ _ _).mp ho
  have hpar := final_warm_parent_ancestry Q.toHealthyQueryAt hpX ho ht
    (fun ell d pay hc hcall hd => duty_head_of_cover Q hpX hcut hR hpass hcover
      (hpX.designated ▸ hc) hcall (hpX.designated ▸ hd)
      (htime.trans ht))
  obtain ⟨_, _, _, _, _, _, _, _, d, pay, _, hX⟩ := (Compose.ownProposalAt_iff _ _ _ _ _ _).mp ho
  have hXpar : X.parent = some d.head.root := by rw [hX, Goldilocks.Node.mkBlock]
  obtain ⟨P, hP, hPr, hB, hBP⟩ := hpar d.head.root hXpar
  have sub : ((Simulation.nativeTrace S policy Q.run.2 Q.hn).state p (q + 1)).fg.toStore.tree ⊆
      Q.trace.HonestBlocksAt (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) := by
    intro C hC
    refine ⟨p, q + 1, Q.trace.time (q + 1), hr.localRun.time_nonneg _,
      fun j hj => hr.localRun.time_mono hj.le, hp, ?_⟩
    rw [projectedTrace_state, Simulation.project_eq]
    exact hC
  have hXU : X ∈ Q.trace.HonestBlocksAt
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) := by
    refine ⟨p, q + 1 + 1, Q.trace.time (q + 1), hr.localRun.time_nonneg _,
      fun j hj => hr.localRun.time_mono (by omega), hp, ?_⟩
    rw [projectedTrace_state, Simulation.project_eq]
    exact Simulation.nativeTrace_accept_mem S policy Q.run.2 Q.hn
      ((projectedTrace_callAt S policy Q.run.2 Q.hn _ _ _).mp hacc)
  exact (Anc.mono sub hBP).tail ⟨sub hP, hXU, hPr ▸ hXpar⟩

omit [Fintype V] [DecidableEq V] in
private theorem execution_cast {Pp : Goldilocks.Params} {ACP ι : Type}
    {K : QuorumFamily ι Pp.n} {E : FGExecution Pp.fg K} {acp₀ : ACP}
    {s t : Goldilocks.Store Pp ACP} (h : s = t) (C : ProtocolBlocks.FGStoreExecution E acp₀ s) :
    (h ▸ C).stateAt = C.stateAt ∧ (h ▸ C).embed = C.embed := by
  subst h
  exact ⟨rfl, rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- An anchor step at a later honest proposal's acceptance: the earlier anchor
is held at the acceptance pre-state below the proposal's parent, and the
selected current-entry rows of the parent give the height step. The duty-head
ancestry and the rows at an equal-height parent stay inputs. -/
theorem final_anchor_step (Q : FinalQueryAt S A V cfg M)
    {x : Nat} {p : Fin (Fintype.card V)} {kX q : Nat} {B X : Blk Q.params}
    (hpX : Generic.HonestProposal Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})
      (NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn) x p kX X)
    (ho : Compose.OwnProposalAt (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot)
      Q.trace p q (q + 1) X)
    (ht : Q.trace.time (q + 1) = Q.params.ts x)
    (hq : Q.query < Q.trace.time (q + 1))
    (hcut : Q.params.ts x + Q.params.Δ ≤ Q.deadline)
    {a : Time} (hR : Healing.drainTime Q.params a ≤ Q.params.ts x)
    (hpass : ∀ {p : Fin (Fintype.card V)} {i u : Nat},
      Q.run.2.key p ∉ Q.run.2.faultyAt (Q.trace.time i) →
      Healing.drainTime Q.params a ≤ Q.params.ts u →
      ∀ {ell : ACLabel (goldilocksNode Q.params)}
        {d : DutyHead (Fintype.card V) (List (FG.Att (Fintype.card V)))
          (AC.Payload (Fintype.card V))} {pay : AC.Payload (Fintype.card V)},
      Q.trace.projAC.CallAt p i ell → ell.call = .proposal →
      (AC.acProposal Q.params (Q.trace.projAC.state p i) ell.frame
        (Q.trace.time i)).2 = some (d, pay) →
      Q.trace.time i = Q.params.ts u → Q.trace.time i ≤ Q.deadline →
      ∀ O, (∃ x r l, Healing.Growing.HighOrigin Q.trace
          (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst x r l O ∧
          Q.trace.time r < Q.params.ts u) →
        Anc (Q.trace.HonestBlocksAt (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}))
          O d.head)
    (hcover : ∃ z r l O, Healing.Growing.HighOrigin Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst z r l O ∧
      Q.trace.time r < Q.params.ts x ∧
      Anc (Q.trace.HonestBlocksAt (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) B O)
    (hrows : let C := store_execution (Simulation.nativeTrace_store_reachable S
        (fun n => (cfg.policies M n).toFGPolicy) Q.run.2 Q.hn p (q + 1 + 1))
      ∀ Pr ∈ (Q.trace.state p (q + 1 + 1)).fg.tree, X.parent = some Pr.root →
      ((Q.trace.state p (q + 1 + 1)).fg.σ Pr.root).h =
        ((Q.trace.state p (q + 1 + 1)).fg.σ B.root).h →
      ∃ S' : Finset (Fin (Fintype.card V)),
        ((QuorumFamily.installed (Fintype.card V)).model
          ((FGExecution.dynasty { Q.params.toParams.fg with
            registry := policyRegistry (cfg.policies M (Fintype.card V)).toFGPolicy }).index
            (C.stateAt Pr.root))).Q S' ∧
        ∀ v ∈ S', ∃ a : FG.Att (Fintype.card V), a.val = v ∧
          (∃ i < q + 1, Q.trace.ProcessAttAt p i a) ∧
          a.h = ((Q.trace.state p (q + 1 + 1)).fg.σ Pr.root).h ∧
          a.T = ((Q.trace.state p (q + 1 + 1)).fg.σ Pr.root).Th ∧ a.timeout = false ∧
          (((Q.trace.state p (q + 1 + 1)).fg.σ Pr.root).previousHeightJustified →
            (((Q.trace.state p (q + 1 + 1)).fg.σ Pr.root).hj,
              ((Q.trace.state p (q + 1 + 1)).fg.σ Pr.root).J) ∈
                ((Q.trace.state p (q + 1 + 1)).fg.σ Pr.root).pending →
            a.fin = some (((Q.trace.state p (q + 1 + 1)).fg.σ Pr.root).hj,
              ((Q.trace.state p (q + 1 + 1)).fg.σ Pr.root).J))) :
    Obligations.Growing.AnchorStepAt Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) B X := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  let H := fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}
  have hΔ := Q.params.toParams.hΔ
  have hr := projectedTrace_acRun S policy Q.run.2 Q.hn Q.valid rfl Q.noCollision
  have geo := heldStoreGeometry S policy Q.run.2 Q.hn Q.deadline Q.valid Q.noCollision
  have hslot : Q.params.toParams.slotTime x = Q.params.ts x := by
    rw [Q.params.slotTime_eq]; rfl
  have hpΔ : Q.run.2.key p ∉ Q.run.2.faultyAt (Q.params.ts x + Q.params.Δ) := by
    have h := hpX.honest
    rw [hslot] at h
    exact h
  have hp : Q.run.2.key p ∉ Q.run.2.faultyAt (Q.trace.time (q + 1)) := by
    rw [ht]
    exact fun hf => hpΔ (Q.run.2.faultyAt_mono (le_add_of_nonneg_right hΔ.le) hf)
  have hmono : Monotone Q.trace.time := fun _ _ h => hr.localRun.time_mono h
  have hle1 : ∀ j < q + 1 + 1, Q.trace.time j ≤ Q.trace.time (q + 1) :=
    fun j hj => hmono (by omega)
  have hle0 : ∀ j < q + 1, Q.trace.time j ≤ Q.trace.time (q + 1) :=
    fun j hj => hmono (by omega)
  have h0 := hr.localRun.time_nonneg (q + 1)
  have htd : Q.trace.time (q + 1) ≤ Q.deadline := by rw [ht]; linarith
  have hgx : AC.gbar Q.gst ≤ Q.params.ts x := by
    have h1 := final_query_after_ready Q.toHealthyQueryAt
    have h2 := Q.run.1.ΔAC_pos
    change max (max Q.gst 0 + 19 * Q.run.1.ΔAC + 1) 0 ≤ Q.query at h1
    have h3 := le_max_left (max Q.gst 0 + 19 * Q.run.1.ΔAC + 1) 0
    change max Q.gst 0 ≤ _
    rw [← ht]
    linarith
  -- the next cut is no later than the proposer's own tick one delay later
  have hnext : Q.trace.time (q + 1 + 1) ≤ Q.params.ts x + Q.params.Δ := by
    have hpub : Q.params.toParams.IsPublic (Q.params.ts x + Q.params.Δ) := by
      refine ⟨4 * (x : Int) + 1, ?_⟩
      simp only [AC.ACParams.ts]
      ring
    have haw := (final_native_regime Q.toHealthyQueryAt hcut).2.2.2.1 p _ hpΔ (by linarith) le_rfl
    have hwn : (Simulation.nativeACTrace S policy Q.run.2 Q.hn).awake p
        (Q.params.ts x + Q.params.Δ) := by
      rw [Simulation.nativeACTrace_awake_iff]
      exact (projectedTrace_awake S policy Q.run.2 Q.hn p _).mp haw
    obtain ⟨c, _, _, _, hc⟩ := Simulation.nativeACTrace_tick_of_awake S policy Q.run.2 Q.hn
      Q.valid hpΔ hpub hwn
    have hct : Q.trace.time c = Q.params.ts x + Q.params.Δ := by
      simpa only [Simulation.nativeACTrace_time_eq, projectedTrace_time] using hc
    have hqc : q + 1 + 1 ≤ c := by
      by_contra hn
      have := hmono (show c ≤ q + 1 by omega)
      rw [hct, ht] at this
      linarith
    exact hct ▸ hmono hqc
  have hp2 : Q.run.2.key p ∉ Q.run.2.faultyAt (Q.trace.time (q + 1 + 1)) :=
    fun hf => hpΔ (Q.run.2.faultyAt_mono hnext hf)
  obtain ⟨_, _, _, _, _, hacc, htime, _, d, pay, _, hX⟩ :=
    (Compose.ownProposalAt_iff _ _ _ _ _ _).mp ho
  have hXpar : X.parent = some d.head.root := by rw [hX, Goldilocks.Node.mkBlock]
  have hcut' : Q.params.ts x ≤ Q.deadline := by linarith
  obtain ⟨P, hP, hPr, hB, hBP⟩ := final_warm_parent_ancestry Q.toHealthyQueryAt hpX ho ht
    (fun ell d pay hc hcall hd => duty_head_of_cover Q hpX hcut' hR hpass hcover
      (hpX.designated ▸ hc) hcall (hpX.designated ▸ hd)
      (htime.trans ht)) d.head.root hXpar
  have st1 : (Q.trace.state p (q + 1)).fg = ((Simulation.nativeTrace S policy Q.run.2
      Q.hn).state p (q + 1)).fg.toStore := by
    rw [projectedTrace_state, Simulation.project_eq]
  have st2 : (Q.trace.state p (q + 1 + 1)).fg = ((Simulation.nativeTrace S policy Q.run.2
      Q.hn).state p (q + 1 + 1)).fg.toStore := by
    rw [projectedTrace_state, Simulation.project_eq]
  have hmono12 := geo.tree_mono p (q + 1 + 1) (Q.trace.time (q + 1)) h0 htd hle1 hp (q + 1)
    (Nat.le_succ _)
  rw [st1] at hmono12
  have reach2 := Simulation.nativeTrace_store_reachable S policy Q.run.2 Q.hn p (q + 1 + 1)
  have hPr2 : P ∈ (Q.trace.state p (q + 1 + 1)).fg.tree := hmono12 hP
  have hpar : X.parent = some P.root := hPr ▸ hXpar
  have hX2 : X ∈ (Q.trace.state p (q + 1 + 1)).fg.tree := by
    rw [st2]
    exact Simulation.nativeTrace_accept_mem S policy Q.run.2 Q.hn
      ((projectedTrace_callAt S policy Q.run.2 Q.hn _ _ _).mp hacc)
  have hB1 : B ∈ (Q.trace.state p (q + 1)).fg.tree := by rw [st1]; exact hB
  have hce := execution_cast st2.symm (store_execution reach2)
  refine Obligations.Growing.anchorStep_of_or_crossed_atWith (kX := q + 1) (Pr := P)
    (st2.symm ▸ store_execution reach2) ?_ hp hp2 hB1 hPr2 hX2 hpar ?_ ?_ ?_ ?_ ?_
  · intro Y Z hY hZ hYZ
    rw [hce.1, hce.2]
    rw [st2] at hY hZ
    exact store_execution_step reach2 hY hZ hYZ
  · exact Anc.mono hmono12 hBP
  · exact (geo.genesis p (q + 1 + 1) (Q.trace.time (q + 1)) h0 htd hle1 hp).2.2.2.2 P hPr2
  · exact geo.shared_state p (q + 1) (Q.trace.time (q + 1)) p (q + 1 + 1)
      (Q.trace.time (q + 1)) h0 htd hle0 hp h0 htd hle1 hp B hB1 (hmono12 hB)
  · intro a ha hah haT
    have hP1 : P ∈ (Q.trace.state p (q + 1)).fg.tree := by rw [st1]; exact hP
    have hσ := geo.shared_state p (q + 1) (Q.trace.time (q + 1)) p (q + 1 + 1)
      (Q.trace.time (q + 1)) h0 htd hle0 hp h0 htd hle1 hp P hP1 hPr2
    obtain ⟨Hh, hHpar, hplace⟩ := own_proposal_placement S policy Q.run.2 Q.hn ho
    have hHr : Hh.root = P.root := Option.some.inj (hHpar.symm.trans hpar)
    have hσ1 : ((Simulation.nativeTrace S policy Q.run.2 Q.hn).state p (q + 1)).fg.σ Hh.root =
        (Q.trace.state p (q + 1 + 1)).fg.σ P.root := by
      rw [← hσ, st1, hHr]
    rcases hplace a ha (by rw [hσ1]; exact hah) (by rw [hσ1]; exact haT) with hpay | hon
    · exact Or.inl hpay
    · right
      obtain ⟨Y, hY, hYH, hYa⟩ := hon
      have hHt : Hh ∈ ((Simulation.nativeTrace S policy Q.run.2 Q.hn).state p
          (q + 1)).fg.toStore.tree := by
        by_cases he : Y = Hh
        · exact he ▸ hY
        · exact (Anc.mem hYH he).2
      have sub : ((Simulation.nativeTrace S policy Q.run.2 Q.hn).state p
          (q + 1)).fg.toStore.tree ⊆ Q.trace.HonestBlocksAt H := by
        intro C hC
        refine ⟨p, q + 1, Q.trace.time (q + 1), h0, hle0, hp, ?_⟩
        rw [st1]
        exact hC
      have hHP : Hh = P := Simulation.projectedTrace_honest_blocks_root_injective S policy
        Q.run.2 Q.hn Q.valid Q.noCollision (sub hHt) (sub hP) hHr
      subst hHP
      exact ⟨Y, hmono12 hY, Anc.mono hmono12 hYH, hYa⟩
  · intro hh
    rw [hce.1]
    exact hrows P hPr2 hpar hh

end Consensus.Goldilocks.Dynasty.FinalProgress
end
