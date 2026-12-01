module
public import ConsensusLeanTest.EpbsGoldilocks.Singleton.Oracles

@[expose] public section

/-! # ePBS Goldilocks M1: non-vacuity witnesses

The silent singleton run `R1` (one validator holding every seat, `Δ = 1`, ticks at `0, …, 5`):
at its tick of time `4` it proposes `B1`, admits it, releases the envelope binding it and samples
its own payload. The availability predicate is `releasedAvail R1`, the payloads of honestly
released envelopes, which holds for `B1`'s payload from time `4` and for no payload before.

* `run1_admissible`: `Admissible` holds jointly with `ExecutionValid` and `¬ Excuse`.
* `run1_serviceR3_premises`: the third `ServiceR` clause is exercised: its premises hold for `B1`.
* `run1_proposalReads_premises`: the outer premises of G4(b) (`ProposalReads`) hold for `B1`:
  it is `Proposed` at event `4` and its proposer is a `ReadyRead` reader at `t = 4`; its
  builder releases the binding envelope at the proposal tick.

Scope of the G4(b) witness: it covers only what this run reaches, the proposal and the
ready-proposer read at `t = 4`. The inner premises of G4(b) read at `t + 2Δ = 6`, `t + 6Δ = 10`
and `t + 10Δ = 14`, past this run's horizon `5`, so this run does not satisfy them; they need a
longer, multi-slot run. -/

namespace Consensus.EpbsGoldilocks.Singleton

open Goldilocks Kit Model

/-- The availability of the witness: payloads of honestly released envelopes. -/
noncomputable abbrev avail1 : PayloadId → Time → Prop := releasedAvail R1

theorem itemOK_it1 : ItemOK it1 := by
  obtain ⟨_, -, _, _, _, -, h4, -⟩ := run_facts
  exact h4.item rfl

theorem B1_slot : B1.slot = 1 := itemOK_it1.slot

theorem B1_proposer : B1.proposer = k0 := rfl

theorem B1_payloadId : payloadId B1 = obs1 := by
  have hit := itemOK_it1
  change (⟨B1.slot, B1.root, it1.header.bid.digest⟩ : PayloadId) = ⟨1, B1.root, it1.input⟩
  rw [B1_slot, hit.bid]

theorem honest1 (v : V1) (t : Time) : R1.2.point.HonestAt v t := by
  change v ∉ (∅ : Finset V1)
  exact Finset.notMem_empty v

/-- The envelope binding `B1`, released at the tick of time `4`. -/
theorem avail1_B1 : ∀ t, 4 ≤ t → avail1 (payloadId B1) t := by
  obtain ⟨_, -, P, _, cs', hP, h4, -, -, hr, -⟩ := run_facts
  have hit := h4.item rfl
  intro t ht
  refine ⟨0, B1, P, oEnv P cs', 4, ht, honest1 0 4, Subsingleton.elim _ _, ?_, ⟨4, ?_, hr⟩, rfl, ?_,
    rfl⟩
  · refine ⟨(fin1_eq _).trans (fin1_eq _).symm, hP.1.trans hit.slot.symm, hP.2.1, ?_⟩
    change P.payload = it1.header.bid.digest
    rw [hit.bid, hP.2.2]; rfl
  · left; rw [evs_get 4 (by decide)]; rfl
  · change (oEnv P cs').auth = _
    rw [fin1_eq P.signer]; rfl

/-- The availability is not `True`: nothing is available before time `4`. -/
theorem avail1_before (b : PayloadId) (t : Time) (ht : t < 4) : ¬ avail1 b t := by
  intro h
  obtain ⟨-, -, -, h4⟩ := released_envelope h
  exact absurd ht (not_lt.2 h4)

theorem run1_sampleSound : SampleSound R1 avail1 := by
  intro v i hi _ b τ hs
  obtain rfl := v1_eq v
  obtain ⟨_, _, _, h⟩ := inv_cut i (evs_length ▸ hi)
  obtain ⟨hb, ht⟩ := h.obs (b, τ) hs
  change b = payloadId B1 at hb
  rw [hb]; exact avail1_B1 τ ht

theorem run1_serviceR : ServiceR R1 avail1 := by
  obtain ⟨u, hu, _, _, _, -, h4, -⟩ := run_facts
  refine ⟨releasedAvail_release R1, releasedAvail_mono R1,
    serviceR3_of (fun _ _ h => h) run1_envelopeReceipts.1 run1_envelopeReceipts.2.2 ⟨u, hu, ?_⟩⟩
  exact h4.reqO _ List.mem_cons_self

theorem run1_admissible : (epbsSystem ep1 V1).Valid R1 ∧ ¬ (epbsSystem ep1 V1).Excuse R1 ∧
    Admissible ep1 R1 avail1 :=
  ⟨run1_valid, run1_noExcuse, ptcOracle_of avail1_B1, headOracle_of avail1_B1,
    run1_serviceR, run1_sampleSound⟩

/-- The first receipt of the envelope binding `B1` exercises the third `ServiceR` clause. -/
theorem run1_serviceR3_premises :
    let envs := (Reads.atCut R1 0 R1.2.events.length).node.ac.envelopes
    P4.Binds B1 id ∧ avail1 (payloadId B1) 4 ∧ (P4, (4 : Time)) ∈ envs ∧
      (∀ τ, (P4, τ) ∈ envs → 4 ≤ τ) ∧
      (if (4 : Time) < max 4 0 + R1.1.ΔAC then max 4 0 + R1.1.ΔAC else 4 + R1.1.ΔAC) ≤
        R1.2.horizon ∧
      R1.2.point.HonestAt 0 5 ∧ R1.2.point.AwakeOnClosed 0 0 5 := by
  refine ⟨⟨(fin1_eq _).trans (fin1_eq _).symm, B1_slot.symm, rfl, ?_⟩, avail1_B1 4 le_rfl,
    run1_envelopeReceipts.2.1, fun τ hτ => (run1_envelopeReceipts.2.2 _ τ hτ).2,
    by decide, honest1 0 5, fun _ _ _ => rfl⟩
  change B1.input = it1.header.bid.digest
  rw [itemOK_it1.bid]; rfl

/-- The outer premises of G4(b) (`ProposalReads`) hold for `B1` at event `4`, and its builder
releases the binding envelope on time. The inner premises read at `t + 2Δ = 6` and later, past
this run's horizon `5`. -/
theorem run1_proposalReads_premises :
    Proposed ep1 R1 4 B1 ∧ ReadyRead ep1 R1 (R1.2.key B1.proposer) (4 * R1.1.ΔAC * B1.slot) ∧
      PromptRelease ep1 R1 B1 := by
  obtain ⟨_, -, P, cs, cs', hP, h4, -, hr, henv, -⟩ := run_facts
  have ht : (4 * R1.1.ΔAC * B1.slot : Time) = 4 := by rw [B1_slot]; rfl
  refine ⟨⟨?_, _, hr, it1, rfl, ?_, ?_⟩, ?_, ?_⟩
  · rw [ht, evs_get 4 (by decide)]; rfl
  · rw [B1_slot]; rfl
  · rfl
  · rw [ht]
    exact ⟨by decide, by decide, honest1 _ _, fun _ _ _ => rfl⟩
  · unfold PromptRelease
    rw [ht]
    refine ⟨P, oEnv P cs', 4, le_rfl, by decide, honest1 _ 4, ⟨4, ?_, henv⟩, rfl, ?_,
      (fin1_eq _).trans (fin1_eq _).symm, hP.1.trans B1_slot.symm, hP.2.1, ?_⟩
    · left; rw [evs_get 4 (by decide), fin1_eq B1.acPayload.bid.builder]; rfl
    · change (oEnv P cs').auth = _
      rw [fin1_eq P.signer]; rfl
    · change P.payload = it1.header.bid.digest
      rw [(h4.item rfl).bid, hP.2.2]; rfl

end Consensus.EpbsGoldilocks.Singleton
