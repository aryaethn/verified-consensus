module
public import ConsensusLeanTest.EpbsGoldilocks.MultiNode.Oracles

@[expose] public section

/-! # ePBS Goldilocks M2: the eager two-node witness

The run `R2` (`MultiNode/Trace`): two honest validators, `Δ = 1`, horizon `5`. Key `k1` bids for
slot `1` at time `2`; the bid reaches proposer `k0`, which at time `4` proposes `B2` on `k1`'s
bid. The eager external builder `k1` receives the proposal at time `4` and releases the envelope
binding `B2` in that same delivery. `k0` receives a sample of `B2`'s payload and then the envelope,
both at time `4`.

* `eager_admissible`: validity, no excuse, and `Admissible` with `avail2`, the payloads of
  honestly released envelopes (`releasedAvail`), which holds for `B2`'s payload from time `4` and
  for no payload before.
* `eager_release`: `B2` is `k0`'s proposal at event `9` and builds on `k1`'s bid; `k1` is eager;
  event `11` delivers the proposal to `k1`, and `k1` releases an authentic envelope binding `B2` at
  that event; no envelope is released before the proposal.
* `eager_serviceR3_premises`: the third `ServiceR` clause, triggered by a held envelope, is
  exercised at both nodes, for the envelope `P2env` each holds from time `4`.
* `eager_samples_available`: every sample a node holds at a cut is of a payload available at that
  cut's time (`SampleSound`, at the receipt time, is part of `eager_admissible`). -/

namespace Consensus.EpbsGoldilocks.MultiNode

open Goldilocks Kit Model

theorem eager_admissible : 2 ≤ Fintype.card V2 ∧ (epbsSystem ep2 V2).Valid R2 ∧
    ¬ (epbsSystem ep2 V2).Excuse R2 ∧ Admissible ep2 R2 avail2 :=
  ⟨le_rfl, run2_admissible⟩

theorem B2_slot : B2.slot = 1 := itemOK2.slot

/-- The availability is not `True`: nothing is available before time `4`. -/
theorem avail2_before (b : PayloadId) (t : Time) (ht : t < 4) : ¬ avail2 b t := by
  intro h
  obtain ⟨-, -, -, h4⟩ := released_envelope h
  exact absurd ht (not_lt.2 h4)

theorem eager_release :
    Proposed ep2 R2 9 B2 ∧ B2.proposer = k0 ∧ B2.acPayload.bid.builder = k1 ∧
      ep2.eager k1.val = true ∧
      R2.2.events[11]? = some (.deliver (R2.2.key k1) oItemE (4 * R2.1.ΔAC * B2.slot)) ∧
      oItemE.item? = some it2 ∧
      (∃ o ∈ R2.2.releasesAt 11, ∃ P : Envelope pub2.n, o.msg = .data (.ac (.envelope P)) ∧
        Wire.authentic o (.envelope P) ∧ R2.2.key P.signer = 1 ∧ P.Binds B2 id) ∧
      ∀ i < 9, ∀ o ∈ R2.2.releasesAt i, ∀ P : Envelope pub2.n,
        o.msg ≠ .data (.ac (.envelope P)) := by
  have hit := itemOK2
  refine ⟨⟨?_, oItemE, oItem_released, it2, rfl, ?_, rfl⟩, rfl, ?_, rfl, ?_, rfl,
    ⟨oEnvDE, oEnvD_released, P2env, rfl, rfl, rfl, P2env_binds hit bid1_builder⟩, ?_⟩
  · rw [e9 restC, B2_slot]; rfl
  · rw [B2_slot]; rfl
  · change it2.header.bid.builder = k1; rw [hit.bid, bid1_builder]
  · rw [e11 restC, B2_slot]; rfl
  · intro i hi o ho P hm
    have hg : MsgGood bid1 it2 (decide (9 ≤ i)) (.data (.ac (.envelope P))) :=
      hm ▸ (released_good i (by omega) o ho).self
    have := (hg.2.1 P rfl).1
    simp only [decide_eq_true_eq] at this
    omega

/-- The third `ServiceR` clause is exercised at both nodes: `B2`'s payload is available from `4`,
`P2env` binds `B2`, each node holds `P2env` from `4` at the end of the run, and the deadline `5`
is within the horizon. -/
theorem eager_serviceR3_premises : ∀ v : V2,
    let envelopes := (Reads.atCut R2 v R2.2.events.length).node.ac.envelopes
    avail2 (payloadId B2) 4 ∧ P2env.Binds B2 id ∧ (P2env, (4 : Time)) ∈ envelopes ∧
      (∀ τ, (P2env, τ) ∈ envelopes → 4 ≤ τ) ∧
      (if (4 : Time) < max 4 0 + R2.1.ΔAC then max 4 0 + R2.1.ΔAC else 4 + R2.1.ΔAC) ≤
        R2.2.horizon ∧ R2.2.point.HonestAt v 5 ∧ R2.2.point.AwakeOnClosed v 0 5 := by
  intro v
  dsimp only
  rw [atCut_final]
  obtain ⟨u0, -, -, -, -, d16, -⟩ := final0
  obtain ⟨u1, -, -, -, -, -, f16, -⟩ := final1
  have key : ∀ (k : Fin pub2.n) (ph : Bool) (T : Time) (R : Req) (L : Loc),
      Inv bid1 it2 k ph T R L → (P2env, (4 : Time)) ∈ R.envReq →
      (P2env, (4 : Time)) ∈ L.node.ac.envelopes ∧ ∀ τ, (P2env, τ) ∈ L.node.ac.envelopes → 4 ≤ τ :=
    fun k ph T R L h hR => ⟨h.reqE _ hR, fun τ hτ => (h.env _ hτ).2.2⟩
  have he : (P2env, (4 : Time)) ∈ (run2.stateBefore 16 v).st.node.ac.envelopes ∧
      ∀ τ, (P2env, τ) ∈ (run2.stateBefore 16 v).st.node.ac.envelopes → 4 ≤ τ := by
    rcases fin2_cases v with rfl | rfl
    · exact key _ _ _ _ _ d16 List.mem_cons_self
    · exact key _ _ _ _ _ f16 List.mem_cons_self
  exact ⟨avail2_B2 4 le_rfl, P2env_binds itemOK2 bid1_builder, he.1, he.2, by decide, honest2 v 5,
    fun _ _ _ => rfl⟩

theorem eager_samples_available : ∀ (v : V2) (i : Nat), i ≤ R2.2.events.length →
    ∀ e ∈ Reads.samples (Reads.atCut R2 v i).node.ac, avail2 e.1 (R2.2.cutTime i) := by
  intro v i hi
  change i ≤ (evC0 ++ restC).length at hi
  rw [evC_length] at hi
  exact samples_available v i hi

end Consensus.EpbsGoldilocks.MultiNode
