module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.ScheduledCuts
public import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.FGProjection
public import ConsensusLean.Instances.Goldilocks.Results.Spec.CanonicalTrace

public section

namespace Consensus.Goldilocks.Dynasty
open Shape Goldilocks.AsChainShape Blocks
open Consensus.Model (pubOf protoOf)
open Consensus.Goldilocks.Dynasty.Simulation

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

/-- The native FG projection makes every AC cut a store stutter. -/
theorem projected_ac_fg_stutter {y : Fin (Fintype.card V)} {q : Nat}
    {l : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (hc : (projectedTrace S epochOf rho hn).CallAt y q (.ac l)) :
    ((projectedTrace S epochOf rho hn).state y (q + 1)).fg =
      ((projectedTrace S epochOf rho hn).state y q).fg := by
  have hcall := (projectedTrace_callAt S epochOf rho hn y q _).mp hc
  obtain ⟨i, j, e, he, hg, hk, hnode⟩ := nativeTrace_origin S epochOf rho hn hcall.2
  have ht := nativeTrace_at S epochOf rho hn he hg
  rw [projectedTrace_state, projectedTrace_state, project_eq, project_eq]
  rw [Trace.state, ite_eq_left ⟨hcall.1, by rw [hcall.2]; simp⟩,
    ← hcall.1, hnode, hk, nativeTrace_state_at S epochOf rho hn he
      (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hg).1), ht.2.2.2.2.2,
    timedMicroState_succ S epochOf rho hn e.node i j hg, Node.cutPost_ac]

/-- A successful honest scheduled duty supplies the exact local own-proposal witness,
including the unchanged FG store and the canonical block constructor, and the duty
releases that block's signed object at its slot time. -/
theorem scheduled_ownProposalAt_released (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    {v : V} {i s : Nat} (hs : 0 < s)
    (he : rho.events[i]? = some (.tick v ((S.params (pubOf E) hn).ts s)))
    (hsel : rho.ownKey v ∈ rho.sel (.proposer s))
    (hh : v ∉ rho.faultyAt ((S.params (pubOf E) hn).ts s))
    {d : DutyHead (Fintype.card V) (List (FG.Att (Fintype.card V)))
      (AC.Payload (Fintype.card V))} {p : AC.Payload (Fintype.card V)}
    (hp : ((goldilocksNode (S.params (pubOf E) hn)).proposal
      ((proposalPrefix S epochOf rho v i ((S.params (pubOf E) hn).ts s)).st.1 hn).node.ac
      ((proposalPrefix S epochOf rho v i ((S.params (pubOf E) hn).ts s)).st.1 hn).fg.toStore.toFrame
      ((S.params (pubOf E) hn).ts s)).2 = some (d, p)) :
    ∃ B q, Compose.OwnProposalAt (Goldilocks.Simulation.dgOf rho.hash S.genesisRoot)
      (projectedTrace S epochOf rho hn) (rho.ownKey v) q (q + 1) B ∧ B.slot = s ∧
      B.proposer = rho.ownKey v ∧
      (projectedTrace S epochOf rho hn).time (q + 1) = (S.params (pubOf E) hn).ts s ∧
      (projectedTrace S epochOf rho hn).pos (q + 1) ≠ 0 ∧
      rho.releases v (blockObj (S.params (pubOf E) hn) B) ((S.params (pubOf E) hn).ts s) := by
  obtain ⟨B, q, l, hq, hl, ht, hst, hf, hk, htk, hslot, hprop, hpar, hin,
      hatts, hac, hroot, hpos⟩ :=
    scheduled_proposal_accepted_pair S epochOf rho hn hv hcol hs he hsel hh hp
  have hqp := (projectedTrace_callAt S epochOf rho hn _ _ _).mpr hq
  have hkp := (projectedTrace_callAt S epochOf rho hn _ _ _).mpr hk
  have hstate := projectedTrace_state S epochOf rho hn (rho.ownKey v) q
  rw [hst, project_eq] at hstate
  have hpos' : (projectedTrace S epochOf rho hn).pos (q + 1) ≠ 0 := by
    rwa [projectedTrace_pos]
  refine ⟨B, q, ?_, hslot, hprop, ?_, hpos', ?_⟩
  rotate_left
  · rw [projectedTrace_time]; exact htk
  · have hrel := scheduled_proposal_released_txs S epochOf rho hn hv hs he hsel _ _ _
      (proposalPrefix_propose_eq S epochOf rho hn hp)
    have hb : B = ⟨B.root, B.parent, B.slot, B.proposer, B.input,
        B.fgPayload, B.acPayload⟩ := rfl
    rw [hb]
    rw [hpar, hslot, hprop, hin, hatts, hac] at *
    exact hrel
  rw [Compose.ownProposalAt_iff]
  refine ⟨l, hqp, hl, ?_, Nat.lt_succ_self _, hkp, ?_,
    projected_ac_fg_stutter S epochOf rho hn hqp, d, p, ?_, ?_⟩
  · rw [hstate]
    exact hf
  · rw [projectedTrace_time, projectedTrace_time, ht, htk]
  · rw [hstate, projectedTrace_time, ht, hf]
    exact hp
  · rw [hstate, projectedTrace_time, ht]
    have hb : B = ⟨B.root, B.parent, B.slot, B.proposer, B.input,
        B.fgPayload, B.acPayload⟩ := rfl
    rw (config := { transparency := .default })
      [hb, Goldilocks.Node.mkBlock, Goldilocks.Simulation.dgOf_eq,
        Goldilocks.Simulation.slotOf_slotTime]
    rw [hroot, headerOf_eq, hpar, hslot, hprop, hatts, hac]
    rfl

/-- A successful honest scheduled duty supplies the exact local own-proposal witness,
including the unchanged FG store and the canonical block constructor. -/
theorem scheduled_ownProposalAt (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    {v : V} {i s : Nat} (hs : 0 < s)
    (he : rho.events[i]? = some (.tick v ((S.params (pubOf E) hn).ts s)))
    (hsel : rho.ownKey v ∈ rho.sel (.proposer s))
    (hh : v ∉ rho.faultyAt ((S.params (pubOf E) hn).ts s))
    {d : DutyHead (Fintype.card V) (List (FG.Att (Fintype.card V)))
      (AC.Payload (Fintype.card V))} {p : AC.Payload (Fintype.card V)}
    (hp : ((goldilocksNode (S.params (pubOf E) hn)).proposal
      ((proposalPrefix S epochOf rho v i ((S.params (pubOf E) hn).ts s)).st.1 hn).node.ac
      ((proposalPrefix S epochOf rho v i ((S.params (pubOf E) hn).ts s)).st.1 hn).fg.toStore.toFrame
      ((S.params (pubOf E) hn).ts s)).2 = some (d, p)) :
    ∃ B q, Compose.OwnProposalAt (Goldilocks.Simulation.dgOf rho.hash S.genesisRoot)
      (projectedTrace S epochOf rho hn) (rho.ownKey v) q (q + 1) B ∧ B.slot = s ∧
      B.proposer = rho.ownKey v ∧
      (projectedTrace S epochOf rho hn).time (q + 1) = (S.params (pubOf E) hn).ts s ∧
      (projectedTrace S epochOf rho hn).pos (q + 1) ≠ 0 := by
  obtain ⟨B, q, ho, hslot, hprop, ht, hpos, -⟩ :=
    scheduled_ownProposalAt_released S epochOf rho hn hv hcol hs he hsel hh hp
  exact ⟨B, q, ho, hslot, hprop, ht, hpos⟩

/-- A ready selected honest duty constructs a proposed and accepted block at its slot time
and releases its signed object then. -/
theorem ready_scheduled_ownProposalAt_released (hv : rho.ExecutionValid)
    (hcol : ¬ rho.HashCollision)
    {v : V} {i s : Nat} {c : Time} (hs : 0 < s)
    (he : rho.events[i]? = some (.tick v ((S.params (pubOf E) hn).ts s)))
    (hsel : rho.ownKey v ∈ rho.sel (.proposer s))
    (hh : v ∉ rho.faultyAt ((S.params (pubOf E) hn).ts s))
    (hc : 4 * (S.params (pubOf E) hn).Δ ≤ c + 1)
    (hw : ∀ u, max 0 ((S.params (pubOf E) hn).ts s - c - 1) ≤ u →
      u ≤ (S.params (pubOf E) hn).ts s →
        (nativeACTrace S epochOf rho hn).awake (rho.ownKey v) u) :
    ∃ B q, Compose.OwnProposalAt (Goldilocks.Simulation.dgOf rho.hash S.genesisRoot)
      (projectedTrace S epochOf rho hn) (rho.ownKey v) q (q + 1) B ∧ B.slot = s ∧
      B.proposer = rho.ownKey v ∧
      (projectedTrace S epochOf rho hn).time (q + 1) = (S.params (pubOf E) hn).ts s ∧
      (projectedTrace S epochOf rho hn).pos (q + 1) ≠ 0 ∧
      rho.releases v (blockObj (S.params (pubOf E) hn) B) ((S.params (pubOf E) hn).ts s) := by
  obtain ⟨k, l, _, _, ht, hstate⟩ := scheduled_proposal_call S epochOf rho hn hv hs he hsel
  obtain ⟨d, p, hp⟩ := ready_proposal_returns S epochOf rho hn hv hs hc ht hw
    ((proposalPrefix S epochOf rho v i ((S.params (pubOf E) hn).ts s)).st.1 hn).fg.toStore.toFrame
  rw [hstate] at hp
  exact scheduled_ownProposalAt_released S epochOf rho hn hv hcol hs he hsel hh hp

/-- A ready selected honest duty constructs a proposed and accepted block at its slot time. -/
theorem ready_scheduled_ownProposalAt (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    {v : V} {i s : Nat} {c : Time} (hs : 0 < s)
    (he : rho.events[i]? = some (.tick v ((S.params (pubOf E) hn).ts s)))
    (hsel : rho.ownKey v ∈ rho.sel (.proposer s))
    (hh : v ∉ rho.faultyAt ((S.params (pubOf E) hn).ts s))
    (hc : 4 * (S.params (pubOf E) hn).Δ ≤ c + 1)
    (hw : ∀ u, max 0 ((S.params (pubOf E) hn).ts s - c - 1) ≤ u →
      u ≤ (S.params (pubOf E) hn).ts s →
        (nativeACTrace S epochOf rho hn).awake (rho.ownKey v) u) :
    ∃ B q, Compose.OwnProposalAt (Goldilocks.Simulation.dgOf rho.hash S.genesisRoot)
      (projectedTrace S epochOf rho hn) (rho.ownKey v) q (q + 1) B ∧ B.slot = s ∧
      B.proposer = rho.ownKey v ∧
      (projectedTrace S epochOf rho hn).time (q + 1) = (S.params (pubOf E) hn).ts s ∧
      (projectedTrace S epochOf rho hn).pos (q + 1) ≠ 0 := by
  obtain ⟨B, q, ho, hslot, hprop, ht, hpos, -⟩ :=
    ready_scheduled_ownProposalAt_released S epochOf rho hn hv hcol hs he hsel hh hc hw
  exact ⟨B, q, ho, hslot, hprop, ht, hpos⟩

end Consensus.Goldilocks.Dynasty

end
