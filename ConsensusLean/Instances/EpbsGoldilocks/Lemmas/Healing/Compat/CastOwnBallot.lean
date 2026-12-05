module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PoolSeats
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun

/-! # The ballot of a HEAD cast

An optimistic read in the cast's event is in the cast's clock slot. The cast's
signer is the voter whose tally records it.
-/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]
  {r : (epbsSystem ep V).Run}

/-- An optimistic read in the HEAD cast's event has the cast's clock slot. -/
theorem optimistic_slot_le_cast (hv : (epbsSystem ep V).Valid r)
    {v : V} {j : Nat} {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {h : HeadVote (Fintype.card V)} (hh : q.emittedHead = some h)
    {q' : Tally (Fintype.card V)} (hq' : q' ∈ Reads.talliesAt r v j)
    (hk : q'.kind = .optimistic) :
    q'.slot ≤ (Family.params (Reads.atCut r v j)).slot q.time := by
  obtain ⟨e, he, ht⟩ := cast_event r hv hq hh
  have hj : j < r.2.events.length := (List.getElem?_eq_some_iff.mp he).1
  have hcut : r.2.cutTime (j + 1) = q.time := by
    simpa only [Model.Run.cutTime, he] using ht
  have ht' := (tally_frame_retained r.2 hv v j hj q' hq').1
  have hs := (AC.optTally_iff.mp (Family.optimistic_event hv v hq' hk)).1
  rw [hs, ht', hcut]

/-- A tally's emitted HEAD is signed by the key of the node that appended the tally. -/
theorem emitted_signer_key (hv : (epbsSystem ep V).Valid r)
    {v : V} {j : Nat} {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {h : HeadVote (Fintype.card V)} (hh : q.emittedHead = some h) : r.2.key h.signer = v := by
  obtain ⟨e, he, ht⟩ := cast_event r hv hq hh
  have hj : j + 1 ≤ r.2.events.length := (List.getElem?_eq_some_iff.mp he).1
  have hcut : r.2.cutTime (j + 1) = q.time := by
    simpa only [Model.Run.cutTime, he] using ht
  obtain ⟨A, -, -, hs, -, -, -, -, -, -, -, -, ⟨self, em, hem, hm⟩,
    -, -, -, -, -, -, hmay⟩ := walkInput_of_head_cast_locks r hv hq hh
  obtain ⟨a, ha, -, hp⟩ := Compat.tryHead_emits A q.frame q.time self em hem
  have heq : a = h := Message.head.inj (ha.symm.trans hm)
  subst a
  have ready := castReady_atCut hv v ((r.2.horizon : Time) : WithBot Time)
    (fun _ _ he => WithBot.coe_le_coe.mpr (hv.in_horizon _ (List.mem_of_getElem? he)).2)
  have hp' : (Reads.atCut r v (j + 1)).node.ac.mayHead h.slot = true := by
    rw [((Compat.castReady_iff.mp (ready (j + 1))).2.1),
      ← ((Compat.castReady_iff.mp (ready j)).2.1), ← hmay]
    exact hp
  have hmem : q ∈ (Reads.atCut r v (j + 1)).node.ac.tallies := by
    unfold Reads.talliesAt at hq
    exact List.mem_of_mem_take (List.mem_reverse.mp hq)
  obtain ⟨hupper, hslot, huniq⟩ := Compat.emitOnce_iff.mp (emitOnce_atCut hv v (j + 1) hj)
  have hvoted : (Reads.atCut r v (j + 1)).node.ac.voted = (h.slot : Int) := by
    apply le_antisymm _ (hslot q hmem h hh)
    rw [hcut] at hupper
    exact hs ▸ hupper
  obtain ⟨hkey, -, hvotes, -⟩ := Compat.castReady_iff.mp (ready (j + 1))
  obtain ⟨q', hq', a, ha, hsa, hka⟩ := Compat.votedEmits_iff.mp hvotes h.slot hvoted hp'
  rw [← huniq q' hq' q hmem a h ha hh hsa, hka, hkey]
  exact r.2.key.apply_symm_apply v

end Consensus.EpbsGoldilocks

end
