module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PoolSeats
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.WriteRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.OwnHeadProvenance
import ConsensusLean.Lemmas.Model.Laws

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

/-- Pool provenance at the actual pre-cast state. An entry not present at the cut
is backed by evidence available from before the event or from the incoming delivery,
unless its slot is already accounted for by the voting guard. -/
structure CastPoolPrefix (r : (epbsSystem ep V).Run) (v : V) (j : Nat) (t : Time)
    (A : State (Fintype.card V)) : Prop where
  voted_mono : (Reads.atCut r v j).node.ac.voted ≤ A.voted
  voted_le : A.voted ≤ ((Family.params (Reads.atCut r v j)).slot t : Int)
  source : ∀ x ∈ A.heads,
    x ∈ (Reads.atCut r v j).node.ac.heads ∨
      Wire.backed (Reads.atCut r v j).seen (.head x.1) ∨
      (∃ o x', r.2.events[j]? = some (.deliver v o t) ∧ x' ∈ o.parts ∧
        x'.msg = .data (.ac (.head x.1)) ∧ Wire.authentic x' (.head x.1)) ∨
      (x.1.slot : Int) ≤ A.voted

private theorem emitted_le_voted_atCut (hv : (epbsSystem ep V).Valid r)
    {a : HeadVote (Fintype.card V)} {i j : Nat} (hij : i < j) (hj : j ≤ r.2.events.length)
    (ha : EmittedAt r a i) :
    (a.slot : Int) ≤ (Reads.atCut r (r.2.key a.signer) j).node.ac.voted := by
  obtain ⟨q, hq, ha, -⟩ := emittedAt_iff.mp ha
  have hmem : q ∈ (Reads.atCut r (r.2.key a.signer) (i + 1)).node.ac.tallies := by
    unfold Reads.talliesAt at hq
    exact List.mem_of_mem_take (List.mem_reverse.mp hq)
  have grow : ∀ k, i + 1 ≤ k → q ∈ (Reads.atCut r (r.2.key a.signer) k).node.ac.tallies := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact hmem
    | succ k _ ih =>
      obtain ⟨qs, hqs, -⟩ := Compat.wMoved_iff.mp
        (wMoved_atCut_succ (r := r) (r.2.key a.signer) (j := k))
      rw [hqs]
      exact List.mem_append_right qs ih
  exact (Compat.emitOnce_iff.mp (emitOnce_atCut hv _ j hj)).2.1 q (grow j hij) a ha

/-- At the emitting walk's input, the node's own cast is not already pooled.
Only prefix receipts can witness earlier release: using everything in `seen` after
the event could incorrectly use the cast's own release to justify its admission. -/
theorem head_cast_not_in_pool_of_prefix (hv : (epbsSystem ep V).Valid r)
    {v : V} {j : Nat} {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {h : HeadVote (Fintype.card V)} (hh : q.emittedHead = some h)
    (hon : r.2.point.HonestAt v (r.2.cutTime (j + 1))) {A : State (Fintype.card V)}
    (hpre : CastPoolPrefix r v j q.time A)
    (hne : A.voted ≠ ((Family.params (Reads.atCut r v j)).slot q.time : Int)) :
    ∀ u, (h, u) ∉ A.heads := by
  obtain ⟨e, he, ht⟩ := cast_event r hv hq hh
  have hj : j + 1 ≤ r.2.events.length := (List.getElem?_eq_some_iff.mp he).1
  have hcut : r.2.cutTime (j + 1) = q.time := by
    simpa only [Model.Run.cutTime, he] using ht
  have hk := emitted_signer_key hv hq hh
  have hmono := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
    j (j + 1) (Nat.le_succ j) hj
  have hhj : r.2.point.HonestAt (r.2.key h.signer) (r.2.cutTime j) := by
    rw [hk]
    exact fun hf => hon (r.2.faultyAt_mono hmono hf)
  have bound : ∀ {i}, i < j → EmittedAt r h i → (h.slot : Int) ≤ A.voted := by
    intro i hi hem
    have hle := emitted_le_voted_atCut hv hi (Nat.le_of_succ_le hj) hem
    rw [hk] at hle
    exact hle.trans hpre.voted_mono
  obtain ⟨_, -, hs, -⟩ := walkInput_of_head_cast r hv hq hh
  intro u hu
  apply hne
  apply le_antisymm hpre.voted_le
  rw [← hs]
  rcases hpre.source (h, u) hu with hold | hseen | ⟨o, x, hd, hx, hm, ha⟩ | hguard
  · obtain ⟨i, hi, hem⟩ := pool_ballot_emitted hv (Nat.le_of_succ_le hj) hold hhj
    exact bound hi hem
  · obtain ⟨i, hi, t, x, hsend, hx, hm⟩ := released_of_backed hv (Nat.le_of_succ_le hj) hseen hhj
    obtain ⟨i', hi', hem⟩ := emittedAt_of_release hv hsend hx hm
    exact bound (hi'.trans_lt hi) hem
  · have hsig : r.2.signerOf x = some v := by
      have hAuth : x.auth = .signed h.signer (.c1 h.slot) := ha
      obtain ⟨auth, msg, parts⟩ := x
      change auth = _ at hAuth
      subst auth
      exact congrArg some hk
    have hv' : r.2.ExecutionValid := hv
    obtain ⟨i, t, hi, hsend, hrel⟩ := hv'.unforgeable j v o q.time hd x hx v hsig (hcut ▸ hon)
    exact (Family.released_head_le_voted r hv (Nat.le_of_succ_le hj) hi hsend hrel h hm ha).trans
      hpre.voted_mono
  · exact hguard

end Consensus.EpbsGoldilocks

end
