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
signer is the voter whose tally records it, and its ballot is absent from the
pool of the pre-cast state that witnesses lock provenance.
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

/-- The actual pre-cast witness for lock provenance does not yet pool the honest
cast's own ballot. An authentic HEAD in the incoming packet requires a strictly
earlier release; the event's own releases cannot justify a pre-cast receipt. -/
theorem walkInput_of_head_cast_locks_own (hv : (epbsSystem ep V).Valid r)
    {v : V} {j : Nat} {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {h : HeadVote (Fintype.card V)} (hh : q.emittedHead = some h)
    (hon : r.2.point.HonestAt v (r.2.cutTime (j + 1))) :
    let sp := Family.params (Reads.atCut r v j)
    let L := (Reads.atCut r v j).node.ac
    let L' := (Reads.atCut r v (j + 1)).node.ac
    ∃ A, (∀ u, (h, u) ∉ A.heads) ∧
      (L.heads ⊆ A.heads ∧ (∀ e ∈ L.blocks, e ∈ A.blocks ∨ (eraseBlock e.1, e.2) ∈ A.blocks) ∧
        (∀ x ∈ L.envelopes, x ∈ A.envelopes) ∧ ∀ x ∈ L.observations, x ∈ A.observations) ∧
      q.kind = .voter ∧ h.slot = sp.slot q.time ∧
      q.time ≤ sp.ts (sp.slot q.time) + sp.Δ ∧ AC.joined sp A q.time ∧
      Set.InjOn Goldilocks.Block.root q.frame.tree ∧
      WalkInput sp q false A ∧ A.heads ⊆ L'.heads ∧ A.ptc ⊆ L'.ptc ∧
      (∀ B ∈ q.frame.tree, ∃ t, (B, t) ∈ A.blocks) ∧
      (∀ B t, (B, t) ∈ A.blocks → ∀ D ∈ q.frame.tree, D.root = B.root → D = B) ∧
      (∃ self e, e ∈ (AC.tryHead sp A q.frame q.time self).2 ∧ e.msg = .head h) ∧
      A.proposalReceipts ⊆ L'.proposalReceipts ∧
      A.envelopes ⊆ L'.envelopes ∧ A.observations ⊆ L'.observations ∧
      (∀ B ∈ q.frame.tree, A.declarations B.root = declOf B) ∧
      A.voted ≠ (sp.slot q.time : Int) ∧
      (∀ l ∈ A.locks,
        (∃ l₀ ∈ L.locks, l₀.slot = l.slot ∧ l₀.fast = l.fast ∧ l₀.expiry = l.expiry ∧
          LocalExtends (Reads.atCut r v (j + 1)) l.target l₀.target) ∨
        ∃ q' ∈ Reads.talliesAt r v j, q'.slot = l.slot ∧ (q'.kind = .optimistic → l.fast = true) ∧
          (∃ x, Compat.Confirms sp q' x ∧
            LocalExtends (Reads.atCut r v (j + 1)) l.target x) ∧
          (∀ B ∈ q'.frame.tree, ∃ D ∈ (Reads.atCut r v (j + 1)).node.fg.tree,
            eraseBlock D = eraseBlock B) ∧
          ∀ c ∈ q'.heads.held ∪ q'.heads.support, c.slot = q'.slot ∧ ∃ u, (c, u) ∈ A.heads) ∧
      A.mayHead = L.mayHead := by
  obtain ⟨A, hlocks, hlow, hupp, hsource⟩ := walkInput_of_head_cast_fresh r hv hq hh
  refine ⟨A, ?_, hlocks⟩
  obtain ⟨-, -, hs, -, -, -, -, -, -, -, -, -, -, -, -, -, hne, -⟩ := hlocks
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
    exact hle.trans hlow
  intro u hu
  apply hne
  apply le_antisymm hupp
  rw [← hs]
  rcases hsource (h, u) hu with hold | ⟨o, x, hd, hx, hm, ha⟩ | hguard
  · obtain ⟨i, hi, hem⟩ := pool_ballot_emitted hv (Nat.le_of_succ_le hj) hold hhj
    exact bound hi hem
  · have hsig : r.2.signerOf x = some v := by
      have hAuth : x.auth = .signed h.signer (.c1 h.slot) := ha
      obtain ⟨auth, msg, parts⟩ := x
      change auth = _ at hAuth
      subst auth
      exact congrArg some hk
    have hv' : r.2.ExecutionValid := hv
    obtain ⟨i, t, hi, hsend, hrel⟩ := hv'.unforgeable j v o q.time hd x hx v hsig (hcut ▸ hon)
    exact (Family.released_head_le_voted r hv (Nat.le_of_succ_le hj) hi hsend hrel h hm ha).trans
      hlow
  · exact hguard

end Consensus.EpbsGoldilocks

end
