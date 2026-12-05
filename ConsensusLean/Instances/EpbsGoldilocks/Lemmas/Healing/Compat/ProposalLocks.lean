module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.ParentSplit
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RefinedCounted
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Kernel
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PoolSeats
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlotRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Lemmas.Model.Candidates

/-! # Counted provenance at a proposer read

A lock recent enough to affect the proposer walk at the start of slot `s + 1` is of
slot `s`. The regular tally of `s` has not happened yet, so the lock has an optimistic
writer. Its quorum supplies an honest counted ballot, with the refined path preserved.
-/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- Each lock from the previous slot or later in the read state of a slot-start tick of
`v` at `ts(s + 1)`, honest then, has an honest counted ballot emitted by the tick. The lock
part of `walkInput_of_proposal_locks`, without the release of a proposal. -/
theorem proposal_locks_counted_of_tick (hv : (epbsSystem ep V).Valid r) {s i : Nat} {v : V}
    {t : Time} (ht : t = 4 * r.1.ΔAC * (s + 1 : Nat))
    (he : r.2.events[i]? = some (.tick v t)) (hF : CommitteeHonestHalf r s)
    (hon : r.2.point.HonestAt v t) :
    ∀ l ∈ (eraseState (proposalRead ep r i v t).node.ac).locks, s ≤ l.slot → ∃ a j,
      EmittedAt r a j ∧ r.2.cutTime (j + 1) ≤ t ∧ a.slot = l.slot ∧
        RunExtends r l.target a.target := by
  classical
  have hi := (List.getElem?_eq_some_iff.mp he).1
  have hcut : r.2.cutTime (i + 1) = t := Family.evtTime_of he
  have htime := hv.in_horizon _ (List.mem_of_getElem? he)
  have hw := hv.tick_awake v t (List.mem_of_getElem? he)
  obtain ⟨post, hd⟩ : ∃ post, (Model.protoOf (epbsFamily ep) r.1).duties t = [.tick t] ++ post :=
    ⟨_, rfl⟩
  let L := proposalRead ep r i v t
  have hL : (Family.tickPre r v i t [.tick t]).1.st = L := by
    rw (config := {transparency := .default})
      [Family.tickPre_eq, r.2.runDuties_cons, r.2.runDuties_nil]
    rfl
  obtain ⟨hslots, hchain⟩ := Family.lockSlot_proposalRead r hv ht he
  intro l hl hsl
  change l ∈ L.node.ac.locks at hl
  have hrs : l.slot = s := le_antisymm ((AC.lockSlot_iff.mp hslots).2 l hl).1 hsl
  obtain ⟨j, hj, q, hq, hqs, hp, -, x, hc, hx⟩ :=
    writer_tickPre v he hw hd l (hL ▸ hl)
  have hxL : LocalExtends L l.target x := hL ▸ hx
  have hjle : j ≤ i := by omega
  have hjlen := hjle.trans_lt hi
  have hjt : r.2.cutTime (j + 1) ≤ t := (Family.evtTime_le_evtTime hv hjle hi).trans_eq hcut
  have hkind : q.kind = .optimistic := by
    rcases Compat.confirms_iff.mp hc with ⟨hk, -⟩ | ⟨hk, -⟩
    · obtain ⟨-, -, -, hqj, B, hB, -⟩ := Family.regular_event hv v hq hk
      have hqt := (AC.regTally_iff.mp hB).1
      change q.time = 4 * r.1.ΔAC * (q.slot + 1 : Nat) + 2 * r.1.ΔAC at hqt
      rw [hqs, hrs, ← ht] at hqt
      have hqle : q.time ≤ t := hqj.trans hjt
      exact (not_lt_of_ge hqle (hqt ▸ lt_add_of_pos_right _
        (Int.mul_pos (by decide : (0 : Int) < 2) r.1.ΔAC_pos))).elim
    · exact hk
  obtain ⟨hsize, hsupp⟩ := optimistic_quorum hkind hc
  let S := (optimisticSupporters q x).image Ballot.signer
  change 3 * min (Fintype.card V) ep.headSeats ≤ 4 * S.card at hsize
  have hpool : ∀ b ∈ optimisticSupporters q x, b.slot = q.slot ∧
      ∃ u, (b, u) ∈ (Reads.atCut r v (j + 1)).node.ac.heads :=
    fun b hb => (readPooled_iff.mp hp) b (Finset.mem_union_right _ (hsupp b hb).1)
  have hseats : S ⊆ r.2.sel (.c1 l.slot) := by
    intro k hk
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨hbs, u, hu⟩ := hpool b hb
    exact (hbs.trans hqs) ▸ (Compat.seated_iff.mp (Compat.seated_atCut hv v (j + 1))).2 _ hu
  let F := (r.2.sel (.c1 l.slot)).filter (fun k => ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon)
  have hstart : 4 * r.1.ΔAC * l.slot ≤ r.2.horizon := by
    have hΔ : 0 ≤ 4 * r.1.ΔAC := Int.mul_nonneg (by decide) r.1.ΔAC_pos.le
    have hs : (l.slot : Int) ≤ ((s + 1 : Nat) : Int) := by omega
    exact (Int.mul_le_mul_of_nonneg_left hs hΔ).trans (ht ▸ htime.2)
  have hbad : 2 * (r.2.sel (.c1 l.slot) ∩ F).card < min (Fintype.card V) ep.headSeats := by
    rw [Finset.inter_eq_right.mpr (Finset.filter_subset _ _)]
    exact committeeHonestHalf_iff.mp hF l.slot hsl hstart
  obtain ⟨k, hk, hkF⟩ := Compat.half_quorum_honest hseats (by omega) hbad
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hk
  have haH : r.2.point.HonestAt (r.2.key a.signer) r.2.horizon := by
    by_contra hf
    exact hkF (Finset.mem_filter.mpr ⟨hseats hk, hf⟩)
  obtain ⟨has, u, hu⟩ := hpool a ha
  have hjhon : r.2.point.HonestAt v (r.2.cutTime (j + 1)) :=
    fun hf => hon (r.2.faultyAt_mono hjt hf)
  obtain ⟨j', hj', hem⟩ := pool_ballot_emitted hv (Nat.succ_le_of_lt hjlen) hu
    (fun hf => haH (r.2.faultyAt_mono (hjt.trans htime.2) hf))
  have hsub : L.node.fg.tree ⊆ HonestBlocks r := by
    rw (config := {transparency := .default}) [← hL]
    exact (tickPre_store_sub hv he hw hd).trans (store_subset_honestBlocks hv hi (hcut ▸ hon))
  obtain ⟨R, hR, -⟩ := (AC.nodeChain_iff.mp hchain).2.2.1 l hl
  exact ⟨a, j', hem, (Family.evtTime_le_evtTime hv (by omega : j' ≤ j) hjlen).trans hjt,
    has.trans hqs, runExtends_trans (runExtends_of_local hsub (hsub hR) hxL)
      (runExtends_of_tally hv hjlen hjhon hq (hsupp a ha).2)⟩


/-- The proposer tally replays its read state, and each lock from the previous slot or later
in that state has an honest counted ballot emitted by the proposal time. -/
theorem walkInput_of_proposal_locks (hv : (epbsSystem ep V).Valid r)
    {s i : Nat} {C : Beacon (Fintype.card V)} (hCs : C.slot = s + 1) (hC : Proposed ep r i C)
    {qp : Tally (Fintype.card V)} (hpq : qp ∈ Reads.talliesAt r (r.2.key C.proposer) i)
    (hpk : qp.kind = .proposer) (hF : CommitteeHonestHalf r s)
    (hon : r.2.point.HonestAt (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot)) :
    let t : Time := 4 * r.1.ΔAC * C.slot
    let v := r.2.key C.proposer
    let A := eraseState (proposalRead ep r i v t).node.ac
    WalkInput (Family.params (Reads.atCut r v i)) qp true A ∧
      ∀ l ∈ A.locks, s ≤ l.slot → ∃ a j, EmittedAt r a j ∧
        r.2.cutTime (j + 1) ≤ t ∧ a.slot = l.slot ∧ RunExtends r l.target a.target := by
  classical
  intro t v A
  have ht : t = 4 * r.1.ΔAC * (s + 1 : Nat) :=
    congrArg (fun n : Nat => 4 * r.1.ΔAC * (n : Int)) hCs
  have he : r.2.events[i]? = some (.tick v t) := hC.1
  refine ⟨?_, ?_⟩
  · have h := proposed_read_walkInput r hCs hC hpq hpk
    rw (config := {transparency := .default}) [← ht] at h
    exact h
  exact proposal_locks_counted_of_tick hv ht he hF hon

end Consensus.EpbsGoldilocks

end
