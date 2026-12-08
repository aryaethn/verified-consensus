module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LockWrite
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.Reads
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LocalPath
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.ReaderLocks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OptimisticSupporter
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlotRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.EmitOnce
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # The pre-cast locks of an honest next-slot cast are on the candidate's line

`hRunStep` of `nextSlotBallot_above` at one cast (`castLocks_comparable`), from the lock provenance
of the pre-cast state (`walkInput_of_head_cast_locks`): a lock moved from the cut before the event
is below a lock of that cut, on `b`'s line by `recentLock_comparable` and the claim for the earlier
events; a lock written in the event by an optimistic tally is below a node its 3/4 quorum supports,
which an honest supporter emitted before the event supports (`optimistic_supporter_emitted`; the
cast itself is not in the pre-cast pool); a regular tally of a slot at least `b.slot` is not read
before `ts(b.slot + 1) + 2Δ`. -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- Comparability with `b` passes down a refined extension. -/
private theorem comparable_below (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {b x y : Node} (hy : NodesComparable r b y)
    (hxy : RunExtends r x y) : NodesComparable r b x := by
  rcases nodesComparable_iff.mp hy with h | h
  · exact nodesComparable_of_common hv hnc h hxy
  · exact nodesComparable_iff.mpr (Or.inr (runExtends_trans hxy h))

/-- A node with a tally appended at event `j` is the node of that event. -/
private theorem talliesAt_node {w : V} {j : Nat} {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r w j) : ∀ e, r.2.events[j]? = some e → e.node = w := by
  intro e he
  by_contra hw
  have hsame : Reads.atCut r w (j + 1) = Reads.atCut r w j := by
    unfold Reads.atCut
    rw [r.2.stateBefore_succ he]
    congr 1
    cases e <;> exact Function.update_of_ne (Ne.symm hw) ..
  unfold Reads.talliesAt at hq
  dsimp only at hq
  rw [hsame, Nat.sub_self, List.take_zero, List.reverse_nil] at hq
  exact List.not_mem_nil hq

open Classical in
/-- **The pre-cast locks of an honest cast are on a line kept by the earlier honest ballots.**
Let `v`, honest after event `j`, emit the slot-`(lo + 1)` HEAD `h` with the tally `q`, read from
the pre-cast state `A` with the lock provenance of `walkInput_of_head_cast_locks` (`hlocks`) and
without `h` in its pool (`hOwn`). Given that the seated horizon-honest ballots of slot at least
`lo` emitted before the event are comparable with `P` (`hLine`, used at slot `lo` too: for the
counted ballots of the cut's fast locks of slot `lo` and the supporters of an optimistic writer of
slot `lo`), the committee bound at `lo` and later, and the optimistic writers' committee bound
(`hOpt`), every lock of `A` of slot `lo` or later is comparable with `P`. Stated from a slot
`m ≥ lo` on: the ballots, optimistic writers and locks of slot at least `m`, with the committee
bound from `m` (the first transfer of a slot-`lo` lock excludes its own slot). -/
theorem castLocks_comparable_from (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r)
    {P : Node} {lo m : Nat} (hm : lo ≤ m) (hF : CommitteeHonestHalf r m)
    {v : V} {j : Nat} (hjl : j < r.2.events.length)
    (hvh : r.2.point.HonestAt v (r.2.cutTime (j + 1)))
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {h : HeadVote (Fintype.card V)} (hh : q.emittedHead = some h) (hhs : h.slot = lo + 1)
    (hsig : r.2.key h.signer = v)
    (hLine : ∀ a jc, jc < j → EmittedAt r a jc →
      r.2.point.HonestAt (r.2.key a.signer) r.2.horizon → a.signer ∈ r.2.sel (.c1 a.slot) →
      m ≤ a.slot → NodesComparable r P a.target)
    (hOpt : ∀ q' ∈ Reads.talliesAt r v j, q'.kind = .optimistic → m ≤ q'.slot →
      2 * ((r.2.sel (.c1 q'.slot)).filter
        (fun k => ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon)).card <
        min (Fintype.card V) ep.headSeats)
    {A : State (Fintype.card V)}
    (hlocks : ∀ l ∈ A.locks,
      (∃ l₀ ∈ (Reads.atCut r v j).node.ac.locks, l₀.slot = l.slot ∧ l₀.fast = l.fast ∧
        l₀.expiry = l.expiry ∧ LocalExtends (Reads.atCut r v (j + 1)) l.target l₀.target) ∨
      ∃ q' ∈ Reads.talliesAt r v j, q'.slot = l.slot ∧ (q'.kind = .optimistic → l.fast = true) ∧
        (∃ x, Compat.Confirms (Family.params (Reads.atCut r v j)) q' x ∧
          LocalExtends (Reads.atCut r v (j + 1)) l.target x) ∧
        (∀ B ∈ q'.frame.tree, ∃ D ∈ (Reads.atCut r v (j + 1)).node.fg.tree,
          eraseBlock D = eraseBlock B) ∧
        ∀ c ∈ q'.heads.held ∪ q'.heads.support, c.slot = q'.slot ∧ ∃ u, (c, u) ∈ A.heads)
    (hOwn : ∀ u, (h, u) ∉ A.heads) :
    ∀ l ∈ A.locks, m ≤ l.slot → NodesComparable r P l.target := by
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hsubH := store_subset_honestBlocks hv hjl hvh
  have toRun : ∀ {x y : Node}, LocalExtends (Reads.atCut r v (j + 1)) x y → RunExtends r x y :=
    fun hxy => runExtends_of_local hsubH (hsubH (Goldilocks.Store.cache_invariants _ _ _ _
      (AC.nodeChain_iff.mp (Family.nodeChain_atCut r v (j + 1))).1).1) hxy
  obtain ⟨-, hct, hlo, hhi⟩ := head_cast_sends hv hq hh
  rw [hhs] at hlo hhi
  push_cast at hlo hhi
  have hseat := fun c jc (hc : EmittedAt r c jc) => emittedAt_seated hv hc
  have hvj : r.2.point.HonestAt v (r.2.cutTime j) := fun hf =>
    hvh (r.2.point.faultyAt_mono
      (((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono j (j + 1)
        (Nat.le_succ j) hjl) hf)
  intro l hl hls
  rcases hlocks l hl with ⟨l₀, hl₀, hs₀, -, -, hx₀⟩ | ⟨q', hq', hqs', -, ⟨x, hc, hlx⟩, -, hcnt⟩
  · -- a lock of the cut before the event
    have hT : ∀ k < j, ∀ e, r.2.events[k]? = some e → e.node = v → e.phase ≠ 0 →
        e.time < 4 * r.1.ΔAC * (m + 1 : Nat) + 2 * r.1.ΔAC := by
      intro k hk e he _ _
      have := Family.evtTime_le_evtTime hv hk.le hjl
      rw [Family.evtTime_of he] at this
      have hle : ((lo + 1 : Nat) : Int) ≤ ((m + 1 : Nat) : Int) := by exact_mod_cast (by omega)
      have := mul_le_mul_of_nonneg_left hle (by linarith : (0 : Int) ≤ 4 * r.1.ΔAC)
      push_cast at this ⊢
      linarith
    exact comparable_below hv hnc
      (recentLock_comparable hv hnc hF hLine hjl.le hvj hT hl₀ (hs₀ ▸ hls)) (toRun hx₀)
  rcases Compat.confirms_iff.mp hc with ⟨hkr, -⟩ | ⟨hko, -⟩
  · -- a regular tally of slot at least `lo` is read at `ts(slot + 1) + 2Δ`, after the cast
    obtain ⟨-, -, -, hqt, A₂, hR, -⟩ := Family.regular_event hv v hq' hkr
    have htime := (AC.regTally_iff.mp hR).1
    change q'.time = 4 * r.1.ΔAC * ((q'.slot + 1 : Nat) : Int) + 2 * r.1.ΔAC at htime
    have hle : ((lo + 1 : Nat) : Int) ≤ ((q'.slot + 1 : Nat) : Int) := by
      exact_mod_cast (by omega : lo + 1 ≤ q'.slot + 1)
    have := mul_le_mul_of_nonneg_left hle (by linarith : (0 : Int) ≤ 4 * r.1.ΔAC)
    push_cast at this htime hlo hhi
    linarith
  · -- an optimistic tally: an honest supporter emitted before the event
    obtain ⟨hS3, hSm⟩ := optimistic_quorum (L := Reads.atCut r v j) hko hc
    obtain ⟨a, j', hj'j, haE, has, hxa, hasup, hah⟩ := optimistic_supporter_emitted hv hjl hvh hq'
      hko (d := r.2.horizon)
      (by
        obtain ⟨e, he, het⟩ := cast_event r hv hq hh
        have hc : r.2.cutTime (j + 1) = e.time := by simp only [Model.Run.cutTime, he]
        rw [hc]
        exact ((show r.2.ExecutionValid from hv).in_horizon e (List.mem_of_getElem? he)).2)
      (hOpt q' hq' hko (hqs' ▸ hls)) hS3 hSm
    have hlx' := toRun hlx
    rcases Nat.lt_or_ge j' j with hlt | hge
    · exact comparable_below hv hnc (hLine a j' hlt haE hah (hseat a j' haE) (has ▸ hqs' ▸ hls))
        (runExtends_trans hlx' hxa)
    · -- the supporter would be the cast itself, which is not in the pre-cast pool
      have hjj : j = j' := le_antisymm hge hj'j
      subst hjj
      exfalso
      obtain ⟨-, u, hu⟩ := hcnt a (Finset.mem_union_right _ hasup)
      obtain ⟨e, he, het⟩ := cast_event r hv hq hh
      have hcut : r.2.cutTime (j + 1) = q.time := by
        simpa only [Model.Run.cutTime, he] using het
      have hhE : EmittedAt r h j :=
        emittedAt_iff.mpr ⟨q, hsig ▸ hq, hh, hsig ▸ hcut ▸ hvh⟩
      obtain ⟨qa, hqa, hea, -⟩ := emittedAt_iff.mp haE
      have hka : r.2.key a.signer = v :=
        (talliesAt_node hqa e he).symm.trans (talliesAt_node hq e he)
      obtain ⟨-, -, hlo', hhi'⟩ := head_cast_sends hv hqa hea
      have hsl : a.slot = h.slot := by
        rw [hhs]
        have h1 : ((a.slot : Nat) : Int) < ((lo + 2 : Nat) : Int) := by
          by_contra hc
          push Not at hc
          have := mul_le_mul_of_nonneg_left hc (by linarith : (0 : Int) ≤ 4 * r.1.ΔAC)
          push_cast at this hlo' hhi
          linarith
        have h2 : ((lo + 1 : Nat) : Int) ≤ ((a.slot : Nat) : Int) := by
          by_contra hc
          push Not at hc
          have hc' : ((a.slot + 1 : Nat) : Int) ≤ ((lo + 1 : Nat) : Int) := by
            push_cast at hc ⊢; omega
          have := mul_le_mul_of_nonneg_left hc' (by linarith : (0 : Int) ≤ 4 * r.1.ΔAC)
          push_cast at this hhi' hlo
          linarith
        push_cast at h1 h2
        omega
      have hah' : a = h := honestEmitsOnce_iff.mp (honestEmitsOnce_of_run hv) a h j j haE hhE
        (r.2.key.injective (hka.trans hsig.symm)) hsl
      exact hOwn u (hah' ▸ hu)

open Classical in
/-- `castLocks_comparable_from` from the batch slot `lo` itself. -/
theorem castLocks_comparable_gen (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r)
    {P : Node} {lo : Nat} (hF : CommitteeHonestHalf r lo)
    {v : V} {j : Nat} (hjl : j < r.2.events.length)
    (hvh : r.2.point.HonestAt v (r.2.cutTime (j + 1)))
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {h : HeadVote (Fintype.card V)} (hh : q.emittedHead = some h) (hhs : h.slot = lo + 1)
    (hsig : r.2.key h.signer = v)
    (hLine : ∀ a jc, jc < j → EmittedAt r a jc →
      r.2.point.HonestAt (r.2.key a.signer) r.2.horizon → a.signer ∈ r.2.sel (.c1 a.slot) →
      lo ≤ a.slot → NodesComparable r P a.target)
    (hOpt : ∀ q' ∈ Reads.talliesAt r v j, q'.kind = .optimistic → lo ≤ q'.slot →
      2 * ((r.2.sel (.c1 q'.slot)).filter
        (fun k => ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon)).card <
        min (Fintype.card V) ep.headSeats)
    {A : State (Fintype.card V)}
    (hlocks : ∀ l ∈ A.locks,
      (∃ l₀ ∈ (Reads.atCut r v j).node.ac.locks, l₀.slot = l.slot ∧ l₀.fast = l.fast ∧
        l₀.expiry = l.expiry ∧ LocalExtends (Reads.atCut r v (j + 1)) l.target l₀.target) ∨
      ∃ q' ∈ Reads.talliesAt r v j, q'.slot = l.slot ∧ (q'.kind = .optimistic → l.fast = true) ∧
        (∃ x, Compat.Confirms (Family.params (Reads.atCut r v j)) q' x ∧
          LocalExtends (Reads.atCut r v (j + 1)) l.target x) ∧
        (∀ B ∈ q'.frame.tree, ∃ D ∈ (Reads.atCut r v (j + 1)).node.fg.tree,
          eraseBlock D = eraseBlock B) ∧
        ∀ c ∈ q'.heads.held ∪ q'.heads.support, c.slot = q'.slot ∧ ∃ u, (c, u) ∈ A.heads)
    (hOwn : ∀ u, (h, u) ∉ A.heads) :
    ∀ l ∈ A.locks, lo ≤ l.slot → NodesComparable r P l.target :=
  castLocks_comparable_from hv hnc le_rfl hF hjl hvh hq hh hhs hsig hLine hOpt hlocks hOwn

end Consensus.EpbsGoldilocks

end
