module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastOwnBallot
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlotRun
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.ReadPoint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.EmitOnce
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Kernel
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PoolSeats
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RefinedCounted
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]
  {r : (epbsSystem ep V).Run}

private theorem tally_actor {v : V} {j : Nat} {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r v j) {e} (he : r.2.events[j]? = some e) : e.node = v := by
  by_contra hn
  have h := (Family.atCut_succ_other (r := r) v (i := j) (fun e' he' => by
    rw [he] at he'
    cases he'
    exact hn)).1
  unfold Reads.talliesAt at hq
  dsimp only at hq
  rw [h, Nat.sub_self, List.take_zero, List.reverse_nil] at hq
  exact List.not_mem_nil hq

open Classical in
/-- A cast-slot confirmation at or before a HEAD cast is optimistic. A horizon-honest supporter
was emitted strictly before the cast if the writer was earlier, or if its supporters were
already pooled at the cast's input without the cast's own ballot. -/
theorem castSlot_confirmation_earlier_support (hv : (epbsSystem ep V).Valid r)
    {v : V} {j : Nat} {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {a : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a)
    (hy : r.2.point.HonestAt v (r.2.cutTime (j + 1)))
    {i : Nat} (hij : i ≤ j) {p : Tally (Fintype.card V)} (hp : p ∈ Reads.talliesAt r v i)
    (hs : p.slot = a.slot) {x : Node}
    (hc : Compat.Confirms (Family.params (Reads.atCut r v j)) p x)
    (hF : 2 * ((r.2.sel (.c1 a.slot)).filter
      (fun k => ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon)).card <
      min (Fintype.card V) ep.headSeats)
    {P : Pool (Fintype.card V) Node}
    (hP : P ⊆ (Reads.atCut r v (i + 1)).node.ac.heads) (hOwn : i = j → ∀ u, (a, u) ∉ P)
    (hpool : ∀ b ∈ p.heads.support, b.slot = p.slot ∧ ∃ u, (b, u) ∈ P) :
    ∃ b k, k < j ∧ EmittedAt r b k ∧ b.slot = a.slot ∧ RunExtends r x b.target := by
  obtain ⟨e, he, -⟩ := cast_event r hv hq ha
  have hj := (List.getElem?_eq_some_iff.mp he).1
  have hi := hij.trans_lt hj
  have ht := Family.evtTime_le_evtTime hv hij hj
  have hh : r.2.cutTime (j + 1) ≤ r.2.horizon := by
    rw [show r.2.cutTime (j + 1) = e.time from Family.evtTime_of he]
    exact (hv.in_horizon _ (List.mem_of_getElem? he)).2
  have hΔ : (0 : Time) < r.1.ΔAC := r.1.ΔAC_pos
  obtain ⟨-, htime, -, hhi⟩ := head_cast_sends hv hq ha
  have hopt : p.kind = .optimistic := by
    rcases Compat.confirms_iff.mp hc with ⟨hr, -⟩ | ⟨ho, -⟩
    · obtain ⟨-, -, -, hpt, B, hB, -⟩ := Family.regular_event hv v hp hr
      have hpr := (AC.regTally_iff.mp hB).1
      change p.time = 4 * r.1.ΔAC * (p.slot + 1 : Nat) + 2 * r.1.ΔAC at hpr
      rw [hs] at hpr
      push_cast at hpr
      linarith only [hpr, hpt, ht, hhi, hΔ]
    · exact ho
  obtain ⟨hsize, hsupp⟩ := optimistic_quorum hopt hc
  let S := (optimisticSupporters p x).image Ballot.signer
  have hseat : S ⊆ r.2.sel (.c1 a.slot) := by
    intro k hk
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨hbs, u, hu⟩ := hpool b (hsupp b hb).1
    exact (hbs.trans hs) ▸ (Compat.seated_iff.mp (Compat.seated_atCut hv v (i + 1))).2 _ (hP hu)
  let F := (r.2.sel (.c1 a.slot)).filter (fun k => ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon)
  have hbad : 2 * (r.2.sel (.c1 a.slot) ∩ F).card < min (Fintype.card V) ep.headSeats := by
    rw [Finset.inter_eq_right.mpr (Finset.filter_subset _ _)]
    exact hF
  obtain ⟨k, hk, hkF⟩ := Compat.half_quorum_honest hseat (by
    change 3 * min (Fintype.card V) ep.headSeats ≤ 4 * S.card at hsize
    omega) hbad
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hk
  obtain ⟨hbs, u, hu⟩ := hpool b (hsupp b hb).1
  have hbH : r.2.point.HonestAt (r.2.key b.signer) (r.2.cutTime (i + 1)) :=
    fun hf => hkF (Finset.mem_filter.mpr ⟨hseat hk,
      fun h => h (r.2.point.faultyAt_mono (ht.trans hh) hf)⟩)
  obtain ⟨k, hk, hbE⟩ := pool_ballot_emitted hv (Nat.succ_le_of_lt hi) (hP hu) hbH
  have hbslot := hbs.trans hs
  have hkj : k < j := by
    by_contra hn
    have heq : k = j := by omega
    have hij' : i = j := by omega
    subst k
    obtain ⟨t, hbt, htb, -⟩ := emittedAt_iff.mp hbE
    have hkey : r.2.key b.signer = r.2.key a.signer :=
      (tally_actor hbt he).symm.trans
        ((tally_actor hq he).trans (emitted_signer_key hv hq ha).symm)
    have haE : EmittedAt r a j := by
      rw [emittedAt_iff, emitted_signer_key hv hq ha]
      exact ⟨q, hq, ha, htime ▸ hy⟩
    have hba := honestEmitsOnce_iff.mp (honestEmitsOnce_of_run hv) b a j j hbE haE
      (r.2.key.injective hkey) hbslot
    exact hOwn hij' u (hba ▸ hu)
  exact ⟨b, k, hkj, hbE, hbslot,
    runExtends_of_tally hv hi (fun hf => hy (r.2.point.faultyAt_mono ht hf)) hp (hsupp b hb).2⟩

open Classical in
/-- **Cast lock origin split.** On the actual walk input, each lock is below an earlier
ballot of the cast slot or below a recorded confirmation of a strictly older slot. -/
theorem walkInput_of_head_cast_lock_origins (hv : (epbsSystem ep V).Valid r)
    {v : V} {j : Nat} {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {a : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a)
    (hy : r.2.point.HonestAt v (r.2.cutTime (j + 1)))
    (hF : 2 * ((r.2.sel (.c1 a.slot)).filter
      (fun k => ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon)).card <
      min (Fintype.card V) ep.headSeats) :
    let sp := Family.params (Reads.atCut r v j)
    ∃ A, WalkInput sp q false A ∧ ∀ l ∈ A.locks,
      (∃ b k, k < j ∧ EmittedAt r b k ∧ b.slot = a.slot ∧ RunExtends r l.target b.target) ∨
      (l.slot < a.slot ∧ ∃ i p x, WrittenBy r l (j + 1) v i p x ∧
        (p.kind = .regular → l.slot + 2 ≤ a.slot)) := by
  intro sp
  obtain ⟨A, hOwn, -, -, -, -, -, -, hA, hPool, -, -, -, -, -, -, -, -, -, hOrigin, -⟩ :=
    walkInput_of_head_cast_locks_own hv hq ha hy
  obtain ⟨e, he, -⟩ := cast_event r hv hq ha
  have hj := (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨-, -, -, hhi⟩ := head_cast_sends hv hq ha
  have hsub := store_subset_honestBlocks hv (Nat.succ_le_of_lt hj) hy
  have toRun {x y : Node} (h : LocalExtends (Reads.atCut r v (j + 1)) x y) : RunExtends r x y :=
    runExtends_of_local hsub (hsub (Goldilocks.Store.cache_invariants _ _ _ _
      (AC.nodeChain_iff.mp (Family.nodeChain_atCut r v (j + 1))).1).1) h
  have bound {i : Nat} (hij : i ≤ j) {p : Tally (Fintype.card V)}
      (hp : p ∈ Reads.talliesAt r v i) {x : Node} (hc : Compat.Confirms sp p x) :
      p.slot ≤ a.slot ∧ (p.kind = .regular → p.slot + 2 ≤ a.slot) := by
    have hi := hij.trans_lt hj
    have hΔ : (0 : Time) < r.1.ΔAC := r.1.ΔAC_pos
    have ht := Family.evtTime_le_evtTime hv hij hj
    rcases Compat.confirms_iff.mp hc with ⟨hr, -⟩ | ⟨ho, -⟩
    · obtain ⟨-, -, -, hpt, B, hB, -⟩ := Family.regular_event hv v hp hr
      have hpr := (AC.regTally_iff.mp hB).1
      change p.time = 4 * r.1.ΔAC * (p.slot + 1 : Nat) + 2 * r.1.ΔAC at hpr
      have hgap : p.slot + 2 ≤ a.slot := by
        by_contra hn
        have hle : (a.slot : Int) ≤ (p.slot : Int) + 1 := by omega
        have hm := Int.mul_le_mul_of_nonneg_left hle (show 0 ≤ 4 * r.1.ΔAC by positivity)
        push_cast at hpr
        linarith only [hpr, hpt, ht, hhi, hm, hΔ]
      exact ⟨by omega, fun _ => hgap⟩
    · refine ⟨?_, fun hr => by rw [ho] at hr; cases hr⟩
      by_contra hn
      have hle : (a.slot : Int) + 1 ≤ p.slot := by omega
      have hm := Int.mul_le_mul_of_nonneg_left hle (show 0 ≤ 4 * r.1.ΔAC by positivity)
      rw [Int.mul_add, Int.mul_one] at hm
      have hps := (AC.optTally_iff.mp (Family.optimistic_event hv v hp ho)).1
      have hpt := (tally_frame_retained r.2 hv v i hi p hp).1
      have h0 := (hv.in_horizon _ (List.mem_of_getElem? (List.getElem?_eq_getElem hi))).1
      rw [← Family.evtTime_of (List.getElem?_eq_getElem hi)] at h0
      rw [hpt] at hps
      let spi := Family.params (Reads.atCut r v i)
      have hts := (ProtocolBlocks.ts_le_iff_le_slot spi h0 p.slot).mpr
        (Int.ofNat_le.mpr hps.le)
      change 4 * r.1.ΔAC * p.slot ≤ evtTime r i at hts
      linarith only [hts, ht, hhi, hm, hΔ]
  have older {l : Lock} {i : Nat} (hij : i ≤ j) {p : Tally (Fintype.card V)}
      (hp : p ∈ Reads.talliesAt r v i) (hs : p.slot = l.slot) (hpool : ReadPooled r v i p)
      {x : Node} (hc : Compat.Confirms sp p x) (hpath : RunExtends r l.target x) :
      WrittenBy r l (j + 1) v i p x ∧ (p.kind = .regular → l.slot + 2 ≤ a.slot) :=
    ⟨writtenBy_iff.mpr ⟨by omega, hij.trans_lt hj,
      fun hf => hy (r.2.point.faultyAt_mono (Family.evtTime_le_evtTime hv hij hj) hf),
      hp, hs, hpool, hc, hpath⟩, fun hr => hs ▸ (bound hij hp hc).2 hr⟩
  refine ⟨A, hA, fun l hl => ?_⟩
  rcases hOrigin l hl with ⟨l₀, hl₀, hs₀, -, -, hpath⟩ | ⟨p, hp, hps, -, ⟨x, hc, hpath⟩, -, hpool⟩
  · obtain ⟨i, hij, p, hp, hps, hpool, -, x, hc, hx⟩ := writer_atCut v j l₀ hl₀
    have hps' := hps.trans hs₀
    have hpath' := toRun (hpath.trans (hx.mono (store_grows_atCut_succ v)))
    rcases (bound hij.le hp hc).1.lt_or_eq with hlt | hEq
    · exact Or.inr ⟨hps' ▸ hlt, i, p, x, older hij.le hp hps' hpool hc hpath'⟩
    · obtain ⟨b, k, hk, hb, hbs, hbx⟩ := castSlot_confirmation_earlier_support hv hq ha hy
        hij.le hp hEq hc hF (fun _ h => h) (fun heq => (hij.ne heq).elim)
        (fun b hb => (readPooled_iff.mp hpool) b (Finset.mem_union_right _ hb))
      exact Or.inl ⟨b, k, hk, hb, hbs, runExtends_trans hpath' hbx⟩
  · rcases (bound le_rfl hp hc).1.lt_or_eq with hlt | hEq
    · have hpool' : ReadPooled r v j p := readPooled_iff.mpr fun b hb => by
        obtain ⟨hbs, u, hu⟩ := hpool b hb
        exact ⟨hbs, u, hPool hu⟩
      exact Or.inr ⟨hps ▸ hlt, j, p, x, older le_rfl hp hps hpool' hc (toRun hpath)⟩
    · obtain ⟨b, k, hk, hb, hbs, hbx⟩ := castSlot_confirmation_earlier_support hv hq ha hy
        le_rfl hp hEq hc hF hPool (fun _ => hOwn)
        (fun b hb => hpool b (Finset.mem_union_right _ hb))
      exact Or.inl ⟨b, k, hk, hb, hbs, runExtends_trans (toRun hpath) hbx⟩

open Classical in
/-- **Cast lock bound from the earlier ballots and older transfers.** The ballot induction
hypothesis is used only at events strictly before this cast. The older writer goes to the
proposal independently, with the live-lock bound and the regular writer's two-slot gap. -/
theorem walkInput_locks_below_of_older_transfer (hv : (epbsSystem ep V).Valid r)
    {v : V} {j : Nat} {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {a : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a)
    (hy : r.2.point.HonestAt v (r.2.cutTime (j + 1)))
    (hF : 2 * ((r.2.sel (.c1 a.slot)).filter
      (fun k => ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon)).card <
      min (Fintype.card V) ep.headSeats) {Q : Beacon (Fintype.card V)}
    (hIH : ∀ b k, k < j → EmittedAt r b k → b.slot = a.slot →
      b.target = ⟨Q.root, .pending⟩)
    (hOlder : ∀ l, a.slot ≤ l.expiry → l.slot < a.slot →
      ∀ i p x, WrittenBy r l (j + 1) v i p x →
        (p.kind = .regular → l.slot + 2 ≤ a.slot) → RunExtends r l.target ⟨Q.root, .pending⟩)
    (hFrame : ∀ x, (∃ B ∈ q.frame.tree, B.root = x.root) →
      RunExtends r x ⟨Q.root, .pending⟩ → Extends q.frame x ⟨Q.root, .pending⟩) :
    let sp := Family.params (Reads.atCut r v j)
    ∃ A, WalkInput sp q false A ∧ ∀ l ∈ A.locks, sp.slot q.time ≤ l.expiry →
      (∃ B ∈ q.frame.tree, B.root = l.target.root) →
      Extends q.frame l.target ⟨Q.root, .pending⟩ := by
  obtain ⟨-, -, hs, -, -⟩ := walkInput_of_head_cast r hv hq ha
  obtain ⟨A, hA, hOrigin⟩ := walkInput_of_head_cast_lock_origins hv hq ha hy hF
  refine ⟨A, hA, fun l hl hLive hRoot => hFrame l.target hRoot ?_⟩
  rcases hOrigin l hl with ⟨b, k, hk, hb, hbs, hPath⟩ | ⟨hOld, i, p, x, hWrite, hGap⟩
  · rwa [hIH b k hk hb hbs] at hPath
  · exact hOlder l (hs ▸ hLive) hOld i p x hWrite hGap

end Consensus.EpbsGoldilocks
