module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastOwnBallot
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlotRun
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.ReadPoint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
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
        (p.kind = .regular → l.slot + 2 ≤ a.slot) ∧ (p.kind = .optimistic → l.fast = true) ∧
        ((∃ l₀ ∈ (Reads.atCut r v j).node.ac.locks, l₀.slot = l.slot ∧ l₀.fast = l.fast ∧
          l₀.expiry = l.expiry ∧ LocalExtends (Reads.atCut r v (j + 1)) l.target l₀.target) ∨
          i = j)) := by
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
  rcases hOrigin l hl with ⟨l₀, hl₀, hs₀, hf₀, hexp, hpath⟩ |
    ⟨p, hp, hps, hfast, ⟨x, hc, hpath⟩, -, hpool⟩
  · obtain ⟨i, hij, p, hp, hps, hpool, hfast, x, hc, hx⟩ := writer_atCut v j l₀ hl₀
    have hps' := hps.trans hs₀
    have hpath' := toRun (hpath.trans (hx.mono (store_grows_atCut_succ v)))
    rcases (bound hij.le hp hc).1.lt_or_eq with hlt | hEq
    · obtain ⟨hw, hg⟩ := older hij.le hp hps' hpool hc hpath'
      exact Or.inr ⟨hps' ▸ hlt, i, p, x, hw, hg, hf₀ ▸ hfast,
        Or.inl ⟨l₀, hl₀, hs₀, hf₀, hexp, hpath⟩⟩
    · obtain ⟨b, k, hk, hb, hbs, hbx⟩ := castSlot_confirmation_earlier_support hv hq ha hy
        hij.le hp hEq hc hF (fun _ h => h) (fun heq => (hij.ne heq).elim)
        (fun b hb => (readPooled_iff.mp hpool) b (Finset.mem_union_right _ hb))
      exact Or.inl ⟨b, k, hk, hb, hbs, runExtends_trans hpath' hbx⟩
  · rcases (bound le_rfl hp hc).1.lt_or_eq with hlt | hEq
    · have hpool' : ReadPooled r v j p := readPooled_iff.mpr fun b hb => by
        obtain ⟨hbs, u, hu⟩ := hpool b hb
        exact ⟨hbs, u, hPool hu⟩
      obtain ⟨hw, hg⟩ := older le_rfl hp hps hpool' hc (toRun hpath)
      exact Or.inr ⟨hps ▸ hlt, j, p, x, hw, hg, hfast, Or.inr rfl⟩
    · obtain ⟨b, k, hk, hb, hbs, hbx⟩ := castSlot_confirmation_earlier_support hv hq ha hy
        le_rfl hp hEq hc hF hPool (fun _ => hOwn)
        (fun b hb => hpool b (Finset.mem_union_right _ hb))
      exact Or.inl ⟨b, k, hk, hb, hbs, runExtends_trans (toRun hpath) hbx⟩

private theorem older_writer_before_slot (hv : (epbsSystem ep V).Valid r)
    {v : V} {i s : Nat} (hi : i < r.2.events.length) {p : Tally (Fintype.card V)}
    (hp : p ∈ Reads.talliesAt r v i) {x : Node}
    (hc : Compat.Confirms (Family.params (Reads.atCut r v i)) p x)
    (hs : p.slot < s) (hdeadline : r.2.cutTime (i + 1) ≤ slotStart r s + r.1.ΔAC) :
    r.2.cutTime (i + 1) < slotStart r s := by
  rw [← (tally_frame_retained r.2 hv v i hi p hp).1] at hdeadline
  rw [← (tally_frame_retained r.2 hv v i hi p hp).1]
  unfold slotStart at hdeadline ⊢
  have hΔ := r.1.ΔAC_pos
  rcases Compat.confirms_iff.mp hc with ⟨hr, -⟩ | ⟨ho, -⟩
  · obtain ⟨-, -, -, -, A, hA, -⟩ := Family.regular_event hv v hp hr
    have ht := (AC.regTally_iff.mp hA).1
    change p.time = 4 * r.1.ΔAC * (p.slot + 1 : Nat) + 2 * r.1.ΔAC at ht
    have hgap : ((p.slot + 1 : Nat) : Int) + 1 ≤ s := by
      by_contra hn
      have hm := mul_le_mul_of_nonneg_left (show (s : Int) ≤ ↑(p.slot + 1) by omega)
        (show 0 ≤ 4 * r.1.ΔAC by positivity)
      linarith
    have hm := mul_le_mul_of_nonneg_left hgap (show 0 ≤ 4 * r.1.ΔAC by positivity)
    linarith
  · have ht := (AC.optTally_iff.mp (Family.optimistic_event hv v hp ho)).2.1
    change p.time < 4 * r.1.ΔAC * p.slot + 2 * r.1.ΔAC at ht
    have hgap : (p.slot : Int) + 1 ≤ s := by exact_mod_cast hs
    have hm := mul_le_mul_of_nonneg_left hgap (show 0 ≤ 4 * r.1.ΔAC by positivity)
    linarith

private theorem older_lock_at_early_cut (hv : (epbsSystem ep V).Valid r) {v : V} {s : Nat} :
    ∀ {n}, n ≤ r.2.events.length → r.2.cutTime n ≤ slotStart r s + r.1.ΔAC →
    ∀ l ∈ (Reads.atCut r v n).node.ac.locks, l.slot < s →
      ∃ k ≤ n, r.2.cutTime k < slotStart r s ∧
        ∃ L ∈ (Reads.atCut r v k).node.ac.locks, L.slot = l.slot ∧ L.fast = l.fast ∧
          LocalExtends (Reads.atCut r v n) l.target L.target := by
  intro n
  induction n with
  | zero =>
    intro _ _ l hl _
    change l ∈ ([] : List Lock) at hl
    cases hl
  | succ i ih =>
    intro hn ht l hl hs
    by_cases h : r.2.cutTime (i + 1) < slotStart r s
    · exact ⟨i + 1, le_rfl, h, l, hl, rfl, rfl, .refl _⟩
    obtain ⟨qs, hqs, hS⟩ := Compat.wMoved_iff.mp (wMoved_atCut_succ (r := r) v (j := i))
    rcases hS l hl with ⟨l₀, hl₀, hf, he, hp⟩ | ⟨p, hp, he, -, ⟨x, hc, -⟩, -⟩
    · have hmono := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
        i (i + 1) (by omega) hn
      obtain ⟨k, hk, hkt, L, hL, hLs, hLf, hpath⟩ := ih (by omega)
        (hmono.trans ht) l₀ hl₀ (he ▸ hs)
      exact ⟨k, by omega, hkt, L, hL, hLs.trans he, hLf.trans hf,
        hp.trans (hpath.mono (store_grows_atCut_succ v))⟩
    · exact (h (older_writer_before_slot hv (by omega) ((mem_talliesAt_of_append hqs).mpr hp)
        hc (he ▸ hs) ht)).elim

/-- An older pre-cast lock comes from an actual stored lock before slot opening. Its target
may have moved down since then; the lock at the immediate pre-event cut retains its expiry. -/
theorem older_cast_lock_at_early_cut (hv : (epbsSystem ep V).Valid r)
    {v : V} {j : Nat} {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {a : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a) {l : Lock} (hs : l.slot < a.slot)
    (hOrigin :
      (∃ l₀ ∈ (Reads.atCut r v j).node.ac.locks, l₀.slot = l.slot ∧ l₀.fast = l.fast ∧
        l₀.expiry = l.expiry ∧ LocalExtends (Reads.atCut r v (j + 1)) l.target l₀.target) ∨
      ∃ p ∈ Reads.talliesAt r v j, p.slot = l.slot ∧
        ∃ x, Compat.Confirms (Family.params (Reads.atCut r v j)) p x) :
    ∃ k ≤ j, r.2.cutTime k < slotStart r a.slot ∧
      ∃ L ∈ (Reads.atCut r v k).node.ac.locks, L.slot = l.slot ∧ L.fast = l.fast ∧
        LocalExtends (Reads.atCut r v (j + 1)) l.target L.target ∧
        ∃ l₀ ∈ (Reads.atCut r v j).node.ac.locks, l₀.slot = l.slot ∧ l₀.expiry = l.expiry := by
  obtain ⟨e, he, -⟩ := cast_event r hv hq ha
  have hj := (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨-, -, hlo, hhi⟩ := head_cast_sends hv hq ha
  change slotStart r a.slot ≤ r.2.cutTime (j + 1) at hlo
  change r.2.cutTime (j + 1) ≤ slotStart r a.slot + r.1.ΔAC at hhi
  rcases hOrigin with ⟨l₀, hl₀, he₀, hf₀, hx, hp⟩ | ⟨p, hp, he', x, hx⟩
  · have hm := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
      j (j + 1) (Nat.le_succ j) (Nat.succ_le_of_lt hj)
    obtain ⟨k, hk, hkt, L, hL, hLs, hLf, hpath⟩ := older_lock_at_early_cut hv hj.le
      (hm.trans hhi) l₀ hl₀ (he₀ ▸ hs)
    exact ⟨k, hk, hkt, L, hL, hLs.trans he₀, hLf.trans hf₀,
      hp.trans (hpath.mono (store_grows_atCut_succ v)), l₀, hl₀, he₀, hx⟩
  · exact (hlo.not_gt (older_writer_before_slot hv hj hp hx (he' ▸ hs) hhi)).elim

/-- A comparable lock stored before the proposal's slot is below its pending node: the reverse
direction would put the proposal at or before a beacon already held before its slot. -/
theorem runExtends_of_early_lock_comparable (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {v : V} {k : Nat} (hk : k ≤ r.2.events.length)
    (hy : r.2.point.HonestAt v (r.2.cutTime k)) {Q : Beacon (Fintype.card V)}
    (hQ : Q ∈ HonestBlocks r) (ht : r.2.cutTime k < slotStart r Q.slot)
    {l : Lock} (hl : l ∈ (Reads.atCut r v k).node.ac.locks) (hs : l.slot < Q.slot)
    (hc : NodesComparable r ⟨Q.root, .pending⟩ l.target) :
    RunExtends r l.target ⟨Q.root, .pending⟩ := by
  rcases nodesComparable_iff.mp hc with h | h
  · exfalso
    have hT : ∀ i < k, ∀ e, r.2.events[i]? = some e → e.node = v → e.phase ≠ 0 →
        e.time < 4 * r.1.ΔAC * (Q.slot - 1 + 1 : Nat) := by
      intro i hi e he _ _
      have hm := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
        (i + 1) k (Nat.succ_le_of_lt hi) hk
      change r.2.cutTime (i + 1) ≤ r.2.cutTime k at hm
      simp only [Model.Run.cutTime, he] at hm
      rw [Nat.sub_add_cancel (by omega : 1 ≤ Q.slot)]
      exact hm.trans_lt ht
    obtain ⟨B, hB, hBr⟩ := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r v k)).2.2.1 l hl
    have hBs := (AC.lockSlot_iff.mp (Family.lockSlot_atCut r hv v hk _ hT)).1 B hB
    have hBH := store_subset_honestBlocks hv hk hy hB
    have hcoh := (heldBlocks_coherent hv hnc).1.mono (honestBlocks_subset_held (r := r))
    obtain ⟨F, -, h⟩ := runExtends_iff.mp h
    obtain ⟨C, hC, hr, hQC⟩ := slot_le_of_extends (Φ := ⟨HonestBlocks r, F, ∅⟩)
      hcoh h hQ rfl
    have he := hcoh hC hBH (hr.trans hBr.symm)
    rw [he] at hQC
    omega
  · exact h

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
  rcases hOrigin l hl with ⟨b, k, hk, hb, hbs, hPath⟩ | ⟨hOld, i, p, x, hWrite, hGap, -, -⟩
  · rwa [hIH b k hk hb hbs] at hPath
  · exact hOlder l (hs ▸ hLive) hOld i p x hWrite hGap

open Classical in
/-- The cast's actual input has all its live rooted locks below the proposal. Older fast
locks use the exact pre-opening cut premise; older slow locks use their regular reading.
Only locks of the cast slot itself use the earlier-ballot induction. -/
theorem walkInput_locks_below_of_carry (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r)
    {v : V} {j : Nat} {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {a : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a)
    (hy : r.2.point.HonestAt v (r.2.cutTime (j + 1)))
    (hF : 2 * ((r.2.sel (.c1 a.slot)).filter
      (fun k => ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon)).card <
      min (Fintype.card V) ep.headSeats) {Q : Beacon (Fintype.card V)}
    (hQ : Q ∈ HonestBlocks r) (hQs : Q.slot = a.slot)
    (hIH : ∀ b k, k < j → EmittedAt r b k → b.slot = a.slot → b.target = ⟨Q.root, .pending⟩)
    (hFast : ∀ v n, n ≤ r.2.events.length → r.2.point.HonestAt v (r.2.cutTime n) →
      r.2.cutTime n < slotStart r Q.slot →
      ∀ l ∈ (Reads.atCut r v n).node.ac.locks, l.fast = true →
        Q.slot - (Family.params (Reads.atCut r v n)).k ≤ l.slot →
        NodesComparable r ⟨Q.root, .pending⟩ l.target)
    (hExpiry : ∀ l ∈ (Reads.atCut r v j).node.ac.locks,
      l.expiry ≤ l.slot + (Family.params (Reads.atCut r v j)).k)
    (hSlowProposalCarry : ∀ (l : Lock), l.fast = false → Q.slot ≤ l.expiry →
      Q.slot - (Family.params (Reads.atCut r v j)).k ≤ l.slot → l.slot + 2 ≤ Q.slot →
      ∀ i p x, RegularRead r v i p l.slot x → RunExtends r l.target x →
        RunExtends r l.target ⟨Q.root, .pending⟩)
    (hFrame : ∀ x, (∃ B ∈ q.frame.tree, B.root = x.root) →
      RunExtends r x ⟨Q.root, .pending⟩ → Extends q.frame x ⟨Q.root, .pending⟩) :
    let sp := Family.params (Reads.atCut r v j)
    ∃ A, WalkInput sp q false A ∧ ∀ l ∈ A.locks, sp.slot q.time ≤ l.expiry →
      (∃ B ∈ q.frame.tree, B.root = l.target.root) →
      Extends q.frame l.target ⟨Q.root, .pending⟩ := by
  obtain ⟨-, -, hs, -, -⟩ := walkInput_of_head_cast r hv hq ha
  obtain ⟨e, he, -⟩ := cast_event r hv hq ha
  have hj := (List.getElem?_eq_some_iff.mp he).1
  have hj' := Nat.succ_le_of_lt hj
  have hsub := store_subset_honestBlocks hv hj' hy
  obtain ⟨A, hA, hOrigin⟩ := walkInput_of_head_cast_lock_origins hv hq ha hy hF
  refine ⟨A, hA, fun l hl hLive hRoot => hFrame l.target hRoot ?_⟩
  rcases hOrigin l hl with ⟨b, k, hk, hb, hbs, hPath⟩ | ⟨hOld, i, p, x, hw, hGap, hKind, hPre⟩
  · rwa [hIH b k hk hb hbs] at hPath
  · obtain ⟨-, hi, hvi, hp, hps, -, hc, hx⟩ := writtenBy_iff.mp hw
    obtain ⟨k, hk, hkt, L, hL, hLs, hLf, hPath, l₀, hl₀, hs₀, he₀⟩ :=
      older_cast_lock_at_early_cut hv hq ha hOld (by
        rcases hPre with h | h
        · exact Or.inl h
        · exact Or.inr ⟨p, h ▸ hp, hps, x, hc⟩)
    have hLive' : Q.slot ≤ l.expiry := hQs.trans hs ▸ hLive
    have he := hExpiry l₀ hl₀
    rw [hs₀, he₀] at he
    have hWindow : Q.slot - (Family.params (Reads.atCut r v j)).k ≤ l.slot := by omega
    cases hf : l.fast with
    | false =>
      rcases Compat.confirms_iff.mp hc with ⟨hr, hReg⟩ | ⟨ho, -⟩
      · exact hSlowProposalCarry l hf hLive' hWindow (hQs ▸ hGap hr) i p x
          (regularRead_iff.mpr ⟨hi, hvi, hp, hr, hps, hps ▸ hReg⟩) hx
      · simp [hf] at hKind
        exact (hKind ho).elim
    | true =>
      have hk' := hk.trans hj.le
      have hm := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
        k (j + 1) (hk.trans (Nat.le_succ j)) hj'
      have hyk : r.2.point.HonestAt v (r.2.cutTime k) :=
        fun h => hy (r.2.point.faultyAt_mono hm h)
      have hc := hFast v k hk' hyk (hQs ▸ hkt) L hL (hLf.trans hf) (hLs.symm ▸ hWindow)
      have hForward := runExtends_of_early_lock_comparable hv hnc hk' hyk hQ
        (hQs ▸ hkt) hL (hQs ▸ hLs ▸ hOld) hc
      have hFmem := (Goldilocks.Store.cache_invariants _ _ _ _
        (AC.nodeChain_iff.mp (Family.nodeChain_atCut r v (j + 1))).1).1
      exact runExtends_trans (runExtends_of_local hsub (hsub hFmem) hPath) hForward

end Consensus.EpbsGoldilocks
