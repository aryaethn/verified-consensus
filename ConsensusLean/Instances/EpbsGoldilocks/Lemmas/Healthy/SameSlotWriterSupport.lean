module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastOwnBallot
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlotRun
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.WalkHeadWitness
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastLockOrigin
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.OwnEmit
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.EmitOnce
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Kernel
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PoolSeats
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OptimisticWriteLock
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.WalkHeadCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.RestartBound
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.RegularTallyNative
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.HeadEmitted
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.TallyIndex
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule

/-! # Same-slot writer support at a healthy HEAD cast

The same-slot arm of `walkInput_of_head_cast_lock_origins` with a strict deadline clock and the
writer's frame kept. On the actual walk input of an honest HEAD cast of slot `s`, a lock of slot
`s` lies below the confirmation of an optimistic read of the caster at or before the cast, and
that read's ¾ quorum has a horizon-honest supporter `b`, emitted strictly before the cast's event
and strictly before `ts(s) + Δ`, whose target extends the confirmation in the writer's frame and is
rooted there (`walkInput_of_head_cast_sameSlot_writer`). Older locks keep the origin split of
`walkInput_of_head_cast_lock_origins`.

The strict clock: an early cast is before `ts(s) + Δ`. A deadline cast is the caster's tick
(`deadline_cast_is_tick`); a prior read of the caster is strictly before the tick
(`prior_reader_tally_before_tick`), and a supporter pooled in the cast's own input was delivered
strictly before the tick (`foreign_pool_head_before_tick`; the input has no own same-slot ballot).

Depends on `Healthy/WalkHeadWitness` (work/epbs-m4-d4-slow-warm 1414ce7977). -/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

private theorem tally_actor' {v : V} {j : Nat} {q : Tally (Fintype.card V)}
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

private theorem emitted_le_voted_atCut' (hv : (epbsSystem ep V).Valid r)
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

/-- The fresh pre-cast witness of `walkInput_of_head_cast_fresh` without the cast's own ballot
in its pool (the argument of `walkInput_of_head_cast_locks_own`). -/
private theorem own_absent (hv : (epbsSystem ep V).Valid r)
    {v : V} {j : Nat} {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {h : HeadVote (Fintype.card V)} (hh : q.emittedHead = some h)
    (hon : r.2.point.HonestAt v (r.2.cutTime (j + 1)))
    {A : State (Family.params (Reads.atCut r v j)).n}
    (hlow : (Reads.atCut r v j).node.ac.voted ≤ A.voted)
    (hs : h.slot = (Family.params (Reads.atCut r v j)).slot q.time)
    (hne : A.voted ≠ ((Family.params (Reads.atCut r v j)).slot q.time : Int))
    (hupp : A.voted ≤ ((Family.params (Reads.atCut r v j)).slot q.time : Int))
    (hsource : ∀ x ∈ A.heads, x ∈ (Reads.atCut r v j).node.ac.heads ∨
        (∃ o x', r.2.events[j]? = some (.deliver v o q.time) ∧ x' ∈ o.parts ∧
          x'.msg = .data (.ac (.head x.1)) ∧ Wire.authentic x' (.head x.1)) ∨
        (x.1.slot : Int) ≤ A.voted) :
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
    have hle := emitted_le_voted_atCut' hv hi (Nat.le_of_succ_le hj) hem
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

open Classical in
/-- **A strict same-slot supporter of a cast-slot confirmation.** As
`castSlot_confirmation_earlier_support`, for a confirmation of an optimistic read `p` of the
caster at event `i ≤ j`, keeping the supporter's frame line and root, and the clock bound supplied
by `hclock` for each horizon-honest supporter pooled in `P` and emitted before the cast. -/
private theorem castSlot_support_strict (hv : (epbsSystem ep V).Valid r)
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
    (hpool : ∀ b ∈ p.heads.support, b.slot = p.slot ∧ ∃ u, (b, u) ∈ P)
    (hclock : ∀ b u k, (b, u) ∈ P → b.slot = a.slot →
      r.2.point.HonestAt (r.2.key b.signer) r.2.horizon → EmittedAt r b k → k ≤ i → k < j →
      ∃ k' < j, EmittedAt r b k' ∧ evtTime r k' < slotStart r a.slot + r.1.ΔAC) :
    p.kind = .optimistic ∧ ∃ b k, k < j ∧ EmittedAt r b k ∧ b.slot = a.slot ∧
      evtTime r k < slotStart r a.slot + r.1.ΔAC ∧ RunExtends r x b.target ∧
      Extends p.frame x b.target ∧ ∃ B ∈ p.frame.tree, B.root = b.target.root := by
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
  have hbHz : r.2.point.HonestAt (r.2.key b.signer) r.2.horizon := fun hf =>
    hkF (Finset.mem_filter.mpr ⟨hseat hk, fun h => h hf⟩)
  have hbH : r.2.point.HonestAt (r.2.key b.signer) (r.2.cutTime (i + 1)) :=
    fun hf => hbHz (r.2.point.faultyAt_mono (ht.trans hh) hf)
  obtain ⟨k, hk, hbE⟩ := pool_ballot_emitted hv (Nat.succ_le_of_lt hi) (hP hu) hbH
  have hbslot := hbs.trans hs
  have hkj : k < j := by
    by_contra hn
    have heq : k = j := by omega
    have hij' : i = j := by omega
    subst k
    obtain ⟨t, hbt, htb, -⟩ := emittedAt_iff.mp hbE
    have hkey : r.2.key b.signer = r.2.key a.signer :=
      (tally_actor' hbt he).symm.trans
        ((tally_actor' hq he).trans (emitted_signer_key hv hq ha).symm)
    have haE : EmittedAt r a j := by
      rw [emittedAt_iff, emitted_signer_key hv hq ha]
      exact ⟨q, hq, ha, htime ▸ hy⟩
    have hba := honestEmitsOnce_iff.mp (honestEmitsOnce_of_run hv) b a j j hbE haE
      (r.2.key.injective hkey) hbslot
    exact hOwn hij' u (hba ▸ hu)
  obtain ⟨-, hxb, hroot⟩ := mem_optimisticSupporters.mp hb
  obtain ⟨k', hk'j, hbE', hk't⟩ := hclock b u k hu hbslot hbHz hbE (by omega) hkj
  exact ⟨hopt, b, k', hk'j, hbE', hbslot, hk't,
    runExtends_of_tally hv hi (fun hf => hy (r.2.point.faultyAt_mono ht hf)) hp hxb, hxb, hroot⟩

open Classical in
/-- **Same-slot writer support at a healthy HEAD cast.** On the actual walk input `A` of an honest
HEAD cast `q` (event `j`, caster `v`) of slot `a.slot`, each lock is either
* of `a.slot`: below the confirmation `x` of an optimistic read `p` of the caster at an event
  `i ≤ j`, whose ¾ quorum has a horizon-honest supporter `b` of `a.slot`, emitted at an event
  `k < j` strictly before `ts(a.slot) + Δ`, with `x ⪯ b.target` in `p`'s frame and `b.target`
  rooted there; or
* of an older slot, written as in `walkInput_of_head_cast_lock_origins`. -/
theorem walkInput_of_head_cast_sameSlot_writer (hv : (epbsSystem ep V).Valid r) {g : Time}
    (hH : (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r)
    {v : V} {j : Nat} {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {a : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a)
    (hy : r.2.point.HonestAt v (r.2.cutTime (j + 1)))
    (hF : 2 * ((r.2.sel (.c1 a.slot)).filter
      (fun k => ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon)).card <
      min (Fintype.card V) ep.headSeats)
    (hs0 : 0 < a.slot) (hg : g ≤ slotStart r (a.slot - 1)) :
    let sp := Family.params (Reads.atCut r v j)
    ∃ A, WalkInput sp q false A ∧ ∀ l ∈ A.locks,
      (l.slot = a.slot ∧ ∃ i p x, i ≤ j ∧ p ∈ Reads.talliesAt r v i ∧ p.kind = .optimistic ∧
        p.slot = a.slot ∧ Compat.Confirms sp p x ∧ RunExtends r l.target x ∧
        ∃ b k, k < j ∧ EmittedAt r b k ∧ b.slot = a.slot ∧
          evtTime r k < slotStart r a.slot + r.1.ΔAC ∧ RunExtends r l.target b.target ∧
          Extends p.frame x b.target ∧ ∃ B ∈ p.frame.tree, B.root = b.target.root) ∨
      (l.slot < a.slot ∧ ∃ i p x, WrittenBy r l (j + 1) v i p x ∧
        (p.kind = .regular → l.slot + 2 ≤ a.slot) ∧ (p.kind = .optimistic → l.fast = true) ∧
        ((∃ l₀ ∈ (Reads.atCut r v j).node.ac.locks, l₀.slot = l.slot ∧ l₀.fast = l.fast ∧
          l₀.expiry = l.expiry ∧ LocalExtends (Reads.atCut r v (j + 1)) l.target l₀.target) ∨
          i = j)) := by
  intro sp
  obtain ⟨A, hfresh, hlo, hhi, hsrc⟩ := walkInput_of_head_cast_fresh r hv hq ha
  obtain ⟨-, -, hslot, hqdl, -, -, hA, hPool, -, -, -, -, -, -, -, -, hne, hOrigin, -⟩ := hfresh
  have hOwn := own_absent hv hq ha hy hlo hslot hne hhi hsrc
  obtain ⟨e, he, het⟩ := cast_event r hv hq ha
  have hj := (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨-, htime, -, hhi'⟩ := head_cast_sends hv hq ha
  have hjt : evtTime r j = q.time := (Family.evtTime_of he).trans het
  have hsub := store_subset_honestBlocks hv (Nat.succ_le_of_lt hj) hy
  have toRun {x y : Node} (h : LocalExtends (Reads.atCut r v (j + 1)) x y) : RunExtends r x y :=
    runExtends_of_local hsub (hsub (Goldilocks.Store.cache_invariants _ _ _ _
      (AC.nodeChain_iff.mp (Family.nodeChain_atCut r v (j + 1))).1).1) h
  have hky := emitted_signer_key hv hq ha
  have hvoted : A.voted < (a.slot : Int) := hslot.symm ▸ lt_of_le_of_ne hhi hne
  -- the cast is at or before the slot's deadline; at the deadline it is the caster's tick
  have hdl : evtTime r j ≤ slotStart r a.slot + r.1.ΔAC := by
    rw [hjt, slotStart, hslot]
    exact hqdl
  have tick : evtTime r j = slotStart r a.slot + r.1.ΔAC →
      r.2.events[j]? = some (.tick v (slotStart r a.slot + r.1.ΔAC)) :=
    deadline_cast_is_tick hv hH hq ha hg hs0
  -- the clock for a supporter pooled at a prior read of the caster
  have clockPrior : ∀ {i : Nat}, i < j → ∀ {p : Tally (Fintype.card V)},
      p ∈ Reads.talliesAt r v i → ∀ (b : HeadVote (Fintype.card V)) (k : Nat),
      EmittedAt r b k → k ≤ i → k < j →
      ∃ k' < j, EmittedAt r b k' ∧ evtTime r k' < slotStart r a.slot + r.1.ΔAC := by
    intro i hij p hp b k hbE hki hkj
    refine ⟨k, hkj, hbE, ?_⟩
    have hki' := Family.evtTime_le_evtTime hv hki (hij.trans hj)
    rcases lt_or_eq_of_le hdl with hlt | heq
    · exact hki'.trans_lt ((Family.evtTime_le_evtTime hv hij.le hj).trans_lt hlt)
    · exact hki'.trans_lt (prior_reader_tally_before_tick hv hij (tick heq) hp)
  -- the clock for a supporter pooled in the cast's own input
  have clockOwn : ∀ (b : HeadVote (Fintype.card V)) (u : Time), (b, u) ∈ A.heads →
      b.slot = a.slot → r.2.point.HonestAt (r.2.key b.signer) r.2.horizon →
      ∀ k, EmittedAt r b k → k < j →
      ∃ k' < j, EmittedAt r b k' ∧ evtTime r k' < slotStart r a.slot + r.1.ΔAC := by
    intro b u hu hbs hbH k hbE hkj
    rcases lt_or_eq_of_le hdl with hlt | heq
    · exact ⟨k, hkj, hbE, (Family.evtTime_le_evtTime hv hkj.le hj).trans_lt hlt⟩
    have htick := tick heq
    have hbj : r.2.point.HonestAt (r.2.key b.signer) (r.2.cutTime j) := fun hf =>
      hbH (r.2.point.faultyAt_mono (((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r
        hv).cutTime_le_horizon j hj.le) hf)
    rcases hsrc (b, u) hu with hL | ⟨o, x, he', -⟩ | hguard
    · have hforeign : r.2.key b.signer ≠ v := by
        intro hk
        have haE : EmittedAt r a j := by
          rw [emittedAt_iff, hky]
          exact ⟨q, hq, ha, htime ▸ hy⟩
        have hba := honestEmitsOnce_iff.mp (honestEmitsOnce_of_run hv) b a k j hbE haE
          (r.2.key.injective (hk.trans hky.symm)) hbs
        exact hOwn u (hba ▸ hu)
      exact foreign_pool_head_before_tick hv htick hforeign hL hbj
    · rw [htick] at he'
      cases he'
    · exact ((hbs ▸ hguard).not_gt (hbs ▸ hvoted)).elim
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
        linarith only [hpr, hpt, ht, hhi', hm, hΔ]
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
      linarith only [hts, ht, hhi', hm, hΔ]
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
    · obtain ⟨hopt, b, k, hk, hb, hbs, hkt, hxb, hFx, hroot⟩ := castSlot_support_strict hv hq ha
        hy hij.le hp hEq hc hF (fun _ h => h) (fun heq => (hij.ne heq).elim)
        (fun b hb => (readPooled_iff.mp hpool) b (Finset.mem_union_right _ hb))
        (fun b _ k _ _ _ hbE hki hkj => clockPrior hij hp b k hbE hki hkj)
      exact Or.inl ⟨hps'.symm.trans hEq, i, p, x, hij.le, hp, hopt, hEq, hc, hpath', b, k, hk,
        hb, hbs, hkt, runExtends_trans hpath' hxb, hFx, hroot⟩
  · rcases (bound le_rfl hp hc).1.lt_or_eq with hlt | hEq
    · have hpool' : ReadPooled r v j p := readPooled_iff.mpr fun b hb => by
        obtain ⟨hbs, u, hu⟩ := hpool b hb
        exact ⟨hbs, u, hPool hu⟩
      obtain ⟨hw, hg⟩ := older le_rfl hp hps hpool' hc (toRun hpath)
      exact Or.inr ⟨hps ▸ hlt, j, p, x, hw, hg, hfast, Or.inr rfl⟩
    · obtain ⟨hopt, b, k, hk, hb, hbs, hkt, hxb, hFx, hroot⟩ := castSlot_support_strict hv hq ha
        hy le_rfl hp hEq hc hF hPool (fun _ => hOwn)
        (fun b hb => hpool b (Finset.mem_union_right _ hb))
        (fun b u k hu hbs hbH hbE _ hkj => clockOwn b u hu hbs hbH k hbE hkj)
      exact Or.inl ⟨hps.symm.trans hEq, j, p, x, le_rfl, hp, hopt, hEq, hc, toRun hpath, b, k,
        hk, hb, hbs, hkt, runExtends_trans (toRun hpath) hxb, hFx, hroot⟩

/-- The native deadline walk reads the pre-cut locks. In particular no optimistic update
in the cast's own event can supply the anchor of this walk. -/
theorem deadline_walk_preCut_locks (hv : (epbsSystem ep V).Valid r) {g : Time}
    (hH : (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r)
    {y : V} {j : Nat} {q : Tally (Fintype.card V)} {a : HeadVote (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y j) (ha : q.emittedHead = some a)
    (hg : g ≤ slotStart r (a.slot - 1)) (hs : 0 < a.slot) :
    let sp := Family.params (Reads.atCut r y j)
    q.time = sp.ts (sp.slot q.time) + sp.Δ →
    ∃ U, WalkInput sp q false U ∧ U.locks = (Reads.atCut r y j).node.ac.locks := by
  intro sp htime
  classical
  obtain ⟨A, -, -, hslot, -, -, -, -, -, -, -, -, ⟨k, m, hm, hmsg⟩, -, -, -, -, -, -, hmay⟩ :=
    walkInput_of_head_cast_locks r hv hq ha
  have hjt := (head_cast_sends hv hq ha).2.1
  have hclock : q.time = slotStart r a.slot + r.1.ΔAC := hslot.symm ▸ htime
  have htick := deadline_cast_is_tick hv hH hq ha hg hs (hjt.trans hclock)
  change r.2.events[j]? = some (.tick y (slotStart r a.slot + r.1.ΔAC)) at htick
  rw [← hclock] at htick
  have haw := hv.tick_awake y q.time (List.mem_of_getElem? htick)
  have hsel : r.2.ownKey y ∈ r.2.sel .localDuty := by
    rw [show r.2.sel .localDuty = Finset.univ from hv.selValid .localDuty]
    exact Finset.mem_univ _
  obtain ⟨e, ℓ, he, hc, ht⟩ := eventLog_starts_with_tick htick haw hsel
  obtain ⟨self, hr⟩ := eventLog_ac_step r hv (List.mem_of_getElem? he) hc
  rw [ht, hjt] at hr
  let U := eraseState e.acPre
  let Φ := eraseFrame ℓ.frame
  change AC.tick sp U Φ q.time self = (e.acPost, ℓ.emits) at hr
  have hpre : e.acPre.locks = (Reads.atCut r y j).node.ac.locks ∧
      e.acPre.voted = (Reads.atCut r y j).node.ac.voted ∧
      e.acPre.restartTime = (Reads.atCut r y j).node.ac.restartTime ∧
      e.acPre.mayHead = (Reads.atCut r y j).node.ac.mayHead := by
    obtain ⟨_, -, hpre, -⟩ := tick_entry_native (List.mem_of_getElem? he) hc ht
    rw [hpre]
    exact ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨b, hb, -, hmb⟩ := Family.tryHead_emits' A q.frame q.time k m hm
  have hab : b = a := Message.head.inj (hb.symm.trans hmsg)
  obtain ⟨_, i, hi, -, -, -, huniq, -, hLo, hHi, -⟩ :=
    walkInput_of_head_cast_emit_order r hv hq ha
  have hvoted : U.voted ≠ (sp.slot q.time : Int) := by
    change e.acPre.voted ≠ _
    rw [hpre.2.1]
    exact (lt_of_le_of_lt hLo hHi).ne
  have hmU : U.mayHead (sp.slot q.time) = true := by
    change e.acPre.mayHead _ = _
    rw [hpre.2.2.2, ← hmay, ← hslot, ← hab]
    exact hmb
  have hj : AC.joined sp U q.time := by
    change e.acPre.restartTime ≤ _
    rw [hpre.2.2.1]
    refine (restartTime_le_gst hv hH y j).trans (WithBot.coe_le_coe.mpr ?_)
    change max g 0 ≤ 4 * r.1.ΔAC * ((sp.slot q.time : Int) - 1)
    rw [← hslot, show (a.slot : Int) - 1 = ((a.slot - 1 : Nat) : Int) by omega]
    have hΔ := r.1.ΔAC_pos
    exact max_le hg (by positivity)
  have hr' := (AC.tick_eq_tryHead (Φ := Φ) self hj htime).symm.trans hr
  obtain ⟨qs, hqs, hQ⟩ := tryHead_cast sp U Φ q.time self
  rw [hr'] at hqs
  have hdelta : tallyDelta e = qs := by
    rw [tallyDelta_eq, hqs]
    change (qs ++ e.acPre.tallies).take ((qs ++ e.acPre.tallies).length - _) = qs
    rw [List.length_append, Nat.add_sub_cancel, List.take_left]
  obtain ⟨em, hem', b, hb⟩ :=
    AC.tryHead_emits_at_deadline (Φ := Φ) (self := self) hj hvoted htime hmU
  obtain ⟨q', hq', hqa', -⟩ := AC.tryHead_head_tally hem' hb
  obtain ⟨xs, hxs⟩ := tryHead_tallies_append hem'
  rw [hr', hq'] at hxs
  have hmem : q' ∈ tallyDelta e := by
    rw [tallyDelta_eq, hxs]
    change q' ∈ (xs ++ q' :: e.acPre.tallies).take ((xs ++ q' :: e.acPre.tallies).length - _)
    rw [show xs ++ q' :: e.acPre.tallies = (xs ++ [q']) ++ e.acPre.tallies by simp,
      List.length_append, Nat.add_sub_cancel, List.take_left]
    simp
  obtain ⟨i', hi'⟩ := List.mem_iff_getElem?.mp
    ((mem_talliesAt_iff hv).mpr ⟨0, e, he, hmem⟩)
  have hii := huniq i' q' hi' (hqa' ▸ Option.some_ne_none b)
  have hqq := Option.some.inj (hi'.symm.trans (hii ▸ hi))
  subst q'
  exact ⟨U, (hQ q (hdelta ▸ hmem) a ha).2.2.2.2.2.2.1, hpre.1⟩

open Classical in
/-- A same-slot pre-cut lock has an early supporter rooted in its actual prior write frame. -/
theorem deadline_sameSlot_lock_support (hv : (epbsSystem ep V).Valid r)
    {y : V} {j : Nat} {q : Tally (Fintype.card V)} {a : HeadVote (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y j) (ha : q.emittedHead = some a)
    (hy : r.2.point.HonestAt y (evtTime r j))
    (htick : r.2.events[j]? = some (.tick y (slotStart r a.slot + r.1.ΔAC)))
    (hF : 2 * ((r.2.sel (.c1 a.slot)).filter
      (fun k => ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon)).card <
      min (Fintype.card V) ep.headSeats)
    {l : Lock} (hl : l ∈ (Reads.atCut r y j).node.ac.locks) (hls : l.slot = a.slot) :
    ∃ i < j, ∃ p ∈ Reads.talliesAt r y i, ∃ b k, k < j ∧ EmittedAt r b k ∧ b.slot = a.slot ∧
      evtTime r k < slotStart r a.slot + r.1.ΔAC ∧ RunExtends r l.target b.target ∧
      ∃ B ∈ p.frame.tree, B.root = b.target.root := by
  obtain ⟨i, hij, p, hp, hps, hpool, -, x, hx, hpath⟩ := writer_atCut y j l hl
  have hj := (List.getElem?_eq_some_iff.mp htick).1
  have hsub := store_subset_honestBlocks hv (Nat.succ_le_of_lt hj) hy
  have hroot := (Goldilocks.Store.cache_invariants _ _ _ _
    (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y (j + 1))).1).1
  have hLx := runExtends_of_local hsub (hsub hroot) (hpath.mono (store_grows_atCut_succ y))
  have htime := prior_reader_tally_before_tick hv hij htick hp
  obtain ⟨-, b, k, hk, hb, hbs, hkt, hxb, -, hr⟩ := castSlot_support_strict hv hq ha
    hy hij.le hp (hps.trans hls) hx hF (fun _ h => h) (fun h => (hij.ne h).elim)
    (fun b hb => (readPooled_iff.mp hpool) b (Finset.mem_union_right _ hb))
    (fun b _ k _ _ _ hbE hki hkj => ⟨k, hkj, hbE,
      (Family.evtTime_le_evtTime hv hki (hij.trans hj)).trans_lt htime⟩)
  exact ⟨i, hij, p, hp, b, k, hk, hb, hbs, hkt, runExtends_trans hLx hxb, hr⟩

end Consensus.EpbsGoldilocks

end
