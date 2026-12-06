module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlotRun
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.TallyIndex
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OptimisticWriteLock
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RefinedCounted
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StateTrace
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.HeadEntries
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- Trace a retained older cast lock back to a specified cut, stopping at a confirmation
written at or after that cut. The result retains the lock label and the descending target
relation; no slot boundary is treated as an implicit write. -/
theorem priorWalk_lock_origin_atCut (hv : (epbsSystem ep V).Valid r)
    {y : V} {j n : Nat} (hn : n ≤ j) (hj : j + 1 ≤ r.2.events.length)
    (hy : r.2.point.HonestAt y (r.2.cutTime (j + 1))) {l l₀ : Lock}
    (hl₀ : l₀ ∈ (Reads.atCut r y j).node.ac.locks) (hs : l₀.slot = l.slot)
    (hf : l₀.fast = l.fast) (hpath : LocalExtends (Reads.atCut r y (j + 1)) l.target l₀.target) :
    (∃ i p x, n ≤ i ∧ i < j ∧ WrittenBy r l (j + 1) y i p x ∧
      (p.kind = .optimistic → l.fast = true)) ∨
      ∃ k ∈ (Reads.atCut r y n).node.ac.locks,
        k.slot = l.slot ∧ k.fast = l.fast ∧ RunExtends r l.target k.target := by
  have trace : ∀ m, n ≤ m → ∀ L ∈ (Reads.atCut r y m).node.ac.locks,
      (∃ i p x, n ≤ i ∧ i < m ∧ p ∈ Reads.talliesAt r y i ∧ p.slot = L.slot ∧
        ReadPooled r y i p ∧ (p.kind = .optimistic → L.fast = true) ∧
        Compat.Confirms (Family.params (Reads.atCut r y i)) p x ∧
        LocalExtends (Reads.atCut r y m) L.target x) ∨
        ∃ K ∈ (Reads.atCut r y n).node.ac.locks, K.slot = L.slot ∧ K.fast = L.fast ∧
          LocalExtends (Reads.atCut r y m) L.target K.target := by
    intro m
    induction m with
    | zero =>
      intro hm L hL
      have : n = 0 := by omega
      subst n
      exact Or.inr ⟨L, hL, rfl, rfl, .refl _⟩
    | succ m ih =>
      intro hm L hL
      by_cases he : n = m + 1
      · exact Or.inr ⟨L, he ▸ hL, rfl, rfl, .refl _⟩
      obtain ⟨qs, hqs, hmove⟩ := Compat.wMoved_iff.mp (wMoved_atCut_succ (r := r) y (j := m))
      rcases hmove L hL with ⟨K, hK, hfK, hsK, hp⟩ | ⟨p, hp, hsP, hfP, ⟨x, hc, hx⟩, -, hpool⟩
      · rcases ih (by omega) K hK with ⟨i, p, x, hi, him, hp', hsP, hpool, hfP, hc, hx⟩ |
          ⟨K', hK', hsK', hfK', hx⟩
        · exact Or.inl ⟨i, p, x, hi, by omega, hp', hsP.trans hsK, hpool, fun h => hfK ▸ hfP h,
            hc, hp.trans (hx.mono (store_grows_atCut_succ y))⟩
        · exact Or.inr ⟨K', hK', hsK'.trans hsK, hfK'.trans hfK,
            hp.trans (hx.mono (store_grows_atCut_succ y))⟩
      · exact Or.inl ⟨m, p, x, by omega, by omega, (mem_talliesAt_of_append hqs).mpr hp, hsP,
          readPooled_iff.mpr hpool, hfP, hc, hx⟩
  have hsub := store_subset_honestBlocks hv hj hy
  have hF := (Goldilocks.Store.cache_invariants _ _ _ _
    (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y (j + 1))).1).1
  have lift {x : Node} (hx : LocalExtends (Reads.atCut r y j) l₀.target x) :
      RunExtends r l.target x :=
    runExtends_of_local hsub (hsub hF) (hpath.trans (hx.mono (store_grows_atCut_succ y)))
  rcases trace j hn l₀ hl₀ with ⟨i, p, x, hi, hij, hp, hsP, hpool, hfP, hc, hx⟩ |
    ⟨K, hK, hsK, hfK, hx⟩
  · have hy' : r.2.point.HonestAt y (r.2.cutTime (i + 1)) := fun hbad =>
      hy (r.2.point.faultyAt_mono (cutTime_le hv (by omega) hj) hbad)
    exact Or.inl ⟨i, p, x, hi, hij, writtenBy_iff.mpr ⟨by omega, by omega, hy', hp,
      hsP.trans hs, hpool, hc, lift hx⟩, fun h => hf ▸ hfP h⟩
  · exact Or.inr ⟨K, hK, hsK.trans hs, hfK.trans hf, lift hx⟩

/-- Trace the remainder of an event after a specified native call. A lock after the event
either refines a lock in that call's actual post-state, or was written by a later call in the
same event. FG calls and restarts do not create a writer. -/
theorem priorWalk_lock_origin_after_call (hv : (epbsSystem ep V).Valid r)
    {y : V} {i p : Nat} {e : LogEntry (Family.params (Reads.atCut r y i))}
    (he : (eventLog r y i)[p]? = some e) (hy : r.2.point.HonestAt y (evtTime r i))
    {l : Lock} (hl : l ∈ (Reads.atCut r y (i + 1)).node.ac.locks) :
    (∃ p' > p, ∃ f, (eventLog r y i)[p']? = some f ∧
      ∃ q x, q ∈ tallyDelta f ∧ WrittenBy r l (i + 1) y i q x ∧
        (q.kind = .optimistic → l.fast = true)) ∨
      ∃ k ∈ e.acPost.locks, k.slot = l.slot ∧ k.fast = l.fast ∧
        RunExtends r l.target k.target := by
  have hi := (isCall_of_log_index (List.getElem?_eq_some_iff.mp he).1).1
  let Good (s : Nat) (ls : List Lock) := p < s → ∀ L ∈ ls,
    (∃ p' > p, ∃ f, (eventLog r y i)[p']? = some f ∧
      ∃ q x, q ∈ tallyDelta f ∧ WrittenBy r L (i + 1) y i q x ∧
        (q.kind = .optimistic → L.fast = true)) ∨
      ∃ k ∈ e.acPost.locks, k.slot = L.slot ∧ k.fast = L.fast ∧
        RunExtends r L.target k.target
  have h0 : Good 0 (Reads.atCut r y i).node.ac.locks := fun h => (Nat.not_lt_zero _ h).elim
  refine (eventLog_locks_forward h0 ?_).1 (List.getElem?_eq_some_iff.mp he).1 l hl
  intro s f hf ih hps L hL
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hps) with rfl | hps'
  · have : f = e := Option.some.inj (hf.symm.trans he)
    subst f
    have hsub := store_subset_honestBlocks hv (Nat.succ_le_of_lt hi) hy
    have hF := (Store.cache_invariants _ _ _ _
      (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y (i + 1))).1).1
    exact Or.inr ⟨L, hL, rfl, rfl, ⟨_, hsub hF, .refl⟩⟩
  have hfm := List.mem_of_getElem? hf
  cases hc : f.cut with
  | fg _ => exact ih hps' L ((eventLog_fg_locks hfm hc) ▸ hL)
  | ac ℓ =>
    obtain ⟨self, hr⟩ := eventLog_ac_step r hv hfm hc
    by_cases hres : ℓ.call = .restart
    · rw [hres] at hr
      rw [← congrArg (fun z => z.1.locks) hr] at hL
      exact ih hps' L hL
    have hfr := acCall_frame_eq_replay hf hc
    let st := fgBeforeCall r y i s
    have hsub := fgBeforeCall_honestBlocks hv hi hy (p := s)
    have hF := (Store.cache_invariants _ _ _ _ (reachable_fgBeforeCall (r := r) y i s)).1
    have lift {u v : Node} (h : Extends (eraseFrame st.toFrame) u v) : RunExtends r u v :=
      ⟨st.F, hsub hF, extends_of_erase (Ψ := st.toFrame) (fun _ h => hsub h.1) h⟩
    have hb : BoundTree st.tree := by
      have hN := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y (i + 1))).2.1
      have hsub' := (fgBeforeCall_tree_bounds (r := r) y i s).2
      exact boundTree_iff.mpr fun C hC P hP => boundTree_iff.mp hN C (hsub' hC) P (hsub' hP)
    have hw := Compat.writeStep_step (t := evtTime r i) (AC.erase_anchored hb)
      (congrArg eraseFrame hfr.symm) f.acPre self ℓ.call hres
    rw [hr] at hw
    obtain ⟨-, qs, hqs, hW⟩ := Compat.writeStep_iff.mp hw
    rcases hW L hL with ⟨K, hK, hfK, hsK, hp, -⟩ |
      ⟨q, hq, hqf, hqs', hopt, hw', -, hpool⟩
    · rcases ih hps' K hK with ⟨s', hps'', f', hf', q, x, hq, hw, hopt⟩ |
        ⟨K', hK', hsK', hfK', hx⟩
      · obtain ⟨hi', hil, hHon, hq', hsQ, hpool, hX, hx⟩ := writtenBy_iff.mp hw
        exact Or.inl ⟨s', hps'', f', hf', q, x, hq, writtenBy_iff.mpr
          ⟨hi', hil, hHon, hq', hsQ.trans hsK, hpool, hX, runExtends_trans (lift hp) hx⟩,
          fun h => hfK ▸ hopt h⟩
      · exact Or.inr ⟨K', hK', hsK'.trans hsK, hfK'.trans hfK, runExtends_trans (lift hp) hx⟩
    · have hq' : q ∈ tallyDelta f := by
        rw [tallyDelta_eq, hqs, List.length_append, Nat.add_sub_cancel, List.take_left]
        exact hq
      obtain ⟨x, hx, hX⟩ := Compat.writes_iff.mp hw'
      have hp : ReadPooled r y i q := readPooled_iff.mpr fun b hb => by
        obtain ⟨hs, u, hu⟩ := hpool b hb
        exact ⟨hs, u, entry_heads_cut hv y hfm _ hu⟩
      exact Or.inl ⟨s, hps', f, hf, q, x, hq', writtenBy_iff.mpr ⟨Nat.lt_succ_self i, hi, hy,
        (mem_talliesAt_iff hv).mpr ⟨s, f, hf, hq'⟩, hqs', hp, hX, lift (hqf ▸ hx)⟩, hopt⟩

private theorem lock_origin_in_tryHead {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} {self : Fin sp.n}
    (hvoted : (AC.tryHead sp A Φ t self).1.voted ≠ A.voted) {l : Lock}
    (hl : l ∈ (AC.tryHead sp A Φ t self).1.locks) :
    (∃ qs, (AC.tryHead sp A Φ t self).1.tallies = qs ++ A.tallies ∧
      ∃ q ∈ qs, q.frame = Φ ∧ q.slot = l.slot ∧ (q.kind = .optimistic → l.fast = true) ∧
        Compat.Writes sp q l.target ∧
        ∀ b ∈ q.heads.held ∪ q.heads.support, b.slot = q.slot ∧
          ∃ u, (b, u) ∈ (AC.tryHead sp A Φ t self).1.heads) ∨
    ∃ k ∈ (AC.unlock sp A Φ t (AC.views sp A Φ t false) (sp.slot t - 1)).locks,
      k.slot = l.slot ∧ k.fast = l.fast ∧ Extends Φ l.target k.target := by
  classical
  have hw := AC.walk_locks (sp := sp) (A := A) (Φ := Φ) (t := t) false false
  have ht : ∃ q, (AC.walk sp A Φ t false).1.tallies = q :: A.tallies := ⟨_, rfl⟩
  simp only [Bool.false_eq_true, ↓reduceIte] at hw
  revert hvoted hl
  unfold AC.tryHead
  dsimp only
  split
  · exact fun hvoted _ => (hvoted rfl).elim
  generalize AC.walk sp A Φ t false = w at hw ht ⊢
  obtain ⟨U, H, d⟩ := w
  dsimp only at hw ht ⊢
  split
  · exact fun hvoted _ => (hvoted rfl).elim
  split
  · exact fun _ hl => Or.inr ⟨l, hw ▸ hl, rfl, rfl, .refl⟩
  generalize (⟨self, sp.slot t, _⟩ : HeadVote sp.n) = b
  intro _ hl
  let R := {U with voted := sp.slot t, tallies := U.tallies.modifyHead fun q =>
    {q with emittedHead := some b}}
  change l ∈ (AC.optimistic sp (AC.receive sp R t (.head b)) Φ t).locks at hl
  obtain ⟨-, qs, hqs, hs⟩ := Compat.writeStep_iff.mp
    (Compat.writeStep_optimistic (Φ := Φ) (t := t) (AC.receive sp R t (.head b)))
  rcases hs l hl with ⟨k, hk, hf, hslot, hx, -⟩ | ⟨q, hq, hΦ, hslot, hfast, hw', -, hh⟩
  · rw [(AC.receive_locks (sp := sp) (A := R) (t := t) (.head b)).1] at hk
    exact Or.inr ⟨k, hw ▸ hk, hslot, hf, hx⟩
  · obtain ⟨p, hp⟩ := ht
    have hR : (AC.receive sp R t (.head b)).tallies =
        {p with emittedHead := some b} :: A.tallies := by
      change U.tallies.modifyHead _ = _
      rw [hp]
      rfl
    exact Or.inl ⟨qs ++ [{p with emittedHead := some b}],
      by rw [hqs, hR, List.append_assoc]; rfl, q, List.mem_append_left _ hq,
      hΦ, hslot, hfast, hw', hh⟩

/-- Trace an older retained lock across the actual logged HEAD walk, when the walk's
native input is known. A same-call optimistic writer counts as a later confirmation,
as do all writers in the log suffix and all later events before the cast. -/
theorem priorWalk_lock_origin (hv : (epbsSystem ep V).Valid r)
    {y : V} {i p j : Nat} {e : LogEntry (Family.params (Reads.atCut r y i))}
    {ℓ : ACLabel (epbsAC (Family.params (Reads.atCut r y i)))}
    (he : (eventLog r y i)[p]? = some e) (hc : e.cut = .ac ℓ)
    (hij : i < j) (hj : j + 1 ≤ r.2.events.length)
    (hy : r.2.point.HonestAt y (r.2.cutTime (j + 1)))
    {l l₀ : Lock} (hl₀ : l₀ ∈ (Reads.atCut r y j).node.ac.locks)
    (hs : l₀.slot = l.slot) (hf : l₀.fast = l.fast)
    (hpath : LocalExtends (Reads.atCut r y (j + 1)) l.target l₀.target)
    {A : State (Family.params (Reads.atCut r y i)).n}
    {self : Fin (Family.params (Reads.atCut r y i)).n}
    (hpost : (AC.tryHead (Family.params (Reads.atCut r y i)) A (eraseFrame ℓ.frame)
      (evtTime r i) self).1 = e.acPost)
    (hvoted : e.acPost.voted ≠ A.voted) (hpre : ∃ ps, A.tallies = ps ++ e.acPre.tallies) :
    (∃ i' q x, i ≤ i' ∧ i' < j ∧ WrittenBy r l (j + 1) y i' q x ∧
      (q.kind = .optimistic → l.fast = true)) ∨
    let sp := Family.params (Reads.atCut r y i)
    let Φ := eraseFrame (fgBeforeCall r y i p).toFrame
    let t := evtTime r i
    ∃ k ∈ (AC.unlock sp A Φ t (AC.views sp A Φ t false) (sp.slot t - 1)).locks,
      k.slot = l.slot ∧ k.fast = l.fast ∧ RunExtends r l.target k.target := by
  have hHon : r.2.point.HonestAt y (evtTime r i) := fun hbad =>
    hy (r.2.point.faultyAt_mono (cutTime_le hv (by omega) hj) hbad)
  rcases priorWalk_lock_origin_atCut hv (n := i + 1) (by omega) hj hy hl₀ hs hf hpath with
    ⟨i', q, x, hi', hi'j, hw, hopt⟩ | ⟨m, hm, hms, hmf, hmx⟩
  · exact Or.inl ⟨i', q, x, by omega, hi'j, hw, hopt⟩
  have later {M : Lock} (hMs : M.slot = l.slot) (hMf : M.fast = l.fast)
      (hMx : RunExtends r l.target M.target) {q x}
      (hw : WrittenBy r M (i + 1) y i q x) (hopt : q.kind = .optimistic → M.fast = true) :
      ∃ i' q x, i ≤ i' ∧ i' < j ∧ WrittenBy r l (j + 1) y i' q x ∧
        (q.kind = .optimistic → l.fast = true) := by
    obtain ⟨-, hil, hH, hq, hqs, hp, hx, hdown⟩ := writtenBy_iff.mp hw
    exact ⟨i, q, x, le_rfl, hij, writtenBy_iff.mpr ⟨by omega, hil, hH, hq, hqs.trans hMs,
      hp, hx, runExtends_trans hMx hdown⟩, fun h => hMf ▸ hopt h⟩
  rcases priorWalk_lock_origin_after_call hv he hHon hm with
    ⟨s', -, f, hf', q, x, hq, hw, hopt⟩ | ⟨M, hM, hMs, hMf, hMx⟩
  · exact Or.inl (later hms hmf hmx hw hopt)
  have hfr := acCall_frame_eq_replay he hc
  rw [hfr] at hpost
  let st := fgBeforeCall r y i p
  have hil : i < r.2.events.length := by omega
  have hsub := fgBeforeCall_honestBlocks hv hil hHon (p := p)
  have hF := (Store.cache_invariants _ _ _ _ (reachable_fgBeforeCall (r := r) y i p)).1
  have lift {u v : Node} (h : Extends (eraseFrame st.toFrame) u v) : RunExtends r u v :=
    ⟨st.F, hsub hF, extends_of_erase (Ψ := st.toFrame) (fun _ h => hsub h.1) h⟩
  rcases lock_origin_in_tryHead (hpost.symm ▸ hvoted) (hpost.symm ▸ hM) with
    ⟨qs, hqs, q, hq, hqf, hqS, hopt, hw, hh⟩ | ⟨k, hk, hks, hkf, hkx⟩
  · obtain ⟨ps, hps⟩ := hpre
    rw [hpost, hps, ← List.append_assoc] at hqs
    have hq' : q ∈ tallyDelta e := by
      rw [tallyDelta_eq, hqs, List.length_append, Nat.add_sub_cancel, List.take_left]
      exact List.mem_append_left _ hq
    obtain ⟨x, hx, hX⟩ := Compat.writes_iff.mp hw
    have hp : ReadPooled r y i q := readPooled_iff.mpr fun b hb => by
      rw [hpost] at hh
      obtain ⟨hs, u, hu⟩ := hh b hb
      exact ⟨hs, u, entry_heads_cut hv y (List.mem_of_getElem? he) _ hu⟩
    exact Or.inl (later (hMs.trans hms) (hMf.trans hmf) (runExtends_trans hmx hMx)
      (writtenBy_iff.mpr ⟨Nat.lt_succ_self i, hil, hHon, (mem_talliesAt_iff hv).mpr
        ⟨p, e, he, hq'⟩, hqS, hp, hX, lift (hqf ▸ hx)⟩) hopt)
  · exact Or.inr ⟨k, hk, hks.trans (hMs.trans hms), hkf.trans (hMf.trans hmf),
      runExtends_trans (runExtends_trans hmx hMx) (lift hkx)⟩

private theorem voted_change_tryHead {sp : Goldilocks.AC.ACParams} {S : State sp.n}
    {Ψ : Frame sp.n} {t : Time} {self : Fin sp.n} {c : (epbsAC sp).Call}
    (hv : ((epbsAC sp).step self S Ψ t c).1.voted ≠ S.voted) :
    ∃ A, (epbsAC sp).step self S Ψ t c = AC.tryHead sp A (eraseFrame Ψ) t self ∧
      A.voted = S.voted ∧ ∃ ps, A.tallies = ps ++ S.tallies := by
  classical
  let Φ := eraseFrame Ψ
  have opt (U : State sp.n) (hV : U.voted = S.voted) (hT : U.tallies = S.tallies)
      (hstep : (epbsAC sp).step self S Ψ t c =
        AC.tryHead sp (AC.optimistic sp U Φ t) Φ t self) :
      ∃ A, (epbsAC sp).step self S Ψ t c = AC.tryHead sp A Φ t self ∧
        A.voted = S.voted ∧ ∃ ps, A.tallies = ps ++ S.tallies := by
    obtain ⟨-, ps, hps, -⟩ := Compat.writeStep_iff.mp
      (Compat.writeStep_optimistic (Φ := Φ) (t := t) U)
    exact ⟨_, hstep, (AC.optimistic_voted U).trans hV, ps, hps.trans (congrArg (ps ++ ·) hT)⟩
  cases c with
  | message m =>
    apply opt (AC.receive sp (eraseState S) t m) (AC.receive_voted _ _) _ rfl
    cases m <;> dsimp only [AC.receive] <;> (try split) <;> rfl
  | block B =>
    let U := if ∃ C u, (C, u) ∈ (eraseState S).blocks ∧ C.root = (eraseBlock B).root then
      eraseState S else {eraseState S with blocks := (eraseBlock B, t) :: (eraseState S).blocks}
    exact opt U (by unfold U; split <;> rfl) (by unfold U; split <;> rfl) rfl
  | restart | toFG => exact (hv rfl).elim
  | proposal =>
    exfalso
    apply hv
    change (AC.proposal sp (eraseState S) Φ t).1.voted = _
    unfold AC.proposal
    dsimp only
    split <;> rfl
  | tick =>
    have ht : AC.joined sp (eraseState S) t ∧ t = sp.ts (sp.slot t) + sp.Δ := by
      change (AC.tick sp (eraseState S) Φ t self).1.voted ≠ _ at hv
      unfold AC.tick at hv
      dsimp only at hv
      split at hv
      · exact (hv rfl).elim
      · rename_i hJ
        split at hv
        · rename_i hT
          exact ⟨by simpa using hJ, hT⟩
        · exfalso
          apply hv
          split
          · have hU : (if sp.slot t = 0 then eraseState S else
                  AC.regular sp (eraseState S) Φ t (sp.slot t - 1)).voted = S.voted := by
              split
              · rfl
              · unfold AC.regular
                dsimp only
                split
                · rfl
                · simp only [AC.record]
                  split_ifs <;> rfl
            generalize (if sp.slot t = 0 then eraseState S else
              AC.regular sp (eraseState S) Φ t (sp.slot t - 1)) = U at hU ⊢
            split
            · exact (AC.receive_voted _ _).trans hU
            · exact hU
          · rfl
    refine ⟨eraseState S, ?_, rfl, [], rfl⟩
    exact AC.tick_eq_tryHead self ht.1 ht.2

/-- A logged change of `voted` identifies a native HEAD walk, including the non-seat
deadline case where the walk does not emit a ballot. -/
theorem priorWalk_native_of_voted_change (hv : (epbsSystem ep V).Valid r)
    {y : V} {i p : Nat} {e : LogEntry (Family.params (Reads.atCut r y i))}
    {ℓ : ACLabel (epbsAC (Family.params (Reads.atCut r y i)))}
    (he : (eventLog r y i)[p]? = some e) (hc : e.cut = .ac ℓ)
    (hV : e.acPost.voted ≠ e.acPre.voted) :
    ∃ (A : State (Family.params (Reads.atCut r y i)).n)
        (self : Fin (Family.params (Reads.atCut r y i)).n),
      AC.tryHead (Family.params (Reads.atCut r y i)) A (eraseFrame ℓ.frame)
        (evtTime r i) self = (e.acPost, ℓ.emits) ∧
      e.acPost.voted ≠ A.voted ∧ (∃ ps, A.tallies = ps ++ e.acPre.tallies) ∧
      ℓ.frame = (fgBeforeCall r y i p).toFrame := by
  obtain ⟨self, hr⟩ := eventLog_ac_step r hv (List.mem_of_getElem? he) hc
  have hchange : ((epbsAC (Family.params (Reads.atCut r y i))).step self e.acPre ℓ.frame
      (evtTime r i) ℓ.call).1.voted ≠ e.acPre.voted := by rw [hr]; exact hV
  obtain ⟨A, hA, hV', hp⟩ := voted_change_tryHead hchange
  exact ⟨A, self, hA.symm.trans hr, hV'.symm ▸ hV, hp, acCall_frame_eq_replay he hc⟩

/-- A logged HEAD write occurs by its own slot's deadline, not merely by the next freeze. -/
theorem priorWalk_clock_of_voted_change (hv : (epbsSystem ep V).Valid r)
    {y : V} {i p s : Nat} {e : LogEntry (Family.params (Reads.atCut r y i))}
    {ℓ : ACLabel (epbsAC (Family.params (Reads.atCut r y i)))}
    (he : (eventLog r y i)[p]? = some e) (hc : e.cut = .ac ℓ)
    (hV : e.acPost.voted ≠ e.acPre.voted)
    (hslot : (Family.params (Reads.atCut r y i)).slot (evtTime r i) = s) :
    evtTime r i ≤ 4 * r.1.ΔAC * s + r.1.ΔAC := by
  obtain ⟨A, self, hW, hchange, -, -⟩ := priorWalk_native_of_voted_change hv he hc hV
  have ht : evtTime r i ≤ (Family.params (Reads.atCut r y i)).ts
      ((Family.params (Reads.atCut r y i)).slot (evtTime r i)) +
      (Family.params (Reads.atCut r y i)).Δ := by
    by_contra! hlate
    apply hchange
    have hskip : ¬AC.joined (Family.params (Reads.atCut r y i)) A (evtTime r i) ∨
        A.voted = ((Family.params (Reads.atCut r y i)).slot (evtTime r i) : Int) ∨
        _ := Or.inr (Or.inr hlate)
    unfold AC.tryHead at hW
    simp only [hskip, ↓reduceIte] at hW
    exact (congrArg (fun (S : State _) => S.voted) (congrArg Prod.fst hW)).symm
  rw [hslot] at ht
  exact ht

/-- At a destination cast, a logged `voted` change in the preceding slot supplies the actual
unlock witness before freeze, unless the retained lock traces to a subsequent confirmation.
The preceding-slot transition is an explicit premise; the later cast alone does not supply it. -/
theorem priorWalk_retained_at_cast (hv : (epbsSystem ep V).Valid r)
    {y : V} {i p j : Nat} {e : LogEntry (Family.params (Reads.atCut r y i))}
    {ℓ : ACLabel (epbsAC (Family.params (Reads.atCut r y i)))}
    (he : (eventLog r y i)[p]? = some e) (hc : e.cut = .ac ℓ)
    (hV : e.acPost.voted ≠ e.acPre.voted) (hij : i < j)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r y j)
    {a : HeadVote (Fintype.card V)} (hqa : q.emittedHead = some a)
    (hprior : (Family.params (Reads.atCut r y i)).slot (evtTime r i) + 1 = a.slot)
    (hy : r.2.point.HonestAt y (evtTime r j))
    {l l₀ : Lock} (hl₀ : l₀ ∈ (Reads.atCut r y j).node.ac.locks)
    (hs : l₀.slot = l.slot) (hf : l₀.fast = l.fast)
    (hpath : LocalExtends (Reads.atCut r y (j + 1)) l.target l₀.target) :
    (∃ i' q x, i ≤ i' ∧ i' < j ∧ WrittenBy r l (j + 1) y i' q x ∧
      (q.kind = .optimistic → l.fast = true)) ∨
    ∃ (A : State (Family.params (Reads.atCut r y i)).n)
        (self : Fin (Family.params (Reads.atCut r y i)).n),
      let sp := Family.params (Reads.atCut r y i)
      let Φ := eraseFrame (fgBeforeCall r y i p).toFrame
      let t := evtTime r i
      AC.tryHead sp A Φ t self = (e.acPost, ℓ.emits) ∧ e.acPost.voted ≠ A.voted ∧
      ℓ.frame = (fgBeforeCall r y i p).toFrame ∧
      t ≤ Goldilocks.AC.freeze (Family.params (Reads.atCut r y j)) a.slot ∧
      ∃ k ∈ (AC.unlock sp A Φ t (AC.views sp A Φ t false) (sp.slot t - 1)).locks,
        k.slot = l.slot ∧ k.fast = l.fast ∧ RunExtends r l.target k.target := by
  obtain ⟨A, self, hW, hchange, hps, hframe⟩ := priorWalk_native_of_voted_change hv he hc hV
  have hj : j + 1 ≤ r.2.events.length := (head_cast_sends hv hq hqa).1.2.1
  rcases priorWalk_lock_origin hv he hc hij hj hy hl₀ hs hf hpath
      (congrArg Prod.fst hW) hchange hps with h | h
  · exact Or.inl h
  have hslot : (Family.params (Reads.atCut r y i)).slot (evtTime r i) = a.slot - 1 := by omega
  have ht := priorWalk_clock_of_voted_change hv he hc hV hslot
  have ha : ((a.slot - 1 : Nat) : Int) = (a.slot : Int) - 1 := by omega
  rw [ha] at ht
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  refine Or.inr ⟨A, self, hframe ▸ hW, hchange, hframe, ?_, h⟩
  change evtTime r i ≤ 4 * r.1.ΔAC * ((a.slot : Int) - 1) + 3 * r.1.ΔAC
  linarith

private theorem voted_transition_atCut (hv : (epbsSystem ep V).Valid r) (y : V) {s n : Nat}
    (hn : n ≤ r.2.events.length) (hV : (Reads.atCut r y n).node.ac.voted = (s : Int)) :
    ∃ i < n, (Reads.atCut r y i).node.ac.voted ≠ (s : Int) ∧
      (Reads.atCut r y (i + 1)).node.ac.voted = (s : Int) ∧
      (Family.params (Reads.atCut r y i)).slot (evtTime r i) ≥ s := by
  induction n with
  | zero =>
    change (-1 : Int) = (s : Int) at hV
    omega
  | succ n ih =>
    by_cases hpre : (Reads.atCut r y n).node.ac.voted = (s : Int)
    · obtain ⟨i, hin, hne, hpost, hslot⟩ := ih (by omega) hpre
      exact ⟨i, by omega, hne, hpost, hslot⟩
    · have hslot := (Compat.emitOnce_iff.mp (emitOnce_atCut hv y (n + 1) hn)).1
      rw [hV] at hslot
      exact ⟨n, Nat.lt_succ_self n, hpre, hV, by exact_mod_cast hslot⟩

private theorem voted_transition_in_event {y : V} {i : Nat}
    (hV : (Reads.atCut r y (i + 1)).node.ac.voted ≠ (Reads.atCut r y i).node.ac.voted) :
    ∃ (p : Nat) (e : LogEntry (Family.params (Reads.atCut r y i)))
        (ℓ : ACLabel (epbsAC (Family.params (Reads.atCut r y i)))),
      (eventLog r y i)[p]? = some e ∧ e.cut = .ac ℓ ∧ e.acPost.voted ≠ e.acPre.voted := by
  classical
  by_contra! hnone
  apply hV
  exact (eventLog_voted_forward (P := fun _ v => v = (Reads.atCut r y i).node.ac.voted)
    rfl fun p e he hpre => by
      cases hc : e.cut with
      | fg f => exact (eventLog_fg_voted (List.mem_of_getElem? he) hc).trans hpre
      | ac ℓ => exact (hnone p e ℓ he hc).trans hpre).1

/-- A joined deadline tick ensures a logged HEAD write in that slot, without a seat premise.
If the deadline tick finds `voted` already set, trace the preceding change instead. -/
theorem priorWalk_transition_of_deadline (hv : (epbsSystem ep V).Valid r)
    {y : V} {s k : Nat}
    (he : r.2.events[k]? = some (.tick y (4 * r.1.ΔAC * s + r.1.ΔAC)))
    (hjoin : (Reads.atCut r y k).node.ac.restartTime ≤
      ((4 * r.1.ΔAC * ((s : Int) - 1) : Time) : WithBot Time)) :
    ∃ i ≤ k, ∃ (p : Nat) (e : LogEntry (Family.params (Reads.atCut r y i)))
        (ℓ : ACLabel (epbsAC (Family.params (Reads.atCut r y i)))),
      (eventLog r y i)[p]? = some e ∧ e.cut = .ac ℓ ∧
      e.acPost.voted ≠ e.acPre.voted ∧
      (Family.params (Reads.atCut r y i)).slot (evtTime r i) = s := by
  have hk : k + 1 ≤ r.2.events.length := (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨i, hik, hpre, hpost, hlow⟩ :=
    voted_transition_atCut hv y hk (voted_at_deadline hv he hjoin)
  have hchange : (Reads.atCut r y (i + 1)).node.ac.voted ≠ (Reads.atCut r y i).node.ac.voted :=
    fun h => hpre (h.symm.trans hpost)
  obtain ⟨p, e, ℓ, hp, hc, hV⟩ := voted_transition_in_event hchange
  let sp := Family.params (Reads.atCut r y i)
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hslot : sp.slot (4 * r.1.ΔAC * s + r.1.ΔAC) = s := by
    apply ProtocolBlocks.slot_of_mem sp s
    · change 4 * r.1.ΔAC * (s : Int) ≤ 4 * r.1.ΔAC * s + r.1.ΔAC
      linarith
    · change 4 * r.1.ΔAC * (s : Int) + r.1.ΔAC < 4 * r.1.ΔAC * ((s + 1 : Nat) : Int)
      rw [Int.natCast_succ, mul_add, mul_one]
      linarith
  have ht := cutTime_le hv (a := i + 1) (b := k + 1) (by omega) hk
  change evtTime r i ≤ evtTime r k at ht
  rw [Family.evtTime_of he] at ht
  change evtTime r i ≤ 4 * r.1.ΔAC * s + r.1.ΔAC at ht
  have hil : i < r.2.events.length := by omega
  have hev := List.getElem?_eq_getElem hil
  have hnonneg : 0 ≤ evtTime r i := by
    rw [Family.evtTime_of hev]
    exact (hv.in_horizon _ (List.getElem_mem hil)).1
  have hhi := ProtocolBlocks.slot_mono sp hnonneg ht
  rw [hslot] at hhi
  exact ⟨i, by omega, p, e, ℓ, hp, hc, hV, le_antisymm hhi hlow⟩

end Consensus.EpbsGoldilocks

end
