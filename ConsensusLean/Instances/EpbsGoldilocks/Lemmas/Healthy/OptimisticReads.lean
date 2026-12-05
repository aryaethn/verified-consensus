module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Batch
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ReadCuts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.OptimisticRead
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.HonestBallots
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.OwnHeadProvenance
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # The read facts of an optimistic beacon read

At the reads `u ∈ [t, t + 2Δ)` of slot `s` (`t = 4ΔAC·s`), for a reader ready at `t + 2Δ` and
awake over the window:

* `honestBlocks_rootInj`: roots are injective on the honest blocks (no excuse).
* `readAt_honest`: the reader is honest at the cut of every time up to `t + 2Δ`.
* `readAt_honestRead`, `readAt_slot`, `readAt_store_slot`: the read is honest, the reader's clock
  is in slot `s` (it ticks at `t`), and its store holds no block of a later slot.
* `window_arrivals`: under `PromptHeads` for `⟨b, PENDING⟩`, the prompt vote of each seat honest at
  `t + 2Δ` arrives in the reader's full view in the window, and names `b`'s root (its view root
  has no later slot than the vote, and descends from `b` in the honest tree). -/

public section

namespace Consensus.EpbsGoldilocks

open Model

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- **Roots are injective on the honest blocks** of an excuse-free run. -/
theorem honestBlocks_rootInj (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) :
    Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
  (heldBlocks_coherent hv hnc).1.mono honestBlocks_subset_held

/-- The cut ending time `τ` is not later than `max τ 0`. -/
private theorem cutTime_endCut_le_max (τ : Time) :
    r.2.cutTime (((epbsSystem ep V).trace r).endCut τ) ≤ max τ 0 := by
  by_cases h : ((epbsSystem ep V).trace r).endCut τ = 0
  · rw [h]; exact le_max_right _ _
  · exact (Nat.findGreatest_of_ne_zero rfl h).trans (le_max_left _ _)

/-- Events before the cut that ends time `u` are at most `u`. -/
private theorem evtTime_le_of_lt_endCut' (hv : (epbsSystem ep V).Valid r) {u : Time} {j : Nat}
    (h : j < ((epbsSystem ep V).trace r).endCut u) : evtTime r j ≤ u := by
  have hk : ((epbsSystem ep V).trace r).endCut u ≤ r.2.events.length := Nat.findGreatest_le _
  have hne : ((epbsSystem ep V).trace r).endCut u ≠ 0 := by omega
  have hle : r.2.cutTime (((epbsSystem ep V).trace r).endCut u) ≤ u :=
    Nat.findGreatest_of_ne_zero rfl hne
  obtain ⟨k, hk'⟩ : ∃ k, ((epbsSystem ep V).trace r).endCut u = k + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos (by omega)).symm⟩
  rw [hk'] at h hk hle
  exact (Family.evtTime_le_evtTime hv (Nat.le_of_lt_succ h) (by omega)).trans hle

/-- **A reader ready at `t₁` is honest at the cut of every time up to `t₁`.** -/
theorem readAt_honest {v : V} {t₁ : Time} (hRR : ReadyRead ep r v t₁) {τ : Time} (hτ : τ ≤ t₁) :
    r.2.point.HonestAt v (r.2.cutTime (((epbsSystem ep V).trace r).endCut τ)) :=
  fun hf => hRR.2.2.1 (r.2.point.faultyAt_mono
    ((cutTime_endCut_le_max τ).trans (max_le hτ hRR.1)) hf)

set_option linter.unusedSectionVars false in
/-- The node's tick and delivery duties at `t` carry no other time. -/
private theorem duty_time' {t : Time} {d : Duty}
    (hd : d ∈ (protoOf (epbsFamily ep) r.1).duties t ∨
      d ∈ (protoOf (epbsFamily ep) r.1).deliverDuties t) {u : Time}
    (hu : d = .receive u) : u = t := by
  have hd' : d ∈ (List.append ([.tick t] ++
      (if t > 0 ∧ t % (4*r.1.ΔAC) = 0 then [.propose (t / (4*r.1.ΔAC)).toNat] else []) ++
      (if t % (4*r.1.ΔAC) = 2*r.1.ΔAC then [.offer ((t / (4*r.1.ΔAC)).toNat+1)] else []))
      [.receive t, .release, .attest, .retry] : List Duty) ∨
      d ∈ ([.receive t, .release] : List Duty) := hd
  subst hu
  rcases hd' with hd | hd <;> (try split_ifs at hd) <;>
    simp only [List.append_eq, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false, Duty.receive.injEq, reduceCtorEq, false_or] at hd <;> exact hd

/-- One event keeps the node's clock in `[lo, hi]` when the event's time is there; a tick or
restart sets the clock, a delivery's receive duty too, after a processing that keeps it. -/
private theorem time_succ {v : V} {i : Nat} {lo hi : Time}
    (hT : ∀ e, r.2.events[i]? = some e → e.node = v → lo ≤ e.time ∧ e.time ≤ hi)
    (hQ : (lo ≤ (Reads.atCut r v i).time ∧ (Reads.atCut r v i).time ≤ hi) ∨
      ∃ t, r.2.events[i]? = some (.tick v t)) :
    lo ≤ (Reads.atCut r v (i + 1)).time ∧ (Reads.atCut r v (i + 1)).time ≤ hi := by
  let Q := fun L : Family.Local ep (pubOf r.1) => lo ≤ L.time ∧ L.time ≤ hi
  have hact : ∀ t (L : Family.Local ep (pubOf r.1)) (d : Duty),
      (d ∈ (protoOf (epbsFamily ep) r.1).duties t ∨
        d ∈ (protoOf (epbsFamily ep) r.1).deliverDuties t) →
      lo ≤ t ∧ t ≤ hi → Q L → Q (Family.act L d).1 := by
    intro t L d hd ht hL
    have h := congrArg Prod.snd (Family.act_key_time L d)
    cases d with
    | receive u =>
      dsimp only at h
      change lo ≤ (Family.act L (.receive u)).1.time ∧ (Family.act L (.receive u)).1.time ≤ hi
      rw [h, duty_time' hd rfl]
      exact ht
    | _ => dsimp only at h; change lo ≤ (Family.act L _).1.time ∧ _ ≤ hi; rw [h]; exact hL
  have hrec : ∀ (L : Family.Local ep (pubOf r.1)) o ds, Q L → Q (Family.recordOwn L o ds) := by
    intro L o ds hL
    have h := congrArg Prod.snd (Family.recordOwn_key_time L o ds)
    change lo ≤ (Family.recordOwn L o ds).time ∧ (Family.recordOwn L o ds).time ≤ hi
    dsimp only at h
    rw [h]
    exact hL
  unfold Reads.atCut at hQ ⊢
  cases he : r.2.events[i]? with
  | none =>
    have hlen : r.2.events.length ≤ i := List.getElem?_eq_none_iff.mp he
    have hQ' : Q (r.2.stateBefore i v).st := by
      rcases hQ with h | ⟨t, ht⟩
      · exact h
      · rw [he] at ht; cases ht
    unfold Run.stateBefore at hQ' ⊢
    rwa [List.take_of_length_le (hlen.trans (Nat.le_succ i)), ← List.take_of_length_le hlen]
  | some e =>
    rw [r.2.stateBefore_succ he]
    by_cases hw : e.node = v
    · have hTe := hT e he hw
      cases e with
      | tick w t =>
        change w = v at hw
        subst w
        rw [Run.step, Function.update_self]
        exact r.2.tick_invariant Q _ v t (fun L d hd hL => hact t L d (Or.inl hd) hTe hL)
          (fun L o ds _ hL => hrec L o ds hL) hTe
      | deliver w o t =>
        change w = v at hw
        subst w
        have hQ' : Q (r.2.stateBefore i v).st := by
          rcases hQ with h | ⟨t', ht⟩
          · exact h
          · rw [he] at ht; cases ht
        rw [Run.step, Function.update_self]
        exact r.2.deliver_invariant Q _ v o t (fun L d hd hL => hact t L d (Or.inr hd) hTe hL)
          (fun L x ds _ hL => hrec L x ds hL) hQ'
      | restart w t =>
        change w = v at hw
        subst w
        rw [Run.step, Function.update_self]
        exact hTe
    · have hQ' : Q (r.2.stateBefore i v).st := by
        rcases hQ with h | ⟨t', ht⟩
        · exact h
        · rw [he] at ht; cases ht; exact absurd rfl hw
      cases e <;> simp only [Event.node] at hw <;>
        rw [Run.step, Function.update_of_ne (Ne.symm hw)] <;> exact hQ'

/-- **The reader's clock at a read of the window is in `[t, u]`**: it ticks at `t` (honest and
awake), and every later event before the read is in `[t, u]`. -/
private theorem readAt_time (hv : (epbsSystem ep V).Valid r) {v : V} {t₁ t u : Time}
    (hRR : ReadyRead ep r v t₁) (ht0 : 0 ≤ t) (hawake : r.1.awake v t = true)
    (hu₀ : t ≤ u) (hu₁ : u ≤ t₁) :
    t ≤ (localAt ep r v u).time ∧ (localAt ep r v u).time ≤ u := by
  have hhon : v ∉ r.2.faultyAt t := fun hf => hRR.2.2.1 (r.2.point.faultyAt_mono
    (hu₀.trans hu₁) hf)
  obtain ⟨kt, hkt⟩ := List.mem_iff_getElem?.mp
    (hv.tick_total v t ht0 ((hu₀.trans hu₁).trans hRR.2.1) hhon hawake)
  have hktl : kt < r.2.events.length := (List.getElem?_eq_some_iff.mp hkt).1
  have hkte : evtTime r kt = t := Family.evtTime_of hkt
  have hkk : kt < ((epbsSystem ep V).trace r).endCut u := event_lt_endCut hktl (hkte ▸ hu₀)
  have hbase : t ≤ (Reads.atCut r v (kt + 1)).time ∧ (Reads.atCut r v (kt + 1)).time ≤ u :=
    time_succ (fun e he _ => by
      rw [hkt] at he; cases he; exact ⟨le_rfl, hu₀⟩) (Or.inr ⟨t, hkt⟩)
  have key : ∀ i, kt + 1 ≤ i → i ≤ ((epbsSystem ep V).trace r).endCut u →
      t ≤ (Reads.atCut r v i).time ∧ (Reads.atCut r v i).time ≤ u := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => exact fun _ => hbase
    | succ j hj ih =>
      intro hju
      refine time_succ (fun e he _ => ?_) (Or.inl (ih (by omega)))
      have hjl : j < r.2.events.length := (List.getElem?_eq_some_iff.mp he).1
      rw [← Family.evtTime_of he]
      exact ⟨hkte ▸ Family.evtTime_le_evtTime hv (by omega) hjl,
        evtTime_le_of_lt_endCut' hv (by omega)⟩
  exact key _ (Nat.succ_le_of_lt hkk) le_rfl

/-- **A read of the window is honest.** -/
theorem readAt_honestRead {v : V} {s : Nat}
    (hRR : ReadyRead ep r v (4 * r.1.ΔAC * s + 2 * r.1.ΔAC))
    (hAJ : Batch.AwakeJoined ep r v (4 * r.1.ΔAC * s) (4 * r.1.ΔAC * s + 2 * r.1.ΔAC))
    {u : Time} (hu₀ : 4 * r.1.ΔAC * s ≤ u) (hu₁ : u < 4 * r.1.ΔAC * s + 2 * r.1.ΔAC) :
    HonestRead r v u := by
  have h0 : (0 : Time) ≤ 4 * r.1.ΔAC * s :=
    mul_nonneg (mul_nonneg (by decide) r.1.ΔAC_pos.le) (by positivity)
  refine ⟨h0.trans hu₀, hu₁.le.trans hRR.2.1,
    fun hf => hRR.2.2.1 (r.2.point.faultyAt_mono hu₁.le hf), fun d hd₀ hd₁ => ?_⟩
  obtain rfl : d = u := le_antisymm hd₁ hd₀
  exact (hAJ d hu₀ hu₁.le).1

/-- **At a read of the window, the reader's clock is in slot `s`.** -/
theorem readAt_slot (hv : (epbsSystem ep V).Valid r) {v : V} {s : Nat}
    (hRR : ReadyRead ep r v (4 * r.1.ΔAC * s + 2 * r.1.ΔAC))
    (hAJ : Batch.AwakeJoined ep r v (4 * r.1.ΔAC * s) (4 * r.1.ΔAC * s + 2 * r.1.ΔAC))
    {u : Time} (hu₀ : 4 * r.1.ΔAC * s ≤ u) (hu₁ : u < 4 * r.1.ΔAC * s + 2 * r.1.ΔAC) :
    (Family.params (localAt ep r v u)).slot (localAt ep r v u).time = s := by
  have hΔ := r.1.ΔAC_pos
  have h0 : (0 : Time) ≤ 4 * r.1.ΔAC * s :=
    mul_nonneg (mul_nonneg (by decide) hΔ.le) (by positivity)
  obtain ⟨hlo, hhi⟩ := readAt_time hv hRR h0 (hAJ _ le_rfl (by linarith)).1 hu₀ hu₁.le
  refine Consensus.ProtocolBlocks.slot_of_mem _ s hlo ?_
  change (localAt ep r v u).time < 4 * r.1.ΔAC * ((s + 1 : Nat) : Int)
  push_cast
  linarith

/-- **At a read of the window, the reader's store holds no block of a later slot than `s`.** -/
theorem readAt_store_slot (hv : (epbsSystem ep V).Valid r) {v : V} {s : Nat} {u : Time}
    (hu₁ : u < 4 * r.1.ΔAC * s + 2 * r.1.ΔAC) :
    ∀ Y ∈ (localAt ep r v u).node.fg.tree, Y.slot ≤ s := by
  have hΔ := r.1.ΔAC_pos
  have hb := Family.lockSlot_atCut r hv v
    (i := ((epbsSystem ep V).trace r).endCut u) (Nat.findGreatest_le _) s fun j hj e he _ _ => by
    have := evtTime_le_of_lt_endCut' (u := u) hv hj
    rw [Family.evtTime_of he] at this
    push_cast
    linarith
  exact (AC.lockSlot_iff.mp hb).1

/-- **The prompt votes arrive in the window and name `b`'s root.** Under `PromptHeads` for
`⟨b, PENDING⟩`, the prompt vote of each seat of `Hn` (honest at `t + 2Δ`) is in the full view of a
reader ready at `t + 2Δ` at some time of `[t, t + 2Δ)`, and targets `b`'s root. -/
theorem window_arrivals (hv : (epbsSystem ep V).Valid r)
    (hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r))
    {b : Beacon (Fintype.card V)} (hb : b ∈ HonestBlocks r)
    {full : Option (Beacon (Fintype.card V))}
    (hPH : PromptHeads ep r b.slot ⟨b.root, .pending⟩ full)
    {v : V} (hRR : ReadyRead ep r v (4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC))
    (Hn : Finset (Fin (Fintype.card V))) (hHs : Hn ⊆ r.2.sel (.c1 b.slot))
    (hHn : ∀ k ∈ Hn, r.2.point.HonestAt (r.2.key k) (4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC)) :
    ∀ k ∈ Hn, ∃ a : HeadVote (Fintype.card V), a.signer = k ∧ a.target.root = b.root ∧
      ∃ z, 4 * r.1.ΔAC * b.slot ≤ z ∧ z < 4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC ∧
        a ∈ ((localAt ep r v z).node.ac.headView
          (Goldilocks.Node.frame (localAt ep r v z).node) b.slot ⊤).support := by
  classical
  intro k hk
  have hΔ := r.1.ΔAC_pos
  obtain ⟨i, u', o, a, -, hu', hsend, -, -, -, hka, has, q, hq, -, -, -, hext, -, harr⟩ :=
    hPH k (hHs hk) (hHn k hk)
  obtain ⟨z, hz₀, hz₁, hsup⟩ := harr v hRR
  refine ⟨a, hka, ?_, z, hz₀, hz₁, hsup⟩
  -- the view's root of the vote
  obtain ⟨B, hB, hBr, hBs⟩ : ∃ B ∈ (localAt ep r v z).node.fg.tree,
      B.root = a.target.root ∧ B.slot ≤ a.slot := by
    have h := (mem_headView_top_support.mp hsup).2
    unfold State.headStamp at h
    split at h
    · obtain ⟨B, hB, hr, hs, -⟩ := ‹∃ B ∈ _, _›
      exact ⟨B, hB.1, hr, hs⟩
    · exact absurd h (lt_irrefl _)
  have hBH : B ∈ HonestBlocks r :=
    store_subset_honestBlocks hv (Nat.findGreatest_le _) (readAt_honest hRR hz₁.le) hB
  -- the prompt vote descends from `b` in the honest tree
  have hev : ∃ ev : Model.Event V (Model.protoOf (epbsFamily ep) r.1).Object,
      r.2.events[i]? = some ev ∧ ev.time = u' := by
    rcases hsend with h | ⟨o', h⟩
    · exact ⟨_, h, rfl⟩
    · exact ⟨_, h, rfl⟩
  obtain ⟨ev, hev, hevt⟩ := hev
  have hi : i < r.2.events.length := (List.getElem?_eq_some_iff.mp hev).1
  have htime : r.2.cutTime (i + 1) = u' := by
    have := Family.evtTime_of hev
    rw [hevt] at this
    exact this
  have hvi : r.2.point.HonestAt (r.2.key k) (r.2.cutTime (i + 1)) :=
    fun hf => hHn k hk (r.2.point.faultyAt_mono (by rw [htime]; linarith) hf)
  obtain ⟨B', -, hE⟩ := runExtends_of_tally hv hi hvi hq hext
  exact root_eq_of_extends_slot (Φ := ⟨HonestBlocks r, B', ∅⟩) hinj hb hE hBH hBr
    (hBs.trans has.le)

end Consensus.EpbsGoldilocks

end
