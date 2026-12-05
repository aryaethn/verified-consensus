module
public import ConsensusLean.Lemmas.Problem.Valset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Positivity

@[expose] public section
namespace Consensus.Valset
noncomputable section
local instance fifoDecidable : DecidablePred (fun p : Prop => p) := Classical.propDecidable

namespace FIFO

structure State where
  pending : List (Tx × Nat)
  done : List Tx
  deriving DecidableEq

def eligible (s : State) (h : Nat) : Bool :=
  match s.pending with
  | [] => false
  | (_, t) :: _ => decide (t ≤ h)

def pop (s : State) (h : Nat) : State :=
  if eligible s h then
    { pending := s.pending.drop 1, done := s.done ++ [s.pending.head!.1] }
  else s

def State.queue (s : State) : List Tx := s.pending.map Prod.fst

def popped (s : State) (h : Nat) : Finset Tx :=
  if eligible s h then {s.pending.head!.1} else ∅

def itemEligible (s : State) (h x : Nat) : Bool :=
  s.pending.any fun p => p.1 == x && decide (p.2 ≤ h)

def captures (L : CommittedLog) : List CommittedLog :=
  (List.range L.length).filterMap fun n =>
    match (L[n]? : Option Entry) with
    | some (.handoff _ _) => some (L.take (n + 1))
    | _ => none

theorem captures_append (L : CommittedLog) (e : Entry) :
    captures (L ++ [e]) = captures L ++
      (match e with | .handoff _ _ => [L ++ [e]] | _ => []) := by
  unfold captures
  simp only [List.length_append, List.length_singleton, List.range_succ, List.filterMap_append]
  have he : (List.range L.length).filterMap (fun n =>
      match ((L ++ [e])[n]? : Option Entry) with
      | some (Entry.handoff _ _) => some ((L ++ [e]).take (n + 1))
      | _ => none) =
    (List.range L.length).filterMap (fun n =>
      match (L[n]? : Option Entry) with
      | some (Entry.handoff _ _) => some (L.take (n + 1))
      | _ => none) := by
    apply List.filterMap_congr
    intro n hn
    have hn' := List.mem_range.mp hn
    rw [List.getElem?_append_left hn']
    rw [List.take_append_of_le_length (by omega)]
  apply congrArg₂ List.append he
  cases e <;> simp

theorem captures_split (pre suffix : CommittedLog) :
    captures (pre ++ suffix) = captures pre ++ (captures suffix).map (pre ++ ·) := by
  induction suffix using List.reverseRecOn with
  | nil => simp [captures]
  | append_singleton L e ih =>
    rw [← List.append_assoc, captures_append, ih, captures_append]
    cases e <;> simp [List.map_append, List.append_assoc]

theorem captures_length (L : CommittedLog) : (captures L).length = markers L := by
  induction L using List.reverseRecOn with
  | nil => rfl
  | append_singleton L e ih =>
    rw [captures_append]
    cases e <;> simp [markers, List.filter_append, ih]

theorem captures_source (L C : CommittedLog) (mem : C ∈ captures L) :
    C <+: L ∧ ∃ before h f, C = before ++ [.handoff h f] := by
  induction L using List.reverseRecOn with
  | nil => simp [captures] at mem
  | append_singleton L e ih =>
    rw [captures_append] at mem
    rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨hp, hs⟩ := ih mem
      exact ⟨hp.trans (List.prefix_append L [e]), hs⟩
    · cases e with
      | request x t => simp at mem
      | handoff h f =>
        have he : C = L ++ [.handoff h f] := List.mem_singleton.mp mem
        subst C
        exact ⟨⟨[], by simp⟩, L, h, f, rfl⟩

def policy : Policy (Fin 3) where
  State := State
  init := ⟨[], []⟩
  request s x t := ⟨s.pending ++ [(x, t)], s.done⟩
  handoff s h _ := pop s h
  departure _ := False
  captured s v := if v = 0 ∨ v.val ∈ s.done then 1 else 0
  authorized x := x = 1 ∨ x = 2
  owner _ := none
  nonce := id
  deposit _ := True
  inert _ := False
  depositBacked _ := True
  -- The last two captures strictly before the tip are the installed roles.
  installedPair L :=
    ⟨(captures L).reverse[2]?.getD [], (captures L).reverse[1]?.getD []⟩

theorem installed_pair_exact (L : CommittedLog) : policy.installedPair L = markerPair L := by
  have capture (n : Nat) : (captures L).reverse[n]?.getD [] =
      markerCapture L (markers L - n) := by
    by_cases hn : n < (captures L).length
    · rw [List.getElem?_reverse hn]
      simp only [markerCapture, ← captures_length]
      rw [ite_eq_right (by omega)]
      simp only [List.getD_eq_getElem?_getD]
      congr 2
      omega
    · have hzero : markers L - n = 0 := by rw [← captures_length]; omega
      rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_gt hn)]
      simp [hzero, markerCapture]
  change InstalledPair.mk _ _ = InstalledPair.mk _ _
  rw [capture 2, capture 1]

/-- Swapping roles preserves every membership-based installation law. -/
def swappedPolicy : Policy (Fin 3) :=
  { policy with installedPair := fun L =>
      ⟨(policy.installedPair L).current, (policy.installedPair L).previous⟩ }

theorem swapped_installed_membership (L C : CommittedLog) :
    C ∈ swappedPolicy.installed L ↔ C ∈ policy.installed L := by
  simp [Policy.installed, InstalledPair.logs, swappedPolicy, or_comm]

theorem swapped_pair_rejected :
    ¬ (∀ L, swappedPolicy.installedPair L = markerPair L) := by
  intro exactPair
  have h := congrArg InstalledPair.previous (exactPair [.handoff 1 0, .handoff 2 0])
  simp [swappedPolicy, policy, captures, markerPair, markerCapture, markerPrefixes,
    markers, List.range_succ] at h

theorem marker_schedule_boundaries :
    markerPair [] = ⟨[], []⟩ ∧
    markerPair [.handoff 1 0] = ⟨[], []⟩ ∧
    markerPair [.handoff 1 0, .handoff 2 0] = ⟨[], [.handoff 1 0]⟩ ∧
    markerPair [.handoff 1 0, .handoff 2 0, .handoff 3 0] =
      ⟨[.handoff 1 0], [.handoff 1 0, .handoff 2 0]⟩ := by
  simp [markerPair, markerCapture, markerPrefixes, markers, List.range_succ]

theorem two_request_fifo :
    let L := [.request 2 4, .request 1 4]
    (policy.replay L).1.pending = [(2, 4), (1, 4)] ∧
    (policy.replay (L ++ [.handoff 4 0])).1.pending = [(1, 4)] ∧
    (policy.replay (L ++ [.handoff 4 0, .handoff 4 0])).1.pending = [] ∧
    (policy.replay (L ++ [.handoff 4 0, .handoff 4 0])).1.done = [2, 1] := by
  simp [Policy.replay, Policy.step, Policy.replayKey, policy, pop, eligible]

theorem gates_do_not_reserve_capacity :
    (policy.replay [.request 2 5, .request 1 4, .handoff 4 0]).1.pending =
      [(2, 5), (1, 4)] ∧
    (policy.replay [.request 2 5, .request 1 4, .handoff 5 0]).1.pending = [(1, 4)] := by
  simp [Policy.replay, Policy.step, Policy.replayKey, policy, pop, eligible]

theorem authorized_requests_are_distinct :
    Fresh policy [.request 2 4] 1 ∧ Fresh policy [.request 1 4] 2 := by
  simp [Fresh, Policy.replay, Policy.step, Policy.replayKey, policy]

theorem done_mono (s : policy.State × List (Option (Fin 3) × Nat))
    (L : CommittedLog) : s.1.done ⊆ (L.foldl policy.step s).1.done := by
  induction L generalizing s with
  | nil => exact List.Subset.refl _
  | cons e L ih =>
    apply List.Subset.trans _ (ih _)
    cases e with
    | request x t =>
      simp only [Policy.step]
      split <;> exact List.Subset.refl _
    | handoff h f =>
      change s.1.done ⊆ (pop s.1 h).done
      by_cases he : eligible s.1 h = true
      · simpa only [pop, he, ↓reduceIte] using
          List.subset_append_left s.1.done [s.1.pending.head!.1]
      · simp [pop, he]

theorem popped_done (s : State) (h : Nat) (x : Tx) (hx : x ∈ popped s h) :
    x ∈ (pop s h).done := by
  unfold popped at hx
  split at hx
  · have he : x = s.pending.head!.1 := Finset.mem_singleton.mp hx
    subst x
    simp [pop, *, List.mem_append]
  · exact False.elim (Finset.notMem_empty x hx)

theorem queue_length (L : CommittedLog) : (policy.replay L).1.pending.length ≤ L.length := by
  induction L using List.reverseRecOn with
  | nil => simp [Policy.replay, policy]
  | append_singleton L e ih =>
    simp only [Policy.replay, List.foldl_append, List.foldl_cons, List.foldl_nil]
    cases e with
    | request x t =>
      simp only [Policy.step]
      split
      · simpa [policy, Policy.replay, List.length_append] using Nat.add_le_add_right ih 1
      · simpa only [Policy.replay, List.length_append, List.length_singleton] using
          Nat.le_succ_of_le ih
    | handoff h f =>
      change (pop (policy.replay L).1 h).pending.length ≤ (L ++ [_]).length
      by_cases he : eligible (policy.replay L).1 h = true
      · simp only [pop, he, ↓reduceIte, List.length_drop, List.length_append,
          List.length_singleton]
        omega
      · simp only [pop, he, Bool.false_eq_true, ↓reduceIte, List.length_append,
          List.length_singleton]
        omega

theorem queue_seen (L : CommittedLog) :
    (policy.replay L).1.queue.Nodup ∧
    ∀ x ∈ (policy.replay L).1.queue, policy.replayKey x ∈ (policy.replay L).2 := by
  induction L using List.reverseRecOn with
  | nil => simp [Policy.replay, policy, State.queue]
  | append_singleton L e ih =>
    simp only [Policy.replay, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change (policy.step (policy.replay L) e).1.queue.Nodup ∧
      ∀ x ∈ (policy.step (policy.replay L) e).1.queue,
        policy.replayKey x ∈ (policy.step (policy.replay L) e).2
    cases e with
    | request x t =>
      simp only [Policy.step]
      split
      next hx =>
        have hn : x ∉ (policy.replay L).1.queue := fun h => hx.2 (ih.2 x h)
        constructor
        · simpa [policy, State.queue] using ih.1.concat hn
        · intro y hy
          have hy' : y ∈ (policy.replay L).1.queue ++ [x] := by
            simpa [policy, State.queue] using hy
          rcases List.mem_append.mp hy' with hy' | hy'
          · exact List.mem_append_left _ (ih.2 y hy')
          · have he : y = x := List.mem_singleton.mp hy'
            subst y
            exact List.mem_append_right _ (by simp)
      next _ => exact ih
    | handoff h f =>
      change (pop (policy.replay L).1 h).queue.Nodup ∧
        ∀ x ∈ (pop (policy.replay L).1 h).queue, policy.replayKey x ∈ (policy.replay L).2
      by_cases he : eligible (policy.replay L).1 h = true
      · have hq : (pop (policy.replay L).1 h).queue = (policy.replay L).1.queue.drop 1 := by
          simp [pop, he, State.queue]
        rw [hq]
        exact ⟨ih.1.drop, fun x hx => ih.2 x (List.mem_of_mem_drop hx)⟩
      · simpa [pop, he] using ih

theorem keys_mono (s : policy.State × List (Option (Fin 3) × Nat)) (L : CommittedLog) :
    s.2 ⊆ (L.foldl policy.step s).2 := by
  induction L generalizing s with
  | nil => exact List.Subset.refl _
  | cons e L ih =>
    apply List.Subset.trans _ (ih _)
    cases e with
    | request x t =>
      simp only [Policy.step]
      split
      · exact List.subset_append_left _ _
      · exact List.Subset.refl _
    | handoff _ _ => exact List.Subset.refl _

theorem key_after_request (pre : CommittedLog) (x t : Nat) (suffix : CommittedLog)
    (hx : Fresh policy pre x) :
    policy.replayKey x ∈ (policy.replay (pre ++ [.request x t] ++ suffix)).2 := by
  have hm := keys_mono (policy.step (policy.replay pre) (.request x t)) suffix
  simp only [Policy.replay, List.foldl_append, List.foldl_cons, List.foldl_nil] at hm ⊢
  apply hm
  change policy.replayKey x ∈ (policy.step (policy.replay pre) (.request x t)).2
  simp [Policy.step, hx.1, hx.2]

theorem fresh_occurrence_unique (L pre before after suffix : CommittedLog) (x t ty : Nat)
    (hx : Fresh policy pre x) (hy : Fresh policy before x)
    (he : L = pre ++ .request x t :: suffix)
    (hf : L = before ++ .request x ty :: after) : t = ty := by
  have hp := List.prefix_or_prefix_of_prefix (show pre <+: L from ⟨_, he.symm⟩)
    (show before <+: L from ⟨_, hf.symm⟩)
  rcases hp with hp | hp
  · obtain ⟨tail, ht⟩ := hp
    have htail : .request x t :: suffix = tail ++ .request x ty :: after := by
      apply List.append_cancel_left (as := pre)
      simpa only [List.append_assoc, ← ht] using he.symm.trans hf
    cases tail with
    | nil => simpa using congrArg (fun l => l.head?) htail
    | cons e tail =>
      obtain ⟨hh, _⟩ := List.cons.inj htail
      subst e
      have hk := key_after_request pre x t tail hx
      have : ¬ policy.replayKey x ∈ (policy.replay before).2 := hy.2
      apply False.elim
      apply this
      simpa [← ht, List.append_assoc] using hk
  · obtain ⟨tail, ht⟩ := hp
    have htail : .request x ty :: after = tail ++ .request x t :: suffix := by
      apply List.append_cancel_left (as := before)
      simpa only [List.append_assoc, ← ht] using hf.symm.trans he
    cases tail with
    | nil => simpa using congrArg (fun l => l.head?) htail.symm
    | cons e tail =>
      obtain ⟨hh, _⟩ := List.cons.inj htail
      subst e
      have hk := key_after_request before x ty tail hy
      exact False.elim (hx.2 (by simpa [← ht, List.append_assoc] using hk))

theorem queue_occurrence (L : CommittedLog) :
    ∀ x t, (x, t) ∈ (policy.replay L).1.pending → policy.authorized x ∧
      ∃ before after, L = before ++ .request x t :: after ∧ Fresh policy before x := by
  induction L using List.reverseRecOn with
  | nil => simp [Policy.replay, policy]
  | append_singleton L e ih =>
    intro x t hx
    have hs : policy.replay (L ++ [e]) = policy.step (policy.replay L) e := by
      simp [Policy.replay]
    rw [hs] at hx
    cases e with
    | request y ty =>
      simp only [Policy.step] at hx
      split at hx
      next hy =>
        have hm : (x, t) ∈ (policy.replay L).1.pending ++ [(y, ty)] := hx
        rcases List.mem_append.mp hm with hm | hm
        · obtain ⟨ha, before, after, he, hf⟩ := ih x t hm
          refine ⟨ha, before, after ++ [.request y ty], ?_, hf⟩
          simp only [he, List.append_assoc, List.cons_append]
        · have he := List.mem_singleton.mp hm
          cases he
          exact ⟨hy.1, L, [], rfl, hy⟩
      next _ =>
        obtain ⟨ha, before, after, he, hf⟩ := ih x t hx
        refine ⟨ha, before, after ++ [.request y ty], ?_, hf⟩
        simp only [he, List.append_assoc, List.cons_append]
    | handoff h f =>
      change (x, t) ∈ (pop (policy.replay L).1 h).pending at hx
      have hm : (x, t) ∈ (policy.replay L).1.pending := by
        by_cases he : eligible (policy.replay L).1 h = true
        · simp only [pop, he, ↓reduceIte] at hx
          exact List.mem_of_mem_drop hx
        · simpa [pop, he] using hx
      obtain ⟨ha, before, after, he, hf⟩ := ih x t hm
      refine ⟨ha, before, after ++ [.handoff h f], ?_, hf⟩
      simp only [he, List.append_assoc, List.cons_append]

theorem zero_gate_wait (pre : CommittedLog) (x t : Nat) (_fresh : Fresh policy pre x)
    (ordered : EpochsThrough pre t) :
    ∀ before y ty after, pre = before ++ .request y ty :: after →
      ty ≤ t := by
  intro before y ty after he
  have hm : Entry.request y ty ∈ pre := by simp [he]
  exact ordered _ hm

theorem pending_stamp (pre mid : CommittedLog) (x t ty : Nat)
    (fresh : Fresh policy pre x)
    (mem : (x, ty) ∈ (policy.replay (pre ++ [.request x t] ++ mid)).1.pending) :
    ty = t := by
  obtain ⟨_, before, after, he, hf⟩ := queue_occurrence _ x ty mem
  exact fresh_occurrence_unique _ before pre mid after x ty t hf fresh he (by simp)

theorem assigned_gate (pre mid : CommittedLog) (x t h : Nat)
    (fresh : Fresh policy pre x)
    (assigned : x ∈ popped (policy.replay (pre ++ [.request x t] ++ mid)).1 h) :
    t ≤ h := by
  generalize hs : (policy.replay (pre ++ [.request x t] ++ mid)).1 = s at assigned
  unfold popped at assigned
  split at assigned
  next ready =>
    have hx : x = s.pending.head!.1 := Finset.mem_singleton.mp assigned
    cases hp : s.pending with
    | nil => simp [eligible, hp] at ready
    | cons p tail =>
      have hm : (x, p.2) ∈ (policy.replay (pre ++ [.request x t] ++ mid)).1.pending := by
        rw [hs, hp]
        have he : x = p.1 := by simpa [hp] using hx
        rw [he]
        exact List.mem_cons_self
      have ht := pending_stamp pre mid x t p.2 fresh hm
      simpa [eligible, hp, ht] using ready
  next _ => simp at assigned

theorem gate_ready (pre mid : CommittedLog) (x t h : Nat)
    (fresh : Fresh policy pre x) (due : t ≤ h)
    (mem : x ∈ (policy.replay (pre ++ [.request x t] ++ mid)).1.queue) :
    itemEligible (policy.replay (pre ++ [.request x t] ++ mid)).1 h x = true := by
  obtain ⟨p, hp, hx⟩ := List.mem_map.mp mem
  have he : p = (x, t) := by
    apply Prod.ext hx
    apply pending_stamp pre mid x t p.2 fresh
    have he : (x, p.2) = p := Prod.ext hx.symm rfl
    rw [he]
    exact hp
  subst p
  simp only [itemEligible, List.any_eq_true]
  exact ⟨(x, t), hp, by simp [due]⟩

theorem pop_capacity (s : State) (h : Nat) : (popped s h).card ≤ 1 := by
  unfold popped
  split <;> simp

theorem pop_queue (s : State) (h : Nat) :
    (pop s h).queue = s.queue.drop (popped s h).card := by
  unfold popped pop
  split <;> simp [State.queue]

theorem pop_order (s : State) (h : Nat) :
    (popped s h).toList.Perm (s.queue.take (popped s h).card) := by
  by_cases ready : eligible s h = true
  · cases hp : s.pending with
    | nil => simp [eligible, hp] at ready
    | cons p tail => simp [popped, ready, State.queue, hp]
  · simp [popped, ready]

theorem head_eligible (p : Tx × Nat) (tail : List (Tx × Nat)) (done : List Tx)
    (h : Nat) (unique : ((p :: tail).map Prod.fst).Nodup) :
    itemEligible ⟨p :: tail, done⟩ h p.1 = decide (p.2 ≤ h) := by
  have hn : p.1 ∉ tail.map Prod.fst := (List.nodup_cons.mp unique).1
  have ht : (tail.any fun q => q.1 == p.1 && decide (q.2 ≤ h)) = false := by
    apply Bool.eq_false_iff.mpr
    intro he
    obtain ⟨q, hq, heq⟩ := List.any_eq_true.mp he
    have heq' : q.1 = p.1 := (by simpa using heq : q.1 = p.1 ∧ q.2 ≤ h).1
    exact hn (List.mem_map.mpr ⟨q, hq, heq'⟩)
  simp [itemEligible, ht]

theorem work_conserving (pre : CommittedLog) (h : Nat) :
    (popped (policy.replay pre).1 h).card =
      min 1 (((policy.replay pre).1.queue).takeWhile
        (itemEligible (policy.replay pre).1 h)).length := by
  have unique := (queue_seen pre).1
  generalize hs : (policy.replay pre).1 = s at unique ⊢
  cases s with
  | mk pending done =>
    cases pending with
    | nil => simp [popped, eligible, State.queue]
    | cons p tail =>
      have he := head_eligible p tail done h unique
      by_cases ready : p.2 ≤ h
      · simp [popped, eligible, State.queue, he, ready]
      · simp [popped, eligible, State.queue, he, ready]

def reflects (x : Tx) (w : Weight (Fin 3)) : Prop :=
  ∃ v : Fin 3, v.val = x ∧ v ≠ 0 ∧ w v = 1

def installation (C pre : CommittedLog) (h f : Nat) : Prop :=
  C <+: pre ∧ (∃ before hc fc, C = before ++ [.handoff hc fc]) ∧
    C ∈ policy.installed (pre ++ [.handoff h f])

theorem install_next (pre mid : CommittedLog) (hc fc h f : Nat)
    (zero : markers mid = 0) :
    installation (pre ++ [.handoff hc fc]) (pre ++ [.handoff hc fc] ++ mid) h f := by
  have hm : captures mid = [] := by
    have := (captures_length mid).trans zero
    simpa using this
  have split : captures (pre ++ [.handoff hc fc] ++ mid) =
      captures (pre ++ [.handoff hc fc]) := by
    calc
      _ = captures (pre ++ [.handoff hc fc]) ++
          (captures mid).map ((pre ++ [.handoff hc fc]) ++ ·) := captures_split _ _
      _ = _ := by simp [hm]
  refine ⟨List.prefix_append _ _, ⟨pre, hc, fc, rfl⟩, ?_⟩
  change pre ++ [.handoff hc fc] ∈
    [((captures ((pre ++ [.handoff hc fc] ++ mid) ++ [.handoff h f])).reverse)[2]?.getD [],
     ((captures ((pre ++ [.handoff hc fc] ++ mid) ++ [.handoff h f])).reverse)[1]?.getD []]
  rw [captures_append, split, captures_append]
  simp

theorem selected_source (L C : CommittedLog) (mem : C ∈ policy.installed L)
    (nonempty : C ≠ []) : C ∈ captures L := by
  have index_mem : ∀ n : Nat, C = (captures L).reverse[n]?.getD [] → C ∈ captures L := by
    intro n eq
    cases he : (captures L).reverse[n]? with
    | none => exact False.elim (nonempty (by simpa [he] using eq))
    | some value =>
      have hv : C = value := by simpa [he] using eq
      rw [hv]
      exact List.mem_reverse.mp (List.mem_of_getElem? he)
  change C ∈ [(captures L).reverse[2]?.getD [], (captures L).reverse[1]?.getD []] at mem
  rcases List.mem_cons.mp mem with he | mem
  · exact index_mem 2 he
  · exact index_mem 1 (List.mem_singleton.mp mem)

theorem not_installed_before_next (pre mid : CommittedLog) (hc fc : Nat)
    (zero : markers mid = 0) :
    pre ++ [.handoff hc fc] ∉ policy.installed (pre ++ [.handoff hc fc] ++ mid) := by
  let C := pre ++ [.handoff hc fc]
  have hm : captures mid = [] := by simpa using (captures_length mid).trans zero
  have he : captures (C ++ mid) = captures pre ++ [C] := by
    rw [captures_split C mid, hm]
    simpa [C] using captures_append pre (.handoff hc fc)
  have impossible : ∀ n : Nat, C ≠ (captures pre).reverse[n]?.getD [] := by
    intro n eq
    cases hv : (captures pre).reverse[n]? with
    | none => have hz : C = [] := by simpa [hv] using eq
              have := congrArg List.length hz
              simp [C] at this
    | some value =>
      have hc : C = value := by simpa [hv] using eq
      have hp := (captures_source pre value
        (List.mem_reverse.mp (List.mem_of_getElem? hv))).1.length_le
      have hl := congrArg List.length hc
      simp [C] at hl
      omega
  intro mem
  change C ∈ [(captures (C ++ mid)).reverse[2]?.getD [],
    (captures (C ++ mid)).reverse[1]?.getD []] at mem
  simp only [he, List.reverse_append, List.reverse_singleton, List.singleton_append,
    List.getElem?_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at mem
  exact mem.elim (impossible 1) (impossible 0)

theorem retire_capture (pre suffix : CommittedLog) (hc fc : Nat)
    (many : 3 ≤ markers suffix) :
    pre ++ [.handoff hc fc] ∉ policy.installed (pre ++ [.handoff hc fc] ++ suffix) := by
  let C := pre ++ [.handoff hc fc]
  have length : 3 ≤ (captures suffix).reverse.length := by simpa [captures_length] using many
  have lenmap : 3 ≤ ((captures suffix).reverse.map (C ++ ·)).length := by simpa using length
  intro mem
  change C ∈ [((captures (C ++ suffix)).reverse)[2]?.getD [],
    ((captures (C ++ suffix)).reverse)[1]?.getD []] at mem
  rw [captures_split C suffix, List.reverse_append, ← List.map_reverse] at mem
  have mem' : C = ((captures suffix).reverse.map (C ++ ·))[2]?.getD [] ∨
      C = ((captures suffix).reverse.map (C ++ ·))[1]?.getD [] := by
    simpa only [List.mem_cons, List.not_mem_nil, or_false,
      List.getElem?_append_left (by omega : 2 < ((captures suffix).reverse.map (C ++ ·)).length),
      List.getElem?_append_left (by omega : 1 < ((captures suffix).reverse.map (C ++ ·)).length)]
      using mem
  have impossible : ∀ n, n < (captures suffix).reverse.length →
      C ≠ ((captures suffix).reverse.map (C ++ ·))[n]?.getD [] := by
    intro n hn eq
    have hn' : n < ((captures suffix).reverse.map (C ++ ·)).length := by simpa using hn
    rw [List.getElem?_eq_getElem hn', Option.getD_some, List.getElem_map] at eq
    have hs := captures_source suffix ((captures suffix).reverse[n])
      (List.mem_reverse.mp (List.getElem_mem hn))
    obtain ⟨before, h, f, he⟩ := hs.2
    have hl := congrArg List.length eq
    simp only [List.length_append] at hl
    rw [he] at hl
    simp at hl
  rcases mem' with he | he
  · exact impossible 2 (by omega) he
  · exact impossible 1 (by omega) he

theorem first_marker (L : CommittedLog) (positive : 0 < markers L) :
    ∃ mid h f suffix, L = mid ++ .handoff h f :: suffix ∧ markers mid = 0 := by
  induction L with
  | nil => simp [markers] at positive
  | cons e L ih =>
    cases e with
    | handoff h f => exact ⟨[], h, f, L, rfl, rfl⟩
    | request x t =>
      have hp : 0 < markers L := by simpa [markers] using positive
      obtain ⟨mid, h, f, suffix, he, hz⟩ := ih hp
      exact ⟨.request x t :: mid, h, f, suffix, by simp [he], by simpa [markers] using hz⟩

theorem selected_after_install (L C : CommittedLog) (mem : C ∈ policy.installed L)
    (nonempty : C ≠ []) :
    ∃ mid h f suffix, L = C ++ mid ++ [.handoff h f] ++ suffix ∧
      installation C (C ++ mid) h f := by
  obtain ⟨hp, before, hc, fc, he⟩ := captures_source L C (selected_source L C mem nonempty)
  obtain ⟨tail, ht⟩ := hp
  have positive : 0 < markers tail := by
    by_contra hn
    have hz : markers tail = 0 := by omega
    apply not_installed_before_next before tail hc fc hz
    simpa [← he, ht] using mem
  obtain ⟨mid, h, f, suffix, hs, hz⟩ := first_marker tail positive
  refine ⟨mid, h, f, suffix, ?_, ?_⟩
  · simp [← ht, hs]
  · simpa [he] using install_next before mid hc fc h f hz

theorem reflects_pop (pre : CommittedLog) (x h f : Nat) (auth : policy.authorized x)
    (hx : x ∈ popped (policy.replay pre).1 h) :
    reflects x (policy.snapshot (pre ++ [.handoff h f])).2 := by
  have hd := popped_done (policy.replay pre).1 h x hx
  have he : (policy.replay (pre ++ [.handoff h f])).1 = pop (policy.replay pre).1 h := by
    simp only [Policy.replay, List.foldl_append, List.foldl_cons, List.foldl_nil,
      Policy.step]; rfl
  rcases auth with rfl | rfl
  · refine ⟨1, rfl, by decide, ?_⟩
    change (if (1 : Fin 3) = 0 ∨ 1 ∈ (policy.replay (pre ++ [.handoff h f])).1.done
      then 1 else 0) = 1
    rw [he]
    simp [hd]
  · refine ⟨2, rfl, by decide, ?_⟩
    change (if (2 : Fin 3) = 0 ∨ 2 ∈ (policy.replay (pre ++ [.handoff h f])).1.done
      then 1 else 0) = 1
    rw [he]
    simp [hd]

def serves : policy.Serves where
  due _ _ t := t
  backlog pre _ := (policy.replay pre).1.queue.length
  churn := 1
  churn_pos := by decide
  baseDelay := 0
  reflects := reflects
  conflictsFixed := rfl
  backlog_bound := by intro pre _; simpa [State.queue] using queue_length pre
  finalizedGate _ _ := 0
  assigned pre x h _ := x ∈ popped (policy.replay pre).1 h
  installation := installation
  superseded _ _ _ := False
  superseded_sound := by simp
  fair := by intros; omega
  gate_le_due := by intros; exact Nat.zero_le _
  entrantEffect := by
    intro pre x t pending hc fc mid h f _ fresh _ _ assigned _ _ _ _ _
    exact reflects_pop _ x hc fc fresh.1 assigned
  effect := by intros; contradiction
  persists := by
    intro L x suffix hx _
    rcases hx with ⟨v, hv, hn, hw⟩
    refine ⟨v, hv, hn, ?_⟩
    have hd : v.val ∈ (policy.replay L).1.done := by
      simpa [Policy.snapshot, policy, hn] using hw
    have hm := done_mono (policy.replay L) suffix hd
    simpa [Policy.snapshot, Policy.replay, List.foldl_append, policy, hn] using hm
  nonconstant := by
    refine ⟨[], 1, 0, [], 0, 0, ?_, by decide, ?_⟩
    · simp [Fresh, Policy.replay, policy]
    · intro he
      have hv := congrFun he 1
      simp [Policy.snapshot, Policy.replay, Policy.step, Policy.replayKey,
        policy, pop, eligible] at hv

theorem admissible : policy.Admissible := by
  refine ⟨?_, ?_⟩
  · intro L _
    have h0 : (policy.snapshot L).2 0 = 1 := by simp [Policy.snapshot, policy]
    have hle := Finset.single_le_sum (s := (Finset.univ : Finset (Fin 3)))
      (f := (policy.snapshot L).2) (fun v _ => Nat.zero_le _) (Finset.mem_univ 0)
    change 0 < ∑ v ∈ (Finset.univ : Finset (Fin 3)), (policy.snapshot L).2 v
    omega
  · intros; rfl

theorem two_request_changes :
    (policy.snapshot []).2 1 = 0 ∧ (policy.snapshot []).2 2 = 0 ∧
    let L : CommittedLog := [.request 2 4, .request 1 4, .handoff 4 0, .handoff 5 0]
    (policy.snapshot L).2 1 = 1 ∧ (policy.snapshot L).2 2 = 1 ∧
    serves.reflects 1 (policy.snapshot L).2 ∧ serves.reflects 2 (policy.snapshot L).2 := by
  constructor
  · simp [Policy.snapshot, Policy.replay, policy]
  constructor
  · simp [Policy.snapshot, Policy.replay, policy]
  dsimp only
  have hw : (policy.snapshot
      [.request 2 4, .request 1 4, .handoff 4 0, .handoff 5 0]).2 = unit := by
    funext v
    have hv : v = 0 ∨ v = 1 ∨ v = 2 := by
      rcases v with ⟨v, hv⟩
      have : v = 0 ∨ v = 1 ∨ v = 2 := by omega
      rcases this with rfl | rfl | rfl <;> simp
    rcases hv with rfl | rfl | rfl <;>
      simp [Policy.snapshot, Policy.replay, Policy.step, Policy.replayKey,
        policy, pop, eligible, unit]
  rw [hw]
  exact ⟨rfl, rfl, ⟨1, rfl, by decide, rfl⟩, ⟨2, rfl, by decide, rfl⟩⟩

/-- Non-unit public churn conversion: one unit of service fits inside one
advertised allowance even when epoch and handoff clocks differ. -/
theorem backlog_allowance (backlog E H u : Nat) (h : H ≤ u * E) :
    ((backlog + 1) / 1) * H ≤ ((backlog + 1) * u) * E := by
  simpa only [Nat.div_one, Nat.mul_assoc] using Nat.mul_le_mul_left (backlog + 1) h

theorem captures_and_turnover :
    let C : CommittedLog := [.request 2 4, .handoff 4 0]
    C ∉ policy.installed C ∧
    C ∈ policy.installed (C ++ [.handoff 5 0]) ∧
    C ∈ policy.installed (C ++ [.handoff 5 0, .handoff 6 0]) ∧
    C ∉ policy.installed (C ++ [.handoff 5 0, .handoff 6 0, .handoff 7 0]) := by
  simp [Policy.installed, InstalledPair.logs, policy, captures, List.range_succ]

def service : Service ℕ+ :=
  ⟨2, by decide, fun _ => 3, by intro; decide, 3, by decide, by decide,
    fun _ => 2, by intro; decide⟩

def binding {Idx : Type} (D : Service Idx)
    (hD : ∀ idx, D.handoffInterval idx ≤ D.epochsPerChurnUnit idx * D.epochDuration) :
    ServiceBinding policy serves D where
  installedPairExact := installed_pair_exact
  operationEffect := reflects
  operationConflict := policy.conflicts
  queue := State.queue
  eligible s h _ x := itemEligible s h x
  popped s h _ := FIFO.popped s h
  installedCapture := installation
  installationExact := by intros; rfl
  installationSource := by intros; assumption
  selectedAfterInstall := selected_after_install
  installNext := by
    intro pre hc fc mid h f C hz _ _
    exact install_next pre mid hc fc h f hz
  retire := by
    intro pre hc fc suffix C many
    exact retire_capture pre suffix hc fc many
  noGenesisAfterThree := by
    intro L many mem
    have len : 3 ≤ (captures L).reverse.length := by simpa [captures_length] using many
    have impossible : ∀ n : Nat, n < (captures L).reverse.length →
        (captures L).reverse[n]?.getD [] ≠ [] := by
      intro n hn eq
      rw [List.getElem?_eq_getElem hn, Option.getD_some] at eq
      obtain ⟨_, pre, h, f, he⟩ := captures_source L ((captures L).reverse[n])
        (List.mem_reverse.mp (List.getElem_mem hn))
      have hl := congrArg List.length (he.symm.trans eq)
      simp at hl
    change [] ∈ [(captures L).reverse[2]?.getD [], (captures L).reverse[1]?.getD []] at mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    exact mem.elim (fun h => impossible 2 (by omega) h.symm)
      (fun h => impossible 1 (by omega) h.symm)
  rotationCaptured := by intros; rfl
  activationCaptured := by intros; rfl
  rotationQueue := by intros; rfl
  activationQueue := by intros; rfl
  gateWait _ _ _ := 0
  gateWaitCovers := by
    intro pre x t _ ordered
    refine ⟨by simp [serves], ?_⟩
    intro before y ty after he _ _
    have ht := ordered_through pre x t ordered (.request y ty) (by simp [he])
    exact ⟨ht, Nat.zero_le _⟩
  gateAndDrainBound := by
    intro idx pre x t _ _
    simpa [serves] using backlog_allowance (serves.backlog pre x) D.epochDuration
      (D.handoffInterval idx) (D.epochsPerChurnUnit idx) (hD idx)
  assignment := by intros; rfl
  queueInit := rfl
  queueAfterRequest := by intros; simp [policy, State.queue]
  reflection := by intros; rfl
  conflict := by intros; rfl
  rank := by intros; rfl
  queuedFresh := by
    intro pre
    refine ⟨(queue_seen pre).1, ?_⟩
    intro x hx
    obtain ⟨p, hp, he⟩ := List.mem_map.mp hx
    obtain ⟨ha, before, after, hl, hf⟩ := queue_occurrence pre p.1 p.2 hp
    rw [he] at ha hf hl
    exact ⟨ha, before, p.2, after, hl, hf⟩
  actualCapacity := by intros; exact pop_capacity _ _
  assignedGate := by
    intro pre x t mid h f fresh assigned
    exact ⟨assigned_gate pre mid x t h fresh assigned, Nat.zero_le _⟩
  workConserving := by intros; exact work_conserving _ _
  gateReady := by
    intro pre x t mid h f fresh due _ mem
    exact gate_ready pre mid x t h fresh due mem
  queueAfterPop := by intros; exact pop_queue _ _
  newlyReflectedOnlyPopped := by intros; contradiction
  batchUnopposed _ _ _ _ := True
  batchUnopposedExact := by intros; simp [serves, policy]
  popEffect := by intros; contradiction
  departureWeight := by intros; contradiction
  popOrder := by intros; exact pop_order _ _

def swappedServes : swappedPolicy.Serves := { serves with }

/-- Every old service law survives the swap: only the new exact-role field
must be supplied. Together with swapped_pair_rejected this isolates the gap. -/
def swapped_binding_other_laws {Idx : Type} (D : Service Idx)
    (hD : ∀ idx, D.handoffInterval idx ≤ D.epochsPerChurnUnit idx * D.epochDuration)
    (exactPair : ∀ L, swappedPolicy.installedPair L = markerPair L) :
    ServiceBinding swappedPolicy swappedServes D :=
  { binding D hD with
    installedPairExact := exactPair
    installationSource := by
      intro capture pre h f hi
      obtain ⟨hp, hs, hm⟩ := (binding D hD).installationSource capture pre h f hi
      exact ⟨hp, hs, (swapped_installed_membership _ _).mpr hm⟩
    selectedAfterInstall := by
      intro L capture hm hn
      exact (binding D hD).selectedAfterInstall L capture
        ((swapped_installed_membership _ _).mp hm) hn
    retire := by
      intro pre hc fc suffix C hn hm
      exact (binding D hD).retire pre hc fc suffix hn
        ((swapped_installed_membership _ _).mp hm)
    noGenesisAfterThree := by
      intro L hn hm
      exact (binding D hD).noGenesisAfterThree L hn
        ((swapped_installed_membership _ _).mp hm) }

theorem two_request_inhabited {Idx : Type} (D : Service Idx)
    (hD : ∀ idx, D.handoffInterval idx ≤ D.epochsPerChurnUnit idx * D.epochDuration) :
    Nonempty (ServiceBinding policy serves D) ∧
      Fresh policy [] 1 ∧ Fresh policy [.request 1 0] 2 :=
  ⟨⟨binding D hD⟩, by simp [Fresh, Policy.replay, policy],
    by simp [Fresh, Policy.replay, Policy.step, Policy.replayKey, policy]⟩

end FIFO

end
end Consensus.Valset
end
