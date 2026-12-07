module
public import ConsensusLean.Instances.Goldilocks.Dynasty.Statements
public import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.ContractDefs
public import ConsensusLeanTest.Valset.FIFO
public import ConsensusLeanTest.Goldilocks.Refinement.Obligations
import ConsensusLean.Lemmas.Tactic.Linarith

@[expose] public section

/-! # The dynamic headline's same-run change clause fails for a supported policy

`Serves.nonconstant` asks a supported policy to change its weights on *some* committed log.
The flat policy below changes them only at a handoff whose finalized epoch exceeds its epoch
and pops a nonempty batch. Every handoff marker the Goldilocks dynasty registry commits has
its finalized epoch at most its epoch (the finalized block's slot is a processed slot), so
every governing log is clean, the flat snapshot is constant on it, and `Valset.Changes` never
holds. With five validators the stock contract has room, so `DynamicGoldilocksCorrectAt`
fails at the flat class, and `DynamicGoldilocksCorrect` is false.

* `flat_snapshot_clean`: on a log whose markers all have `f ≤ h`, the flat weights are the seed.
* `committedLog_clean`: every committed registry log has `f ≤ h` markers (monotone clock).
* `governing_clean`: every governing source log of the concrete interface is clean.
* `flat_not_changes`: no run satisfies `Valset.Changes` at the flat policy.
* `not_dynamicGoldilocksCorrect`, `not_dynamicGoldilocksCorrectWithExcuses`: both dynamic
  headlines are false. -/

namespace Consensus.Valset.Flat
noncomputable section
local instance flatDecidable : DecidablePred (fun p : Prop => p) := Classical.propDecidable

open FIFO

/-- The FIFO queue, with a sticky flag set by a handoff of finalized epoch above its epoch
that pops a nonempty batch. -/
abbrev State := FIFO.State × Bool

def handoffState (s : State) (h f : Nat) : State :=
  (pop s.1 h, s.2 || (decide (h < f) && decide (popped s.1 h).Nonempty))

/-- Every request is an authorized deposit; weights are `2` once the flag is set, else the seed
`w`. -/
def policyWith {n : Nat} (w : Fin n → Nat) : Policy (Fin n) where
  State := State
  init := (⟨[], []⟩, false)
  request s x t := (⟨s.1.pending ++ [(x, t)], s.1.done⟩, s.2)
  handoff := handoffState
  departure _ := False
  captured s v := if s.2 then 2 else w v
  authorized _ := True
  owner _ := none
  nonce := id
  deposit _ := True
  inert _ := False
  depositBacked _ := True
  installedPair L :=
    ⟨(captures L).reverse[2]?.getD [], (captures L).reverse[1]?.getD []⟩

/-- The flat policy with the all-one seed. -/
abbrev policy (n : Nat) : Policy (Fin n) := policyWith (fun _ => 1)

variable {n : Nat} {w : Fin n → Nat}

theorem installed_pair_exact (L : CommittedLog) :
    (policyWith w).installedPair L = markerPair L := by
  have capture (k : Nat) : (captures L).reverse[k]?.getD [] =
      markerCapture L (markers L - k) := by
    by_cases hk : k < (captures L).length
    · rw [List.getElem?_reverse hk]
      simp only [markerCapture, ← captures_length]
      rw [ite_eq_right (by omega)]
      simp only [List.getD_eq_getElem?_getD]
      congr 2
      omega
    · have hzero : markers L - k = 0 := by rw [← captures_length]; omega
      rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_gt hk)]
      simp [hzero, markerCapture]
  change InstalledPair.mk _ _ = InstalledPair.mk _ _
  rw [capture 2, capture 1]

theorem replay_snoc (L : CommittedLog) (e : Entry) :
    (policyWith w).replay (L ++ [e]) = (policyWith w).step ((policyWith w).replay L) e := by
  simp [Policy.replay]

theorem queue_seen (L : CommittedLog) :
    ((policyWith w).replay L).1.1.queue.Nodup ∧
    ∀ x ∈ ((policyWith w).replay L).1.1.queue,
      (policyWith w).replayKey x ∈ ((policyWith w).replay L).2 := by
  induction L using List.reverseRecOn with
  | nil => simp [Policy.replay, policyWith, State.queue]
  | append_singleton L e ih =>
    rw [replay_snoc]
    cases e with
    | request x t =>
      simp only [Policy.step]
      split
      next hx =>
        have hn : x ∉ ((policyWith w).replay L).1.1.queue := fun h => hx.2 (ih.2 x h)
        constructor
        · simpa [policyWith, State.queue] using ih.1.concat hn
        · intro y hy
          have hy' : y ∈ ((policyWith w).replay L).1.1.queue ++ [x] := by
            simpa [policyWith, State.queue] using hy
          rcases List.mem_append.mp hy' with hy' | hy'
          · exact List.mem_append_left _ (ih.2 y hy')
          · have he : y = x := List.mem_singleton.mp hy'
            subst y
            exact List.mem_append_right _ (by simp)
      next _ => exact ih
    | handoff h f =>
      change (pop ((policyWith w).replay L).1.1 h).queue.Nodup ∧
        ∀ x ∈ (pop ((policyWith w).replay L).1.1 h).queue,
          (policyWith w).replayKey x ∈ ((policyWith w).replay L).2
      have hq : (pop ((policyWith w).replay L).1.1 h).queue =
          ((policyWith w).replay L).1.1.queue.drop
          ((((policyWith w).replay L).1.1.queue).takeWhile
            (itemEligible ((policyWith w).replay L).1.1 h)).length := by
        simp [pop, State.queue]
      rw [hq]
      exact ⟨ih.1.drop, fun x hx => ih.2 x (List.mem_of_mem_drop hx)⟩

theorem keys_mono (s : (policyWith w).State × List (Option (Fin n) × Nat)) (L : CommittedLog) :
    s.2 ⊆ (L.foldl (policyWith w).step s).2 := by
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
    (hx : Fresh (policyWith w) pre x) :
    (policyWith w).replayKey x ∈ ((policyWith w).replay (pre ++ [.request x t] ++ suffix)).2 := by
  have hm := keys_mono ((policyWith w).step ((policyWith w).replay pre) (.request x t)) suffix
  simp only [Policy.replay, List.foldl_append, List.foldl_cons, List.foldl_nil] at hm ⊢
  apply hm
  change (policyWith w).replayKey x ∈
    ((policyWith w).step ((policyWith w).replay pre) (.request x t)).2
  simp [Policy.step, hx.1, hx.2]

theorem fresh_occurrence_unique (L pre before after suffix : CommittedLog) (x t ty : Nat)
    (hx : Fresh (policyWith w) pre x) (hy : Fresh (policyWith w) before x)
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
      exact False.elim (hy.2 (by simpa [← ht, List.append_assoc] using hk))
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
    ∀ x t, (x, t) ∈ ((policyWith w).replay L).1.1.pending →
      ∃ before after, L = before ++ .request x t :: after ∧ Fresh (policyWith w) before x := by
  induction L using List.reverseRecOn with
  | nil => simp [Policy.replay, policyWith]
  | append_singleton L e ih =>
    intro x t hx
    rw [replay_snoc] at hx
    cases e with
    | request y ty =>
      simp only [Policy.step] at hx
      split at hx
      next hy =>
        have hm : (x, t) ∈ ((policyWith w).replay L).1.1.pending ++ [(y, ty)] := hx
        rcases List.mem_append.mp hm with hm | hm
        · obtain ⟨before, after, he, hf⟩ := ih x t hm
          exact ⟨before, after ++ [.request y ty], by simp [he], hf⟩
        · have he := List.mem_singleton.mp hm
          cases he
          exact ⟨L, [], rfl, hy⟩
      next _ =>
        obtain ⟨before, after, he, hf⟩ := ih x t hx
        exact ⟨before, after ++ [.request y ty], by simp [he], hf⟩
    | handoff h f =>
      change (x, t) ∈ (pop ((policyWith w).replay L).1.1 h).pending at hx
      obtain ⟨before, after, he, hf⟩ := ih x t (List.mem_of_mem_drop hx)
      exact ⟨before, after ++ [.handoff h f], by simp [he], hf⟩

theorem pending_stamp (pre mid : CommittedLog) (x t ty : Nat)
    (fresh : Fresh (policyWith w) pre x)
    (mem : (x, ty) ∈ ((policyWith w).replay (pre ++ [.request x t] ++ mid)).1.1.pending) :
    ty = t := by
  obtain ⟨before, after, he, hf⟩ := queue_occurrence _ x ty mem
  exact fresh_occurrence_unique _ before pre mid after x ty t hf fresh he (by simp)

theorem assigned_gate (pre mid : CommittedLog) (x t h : Nat)
    (fresh : Fresh (policyWith w) pre x)
    (assigned : x ∈ popped ((policyWith w).replay (pre ++ [.request x t] ++ mid)).1.1 h) :
    t ≤ h := by
  have ready := List.mem_takeWhile_imp (List.mem_toFinset.mp assigned)
  obtain ⟨p, hp, he⟩ := List.any_eq_true.mp ready
  have he' : p.1 = x ∧ p.2 ≤ h := by simpa using he
  have hm : (x, p.2) ∈ ((policyWith w).replay (pre ++ [.request x t] ++ mid)).1.1.pending := by
    have eq : (x, p.2) = p := Prod.ext he'.1.symm rfl
    rw [eq]
    exact hp
  have ht := pending_stamp pre mid x t p.2 fresh hm
  omega

theorem gate_ready (pre mid : CommittedLog) (x t h : Nat)
    (fresh : Fresh (policyWith w) pre x) (due : t ≤ h)
    (mem : x ∈ ((policyWith w).replay (pre ++ [.request x t] ++ mid)).1.1.queue) :
    itemEligible ((policyWith w).replay (pre ++ [.request x t] ++ mid)).1.1 h x = true := by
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

theorem work_conserving (pre : CommittedLog) (h : Nat) :
    (popped ((policyWith w).replay pre).1.1 h).card =
      ((((policyWith w).replay pre).1.1.queue).takeWhile
        (itemEligible ((policyWith w).replay pre).1.1 h)).length := by
  exact List.toFinset_card_of_nodup ((List.takeWhile_sublist _).nodup (queue_seen pre).1)

def installation (w : Fin n → Nat) (C pre : CommittedLog) (h f : Nat) : Prop :=
  C <+: pre ∧ (∃ before hc fc, C = before ++ [.handoff hc fc]) ∧
    C ∈ (policyWith w).installed (pre ++ [.handoff h f])

theorem install_next (pre mid : CommittedLog) (hc fc h f : Nat)
    (zero : markers mid = 0) :
    installation w (pre ++ [.handoff hc fc]) (pre ++ [.handoff hc fc] ++ mid) h f := by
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

theorem selected_source (L C : CommittedLog) (mem : C ∈ (policyWith w).installed L)
    (nonempty : C ≠ []) : C ∈ captures L := by
  have index_mem : ∀ k : Nat, C = (captures L).reverse[k]?.getD [] → C ∈ captures L := by
    intro k eq
    cases he : (captures L).reverse[k]? with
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
    pre ++ [.handoff hc fc] ∉ (policyWith w).installed (pre ++ [.handoff hc fc] ++ mid) := by
  let C := pre ++ [.handoff hc fc]
  have hm : captures mid = [] := by simpa using (captures_length mid).trans zero
  have he : captures (C ++ mid) = captures pre ++ [C] := by
    rw [captures_split C mid, hm]
    simpa [C] using captures_append pre (.handoff hc fc)
  have impossible : ∀ k : Nat, C ≠ (captures pre).reverse[k]?.getD [] := by
    intro k eq
    cases hv : (captures pre).reverse[k]? with
    | none =>
      have hz : C = [] := by simpa [hv] using eq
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
    pre ++ [.handoff hc fc] ∉ (policyWith w).installed (pre ++ [.handoff hc fc] ++ suffix) := by
  let C := pre ++ [.handoff hc fc]
  have length : 3 ≤ (captures suffix).reverse.length := by simpa [captures_length] using many
  intro mem
  change C ∈ [((captures (C ++ suffix)).reverse)[2]?.getD [],
    ((captures (C ++ suffix)).reverse)[1]?.getD []] at mem
  rw [captures_split C suffix, List.reverse_append, ← List.map_reverse] at mem
  have mem' : C = ((captures suffix).reverse.map (C ++ ·))[2]?.getD [] ∨
      C = ((captures suffix).reverse.map (C ++ ·))[1]?.getD [] := by
    simpa only [List.mem_cons, List.not_mem_nil, or_false,
      List.getElem?_append_left (by simpa using (by omega : 2 < (captures suffix).reverse.length) :
        2 < ((captures suffix).reverse.map (C ++ ·)).length),
      List.getElem?_append_left (by simpa using (by omega : 1 < (captures suffix).reverse.length) :
        1 < ((captures suffix).reverse.map (C ++ ·)).length)]
      using mem
  have impossible : ∀ k, k < (captures suffix).reverse.length →
      C ≠ ((captures suffix).reverse.map (C ++ ·))[k]?.getD [] := by
    intro k hk eq
    have hk' : k < ((captures suffix).reverse.map (C ++ ·)).length := by simpa using hk
    rw [List.getElem?_eq_getElem hk', Option.getD_some, List.getElem_map] at eq
    have hs := captures_source suffix ((captures suffix).reverse[k])
      (List.mem_reverse.mp (List.getElem_mem hk))
    obtain ⟨before, h, f, he⟩ := hs.2
    have hl := congrArg List.length eq
    simp only [List.length_append] at hl
    rw [he] at hl
    simp at hl
  rcases mem' with he | he
  · exact impossible 2 (by omega) he
  · exact impossible 1 (by omega) he

theorem selected_after_install (L C : CommittedLog) (mem : C ∈ (policyWith w).installed L)
    (nonempty : C ≠ []) :
    ∃ mid h f suffix, L = C ++ mid ++ [.handoff h f] ++ suffix ∧
      installation w C (C ++ mid) h f := by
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

/-- A request followed by a handoff of finalized epoch `1` above its epoch `0` sets the flag. -/
theorem flag_nonconstant (hn : 0 < n) (hw0 : w ⟨0, hn⟩ ≠ 2) :
    ((policyWith w).snapshot ([] ++ [.request 0 0] ++ [] ++ [.handoff 0 1])).2 ≠
      ((policyWith w).snapshot ([] ++ [] ++ [.handoff 0 1])).2 := by
  intro he
  have hv := congrFun he ⟨0, hn⟩
  have h2 : 2 = w ⟨0, hn⟩ := by
    simpa [Policy.snapshot, Policy.replay, Policy.step, Policy.replayKey, policyWith,
      handoffState, pop, popped, State.queue, itemEligible] using hv
  exact hw0 h2.symm

def serves (w : Fin n → Nat) (hn : 0 < n) (hw0 : w ⟨0, hn⟩ ≠ 2) : (policyWith w).Serves where
  due _ _ t := t
  baseDelay := 0
  reflects _ _ := True
  conflictsFixed := rfl
  finalizedGate _ _ := 0
  assigned pre x h _ := x ∈ popped ((policyWith w).replay pre).1.1 h
  installation := installation w
  superseded _ _ _ := False
  superseded_sound := by simp
  superseded_extend := fun _ _ _ _ h => h
  superseded_shift := fun _ _ _ _ h => h
  fair := by intros; omega
  gate_le_due := by intros; exact Nat.zero_le _
  entrantEffect := by intros; trivial
  effect := by intros; contradiction
  persists := by intros; trivial
  nonconstant := ⟨[], 0, 0, [], 0, 1, ⟨trivial, by simp [Policy.replay]⟩, le_rfl,
    flag_nonconstant hn hw0⟩

theorem admissible (hpos : ∃ v, 0 < w v) : (policyWith w).Admissible := by
  refine ⟨?_, ?_⟩
  · intro L _
    obtain ⟨v, hv⟩ := hpos
    have h0 : 1 ≤ ((policyWith w).snapshot L).2 v := by
      simp only [Policy.snapshot, policyWith]
      split <;> omega
    have hle := Finset.single_le_sum (s := (Finset.univ : Finset (Fin n)))
      (f := ((policyWith w).snapshot L).2) (fun v _ => Nat.zero_le _) (Finset.mem_univ v)
    change 0 < ∑ v ∈ (Finset.univ : Finset (Fin n)), ((policyWith w).snapshot L).2 v
    omega
  · intros; rfl

theorem integrity : (policyWith w).Integrity where
  authorization _ _ := ⟨fun h => h.elim, fun _ => Or.inl trivial⟩
  classification _ := Or.inr (Or.inl ⟨trivial, id, id⟩)
  inertUnauthorized _ h := h.elim
  requestKind _ _ := ⟨fun h => h.elim, fun _ h => h⟩
  nonceScope _ _ h := by simp [policyWith] at h
  invalidNoop _ _ _ h := (h trivial).elim

def binding {Idx : Type} (w : Fin n → Nat) (hn : 0 < n) (hw0 : w ⟨0, hn⟩ ≠ 2)
    (D : Service Idx) : ServiceBinding (policyWith w) (serves w hn hw0) D where
  installedPairExact := installed_pair_exact
  operationEffect _ _ := True
  operationConflict := (policyWith w).conflicts
  queue s := s.1.queue
  eligible s h _ x := itemEligible s.1 h x
  popped s h _ := FIFO.popped s.1 h
  installedCapture := installation w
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
    have impossible : ∀ k : Nat, k < (captures L).reverse.length →
        (captures L).reverse[k]?.getD [] ≠ [] := by
      intro k hk eq
      rw [List.getElem?_eq_getElem hk, Option.getD_some] at eq
      obtain ⟨_, pre, h, f, he⟩ := captures_source L ((captures L).reverse[k])
        (List.mem_reverse.mp (List.getElem_mem hk))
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
  assignment := by intros; rfl
  queueInit := rfl
  queueAfterRequest := by intros; simp [policyWith, State.queue]
  reflection := by intros; rfl
  conflict := by intros; rfl
  queuedFresh := by
    intro pre
    refine ⟨(queue_seen pre).1, ?_⟩
    intro x hx
    obtain ⟨p, hp, he⟩ := List.mem_map.mp hx
    obtain ⟨before, after, hl, hf⟩ := queue_occurrence pre p.1 p.2 hp
    rw [he] at hf hl
    exact ⟨trivial, before, p.2, after, hl, hf⟩
  assignedGate := by
    intro pre x t mid h f fresh assigned
    exact ⟨assigned_gate pre mid x t h fresh assigned, Nat.zero_le _⟩
  workConserving := by intros; exact work_conserving _ _
  gateReady := by
    intro pre x t mid h f fresh due _ mem
    exact gate_ready pre mid x t h fresh due mem
  queueAfterPop := by intros; exact pop_queue _ _ (queue_seen _).1
  newlyReflectedOnlyPopped := by intros; contradiction
  batchUnopposed _ _ _ _ := True
  batchUnopposedExact := by intros; simp [serves, policyWith]
  popEffect := by intros; contradiction
  departureWeight := by intros; contradiction
  popOrder := by intros; exact pop_order _ _ (queue_seen _).1

/-! ### Clean logs keep the flat weights -/

/-- Every handoff marker has its finalized epoch at most its epoch. -/
def CleanMarkers (L : CommittedLog) : Prop := ∀ h f, Entry.handoff h f ∈ L → f ≤ h

theorem flag_of_clean (L : CommittedLog) (hL : CleanMarkers L)
    (s : (policyWith w).State × List (Option (Fin n) × Nat)) :
    (L.foldl (policyWith w).step s).1.2 = s.1.2 := by
  induction L generalizing s with
  | nil => rfl
  | cons e L ih =>
    rw [List.foldl_cons, ih (fun h f hm => hL h f (List.mem_cons_of_mem _ hm))]
    cases e with
    | request x t =>
      simp only [Policy.step]
      split <;> rfl
    | handoff h f =>
      have hfh := hL h f List.mem_cons_self
      change (s.1.2 || (decide (h < f) && _)) = s.1.2
      simp [show ¬ h < f by omega]

/-- **The flat weights are constant on clean logs.** -/
theorem flat_snapshot_clean (L : CommittedLog) (hL : CleanMarkers L) :
    ((policyWith w).snapshot L).2 = w := by
  have := flag_of_clean L hL ((policyWith w).init, [])
  simp only [Policy.snapshot, Policy.replay, policyWith] at this ⊢
  simp [this]

end
end Consensus.Valset.Flat

/-! ### Committed registry markers are clean -/

namespace Consensus.Goldilocks.Dynasty.Test.Changes
noncomputable section
open Valset.Flat

variable {base : FG.FGParams} {P : Valset.FGPolicy base.n}

/-- The slot field is untouched by attestation processing. -/
theorem foldl_processAtt_s {m : Nat} (atts : List (FG.Att m)) (σ : FG.ChainState m) :
    (atts.foldl FG.ChainState.processAtt σ).s = σ.s := by
  induction atts generalizing σ with
  | nil => rfl
  | cons a atts ih =>
    rw [List.foldl_cons, ih]
    unfold FG.ChainState.processAtt
    split <;> (try split) <;> (try split) <;> rfl

theorem finalizedCountingState_s {m : Nat} {App : Type} (c : Cfg m App)
    (σ : FG.ChainState m) : (finalizedCountingState c σ).s = σ.s := by
  unfold finalizedCountingState
  cases bestFinal c σ <;> rfl

theorem heightEvents_s {m : Nat} {App : Type} (gp : FG.FGParams) (c : Cfg m App)
    (σ : FG.ChainState m) : (heightEvents gp c σ).s = σ.s := by
  unfold heightEvents
  simp only
  split
  · simp [FG.ChainState.advance, finalizedCountingState_s]
  · split <;> simp [FG.ChainState.advance, finalizedCountingState_s]

/-- The registry invariant: clean markers, and every recorded slot is at most the current one. -/
def RegistryInv (s : ChainState base.n (PolicyApp P)) : Prop :=
  CleanMarkers s.cfg.app.log ∧ ∀ r, s.cfg.app.slots r ≤ s.s

theorem stateTransition_inv (hmono : Monotone P.epochOf)
    {s t : ChainState base.n (PolicyApp P)} {B : FGBlock base.n}
    (ht : stateTransition { base with registry := policyRegistry P } s B = some t)
    (hs : RegistryInv s) : RegistryInv t := by
  unfold stateTransition at ht
  split at ht
  next hadm =>
    obtain rfl := Option.some.inj ht
    have hnext : (heightEvents base s.cfg (countingState s B)).s = B.slot := by
      rw [heightEvents_s]
      unfold countingState
      exact foldl_processAtt_s _ _
    have hslots : ∀ r, Function.update s.cfg.app.slots B.root B.slot r ≤ B.slot := by
      intro r
      by_cases hr : r = B.root
      · subst hr; simp
      · rw [Function.update_of_ne hr]
        exact (hs.2 r).trans hadm.1.le
    have hreq : ∀ h f, Valset.Entry.handoff h f ∉
        (P.decode B.input).map (fun x => Valset.Entry.request x (P.epochOf B.slot)) := by
      intro h f hm
      obtain ⟨_, _, he⟩ := List.mem_map.mp hm
      cases he
    unfold rotate
    split
    · refine ⟨?_, ?_⟩
      · intro h f hm
        simp only [policyRegistry, List.mem_append, List.mem_singleton] at hm
        rcases hm with (hm | hm) | hm
        · exact hs.1 h f hm
        · exact (hreq h f hm).elim
        · cases hm
          exact hmono (hslots _)
      · intro r
        simp only [policyRegistry]
        exact hnext ▸ hslots r
    · refine ⟨?_, ?_⟩
      · intro h f hm
        simp only [policyRegistry, List.mem_append] at hm
        rcases hm with hm | hm
        · exact hs.1 h f hm
        · exact (hreq h f hm).elim
      · intro r
        simp only [policyRegistry]
        exact hnext ▸ hslots r
  next => cases ht

theorem replay_inv (hmono : Monotone P.epochOf) (chain : List (FGBlock base.n))
    {s : ChainState base.n (PolicyApp P)}
    (hs : replay { base with registry := policyRegistry P } chain = some s) : RegistryInv s := by
  have key : ∀ (chain : List (FGBlock base.n))
      (acc : Option (ChainState base.n (PolicyApp P))),
      (∀ s, acc = some s → RegistryInv s) → ∀ s,
      chain.foldl (fun acc b => acc.bind fun s =>
        stateTransition { base with registry := policyRegistry P } s b) acc = some s →
      RegistryInv s := by
    intro chain
    induction chain with
    | nil => intro acc hacc s hs; exact hacc s hs
    | cons b chain ih =>
      intro acc hacc s hs
      refine ih _ ?_ s hs
      intro t ht
      cases acc with
      | none => cases ht
      | some u => exact stateTransition_inv hmono ht (hacc u rfl)
  refine key chain _ ?_ s hs
  intro s hs
  obtain rfl := Option.some.inj hs
  exact ⟨fun _ _ hm => by simp [initial, policyRegistry] at hm, fun _ => Nat.zero_le _⟩

/-- **Committed registry logs have clean markers**, for a monotone epoch clock. -/
theorem committedLog_clean (hmono : Monotone P.epochOf) (chain : List (FGBlock base.n)) :
    CleanMarkers (AsChainShape.committedLog base P chain) := by
  unfold AsChainShape.committedLog
  cases hr : replay { base with registry := policyRegistry P } chain with
  | none => intro _ _ hm; simp at hm
  | some s => exact (replay_inv hmono chain hr).1

/-- **Governing source logs of the concrete interface are clean**, for monotone clocks. -/
theorem governing_clean {V : Type} [Fintype V] [DecidableEq V] (S : Goldilocks.AsChainShape.Setup)
    (Pc : ∀ n, PolicyConfig n) (hmono : ∀ n, Monotone (Pc n).epochOf)
    (r : (Shape.WSys (AsChainShape.goldilocks S (fun n => (Pc n).toFGPolicy)) V).Run)
    (v : V) (i : Nat) (b : Valset.Source V)
    (hb : b ∈ (AsChainShape.interface S Pc).governing r v i) : CleanMarkers b.log := by
  change b ∈ AsChainShape.governing S _ r v i at hb
  unfold AsChainShape.governing at hb
  split at hb
  · obtain ⟨p, -, rfl⟩ := hb
    exact committedLog_clean (P := (Pc _).toFGPolicy) (hmono _) _
  · exact hb.elim

end
end Consensus.Goldilocks.Dynasty.Test.Changes


/-! ### The flat class refutes the dynamic headline -/

namespace Consensus.Goldilocks.Dynasty.Test.Changes
noncomputable section
open Valset.Flat
open Goldilocks.AsChainShape (Setup)

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **No run satisfies the same-run change clause at the flat policy**: its governing logs are
clean, so the flat snapshot cannot differ with and without the processed request. -/
theorem flat_not_changes (S : Setup) (cfg : AsChainShape.AdapterConfig V)
    (C : Valset.Advertisement V)
    (hmono : ∀ n, Monotone (cfg.policies (policy (Fintype.card V)) n).epochOf) {Prog : Type}
    (X : Progress (Shape.WSys ((AsChainShape.dynamicAdapter S cfg C).shape
      (policy (Fintype.card V))) V).toSystem Prog)
    (K : Contract Prog) (Q : (policy (Fintype.card V)).Serves)
    (r : (Shape.WSys ((AsChainShape.dynamicAdapter S cfg C).shape
      (policy (Fintype.card V))) V).Run) :
    ¬ Valset.Changes (Shape.WSys ((AsChainShape.dynamicAdapter S cfg C).shape
        (policy (Fintype.card V))) V) (policy (Fintype.card V)) Q
      ((AsChainShape.dynamicAdapter S cfg C).interface (policy (Fintype.card V))) X K r := by
  rintro ⟨g, idx, gst, v, i, j, a, b, pre, x, t, k, -, -, -, -, -, -, -, -, -, -, hb, -, -, -,
    -, suffix, hlog, hne⟩
  have hc := governing_clean S (cfg.policies (policy (Fintype.card V))) hmono r v j b hb
  rw [hlog] at hc
  apply hne
  rw [hlog, flat_snapshot_clean _ hc, flat_snapshot_clean]
  intro h f hm
  apply hc h f
  simp only [List.mem_append] at hm ⊢
  tauto

/-- A seed family for the flat class: at every nonempty population some slot has positive
weight, and slot `0` does not already carry the flagged weight `2`. -/
structure Seed where
  w : (n : Nat) → Fin n → Nat
  pos : ∀ n, 0 < n → ∃ v, 0 < w n v
  ne_two : ∀ n (hn : 0 < n), w n ⟨0, hn⟩ ≠ 2

/-- The all-one seed of the flat class. -/
def Seed.ones : Seed where
  w _ _ := 1
  pos _ hn := ⟨⟨0, hn⟩, Nat.one_pos⟩
  ne_two _ _ := by decide

/-- The flat class with seed `W`: its flat policy alone, at a nonempty population. -/
def flatAdWith (W : Seed) (V : Type) [Fintype V] [DecidableEq V] (hV : 0 < Fintype.card V) :
    Valset.Advertisement V where
  supports := {policyWith (W.w (Fintype.card V))}
  nonempty := ⟨_, rfl⟩
  admissible P hP := by rw [Set.mem_singleton_iff.mp hP]; exact admissible (W.pos _ hV)
  integrity P hP := by rw [Set.mem_singleton_iff.mp hP]; exact integrity
  serves P hP := by rw [Set.mem_singleton_iff.mp hP]; exact serves _ hV (W.ne_two _ hV)

/-- The flat class: the flat policy alone, at a nonempty population. -/
abbrev flatAd (V : Type) [Fintype V] [DecidableEq V] (hV : 0 < Fintype.card V) :
    Valset.Advertisement V :=
  flatAdWith Seed.ones V hV

/-- Epoch clock `4s/1` for every slot policy; the supported policy is used verbatim, and other
populations use the flat policy with seed `W`. -/
def flatCfgWith (W : Seed) (V : Type) [Fintype V] : AsChainShape.AdapterConfig V where
  policies M m :=
    { policy := if h : m = Fintype.card V then
        cast (congrArg (fun k => Valset.Policy (Fin k)) h.symm) M else policyWith (W.w m)
      decode := Blocks.decodeTxs
      epochOf := fun s => 4 * s / 1
      decode_approved := fun _ => rfl }
  policy_eq M := by simp
  signed _ _ _ _ := False

/-- Epoch clock `4s/1` for every slot policy; the supported policy is used verbatim. -/
abbrev flatCfg (V : Type) [Fintype V] : AsChainShape.AdapterConfig V := flatCfgWith Seed.ones V

/-- The useful handoff interval, unit epochs, and the flat class with seed `W` at every nonempty
population. -/
def flatContractWith (W : Seed) (S : Setup) (A : ContractAssumptions S) : DynamicContract S A where
  service :=
    { epochDuration := 1
      epochDuration_pos := Nat.one_pos
      handoffInterval := handoffBound S A
      handoffInterval_pos := fun _ => by unfold handoffBound; omega
      adoptionHandoffs := 3
      adoptionHandoffs_ge_three := le_rfl
      adoptionHandoffs_le_three := le_rfl }
  advertisement V := if hV : 0 < Fintype.card V then some (flatAdWith W V hV) else none
  serviceBinding V _ _ C hC M hM := by
    by_cases hV : 0 < Fintype.card V
    · simp only [hV, ↓reduceDIte] at hC
      obtain rfl := Option.some.inj hC
      obtain rfl := Set.mem_singleton_iff.mp hM
      exact ⟨binding _ hV (W.ne_two _ hV) _⟩
    · simp only [hV, ↓reduceDIte] at hC
      cases hC

/-- The useful handoff interval, unit epochs, and the flat class at every nonempty population. -/
abbrev flatContract (S : Setup) (A : ContractAssumptions S) : DynamicContract S A :=
  flatContractWith Seed.ones S A

/-- The flat class with any seed meets every explicit dynamic premise. -/
theorem flat_premises_with (W : Seed) (S : Setup) (A : ContractAssumptions S)
    (hV : 0 < Fintype.card V) :
    DynamicPremises S A V (flatCfgWith W V) (flatAdWith W V hV) (flatContractWith W S A) where
  advertisement := by simp [flatContractWith, hV]
  handoff _ := le_rfl
  epoch _ _ _ := rfl
  integrity M hM := by
    obtain rfl := Set.mem_singleton_iff.mp hM
    exact ⟨fun _ _ h => h.elim, fun _ _ h => h.elim, fun _ h => h.elim⟩

/-- The flat class meets every explicit dynamic premise. -/
theorem flat_premises (S : Setup) (A : ContractAssumptions S) (hV : 0 < Fintype.card V) :
    DynamicPremises S A V (flatCfg V) (flatAd V hV) (flatContract S A) :=
  flat_premises_with Seed.ones S A hV

omit [DecidableEq V] in
theorem flat_monotone {W : Seed} (M : Valset.Policy (Valset.Slot V)) (m : Nat) :
    Monotone ((flatCfgWith W V).policies M m).epochOf :=
  fun _ _ h => Nat.div_le_div_right (Nat.mul_le_mul_left 4 h)

/-- At the optimal fractions, five validators give room. -/
theorem room_of_five (S : Setup) (A : ContractAssumptions S) {n : Nat} (hn : 5 ≤ n) :
    (goldilocksContract A (contract_coefficients S A)).params.Room n := by
  obtain ⟨hθ, hβ, hβK⟩ := Obligations.meetsObligations_optimalFaultTolerance S A
  have hq : (5 : ℚ) ≤ n := by exact_mod_cast hn
  refine ⟨?_, ?_, ?_⟩
  · rw [hθ]; linarith
  · rw [hβ]; linarith
  · rw [hβK]; linarith

/-- **The headline fails at the flat class** on five or more validators. -/
theorem not_dynamicGoldilocksCorrectAt (S : Setup) (A : ContractAssumptions S)
    (hV : 5 ≤ Fintype.card V) :
    ¬ DynamicGoldilocksCorrectAt S A V (flatCfg V) (flatAd V (by omega)) (flatContract S A) := by
  intro h
  have hc := (h.2.2 (policy (Fintype.card V)) rfl).changes (room_of_five S A hV)
  obtain ⟨r, -, -, hch⟩ := hc
  exact flat_not_changes S (flatCfg V) _ (flat_monotone _) _ _ _ r hch

/-- The excuse-retaining headline fails at the flat class too: its realizability conjunct
asks for the same change run. -/
theorem not_dynamicGoldilocksCorrectWithExcusesAt (S : Setup) (A : ContractAssumptions S)
    (hV : 5 ≤ Fintype.card V) :
    ¬ DynamicGoldilocksCorrectWithExcusesAt S A V (flatCfg V) (flatAd V (by omega))
      (flatContract S A) := by
  intro h
  obtain ⟨r, -, -, hch⟩ := ((h.2 (policy (Fintype.card V)) rfl).2.2.2 (room_of_five S A hV)).2
  exact flat_not_changes S (flatCfg V) _ (flat_monotone _) _ _ _ r hch

/-- **`DynamicGoldilocksCorrect` is false**: the flat class on five validators at the smallest
setup meets every dynamic premise, and its same-run change clause cannot hold. -/
theorem not_dynamicGoldilocksCorrect : ¬ DynamicGoldilocksCorrect := by
  intro h
  have hV : 5 ≤ Fintype.card (Fin 5) := by simp
  exact not_dynamicGoldilocksCorrectAt (V := Fin 5) Obligations.Test.Contract.setupSmall
    Obligations.Test.Contract.assumptionsSmall hV
    (h _ _ (Fin 5) _ _ _ (flat_premises _ _ (by omega)))

/-- **`DynamicGoldilocksCorrectWithExcuses` is false**, by the same class and setup. -/
theorem not_dynamicGoldilocksCorrectWithExcuses : ¬ DynamicGoldilocksCorrectWithExcuses := by
  intro h
  have hV : 5 ≤ Fintype.card (Fin 5) := by simp
  exact not_dynamicGoldilocksCorrectWithExcusesAt (V := Fin 5)
    Obligations.Test.Contract.setupSmall Obligations.Test.Contract.assumptionsSmall hV
    (h _ _ (Fin 5) _ _ _ (flat_premises _ _ (by omega)))

end
end Consensus.Goldilocks.Dynasty.Test.Changes

end
