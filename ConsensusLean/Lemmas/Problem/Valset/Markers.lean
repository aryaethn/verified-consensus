module
public import ConsensusLean.Lemmas.Problem.Valset.Basic

public section

/-! # Processing from three handoff markers

The generic step of Adoption (`processed_of_markers`): a fresh request followed by three handoff
markers, the first passing the request's delay, is processed in both logs of the installed pair.

* The request stays queued behind requests of earlier stamps until a handoff pops it, and the
  first marker past the delay pops it (`exists_assigned`): every request ahead of it is due by then.
* The capture `C` ending at that pop extends into both installed logs (`capture_extends`); the
  next marker installs `C`.
* For an entrant, whole-suffix non-supersession splits into the pending interval, the empty
  installation interval and the persistence suffix (`superseded_extend`, `superseded_shift`). -/

namespace Consensus.Valset
noncomputable section
variable {V : Type} [DecidableEq V]
variable {P : Policy V} {Q : P.Serves} {Idx : Type} {D : Service Idx}

private theorem replay_snoc (P : Policy V) (L : CommittedLog) (e : Entry) :
    P.replay (L ++ [e]) = P.step (P.replay L) e := by
  unfold Policy.replay
  rw [List.foldl_append]
  rfl

/-! ### Log order and marker lists -/

private theorem first_snoc {A : CommittedLog → Nat → Nat → Prop} {u : CommittedLog} {e : Entry}
    (hu : ∀ b h f a, u = b ++ .handoff h f :: a → ¬ A b h f)
    (he : ∀ h f, e = .handoff h f → ¬ A u h f) :
    ∀ b h f a, u ++ [e] = b ++ .handoff h f :: a → ¬ A b h f := by
  intro b h f a hb
  rcases List.eq_nil_or_concat a with rfl | ⟨a', y, rfl⟩
  · obtain ⟨rfl, he'⟩ := List.append_inj' hb rfl
    exact he h f (List.singleton_inj.mp he')
  · have hb' : u ++ [e] = (b ++ .handoff h f :: a') ++ [y] := by simpa using hb
    obtain ⟨rfl, -⟩ := List.append_inj' hb' rfl
    exact hu b h f a' rfl

theorem markers_append (A B : CommittedLog) : markers (A ++ B) = markers A + markers B := by
  simp [markers, List.filter_append]

private theorem markerPrefixes_snoc (L : CommittedLog) (e : Entry) :
    markerPrefixes (L ++ [e]) = markerPrefixes L ++
      (match e with | .handoff _ _ => [L ++ [e]] | _ => []) := by
  unfold markerPrefixes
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

private theorem markerPrefixes_split (C R : CommittedLog) :
    markerPrefixes (C ++ R) = markerPrefixes C ++ (markerPrefixes R).map (C ++ ·) := by
  induction R using List.reverseRecOn with
  | nil => simp [markerPrefixes]
  | append_singleton R e ih =>
    rw [← List.append_assoc, markerPrefixes_snoc, ih, markerPrefixes_snoc]
    cases e <;> simp [List.map_append, List.append_assoc]

/-- A capture `C` ending in a marker extends into every later capture of a log it starts. -/
private theorem capture_extends (C R : CommittedLog) (hC : ∃ b h f, C = b ++ [.handoff h f])
    (j : Nat) (hj : markers C ≤ j) (hjR : j ≤ markers (C ++ R)) :
    C <+: markerCapture (C ++ R) j := by
  obtain ⟨b, h, f, rfl⟩ := hC
  have hm : markers (b ++ [.handoff h f]) = markers b + 1 := by
    rw [markers_append]; rfl
  have hj0 : j ≠ 0 := by omega
  unfold markerCapture
  rw [ite_eq_right hj0, markerPrefixes_split, markerPrefixes_snoc]
  simp only [List.getD_eq_getElem?_getD]
  have hb := markerPrefixes_length b
  by_cases hjc : j = markers b + 1
  · subst hjc
    rw [List.getElem?_append_left (by simp [hb]), List.getElem?_append_right (by simp [hb])]
    simp [hb]
  · have hR := markerPrefixes_length R
    rw [markers_append, hm] at hjR
    rw [List.getElem?_append_right (by simp [hb]; omega), List.getElem?_map]
    have hlt : j - 1 - (markerPrefixes b ++ [b ++ [Entry.handoff h f]]).length <
        (markerPrefixes R).length := by
      simp only [List.length_append, List.length_singleton, hb, hR]; omega
    obtain ⟨c, hc⟩ : ∃ c, (markerPrefixes R)[j - 1 - (markerPrefixes b ++ [b ++
        [Entry.handoff h f]]).length]? = some c := ⟨_, List.getElem?_eq_getElem hlt⟩
    rw [hc]
    exact ⟨c, rfl⟩

private theorem exists_first_marker (R : CommittedLog) (hR : 0 < markers R) :
    ∃ mid h f suf, R = mid ++ .handoff h f :: suf ∧ markers mid = 0 := by
  induction R with
  | nil => simp [markers] at hR
  | cons e R ih =>
    cases e with
    | handoff h f => exact ⟨[], h, f, R, rfl, rfl⟩
    | request y ty =>
      have hR' : 0 < markers R := by simpa [markers] using hR
      obtain ⟨mid, h, f, suf, rfl, hm⟩ := ih hR'
      exact ⟨.request y ty :: mid, h, f, suf, rfl, by simpa [markers] using hm⟩

/-- Every entry before an entry of an ordered log has at most its epoch. -/
private theorem epochs_before {X Y : CommittedLog} {e : Entry} (ord : LogOrdered (X ++ e :: Y)) :
    EpochsThrough X e.epoch := fun a ha =>
  (List.pairwise_append.mp ord).2.2 a ha e (List.mem_cons_self ..)

private theorem ordered_prefix {X Y : CommittedLog} (ord : LogOrdered (X ++ Y)) : LogOrdered X :=
  (List.pairwise_append.mp ord).1

/-! ### The queue up to the first pop -/

/-- A fresh request step replays to the policy's request state. -/
private theorem replay_fresh (L : CommittedLog) {y : Tx} (ty : Nat) (hy : Fresh P L y) :
    (P.replay (L ++ [.request y ty])).1 = P.request (P.replay L).1 y ty := by
  rw [replay_snoc]
  simp only [Policy.step]
  split_ifs with h
  · rfl
  · exact absurd hy h

/-- The queue after one request step: unchanged, or extended by the request. -/
private theorem queue_request (B : ServiceBinding P Q D) (L : CommittedLog) (y : Tx) (ty : Nat) :
    B.queue (P.replay (L ++ [.request y ty])).1 = B.queue (P.replay L).1 ∨
      B.queue (P.replay (L ++ [.request y ty])).1 = B.queue (P.replay L).1 ++ [y] := by
  rw [replay_snoc]
  by_cases hy : Fresh P L y
  · right
    rw [← replay_snoc, replay_fresh L ty hy]
    exact B.queueAfterRequest L y ty hy
  · left
    have : P.step (P.replay L) (.request y ty) = P.replay L := by
      simp only [Policy.step]
      split_ifs with h
      · exact absurd h hy
      · rfl
    rw [this]

/-- When more of the queue pops than the requests ahead of `x`, `x` pops. -/
private theorem mem_popped_of_lt (B : ServiceBinding P Q D) {L : CommittedLog} {x : Tx}
    {A R : List Tx} {h f : Nat} (hq : B.queue (P.replay L).1 = A ++ x :: R)
    (hlt : A.length < (B.popped (P.replay L).1 h f).card) :
    x ∈ B.popped (P.replay L).1 h f := by
  have hp := (B.popOrder L h f).mem_iff (a := x)
  rw [Finset.mem_toList] at hp
  refine hp.mpr ?_
  rw [hq]
  obtain ⟨k, hk⟩ : ∃ k, (B.popped (P.replay L).1 h f).card = A.length + (k + 1) :=
    ⟨(B.popped (P.replay L).1 h f).card - A.length - 1, by omega⟩
  rw [hk, List.take_append]
  simp

/-- At a marker whose stamps pass the request's delay, the request and every request ahead of it
are eligible, so the request pops. -/
private theorem mem_popped (B : ServiceBinding P Q D) {pre u : CommittedLog} {x : Tx} {t : Nat}
    (fresh : Fresh P pre x) {h f : Nat} (hh : t + Q.baseDelay ≤ h) (hf : t + Q.baseDelay ≤ f)
    (ord : LogOrdered (pre ++ [.request x t] ++ u)) {A R : List Tx}
    (hq : B.queue (P.replay (pre ++ [.request x t] ++ u)).1 = A ++ x :: R)
    (hA : ∀ y ∈ A, y ∈ B.queue (P.replay pre).1) :
    x ∈ B.popped (P.replay (pre ++ [.request x t] ++ u)).1 h f := by
  have ordx : LogOrdered (pre ++ [.request x t]) := ordered_prefix ord
  have helig : ∀ y ∈ A ++ [x],
      B.eligible (P.replay (pre ++ [.request x t] ++ u)).1 h f y = true := by
    intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · obtain ⟨-, before, ty, after, hpre, hfy⟩ := (B.queuedFresh pre).2 y (hA y hy)
      have hord : LogOrdered (before ++ [.request y ty]) := by
        rw [hpre] at ordx
        exact ordered_prefix (by simpa [List.append_assoc] using ordx)
      have hty : ty ≤ t := by
        rw [hpre] at ordx
        exact (epochs_before (X := before ++ .request y ty :: after) (Y := [])
          (by simpa [List.append_assoc] using ordx)) (.request y ty) (by simp)
      have hdue := (Q.fair before y ty hfy hord).2
      have hgate := Q.gate_le_due before y ty hfy
      have he : pre ++ [.request x t] ++ u =
          before ++ [.request y ty] ++ (after ++ [.request x t] ++ u) := by
        rw [hpre]; simp [List.append_assoc]
      rw [he] at hq ⊢
      exact B.gateReady before y ty _ h f hfy (by omega) (by omega) (by rw [hq]; simp [hy])
    · rw [List.mem_singleton.mp hy]
      have hdue := (Q.fair pre x t fresh ordx).2
      have hgate := Q.gate_le_due pre x t fresh
      exact B.gateReady pre x t u h f fresh (by omega) (by omega) (by rw [hq]; simp)
  apply mem_popped_of_lt B hq
  rw [B.workConserving, hq, show A ++ x :: R = (A ++ [x]) ++ R by simp,
    List.takeWhile_append_of_pos helig]
  simp

/-- The first marker of `u ++ m ++ [H]` that pops the request exists, when the request is queued
behind earlier-stamped requests after `u` and the marker `H` passes its delay. -/
private theorem exists_assigned (B : ServiceBinding P Q D) {pre : CommittedLog} {x : Tx} {t : Nat}
    (fresh : Fresh P pre x) {h f : Nat} (hh : t + Q.baseDelay ≤ h) (hf : t + Q.baseDelay ≤ f)
    (m : CommittedLog) :
    ∀ u, LogOrdered (pre ++ [.request x t] ++ u ++ m) →
      (∃ A R, B.queue (P.replay (pre ++ [.request x t] ++ u)).1 = A ++ x :: R ∧
        ∀ y ∈ A, y ∈ B.queue (P.replay pre).1) →
      (∀ b h' f' a, u = b ++ .handoff h' f' :: a →
        ¬ Q.assigned (pre ++ [.request x t] ++ b) x h' f') →
      ∃ mid hH fH rest, u ++ m ++ [.handoff h f] = mid ++ .handoff hH fH :: rest ∧
        Q.assigned (pre ++ [.request x t] ++ mid) x hH fH ∧
        ∀ b h' f' a, mid = b ++ .handoff h' f' :: a →
          ¬ Q.assigned (pre ++ [.request x t] ++ b) x h' f' := by
  induction m with
  | nil =>
    intro u ord ⟨A, R, hq, hA⟩ hfirst
    refine ⟨u, h, f, [], by simp, ?_, hfirst⟩
    exact (B.assignment _ _ _ _).mpr
      (mem_popped B fresh hh hf (by simpa using ord) hq hA)
  | cons e m ih =>
    intro u ord ⟨A, R, hq, hA⟩ hfirst
    have ord' : LogOrdered (pre ++ [.request x t] ++ (u ++ [e]) ++ m) := by
      simpa [List.append_assoc] using ord
    have hre : u ++ e :: m ++ [.handoff h f] = (u ++ [e]) ++ m ++ [.handoff h f] := by simp
    cases e with
    | request y ty =>
      have hstep := queue_request B (pre ++ [.request x t] ++ u) y ty
      rw [hre]
      refine ih (u ++ [.request y ty]) ord' ?_ (first_snoc hfirst (by simp))
      rw [show pre ++ [.request x t] ++ (u ++ [.request y ty]) =
        pre ++ [.request x t] ++ u ++ [.request y ty] by simp]
      rcases hstep with hs | hs
      · exact ⟨A, R, hs.trans hq, hA⟩
      · exact ⟨A, R ++ [y], by rw [hs, hq]; simp, hA⟩
    | handoff h' f' =>
      by_cases hp : x ∈ B.popped (P.replay (pre ++ [.request x t] ++ u)).1 h' f'
      · exact ⟨u, h', f', m ++ [.handoff h f], by simp,
          (B.assignment _ _ _ _).mpr hp, hfirst⟩
      · rw [hre]
        refine ih (u ++ [.handoff h' f']) ord' ?_ (first_snoc hfirst fun h'' f'' he => ?_)
        · have hle : (B.popped (P.replay (pre ++ [.request x t] ++ u)).1 h' f').card ≤
              A.length := by
            by_contra hlt
            exact hp (mem_popped_of_lt B hq (by omega))
          refine ⟨A.drop (B.popped (P.replay (pre ++ [.request x t] ++ u)).1 h' f').card, R,
            ?_, fun y hy => hA y (List.mem_of_mem_drop hy)⟩
          rw [show pre ++ [.request x t] ++ (u ++ [.handoff h' f']) =
            pre ++ [.request x t] ++ u ++ [.handoff h' f'] by simp, replay_snoc]
          change B.queue (P.activate (P.rotate (P.handoff (P.replay
            (pre ++ [.request x t] ++ u)).1 h' f') h' f') h' f') = _
          rw [B.activationQueue, B.rotationQueue, B.queueAfterPop, hq,
            List.drop_append_of_le_length hle]
        · obtain ⟨rfl, rfl⟩ := Entry.handoff.inj he
          exact fun ha => hp ((B.assignment _ _ _ _).mp ha)

/-! ### Processing -/

/-- **Processing from three handoff markers.** A fresh request followed by three handoff markers,
the first stamped past the request's delay, on an ordered log: every log of the installed pair
extends the request and processes it. -/
theorem processed_of_markers (B : ServiceBinding P Q D) {pre : CommittedLog} {x : Tx} {t : Nat}
    {m₁ m₂ m₃ tail : CommittedLog} {h₁ f₁ h₂ f₂ h₃ f₃ : Nat} (fresh : Fresh P pre x)
    (ord : LogOrdered (pre ++ [.request x t] ++ m₁ ++ [.handoff h₁ f₁] ++ m₂ ++
      [.handoff h₂ f₂] ++ m₃ ++ [.handoff h₃ f₃] ++ tail))
    (hh : t + Q.baseDelay ≤ h₁) (hf : t + Q.baseDelay ≤ f₁) :
    ∀ s ∈ (markerPair (pre ++ [.request x t] ++ m₁ ++ [.handoff h₁ f₁] ++ m₂ ++
      [.handoff h₂ f₂] ++ m₃ ++ [.handoff h₃ f₃] ++ tail)).logs,
      pre ++ [.request x t] <+: s ∧
        (Q.superseded (pre ++ [.request x t]) x (s.drop (pre.length + 1)) ∨
          Processed P Q pre x t s (pre ++ [.request x t] ++ m₁ ++ [.handoff h₁ f₁] ++ m₂ ++
            [.handoff h₂ f₂] ++ m₃ ++ [.handoff h₃ f₃] ++ tail)) := by
  have ordm : LogOrdered (pre ++ [.request x t] ++ [] ++ m₁) := by
    refine ordered_prefix (Y := [.handoff h₁ f₁] ++ m₂ ++ [.handoff h₂ f₂] ++ m₃ ++
      [.handoff h₃ f₃] ++ tail) ?_
    simpa [List.append_assoc] using ord
  have hinit : B.queue (P.replay (pre ++ [.request x t] ++ [])).1 =
      B.queue (P.replay pre).1 ++ x :: [] := by
    rw [List.append_nil, replay_fresh pre t fresh]
    exact B.queueAfterRequest pre x t fresh
  obtain ⟨mid, hH, fH, rest, hseg, hass, hfirst⟩ := exists_assigned B fresh hh hf m₁ [] ordm
    ⟨_, [], hinit, fun y hy => hy⟩ (fun b _ _ a hb => by simp at hb)
  set C := pre ++ [.request x t] ++ mid ++ [.handoff hH fH] with hC
  set R := rest ++ m₂ ++ [.handoff h₂ f₂] ++ m₃ ++ [.handoff h₃ f₃] ++ tail with hR
  have hLC : pre ++ [.request x t] ++ m₁ ++ [.handoff h₁ f₁] ++ m₂ ++ [.handoff h₂ f₂] ++ m₃ ++
      [.handoff h₃ f₃] ++ tail = C ++ R := by
    have := congrArg (fun z => pre ++ [.request x t] ++ z ++
      (m₂ ++ [.handoff h₂ f₂] ++ m₃ ++ [.handoff h₃ f₃] ++ tail)) hseg
    simpa [hC, hR, List.append_assoc] using this
  rw [hLC] at ord ⊢
  have hmR : 2 ≤ markers R := by
    simp only [hR, markers_append]
    change 2 ≤ _ + _ + 1 + _ + 1 + _
    omega
  have hmL := markers_append C R
  have hCe : ∃ b h f, C = b ++ [.handoff h f] := ⟨_, hH, fH, rfl⟩
  intro s hs
  simp only [markerPair, InstalledPair.logs, List.mem_cons, List.not_mem_nil, or_false] at hs
  have hCs : C <+: s := by
    rcases hs with rfl | rfl
    · exact capture_extends C R hCe _ (by omega) (by omega)
    · exact capture_extends C R hCe _ (by omega) (by omega)
  obtain ⟨ts, rfl⟩ := hCs
  have hgate := B.assignedGate pre x t mid hH fH fresh hass
  have ordC : LogOrdered (pre ++ [.request x t] ++ mid ++ .handoff hH fH :: R) := by
    simpa [hC, List.append_assoc] using ord
  refine ⟨⟨mid ++ [.handoff hH fH] ++ ts, by simp [hC]⟩, Or.inr ?_⟩
  unfold Processed
  split_ifs with hdep
  · exact ⟨mid, hH, fH, ts, rfl, hgate.1, hgate.2, hass, hfirst⟩
  refine ⟨C, ts, ⟨mid, hH, fH, rfl, hgate.1, hgate.2, hass, hfirst⟩, rfl, ?_, ?_⟩
  · obtain ⟨mid', h', f', suf, hR', hm0⟩ := exists_first_marker R (by omega)
    have hep : EpochsThrough (C ++ mid') h' :=
      epochs_before (e := .handoff h' f') (Y := suf) (by rw [hR'] at ord; simpa using ord)
    refine ⟨mid', h', f', suf, by rw [hR']; simp, (B.installationExact _ _ _ _).mpr ?_⟩
    exact B.installNext (pre ++ [.request x t] ++ mid) hH fH mid' h' f' hm0
      (fun a ha => hep a (List.mem_append_left _ ha))
      (fun a ha => hep a (List.mem_append_right _ ha))
  · intro hns
    have hdrop : (C ++ ts).drop (pre.length + 1) = mid ++ [.handoff hH fH] ++ ts := by
      rw [show C ++ ts = (pre ++ [.request x t]) ++ (mid ++ [.handoff hH fH] ++ ts) by
        simp [hC]]
      exact List.drop_left' (by simp)
    rw [hdrop] at hns
    have h1 : ¬ Q.superseded (pre ++ [.request x t]) x mid := fun h =>
      hns (by rw [List.append_assoc]; exact Q.superseded_extend _ x mid _ h)
    have h2 : ¬ Q.superseded C x [] := fun h => hns (by
      have h' := Q.superseded_shift (pre ++ [.request x t]) x (mid ++ [.handoff hH fH]) []
        (by simpa [hC, List.append_assoc] using h)
      have h'' := Q.superseded_extend _ x _ ts h'
      rwa [List.append_nil] at h'')
    have h3 : ¬ Q.superseded C x ts := fun h => hns
      (Q.superseded_shift (pre ++ [.request x t]) x (mid ++ [.handoff hH fH]) ts
        (by simpa [hC, List.append_assoc] using h))
    have hepC : EpochsThrough C hH := by
      intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact epochs_before ordC a ha
      · rw [List.mem_singleton.mp ha]; exact le_rfl
    have hinst : Q.installation C (C ++ []) hH fH :=
      (B.installationExact _ _ _ _).mpr (B.installNext (pre ++ [.request x t] ++ mid) hH fH []
        hH fH rfl hepC (fun _ ha => absurd ha List.not_mem_nil))
    exact Q.persists C x ts
      (Q.entrantEffect pre x t mid hH fH [] hH fH hdep fresh hgate.1 hgate.2 hass hfirst h1 h2
        hinst) h3

section Window

/-- **Time-indexed handoff window** of width `W` and latency `R`: from any time `t` after the
heal point, every reader ready at a cut `R` delays later has a handoff entry in its final log
whose entry time lies in `[t, t + W·ΔAC]` and whose finalized-entry time is at least `t`.
`HandoffLive` is its instance at `t := cutTime k` when `R` is at most the handoff interval;
the upper bound separates the windows that Adoption needs. -/
def HandoffWindow {V : Type} [Fintype V] [DecidableEq V] (S : WSystem V) (I : Interface S)
    {Prog : Type} (X : Progress S.toSystem Prog) (K : Contract Prog) (W R : K.Idx → Nat) :
    Prop :=
  ∀ g, S.schema.output .final = some g → ∀ idx gst,
    S.Holds (fun r => S.Healthy X.toExternal K gst r ∧ FGObservationBudget S I r ∧
      S.prog X K .final idx (S.ready K gst r) (S.pt r).horizon r)
    (fun r => ∀ (t : Time) v i, i ≤ (S.trace r).cuts → S.heal K .final idx gst r ≤ t →
      t + (R idx : Time) * (S.pt r).env.ΔAC ≤ (S.trace r).cutTime i →
      (S.pt r).Ready (S.cDur K r) v ((S.trace r).cutTime i) →
      ∃ pre h f post, I.finalLog r g v i = pre ++ .handoff h f :: post ∧
        t ≤ I.entryTime r (I.readChain r g v i) pre.length ∧
        I.entryTime r (I.readChain r g v i) pre.length ≤ t + (W idx : Time) * (S.pt r).env.ΔAC ∧
        f = I.entryFinalizedEpoch r (I.readChain r g v i) pre.length ∧
        t ≤ I.entryFinalizedTime r (I.readChain r g v i) pre.length)

theorem handoffWindow_iff {V : Type} [Fintype V] [DecidableEq V] (S : WSystem V)
    (I : Interface S) {Prog : Type} (X : Progress S.toSystem Prog) (K : Contract Prog)
    (W R : K.Idx → Nat) :
    HandoffWindow S I X K W R ↔ ∀ g, S.schema.output .final = some g → ∀ idx gst,
      S.Holds (fun r => S.Healthy X.toExternal K gst r ∧ FGObservationBudget S I r ∧
        S.prog X K .final idx (S.ready K gst r) (S.pt r).horizon r)
      (fun r => ∀ (t : Time) v i, i ≤ (S.trace r).cuts → S.heal K .final idx gst r ≤ t →
        t + (R idx : Time) * (S.pt r).env.ΔAC ≤ (S.trace r).cutTime i →
        (S.pt r).Ready (S.cDur K r) v ((S.trace r).cutTime i) →
        ∃ pre h f post, I.finalLog r g v i = pre ++ .handoff h f :: post ∧
          t ≤ I.entryTime r (I.readChain r g v i) pre.length ∧
          I.entryTime r (I.readChain r g v i) pre.length ≤
            t + (W idx : Time) * (S.pt r).env.ΔAC ∧
          f = I.entryFinalizedEpoch r (I.readChain r g v i) pre.length ∧
          t ≤ I.entryFinalizedTime r (I.readChain r g v i) pre.length) := Iff.rfl

end Window

end
end Consensus.Valset
end
