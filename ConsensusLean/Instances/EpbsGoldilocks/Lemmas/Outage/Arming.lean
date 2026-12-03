module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.CallLog
import ConsensusLean.Lemmas.Tactic.Linarith

public section

namespace Consensus.EpbsGoldilocks.AC

open Goldilocks.AC (ETime)

open Classical in
/-- Only opponents can contribute to the unlock count if each holder's held votes are
unique and each supported holder vote is compatible with the protected node. Holders
need not be represented in the declaration for this upper bound. -/
theorem unlock_count_lt_of_holders {sp : Goldilocks.AC.ACParams} {Φ : Frame sp.n}
    {D : Declaration sp.n Node} {a : Node} {opponents : Finset (Fin sp.n)}
    (hcount : 2 * opponents.card < sp.committeeSize)
    (held_unique : ∀ i ∈ D.participants, i ∉ opponents →
      ∀ v ∈ D.held, ∀ w ∈ D.held, v.signer = i → w.signer = i → v = w)
    (support_compatible : ∀ i ∈ D.participants, i ∉ opponents →
      ∀ v ∈ D.support, v.signer = i → Extends Φ a v.target ∨ Extends Φ v.target a) :
    2 * (D.participants.filter fun i =>
      1 < (D.held.filter fun v => v.signer = i).card ∨ ∃ v ∈ D.support, v.signer = i ∧
        ¬ Extends Φ a v.target ∧ ¬ Extends Φ v.target a).card < sp.committeeSize := by
  apply lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Finset.card_le_card ?_)) hcount
  intro i hi
  obtain ⟨hpart, hbad⟩ := Finset.mem_filter.mp hi
  by_contra hn
  rcases hbad with hdup | ⟨v, hv, hvi, hleft, hright⟩
  · rw [Finset.one_lt_card] at hdup
    obtain ⟨v, hv, w, hw, hne⟩ := hdup
    obtain ⟨hv, hvi⟩ := Finset.mem_filter.mp hv
    obtain ⟨hw, hwi⟩ := Finset.mem_filter.mp hw
    exact hne (held_unique i hpart hn v hv w hw hvi hwi)
  · exact (support_compatible i hpart hn v hv hvi).elim hleft hright

/-- A regular update arms a slow lock above `a` when its result and the preceding
saved confirmations extend `a`. Only `a` must pass the veto: the regular result
can be vetoed for the record without blocking the slow lock. -/
theorem regular_arms_slow_lock {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} {s : Nat} {a x : Node}
    (extends_total : ∀ {u v w}, Extends Φ u w → Extends Φ v w → Extends Φ u v ∨ Extends Φ v u)
    (deepest_exists : ∀ {p : Node → Prop} {u}, p u →
      (∀ y, p y → ∃ B ∈ Φ.tree, B.root = y.root) → ∃ y, Confirmation.deepest Φ p = some y)
    (extends_deepest : ∀ {p : Node → Prop} {u y}, Confirmation.deepest Φ p = some y → p u →
      (Extends Φ u y ∨ Extends Φ y u) → Extends Φ u y)
    (hresult : Confirmation.getConfirmation Φ s
      { A.headView Φ s ⊤ with support := (A.headView Φ s (ETime.of (sp.ts s + 2 * sp.Δ))).support } =
      some x)
    (hcan : Confirmation.Candidate Φ s a) (hgen : a.root ≠ sp.genesisRoot)
    (hax : Extends Φ a x) (hVeto : ¬ veto sp A Φ t a)
    (hSaved : ∀ j : Int, (s : Int) - sp.k < j → j < s →
      ∃ w, A.saved j = some w ∧ Extends Φ a w) :
    ∃ y, Extends Φ a y ∧ Extends Φ y x ∧
      (⟨y, s, false, s + sp.k⟩ : Lock) ∈ (regular sp A Φ t s).locks := by
  classical
  let slow := fun y => (Confirmation.Candidate Φ s y ∧ y.root ≠ sp.genesisRoot ∧
    Extends Φ y x ∧ ¬ veto sp A Φ t y) ∧ ∀ j : Int, (s : Int) - sp.k < j → j < s →
      ∃ w, Function.update A.saved (s : Int) (some x) j = some w ∧ Extends Φ y w
  have ha : slow a := by
    refine ⟨⟨hcan, hgen, hax, hVeto⟩, fun j h₁ h₂ => ?_⟩
    rw [Function.update_of_ne (ne_of_lt h₂)]
    exact hSaved j h₁ h₂
  obtain ⟨y, hy⟩ := deepest_exists ha (fun _ hz => by
    obtain ⟨B, hB, _, hroot, _⟩ := hz.1.1
    exact ⟨B, hB, hroot⟩)
  have hyx : Extends Φ y x := by
    simp only [Confirmation.deepest] at hy
    split at hy
    · rename_i h
      cases hy
      exact h.choose_spec.1.1.2.2.1
    · contradiction
  refine ⟨y, extends_deepest hy ha (extends_total hax hyx), hyx, ?_⟩
  unfold regular
  dsimp only
  rw [hresult]
  dsimp only
  change (⟨y, s, false, s + sp.k⟩ : Lock) ∈
    _ ++ ((Confirmation.deepest Φ slow).map _).toList ++ live sp A Φ t
  rw [hy]
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))

open Classical in
/-- A joined regular tick keeps the locks and saved rows of the regular update.
The subsequent PTC walk supplies a tally and a duty head, not a persistent unlock. -/
theorem tick_keeps_regular {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} {s : Nat} (self : Fin sp.n)
    (hjoin : joined sp A t) (hslot : sp.slot t = s + 1)
    (ht : t = sp.ts ↑(s + 1) + 2 * sp.Δ) :
    (tick sp A Φ t self).1.locks = (regular sp A Φ t s).locks ∧
      (tick sp A Φ t self).1.saved = (regular sp A Φ t s).saved := by
  have hnot : t ≠ sp.ts ↑(s + 1) + sp.Δ := by
    rw [ht]
    have hΔ := sp.toParams.hΔ
    intro he
    linarith
  unfold tick
  dsimp only
  rw [ite_eq_right (not_not_intro hjoin), hslot, ite_eq_right hnot, ite_eq_left ht,
    ite_eq_right (Nat.succ_ne_zero s), Nat.add_sub_cancel]
  split <;> exact ⟨rfl, rfl⟩

open Classical in
/-- A live lock stays above the protected node across unlock if the batch does not
have half a committee counted against that node. The same lock label and expiry
survive even when the target is moved to a shallower ancestor. -/
theorem unlock_keeps_armed_lock {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} {batch : Nat} {D : Declaration sp.n Node} {a : Node} {l : Lock}
    (extends_total : ∀ {u v w}, Extends Φ u w → Extends Φ v w → Extends Φ u v ∨ Extends Φ v u)
    (deepest_exists : ∀ {p : Node → Prop} {u}, p u →
      (∀ y, p y → ∃ B ∈ Φ.tree, B.root = y.root) → ∃ y, Confirmation.deepest Φ p = some y)
    (extends_deepest : ∀ {p : Node → Prop} {u y}, Confirmation.deepest Φ p = some y → p u →
      (Extends Φ u y ∨ Extends Φ y u) → Extends Φ u y)
    (hl : l ∈ live sp A Φ t) (hFp : Extends Φ ⟨Φ.F.root, .pending⟩ a)
    (hap : Extends Φ a l.target)
    (root_of_between : ∀ y, Extends Φ ⟨Φ.F.root, .pending⟩ y → Extends Φ y l.target →
      ∃ B ∈ Φ.tree, B.root = y.root)
    (hcount : 2 * (D.participants.filter fun i =>
      1 < (D.held.filter fun v => v.signer = i).card ∨ ∃ v ∈ D.support, v.signer = i ∧
        ¬ Extends Φ a v.target ∧ ¬ Extends Φ v.target a).card < sp.committeeSize) :
    ∃ y, Extends Φ a y ∧ {l with target := y} ∈ (unlock sp A Φ t D batch).locks := by
  let allowed := fun y => Extends Φ ⟨Φ.F.root,.pending⟩ y ∧ Extends Φ y l.target ∧
    2 * (D.participants.filter fun i =>
      1 < (D.held.filter fun v => v.signer = i).card ∨ ∃ v ∈ D.support, v.signer = i ∧
        ¬ Extends Φ y v.target ∧ ¬ Extends Φ v.target y).card < sp.committeeSize
  have ha : allowed a := ⟨hFp, hap, hcount⟩
  obtain ⟨y, hy⟩ := deepest_exists ha (fun y hy => root_of_between y hy.1 hy.2.1)
  have hyl : Extends Φ y l.target := by
    simp only [Confirmation.deepest] at hy
    split at hy
    · rename_i h
      cases hy
      exact h.choose_spec.1.2.1
    · contradiction
  unfold unlock
  dsimp only
  by_cases hbatch : l.slot < batch
  · refine ⟨y, extends_deepest hy ha (extends_total hap hyl), List.mem_map.mpr ⟨l, hl, ?_⟩⟩
    rw [ite_eq_left hbatch]
    change {l with target := (Confirmation.deepest Φ allowed).getD ⟨Φ.F.root, .pending⟩} = _
    rw [hy, Option.getD_some]
  · exact ⟨l.target, hap, List.mem_map.mpr ⟨l, hl, ite_eq_right hbatch⟩⟩

end Consensus.EpbsGoldilocks.AC

namespace Consensus.EpbsGoldilocks

open Classical in
/-- The first logged call of an awake tick is the tick duty, before proposal,
receive, or retry can update its saved rows or locks. -/
theorem eventLog_tick_first {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]
    (r : (epbsSystem ep V).Run) (y : V) (i : Nat) (t : Time)
    (he : r.2.events[i]? = some (.tick y t)) (haw : r.1.awake y t)
    (hsel : r.2.ownKey y ∈ r.2.sel .localDuty) :
    let nd := r.2.stateBefore i y
    let P := Model.protoOf (epbsFamily ep) r.1
    let L := P.clock nd.st t (Model.mempool r.2.inbox y t)
    let f := Goldilocks.Node.frame L.node
    let z := (epbsAC (Family.params L)).onTick L.key L.node.ac f t
    (eventLog r y i).head? = some ⟨.duty (.tick t), .ac ⟨.tick, f, z.2⟩, L.node.ac, z.1⟩ := by
  have fold {α β γ : Type} (f : β → α → β × List γ) (xs : List α) (b : β) (l : List γ) :
      ∃ tail, (xs.foldl (fun (u : β × List γ) a =>
        let w := f u.1 a; (w.1, u.2 ++ w.2)) (b, l)).2 = l ++ tail := by
    induction xs generalizing b l with
    | nil => exact ⟨[], (List.append_nil _).symm⟩
    | cons a xs ih =>
      obtain ⟨tail, htail⟩ := ih (f b a).1 (l ++ (f b a).2)
      exact ⟨(f b a).2 ++ tail, htail.trans (List.append_assoc _ _ _)⟩
  dsimp only
  simp only [eventLog, he, eq_self, ite_true, CallLog.tickLog, ite_eq_left haw]
  let P := Model.protoOf (epbsFamily ep) r.1
  let nd := r.2.stateBefore i y
  let start : CallLog.EngineNode ep r.1 :=
    ⟨P.clock nd.st t (Model.mempool r.2.inbox y t), nd.seen⟩
  obtain ⟨ds, hds⟩ : ∃ ds, P.duties t = .tick t :: ds := ⟨_, rfl⟩
  change (Model.protoOf (epbsFamily ep) r.1).duties t = _ at hds
  let f := fun (r₀ : CallLog.EngineNode ep r.1 × List P.Object) d =>
    let u := CallLog.dutyStepLog r.2 y r₀.1 d
    ((u.1.1, r₀.2 ++ u.1.2), u.2)
  generalize hsuffix : (CallLog.releaseAllLog r.2 y none _ _).2 = suffix
  change ((CallLog.foldLog f (start, []) ((Model.protoOf (epbsFamily ep) r.1).duties t)).2 ++
    suffix).head? = _
  rw [hds]
  unfold CallLog.foldLog
  rw (config := { transparency := .default }) [List.foldl_cons]
  obtain ⟨tail, htail⟩ := fold f ds (f (start, []) (.tick t)).1
    ([] ++ (f (start, []) (.tick t)).2)
  rw (config := { transparency := .default }) [htail]
  have hr : (Model.protoOf (epbsFamily ep) r.1).role (.tick t) = .localDuty := rfl
  simp [f, start, CallLog.dutyStepLog, hr, hsel, CallLog.actLog,
    Goldilocks.Node.acCall, Goldilocks.ACInterface.step, CallLog.entries]
  rfl

end Consensus.EpbsGoldilocks

end
