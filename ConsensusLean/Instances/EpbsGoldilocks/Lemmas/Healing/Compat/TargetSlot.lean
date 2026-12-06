module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Walk
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusVote
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusChoice
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.Agree
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextComparable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LockMove
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput

/-! # The target slot of an honest HEAD

An honest HEAD of slot `s` names a block of slot at most `s`, and of slot below `s` when it names
FULL or EMPTY (`HonestTargetSlot`). At the cast the voter holds blocks of slot at most `s` and its
refined lock targets are named below `s` (`LockSlot`, LockSlot.lean), so a refined anchor is below
`s`; the walk then reaches a slot-`s` beacon only PENDING, the readiness retreat stays below a
PENDING tip of slot `s`, and presenting keeps PENDING only at slot `s`. -/

public section

namespace Consensus.EpbsGoldilocks

open AC

variable {sp : Goldilocks.AC.ACParams}

private theorem headWalk_tip' (Φ : Frame sp.n) (a : Node) (s : Nat)
    (heads votes : Declaration sp.n Node) (ptc : Beacon sp.n → PtcCount sp.n) (dom : Node → Prop)
    (signed : Envelope sp.n → Prop) (fuel : Nat) (B : Beacon sp.n) (initial : Status)
    (hB : B ∈ Φ.tree) (hInitial : B.slot = s → initial = .pending) :
    let H := headWalk Φ a s heads ptc votes dom signed id fuel B initial
    ∃ C ∈ Φ.tree, C.root = H.root ∧ (C.slot = s → H.status = .pending) := by
  classical
  induction fuel generalizing B initial with
  | zero =>
      rw [headWalk]
      exact ⟨B,hB,rfl,fun hs => by simp [hInitial hs, chooseStatus, hs]⟩
  | succ k ih =>
      let status := if initial = .pending then
        chooseStatus Φ a s B heads (ptc B) dom signed id votes
        else initial
      have hStatus : B.slot = s → status = .pending := by
        intro hs
        simp [status, hInitial hs, chooseStatus, hs]
      rw [headWalk]
      dsimp only
      generalize hstatus : (if initial = .pending then
        chooseStatus Φ a s B heads (ptc B) dom signed id votes else initial) = status' at *
      split
      · rename_i h
        exact ih h.choose .pending h.choose_spec.1.1 (fun _ => rfl)
      · exact ⟨B,hB,rfl,fun hs => hstatus.symm.trans (hStatus hs)⟩

/-- The target fact of one HEAD: a frame block of slot at most the HEAD's names its target,
below the HEAD's slot when the target is refined. -/
def TargetSlotIn {n : Nat} (Φ : Frame n) (a : HeadVote n) : Prop :=
  ∃ X ∈ Φ.tree, X.root = a.target.root ∧ X.slot ≤ a.slot ∧
    (a.target.status ≠ .pending → X.slot < a.slot)

theorem targetSlotIn_iff {n : Nat} {Φ : Frame n} {a : HeadVote n} : TargetSlotIn Φ a ↔
    ∃ X ∈ Φ.tree, X.root = a.target.root ∧ X.slot ≤ a.slot ∧
      (a.target.status ≠ .pending → X.slot < a.slot) := Iff.rfl

variable {A : State sp.n} {Φ : Frame sp.n} {t : Time} {T : Set (Beacon sp.n)} {c : Nat}

private theorem retreat_cases {n : Nat} {Φ : Frame n} {H : Node} (c : Prop) [Decidable c]
    {p : Node → Prop} (hp : ∀ y, p y → Extends Φ y H) :
    (if c then H else (Confirmation.deepest Φ p).getD ⟨Φ.F.root, .pending⟩) = H ∨
      (if c then H else (Confirmation.deepest Φ p).getD ⟨Φ.F.root, .pending⟩) =
        ⟨Φ.F.root, .pending⟩ ∨
      Extends Φ (if c then H else (Confirmation.deepest Φ p).getD ⟨Φ.F.root, .pending⟩) H := by
  split
  · exact Or.inl rfl
  · rcases hm : Confirmation.deepest Φ p with _ | m
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (hp m (Confirmation.deepest_spec hm).1))

/-- A presented retreat of a walk tip that is PENDING at a slot-`s` beacon is refined only at a
beacon below `s`. -/
private theorem present_not_refined (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree)
    {s : Nat} (hslots : ∀ Y ∈ Φ.tree, Y.slot ≤ s) {x H : Node} {X : Beacon sp.n}
    (hX : X ∈ Φ.tree) (hXs : X.slot = s)
    (hXr : X.root = (present x ((beacon sp Φ x).slot == s)).root)
    (hst : (present x ((beacon sp Φ x).slot == s)).status ≠ .pending)
    (hTip : ∃ C ∈ Φ.tree, C.root = H.root ∧ (C.slot = s → H.status = .pending))
    (hx : x = H ∨ x = ⟨Φ.F.root, .pending⟩ ∨ Extends Φ x H) : False := by
  have hxr : X.root = x.root := hXr
  have hb : beacon sp Φ x = X := beacon_of_root sp hRoot hX hxr
  rw [hb, hXs, beq_self_eq_true] at hst
  have hxs : x.status ≠ .pending := by
    unfold present at hst
    simpa using hst
  obtain ⟨C, hC, hCr, hCs⟩ := hTip
  rcases hx with rfl | rfl | h
  · obtain rfl := hRoot hC hX (hCr.trans hxr.symm)
    exact hxs (hCs hXs)
  · exact hxs rfl
  · rcases root_or_slot_lt hRoot h hX hxr with ⟨hr, hp | rfl⟩ | ⟨D, hD, hDr, hlt⟩
    · exact hxs hp
    · obtain rfl := hRoot hC hX (hCr.trans hxr.symm)
      exact hxs (hCs hXs)
    · obtain rfl := hRoot hC hD (hCr.trans hDr.symm)
      have := hslots C hC
      omega

/-- **A HEAD cast by a node with the lock-slot bound at its slot names a block of slot at most
the HEAD's, below it when refined.** -/
theorem tryHead_targetSlot (hsub : Φ.tree ⊆ T)
    (hRT : Set.InjOn (fun B : Beacon sp.n => B.root) T) (hTc : ∀ X ∈ T, X.slot ≤ c)
    (hFt : Φ.F ∈ Φ.tree) (hct : sp.slot t = c) (hA : ∀ l ∈ A.locks, SlotOk T c l)
    (self : Fin sp.n) :
    ∀ e ∈ (tryHead sp A Φ t self).2, ∀ v, e.msg = .head v → TargetSlotIn Φ v := by
  classical
  have hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree := hRT.mono hsub
  -- the walk's tip at a slot-`c` beacon is PENDING
  have hTip : ∃ C ∈ Φ.tree, C.root = (walk sp A Φ t false).2.1.root ∧
      (C.slot = sp.slot t → (walk sp A Φ t false).2.1.status = .pending) := by
    have hU : ∀ l ∈ (unlock sp A Φ t (views sp A Φ t false) (sp.slot t - 1)).locks,
        SlotOk T c l := fun l hl => unlock_slotOk hsub hRT hTc hFt hA hl
    unfold walk
    simp only [Bool.false_eq_true, ↓reduceIte, false_or]
    generalize unlock sp A Φ t (views sp A Φ t false) (sp.slot t - 1) = U at hU ⊢
    obtain ⟨hX, hXr⟩ := AC.beacon_spec (sp := sp) (Φ := Φ) (anchor_root (A := U) (t := t) hFt)
    refine headWalk_tip' Φ _ _ _ _ _ _ _ _ _ _ hX fun hs => ?_
    by_contra hp
    obtain ⟨X, hX', hXr', hXc⟩ :=
      refinedBelow_iff.mp (anchor_refinedBelow (t := t) hsub hRT hTc hU) hp
    obtain rfl := hRT (hsub hX) hX' (hXr.trans hXr'.symm)
    omega
  have hTr := tryHead_target_root A Φ t self hFt
  intro e he v hv
  obtain ⟨X, hX, hXr⟩ := hTr e he v hv
  -- the HEAD's slot is the clock's
  have hvs : v.slot = sp.slot t := by
    unfold tryHead at he
    dsimp only at he
    split at he
    · cases he
    generalize walk sp A Φ t false = w at he
    obtain ⟨U, H, d⟩ := w
    dsimp only at he
    split at he
    · cases he
    split at he
    · cases he
    obtain rfl := List.mem_singleton.mp he
    cases hv
    rfl
  refine ⟨X, hX, hXr, hvs ▸ hct ▸ hTc X (hsub hX), fun hst => ?_⟩
  rw [hvs]
  refine lt_of_le_of_ne (hct ▸ hTc X (hsub hX)) fun hXs => ?_
  -- a refined target at a slot-`c` block is impossible
  unfold tryHead at he
  dsimp only at he
  split at he
  · cases he
  generalize hw : walk sp A Φ t false = w at he hTip
  obtain ⟨U, H, d⟩ := w
  dsimp only at he hTip
  split at he
  · cases he
  split at he
  · cases he
  obtain rfl := List.mem_singleton.mp he
  cases hv
  dsimp only at hst hXr
  have hR := relabel_eq_of_ne hst
  rw [hR] at hst hXr
  exact present_not_refined hRoot (fun Y hY => hct ▸ hTc Y (hsub hY)) hX hXs hXr hst hTip
    (retreat_cases _ fun y hy => hy.2.1)

/-! ### Through the AC call -/

/-- `B` extends `A`'s tallies by new ones whose emitted HEADs satisfy `TargetSlotIn Φ`. -/
def SlotAppend (Φ : Frame sp.n) (A B : State sp.n) : Prop :=
  ∃ qs, B.tallies = qs ++ A.tallies ∧ ∀ q ∈ qs, ∀ a, q.emittedHead = some a → TargetSlotIn Φ a

private theorem SlotAppend.quiet {Φ : Frame sp.n} {A B : State sp.n}
    (h : ∃ qs, B.tallies = qs ++ A.tallies ∧ ∀ q ∈ qs, q.emittedHead = none) :
    SlotAppend Φ A B := by
  obtain ⟨qs, hqs, hn⟩ := h
  exact ⟨qs, hqs, fun q hq a ha => by rw [hn q hq] at ha; cases ha⟩

private theorem SlotAppend.trans {Φ : Frame sp.n} {A B C : State sp.n} (h₁ : SlotAppend Φ A B)
    (h₂ : SlotAppend Φ B C) : SlotAppend Φ A C := by
  obtain ⟨xs, hx, hxs⟩ := h₁
  obtain ⟨ys, hy, hys⟩ := h₂
  refine ⟨ys ++ xs, by rw [hy, hx, List.append_assoc], fun q hq => ?_⟩
  rcases List.mem_append.mp hq with hq | hq
  · exact hys q hq
  · exact hxs q hq

private theorem receive_tallies' (A : State sp.n) (t : Time) (m : Message sp.n) :
    (AC.receive sp A t m).tallies = A.tallies := by
  cases m <;> dsimp only [AC.receive] <;> (try split_ifs) <;> rfl

private theorem slotAppend_optimistic (A : State sp.n) (Φ Ψ : Frame sp.n) (t : Time) :
    SlotAppend Ψ A (AC.optimistic sp A Φ t) := by
  classical
  refine SlotAppend.quiet ?_
  unfold AC.optimistic AC.record
  dsimp only
  split <;> split_ifs <;> first
    | exact ⟨[], rfl, by simp⟩
    | exact ⟨[_], rfl, by simp⟩

private theorem slotAppend_tryHead (hsub : Φ.tree ⊆ T)
    (hRT : Set.InjOn (fun B : Beacon sp.n => B.root) T) (hTc : ∀ X ∈ T, X.slot ≤ c)
    (hFt : Φ.F ∈ Φ.tree) (hct : sp.slot t = c) (hA : ∀ l ∈ A.locks, SlotOk T c l)
    (self : Fin sp.n) : SlotAppend Φ A (tryHead sp A Φ t self).1 := by
  obtain ⟨qs, hqs, h⟩ := tryHead_cast sp A Φ t self
  refine ⟨qs, hqs, fun q hq a ha => ?_⟩
  obtain ⟨e, he, hm⟩ := (h q hq a ha).2.2.2.2.2.2.2
  exact tryHead_targetSlot hsub hRT hTc hFt hct hA self e he a hm

/-- **The emitted HEADs of an AC call at the slot of the bound name blocks of the call's erased
frame of slot at most theirs, below theirs when refined.** -/
theorem step_slotAppend {Ψ : Frame sp.n} (hsub : (eraseFrame Ψ).tree ⊆ T)
    (hRT : Set.InjOn (fun B : Beacon sp.n => B.root) T) (hTc : ∀ X ∈ T, X.slot ≤ c)
    (hFt : (eraseFrame Ψ).F ∈ (eraseFrame Ψ).tree) (hct : sp.slot t = c)
    (hA : ∀ l ∈ A.locks, SlotOk T c l) (self : Fin sp.n) (call : (epbsAC sp).Call) :
    SlotAppend (eraseFrame Ψ) A ((epbsAC sp).step self A Ψ t call).1 := by
  classical
  have hE : ∀ l ∈ (eraseState A).locks, SlotOk T c l := hA
  have hE0 : SlotAppend (eraseFrame Ψ) A (eraseState A) := SlotAppend.quiet ⟨[], rfl, by simp⟩
  have msg : ∀ U : State sp.n, (∀ l ∈ U.locks, SlotOk T c l) →
      SlotAppend (eraseFrame Ψ) A U → SlotAppend (eraseFrame Ψ) A
        (AC.tryHead sp (AC.optimistic sp U (eraseFrame Ψ) t) (eraseFrame Ψ) t self).1 :=
    fun U hU hAU => (hAU.trans (slotAppend_optimistic U _ _ t)).trans
      (slotAppend_tryHead hsub hRT hTc hFt hct
        (fun l hl => optimistic_slotOk hsub hRT hTc hct.le hU hl) self)
  cases call with
  | tick =>
    refine hE0.trans ?_
    change SlotAppend _ _ (AC.tick sp (eraseState A) (eraseFrame Ψ) t self).1
    unfold AC.tick
    dsimp only
    split
    · exact SlotAppend.quiet ⟨[], rfl, by simp⟩
    split
    · exact slotAppend_tryHead hsub hRT hTc hFt hct hE self
    split
    · have hU : SlotAppend (eraseFrame Ψ) (eraseState A)
          (if sp.slot t = 0 then eraseState A else
            AC.regular sp (eraseState A) (eraseFrame Ψ) t (sp.slot t - 1)) := by
        refine SlotAppend.quiet ?_
        split
        · exact ⟨[], rfl, by simp⟩
        · unfold AC.regular
          dsimp only
          split
          · exact ⟨[_], rfl, by simp⟩
          · simp only [AC.record]
            split_ifs <;> exact ⟨[_], rfl, by simp⟩
      generalize (if sp.slot t = 0 then eraseState A else
        AC.regular sp (eraseState A) (eraseFrame Ψ) t (sp.slot t - 1)) = U at hU ⊢
      split
      · obtain ⟨q, hq, hn⟩ : ∃ q, (AC.walk sp U (eraseFrame Ψ) t false true).1.tallies =
            q :: U.tallies ∧ q.emittedHead = none := ⟨_, rfl, rfl⟩
        refine hU.trans (SlotAppend.quiet ⟨[q], ?_, by simpa using hn⟩)
        change (AC.receive sp _ t _).tallies = _
        rw [receive_tallies']
        exact hq
      · exact hU
    · exact SlotAppend.quiet ⟨[], rfl, by simp⟩
  | proposal =>
    change SlotAppend _ A (AC.proposal sp (eraseState A) (eraseFrame Ψ) t).1
    unfold AC.proposal
    dsimp only
    split
    · exact hE0
    · obtain ⟨q, hq, hn⟩ : ∃ q, (AC.walk sp (eraseState A) (eraseFrame Ψ) t true).1.tallies =
          q :: (eraseState A).tallies ∧ q.emittedHead = none := ⟨_, rfl, rfl⟩
      exact hE0.trans (SlotAppend.quiet ⟨[q], hq, by simpa using hn⟩)
  | toFG => exact hE0
  | message m =>
    exact msg _ (fun l hl => hE l ((receive_locks m).1 ▸ hl))
      (hE0.trans (SlotAppend.quiet ⟨[], receive_tallies' _ t m, by simp⟩))
  | block B =>
    refine msg _ ?_ ?_
    · split
      · exact hE
      · exact hE
    · split
      · exact hE0
      · exact hE0.trans (SlotAppend.quiet ⟨[], rfl, by simp⟩)
  | restart => exact SlotAppend.quiet ⟨[], rfl, by simp⟩

/-- The erased tree of a node with the bound, as the call-level setting (LockSlot.lean's
`erased_setting`). -/
private theorem erased_setting' {c : Nat} {nd : Goldilocks.NodeState (epbsAC sp)}
    (hn : AC.NodeChain nd) (h : AC.LockSlot c nd) :
    (eraseFrame (Goldilocks.Node.frame nd)).tree ⊆ eraseBlock '' nd.fg.tree ∧
    Set.InjOn (fun B : Beacon sp.n => B.root) (eraseBlock '' nd.fg.tree) ∧
    (∀ X ∈ eraseBlock '' nd.fg.tree, X.slot ≤ c) ∧
    (eraseFrame (Goldilocks.Node.frame nd)).F ∈ (eraseFrame (Goldilocks.Node.frame nd)).tree ∧
    ∀ l ∈ nd.ac.locks, SlotOk (eraseBlock '' nd.fg.tree) c l := by
  obtain ⟨hr, -, -, -⟩ := AC.nodeChain_iff.mp hn
  obtain ⟨hT, hL⟩ := AC.lockSlot_iff.mp h
  have hcoh := (Goldilocks.Store.accepted_tree _ _ _ nd.fg hr).2.1
  refine ⟨?_, ?_, ?_, AC.erase_F_mem hr, fun l hl =>
    slotOk_iff.mpr ⟨(hL l hl).1, refinedBelow_iff.mpr fun hp => ?_⟩⟩
  · rintro _ ⟨X, hX, rfl⟩
    exact ⟨X, hX.1, rfl⟩
  · rintro _ ⟨X, hX, rfl⟩ _ ⟨Y, hY, rfl⟩ he
    rw [hcoh.1 hX hY he]
  · rintro _ ⟨X, hX, rfl⟩
    exact hT X hX
  · obtain ⟨X, hX, hr', hs⟩ := (hL l hl).2 hp
    exact ⟨eraseBlock X, ⟨X, hX, rfl⟩, hr', hs⟩

/-! ### Through node events and cuts -/

open Family in
/-- The node keeps the lock-slot bound at `c`, and each new emitted HEAD of its tallies since `P0`
names a held block of slot at most the HEAD's, below it when refined. -/
def TargetSlotRel {ep : EpbsParams} {p : Model.Public} (c : Nat) (P0 L : Local ep p) : Prop :=
  AC.LockSlot (sp := params L) c L.node ∧
    ∃ qs, L.node.ac.tallies = qs ++ P0.node.ac.tallies ∧ ∀ q ∈ qs, ∀ a, q.emittedHead = some a →
      ∃ X ∈ L.node.fg.tree, X.root = a.target.root ∧ X.slot ≤ a.slot ∧
        (a.target.status ≠ .pending → X.slot < a.slot)

open Family in
private theorem targetSlotRel_call {ep : EpbsParams} {p : Model.Public} {c : Nat}
    {P0 L U : Local ep p} (h : TargetSlotRel c P0 L)
    (nd : Goldilocks.NodeState (epbsAC (params L))) (hsub : L.node.fg.tree ⊆ U.node.fg.tree)
    (hndsub : nd.fg.tree ⊆ U.node.fg.tree) (hU : AC.LockSlot (sp := params L) c U.node)
    (hA : SlotAppend (eraseFrame (Goldilocks.Node.frame nd)) L.node.ac U.node.ac) :
    TargetSlotRel c P0 U := by
  obtain ⟨-, qs, hqs, hq⟩ := h
  obtain ⟨xs, hxs, hx⟩ := hA
  refine ⟨hU, xs ++ qs, by rw [hxs, hqs, List.append_assoc], fun q hm a ha => ?_⟩
  rcases List.mem_append.mp hm with hm | hm
  · obtain ⟨_, ⟨X, ⟨hX, -⟩, rfl⟩, hr, hs, hs'⟩ := hx q hm a ha
    exact ⟨X, hndsub hX, hr, hs, hs'⟩
  · obtain ⟨X, hX, h1, h2, h3⟩ := hq q hm a ha
    exact ⟨X, hsub hX, h1, h2, h3⟩

open Family in
/-- **`TargetSlotRel` lifts through the node events at a time `T` of slot `c`.** -/
theorem targetSlot_step {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
    (r : (epbsSystem ep V).Run) (P0 : Local ep (Model.pubOf r.1))
    (ok : Wire.Object (Model.pubOf r.1).n → Prop) {T : Time} {c : Nat}
    (hc : (params P0).slot T = c) (hT : T < 4 * (Model.pubOf r.1).ΔAC * (c + 1 : Nat)) :
    NodeStepOn ok (fun τ => τ = T) (TargetSlotRel c P0) := by
  have acStep : ∀ (L : Local ep (Model.pubOf r.1)) (nd : Goldilocks.NodeState (epbsAC (params L)))
      (call : (epbsAC (params L)).Call), AC.NodeChain nd → AC.LockSlot (sp := params L) c nd →
      SlotAppend (eraseFrame (Goldilocks.Node.frame nd)) nd.ac
        (Goldilocks.Node.acCall L.key nd T call).1.ac ∧
      AC.LockSlot (sp := params L) c (Goldilocks.Node.acCall L.key nd T call).1 := by
    intro L nd call hn hl
    obtain ⟨hsub, hRT, hTc, hFt, hA⟩ := erased_setting' hn hl
    exact ⟨step_slotAppend hsub hRT hTc hFt hc hA L.key call,
      AC.lockSlot_acCall hn hl L.key hc.le call⟩
  refine ⟨fun L U _ _ hq hk hn => ?_, fun L U hn _ hq hk hf hac => ?_,
    fun L m hn _ hq hG _ => ?_, fun L B hn _ hq hG hbind => ?_, fun L a hn _ hq _ => ?_,
    fun L t hn _ hq hG => ?_⟩
  · obtain ⟨h1, qs, hqs, h⟩ := hq
    exact ⟨by rw [hn]; exact h1, qs, by rw [hn]; exact hqs, by rw [hn]; exact h⟩
  · obtain ⟨tal, dec, rcp, inp, blk, ha⟩ := hac
    obtain ⟨h1, qs, hqs, h⟩ := hq
    refine ⟨AC.lockSlot_keep h1 (by rw [hf]) (by rw [ha]),
      List.map (fun q : Tally _ => {q with emittedHead := none}) tal ++ qs,
      by rw [ha]; simp [hqs], fun q hm a hqa => ?_⟩
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨q', -, rfl⟩ := List.mem_map.mp hm
      cases hqa
    · obtain ⟨X, hX, h1', h2, h3⟩ := h q hm a hqa
      exact ⟨X, by rw [hf]; exact hX, h1', h2, h3⟩
  · subst hG
    obtain ⟨hA, hU⟩ := acStep L L.node (.message m) hn hq.1
    exact targetSlotRel_call hq L.node (fun _ h => h) (fun _ h => h) hU hA
  · subst hG
    unfold Goldilocks.Node.onBlock
    split
    · exact hq
    rename_i hfut
    split
    · exact hq
    · rename_i fg' hfg
      obtain ⟨hr, -, -, -⟩ := AC.nodeChain_iff.mp hn
      have hT' : fg'.tree = insert B L.node.fg.tree :=
        (Goldilocks.Store.tree_grows _ _ _ L.node.fg hr).1 B fg' hfg
      have hsub : L.node.fg.tree ⊆ fg'.tree := hT' ▸ Set.subset_insert _ _
      have h' : AC.LockSlot (sp := params L) c {L.node with fg := fg'} := by
        obtain ⟨hTs, hL⟩ := AC.lockSlot_iff.mp hq.1
        refine AC.lockSlot_iff.mpr ⟨?_, fun l hl => ?_⟩
        · intro X hX
          change X ∈ fg'.tree at hX
          rw [hT'] at hX
          rcases hX with rfl | hX
          · exact le_trans (Nat.le_of_not_lt hfut) hc.le
          · exact hTs X hX
        · refine ⟨(hL l hl).1, fun hp => ?_⟩
          obtain ⟨X, hX, hr', hs⟩ := (hL l hl).2 hp
          exact ⟨X, hsub hX, hr', hs⟩
      have hn' := AC.nodeChain_fgBlock hn hfg hbind
      obtain ⟨hA, hU⟩ := acStep L {L.node with fg := fg'} (.block B) hn' h'
      exact targetSlotRel_call (U := {L with node := (Goldilocks.Node.acCall L.key
          {L.node with fg := fg'} L.time (.block B)).1}) hq _ hsub (fun _ h => h) hU hA
  · obtain ⟨hr, -, -, -⟩ := AC.nodeChain_iff.mp hn
    have hTa : (L.node.fg.onAttestation a).tree = L.node.fg.tree :=
      (Goldilocks.Store.tree_grows _ _ _ L.node.fg hr).2 a
    obtain ⟨h1, qs, hqs, h⟩ := hq
    refine ⟨AC.lockSlot_keep h1 hTa rfl, qs, hqs, fun q hm a' ha => ?_⟩
    obtain ⟨X, hX, h1', h2, h3⟩ := h q hm a' ha
    exact ⟨X, by change X ∈ (L.node.fg.onAttestation a).tree; rw [hTa]; exact hX, h1', h2, h3⟩
  · subst hG
    obtain ⟨hA, hU⟩ := acStep L L.node .tick hn hq.1
    exact targetSlotRel_call hq L.node (fun _ h => h) (fun _ h => h) hU hA

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **An honest HEAD names a block of slot at most its own, PENDING at equality.** Every honest
block with the root of an emitted HEAD's target has slot at most the HEAD's, and the target is
PENDING when the slots are equal. (The `headStamp` shape gate, Spec/AC.lean:104-106, and the
lock shape that `anchor_pending_at_origin` assumes, AC/Agree.lean.) -/
def HonestTargetSlot (r : (epbsSystem ep V).Run) : Prop :=
  ∀ a j, EmittedAt r a j → ∀ B ∈ HonestBlocks r, B.root = a.target.root →
    B.slot ≤ a.slot ∧ (B.slot = a.slot → a.target.status = .pending)

theorem honestTargetSlot_iff : HonestTargetSlot r ↔
    ∀ a j, EmittedAt r a j → ∀ B ∈ HonestBlocks r, B.root = a.target.root →
      B.slot ≤ a.slot ∧ (B.slot = a.slot → a.target.status = .pending) := Iff.rfl

/-- **`HonestTargetSlot` holds in every valid run without excuse.** At the cast the voter has
the lock-slot bound at the event's slot (`lockSlot_atCut`); `TargetSlotRel` carries the target fact
of the new HEAD to the next cut, where the honest voter's store holds only honest blocks. -/
theorem honestTargetSlot_of_run (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) : HonestTargetSlot r := by
  rw [honestTargetSlot_iff]
  intro a j ha B hB hBr
  obtain ⟨q, hq, hqe, hhon⟩ := emittedAt_iff.mp ha
  obtain ⟨ev, hev, -⟩ := cast_event r hv hq hqe
  have hj : j < r.2.events.length := (List.getElem?_eq_some_iff.mp hev).1
  have hv' : r.2.ExecutionValid := hv
  have hqt := (tally_frame_retained r.2 hv' _ j hj q hq).1
  by_cases hres : ∃ t, r.2.events[j]? = some (.restart (r.2.key a.signer) t)
  · obtain ⟨t, he⟩ := hres
    obtain ⟨-, hn⟩ := Compat.atCut_succ_restart he
    have hnil : Reads.talliesAt r (r.2.key a.signer) j = [] := by
      unfold Reads.talliesAt
      dsimp only
      rw [hn]
      change ((Reads.atCut r (r.2.key a.signer) j).node.ac.tallies.take
        ((Reads.atCut r (r.2.key a.signer) j).node.ac.tallies.length -
          (Reads.atCut r (r.2.key a.signer) j).node.ac.tallies.length)).reverse = []
      simp
    rw [hnil] at hq
    exact (List.not_mem_nil hq).elim
  have hmono := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
  have hT0 : 0 ≤ r.2.cutTime (j + 1) := by
    simp only [Model.Run.cutTime, List.getElem?_eq_getElem hj]
    exact (hv'.in_horizon _ (List.getElem_mem hj)).1
  obtain ⟨c, hcdef⟩ : ∃ c, (Family.params (Reads.atCut r (r.2.key a.signer) j)).slot
      (r.2.cutTime (j + 1)) = c := ⟨_, rfl⟩
  have hTc : r.2.cutTime (j + 1) < 4 * (Model.pubOf r.1).ΔAC * (c + 1 : Nat) := by
    by_contra hge
    have h := (ProtocolBlocks.ts_le_iff_le_slot
      (Family.params (Reads.atCut r (r.2.key a.signer) j)) hT0
      ((c + 1 : Nat) : Int)).mp (by
        change 4 * (Model.pubOf r.1).ΔAC * ((c + 1 : Nat) : Int) ≤ r.2.cutTime (j + 1)
        exact not_lt.mp hge)
    omega
  have hbase : AC.LockSlot (sp := Family.params (Reads.atCut r (r.2.key a.signer) j)) c
      (Reads.atCut r (r.2.key a.signer) j).node :=
    Family.lockSlot_atCut r hv (r.2.key a.signer) hj.le c fun j' hj' e he _ _ => by
      have hj'l : j' < r.2.events.length := (List.getElem?_eq_some_iff.mp he).1
      have ht : r.2.cutTime (j' + 1) = e.time := by simp only [Model.Run.cutTime, he]
      exact lt_of_le_of_lt (ht ▸ hmono (j' + 1) (j + 1) (by omega) hj) hTc
  have h := Family.nodeStepOn_succ_exact r hv
    (targetSlot_step r (Reads.atCut r (r.2.key a.signer) j) _ hcdef hTc) (r.2.key a.signer) j
    (fun e he _ => by simp only [Model.Run.cutTime, he]) (fun t h => hres ⟨t, h⟩)
    ⟨hbase, [], rfl, by simp⟩
  obtain ⟨-, qs, hqs, hnew⟩ := h
  simp only [Reads.talliesAt, hqs, List.length_append, Nat.add_sub_cancel, List.take_append,
    List.take_length, Nat.sub_self, List.take_zero, List.append_nil] at hq
  obtain ⟨X, hX, hXr, hXs, hXs'⟩ := hnew q (List.mem_reverse.mp hq) a hqe
  have hXH := store_subset_honestBlocks hv hj (hqt ▸ hhon) hX
  obtain rfl : B = X := (heldBlocks_coherent hv hnc).1 (honestBlocks_subset_held hB)
    (honestBlocks_subset_held hXH) (hBr.trans hXr.symm)
  refine ⟨hXs, fun heq => ?_⟩
  by_contra hp
  exact absurd (hXs' hp) (by omega)

end Consensus.EpbsGoldilocks

end
