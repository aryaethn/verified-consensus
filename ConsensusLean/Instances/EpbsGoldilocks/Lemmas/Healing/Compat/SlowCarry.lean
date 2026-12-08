module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastFinalized
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointCarry
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlotRun
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SuccessorCover
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CastWindow
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockExpiry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastPayload
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextComparable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Carry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastOwnBallot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Kernel
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SlowCastLocks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.RegularTally
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.RegularTallyNative
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockSlots
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.TallyIndex
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule

/-! # Slow-lock provenance and carry -/

public section

namespace Consensus.EpbsGoldilocks

open Classical in
/-- A regular call either retains an old slow lock through `live`, or writes one whose
target is below each successful saved result in the open confirmation window. -/
theorem AC.slow_regular_saved {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} {s : Nat} {l : Lock}
    (hl : l ∈ (regular sp A Φ t s).locks) (hf : l.fast = false) :
    l ∈ A.locks ∨ l ∈ live sp A Φ t ∨ l.slot = s ∧ l.expiry = s + sp.k ∧
      let V := { A.headView Φ s ⊤ with support :=
        (A.headView Φ s (.of (sp.ts s + 2 * sp.Δ))).support }
      (∃ x, Confirmation.getConfirmation Φ s V = some x ∧ Extends Φ l.target x) ∧
        ∀ j : Int, (s : Int) - sp.k < j → j < s →
          ∃ w, A.saved j = some w ∧ Extends Φ l.target w := by
  unfold regular at hl
  dsimp only at hl
  split at hl
  · exact Or.inl hl
  rename_i x hx
  rcases List.mem_append.mp hl with hl | hl
  · rcases List.mem_append.mp hl with hl | hl
    · simp only [Option.mem_toList, Option.map_eq_some_iff] at hl
      obtain ⟨_, _, rfl⟩ := hl
      cases hf
    · simp only [Option.mem_toList, Option.map_eq_some_iff] at hl
      obtain ⟨y, hy, rfl⟩ := hl
      have hDeep := (Confirmation.deepest_spec hy).1
      refine Or.inr (Or.inr ⟨rfl, rfl, ⟨x, hx, hDeep.1.2.2.1⟩, fun j h₁ h₂ => ?_⟩)
      have h := hDeep.2 j h₁ h₂
      rw [Function.update_of_ne (ne_of_lt h₂)] at h
      exact h
  · exact Or.inr (Or.inl hl)

open Classical in
/-- A regular update records its saved confirmation in the same tally it appends,
including when the veto prevents it updating `latestConfirmed`. -/
private theorem AC.regular_saved_tally {sp : Goldilocks.AC.ACParams} (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) (s : Nat) :
    let q : Tally sp.n := ⟨.regular, Φ, t, s, { A.headView Φ s ⊤ with support :=
      (A.headView Φ s (.of (sp.ts s + 2 * sp.Δ))).support }, none, none, none⟩
    (regular sp A Φ t s).saved = Function.update A.saved (s : Int)
      (Confirmation.getConfirmation q.frame q.slot q.heads) := by
  unfold regular
  dsimp only
  split
  · rfl
  · simp only [record]
    split_ifs <;> rfl

private theorem AC.optimistic_saved_eq {sp : Goldilocks.AC.ACParams} (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) : (optimistic sp A Φ t).saved = A.saved := by
  classical
  unfold optimistic
  dsimp only
  generalize hU : (if joined sp A t ∧ 0 < sp.slot t ∧ t < sp.ts (sp.slot t) + 2 * sp.Δ then
    {A with tallies := ⟨.optimistic, Φ, t, sp.slot t, A.headView Φ (sp.slot t) ⊤,
      none, none, none⟩ :: A.tallies} else A) = U
  have h : U.saved = A.saved := by rw [← hU]; split <;> rfl
  split
  · exact h
  · unfold record
    split <;> exact h

private theorem AC.receive_saved_eq {sp : Goldilocks.AC.ACParams} (A : State sp.n)
    (t : Time) (m : Message sp.n) : (receive sp A t m).saved = A.saved := by
  cases m <;> simp only [receive] <;> try (split <;> rfl)

private theorem AC.tryHead_saved_eq {sp : Goldilocks.AC.ACParams} (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) (self : Fin sp.n) : (tryHead sp A Φ t self).1.saved = A.saved := by
  unfold tryHead
  dsimp only
  split_ifs
  all_goals first | rfl | (rw [optimistic_saved_eq, receive_saved_eq]; rfl)

open Classical in
/-- Only a joined regular gate can write a saved row; the PTC walk at that gate
does not undo the write. -/
private theorem AC.tick_saved {sp : Goldilocks.AC.ACParams} (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) (self : Fin sp.n) :
    (tick sp A Φ t self).1.saved =
      if joined sp A t ∧ 0 < sp.slot t ∧ t = sp.ts (sp.slot t) + 2 * sp.Δ then
        (regular sp A Φ t (sp.slot t - 1)).saved
      else A.saved := by
  classical
  have hΔ : 0 < sp.Δ := sp.toParams.hΔ
  have hhead (h : t = sp.ts (sp.slot t) + sp.Δ) :
      t ≠ sp.ts (sp.slot t) + 2 * sp.Δ := by
    intro ht
    linarith only [h, ht, hΔ]
  unfold tick
  dsimp only
  by_cases hj : joined sp A t
  · rw [ite_eq_right (not_not_intro hj)]
    by_cases hh : t = sp.ts (sp.slot t) + sp.Δ
    · rw [ite_eq_left hh, ite_eq_right (fun h => hhead hh h.2.2), tryHead_saved_eq]
    · rw [ite_eq_right hh]
      by_cases ht : t = sp.ts (sp.slot t) + 2 * sp.Δ
      · rw [ite_eq_left ht]
        by_cases hs : sp.slot t = 0
        · have hn : ¬(joined sp A t ∧ 0 < sp.slot t ∧ t = sp.ts (sp.slot t) + 2 * sp.Δ) :=
            fun h => (Nat.ne_of_gt h.2.1) hs
          rw [ite_eq_right hn, ite_eq_left hs]
          split <;> rfl
        · have hy : joined sp A t ∧ 0 < sp.slot t ∧ t = sp.ts (sp.slot t) + 2 * sp.Δ :=
            ⟨hj, Nat.pos_of_ne_zero hs, ht⟩
          rw [ite_eq_left hy, ite_eq_right hs]
          split <;> rfl
      · rw [ite_eq_right ht, ite_eq_right (fun h => ht h.2.2)]
  · rw [ite_eq_left hj, ite_eq_right (fun h => hj h.1)]

open Classical in
/-- No AC call other than the joined regular tick can change a saved row. -/
private theorem AC.step_saved {sp : Goldilocks.AC.ACParams} (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) (self : Fin sp.n) (c : (epbsAC sp).Call) :
    ((epbsAC sp).step self A Φ t c).1.saved =
      if c = .tick ∧ joined sp (eraseState A) t ∧ 0 < sp.slot t ∧
          t = sp.ts (sp.slot t) + 2 * sp.Δ then
        (regular sp (eraseState A) (eraseFrame Φ) t (sp.slot t - 1)).saved
      else A.saved := by
  cases c <;> simp only [reduceCtorEq, false_and, ite_false, true_and]
  case tick => exact tick_saved (eraseState A) (eraseFrame Φ) t self
  case toFG => rfl
  case restart => rfl
  case proposal =>
    change (proposal sp (eraseState A) (eraseFrame Φ) t).1.saved = A.saved
    unfold proposal
    split <;> rfl
  case message m =>
    change Message sp.n at m
    change (tryHead sp (optimistic sp (receive sp (eraseState A) t m) (eraseFrame Φ) t)
      (eraseFrame Φ) t self).1.saved = A.saved
    rw [tryHead_saved_eq, optimistic_saved_eq, receive_saved_eq (eraseState A) t m]
    rfl
  case block B =>
    let U := if ∃ C u, (C, u) ∈ (eraseState A).blocks ∧ C.root = B.root then eraseState A else
        {eraseState A with blocks := (eraseBlock B, t) :: (eraseState A).blocks}
    change (tryHead sp (optimistic sp U (eraseFrame Φ) t) (eraseFrame Φ) t self).1.saved = A.saved
    rw [tryHead_saved_eq, optimistic_saved_eq]
    unfold U
    split <;> rfl

open Classical in
private theorem AC.tryHead_slow_locks {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} (self : Fin sp.n)
    (hAnch : ∀ y : Node, (∃ B ∈ Φ.tree, B.root = y.root) →
      Extends Φ ⟨Φ.F.root, .pending⟩ y) {l : Lock}
    (hl : l ∈ (tryHead sp A Φ t self).1.locks) (hf : l.fast = false) :
    ∃ k ∈ A.locks, k.fast = false ∧ k.slot = l.slot ∧ Extends Φ l.target k.target := by
  have fromUnlock {k : Lock} (hk : k ∈ (unlock sp A Φ t (views sp A Φ t false)
      (sp.slot t - 1)).locks) :
      ∃ old ∈ A.locks, old.fast = k.fast ∧ old.slot = k.slot ∧ Extends Φ k.target old.target := by
    obtain ⟨m, hm, hs, hfa, _, hkeep, hclip⟩ := unlock_locks hk
    obtain ⟨old, ho, _, hroot, hslot, hfast, _, _, hPath⟩ := mem_live hm
    refine ⟨old, ho, (hfa.trans hfast).symm, (hs.trans hslot).symm, ?_⟩
    by_cases h : sp.slot t - 1 ≤ m.slot
    · exact (hkeep h).symm ▸ hPath
    · rcases hclip (Nat.lt_of_not_ge h) with he | ⟨y, he, _, hy, _⟩
      · exact he.symm ▸ hAnch _ hroot
      · exact he.symm ▸ hy.trans hPath
  have hw := walk_locks (sp := sp) (A := A) (Φ := Φ) (t := t) false false
  unfold tryHead at hl
  dsimp only at hl
  split at hl
  · exact ⟨l, hl, hf, rfl, .refl⟩
  generalize walk sp A Φ t false = w at hw hl
  obtain ⟨U, H, d⟩ := w
  dsimp only at hl
  split at hl
  · exact ⟨l, hl, hf, rfl, .refl⟩
  split at hl
  · obtain ⟨old, ho, hfa, hs, hx⟩ := fromUnlock (hw ▸ hl)
    exact ⟨old, ho, hfa.trans hf, hs, hx⟩
  generalize hIn : receive sp _ t (Message.head _) = I at hl
  have hI : I.locks = U.locks := hIn ▸ rfl
  have hIU : I.locks = (unlock sp A Φ t (views sp A Φ t false) (sp.slot t - 1)).locks :=
    hI.trans hw
  unfold optimistic at hl
  dsimp only at hl
  split at hl
  · split at hl <;>
      obtain ⟨old, ho, hfa, hs, hx⟩ := fromUnlock (hIU ▸ hl) <;>
      exact ⟨old, ho, hfa.trans hf, hs, hx⟩
  · rcases List.mem_cons.mp hl with he | hLive
    · rw [he] at hf
      cases hf
    obtain ⟨k, hk, _, _, hs, hfa, _, _, hx⟩ := mem_live hLive
    split at hk <;> obtain ⟨old, ho, hfast, hslot, hPath⟩ := fromUnlock (hIU ▸ hk) <;>
      exact ⟨old, ho, hfast.trans (hfa.symm.trans hf), hslot.trans hs.symm, hx.trans hPath⟩

/-- The native regular gate is also the only tick branch that creates a slow lock. -/
private theorem AC.tick_slow_locks {sp : Goldilocks.AC.ACParams} (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) (self : Fin sp.n)
    (hAnch : ∀ y : Node, (∃ B ∈ Φ.tree, B.root = y.root) →
      Extends Φ ⟨Φ.F.root, .pending⟩ y) {l : Lock}
    (hl : l ∈ (tick sp A Φ t self).1.locks) (hf : l.fast = false) :
    (∃ l₀ ∈ A.locks, l₀.fast = false ∧ l₀.slot = l.slot ∧ Extends Φ l.target l₀.target) ∨
    (joined sp A t ∧ 0 < sp.slot t ∧ t = sp.ts (sp.slot t) + 2 * sp.Δ ∧
      l.slot = sp.slot t - 1 ∧
      ∃ x, Confirmation.getConfirmation Φ l.slot
        {A.headView Φ l.slot ⊤ with support :=
          (A.headView Φ l.slot (.of (sp.ts l.slot + 2 * sp.Δ))).support} = some x ∧
        Extends Φ l.target x ∧
        ∀ j : Int, (l.slot : Int) - sp.k < j → j < l.slot →
          ∃ w, A.saved j = some w ∧ Extends Φ l.target w) := by
  unfold tick at hl
  dsimp only at hl
  split at hl
  · exact Or.inl ⟨l, hl, hf, rfl, .refl⟩
  rename_i hj
  split at hl
  · exact Or.inl (tryHead_slow_locks self hAnch hl hf)
  split at hl
  · rename_i ht
    by_cases hz : sp.slot t = 0
    · rw [ite_eq_left hz] at hl
      have h : l ∈ A.locks := by split at hl <;> exact hl
      exact Or.inl ⟨l, h, hf, rfl, .refl⟩
    · rw [ite_eq_right hz] at hl
      have h : l ∈ (regular sp A Φ t (sp.slot t - 1)).locks := by split at hl <;> exact hl
      rcases slow_regular_saved h hf with h | h | ⟨hs, _, ⟨x, hx, hPath⟩, hRows⟩
      · exact Or.inl ⟨l, h, hf, rfl, .refl⟩
      · obtain ⟨l₀, h₀, _, _, hs, hf₀, _, _, hline⟩ := mem_live h
        exact Or.inl ⟨l₀, h₀, hf₀.symm.trans hf, hs.symm, hline⟩
      · exact Or.inr ⟨not_not.mp hj, Nat.pos_of_ne_zero hz, ht, hs, x,
          hs.symm ▸ hx, hPath, fun _ hj₁ hj₂ => hRows _ (by simpa only [hs] using hj₁)
            (by simpa only [hs] using hj₂)⟩
  · exact Or.inl ⟨l, hl, hf, rfl, .refl⟩

open Classical in
/-- A non-tick call can only retain or clip a slow lock. -/
private theorem AC.step_slow_locks_of_ne_tick {sp : Goldilocks.AC.ACParams} (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) (self : Fin sp.n) (c : (epbsAC sp).Call) (hc : c ≠ .tick)
    (hAnch : ∀ y : Node, (∃ B ∈ (eraseFrame Φ).tree, B.root = y.root) →
      Extends (eraseFrame Φ) ⟨(eraseFrame Φ).F.root, .pending⟩ y) {l : Lock}
    (hl : l ∈ ((epbsAC sp).step self A Φ t c).1.locks) (hf : l.fast = false) :
    ∃ k ∈ A.locks, k.fast = false ∧ k.slot = l.slot ∧ Extends (eraseFrame Φ) l.target k.target := by
  have opt (U : State sp.n) (hU : U.locks = A.locks) {k : Lock} (hk : k.fast = false)
      (hm : k ∈ (optimistic sp U (eraseFrame Φ) t).locks) :
      ∃ old ∈ A.locks, old.fast = false ∧ old.slot = k.slot ∧
        Extends (eraseFrame Φ) k.target old.target := by
    unfold optimistic at hm
    dsimp only at hm
    split at hm
    · split at hm <;> exact ⟨k, hU ▸ hm, hk, rfl, .refl⟩
    · rcases List.mem_cons.mp hm with he | hLive
      · rw [he] at hk
        cases hk
      · obtain ⟨old, ho, _, _, hs, hfa, _, _, hx⟩ := mem_live hLive
        split at ho <;> exact ⟨old, hU ▸ ho, hfa.symm.trans hk, hs.symm, hx⟩
  have fromHead (U : State sp.n) (hU : U.locks = A.locks)
      (hm : l ∈ (tryHead sp (optimistic sp U (eraseFrame Φ) t) (eraseFrame Φ) t self).1.locks) :
      ∃ old ∈ A.locks, old.fast = false ∧ old.slot = l.slot ∧
        Extends (eraseFrame Φ) l.target old.target := by
    obtain ⟨k, hk, hf₀, hs, h₁⟩ := tryHead_slow_locks self hAnch hm hf
    obtain ⟨old, ho, hf₁, hs', h₂⟩ := opt U hU hf₀ hk
    exact ⟨old, ho, hf₁, hs'.trans hs, h₁.trans h₂⟩
  cases c with
  | tick => exact (hc rfl).elim
  | toFG | restart => exact ⟨l, hl, hf, rfl, .refl⟩
  | proposal =>
    change l ∈ (proposal sp (eraseState A) (eraseFrame Φ) t).1.locks at hl
    unfold proposal at hl
    split at hl <;> exact ⟨l, hl, hf, rfl, .refl⟩
  | message m =>
    change Message sp.n at m
    exact fromHead (receive sp (eraseState A) t m) (receive_locks m).1 hl
  | block B =>
    refine fromHead _ ?_ hl
    split <;> rfl

open Family in
/-- A nonempty saved row has its regular confirmation tally in the append-only read history. -/
private theorem savedRow_lift {ep : EpbsParams} {p : Model.Public}
    (ok : Wire.Object p.n → Prop) (s : Nat) (x : Node) :
    NodeLiftOn (ep := ep) ok (fun _ => True) (fun L => L.node.ac.saved s = some x →
      ∃ q ∈ L.node.ac.tallies, q.kind = .regular ∧ q.slot = s ∧
        Confirmation.getConfirmation q.frame s q.heads = some x) := by
  let Q : Local ep p → Prop := fun L => L.node.ac.saved s = some x →
    ∃ q ∈ L.node.ac.tallies, q.kind = .regular ∧ q.slot = s ∧
        Confirmation.getConfirmation q.frame s q.heads = some x
  have acStep (L : Local ep p) (t : Time) (c : (epbsAC (params L)).Call)
      (hc : c ≠ .restart) (h : Q L) :
      Q {L with node := (Goldilocks.Node.acCall L.key L.node t c).1} := by
    let sp := params L
    let A := L.node.ac
    let Φ := Goldilocks.Node.frame L.node
    intro hx'
    change ((epbsAC sp).step L.key A Φ t c).1.saved s = some x at hx'
    change ∃ q ∈ ((epbsAC sp).step L.key A Φ t c).1.tallies, q.kind = .regular ∧ q.slot = s ∧
      Confirmation.getConfirmation q.frame s q.heads = some x
    obtain ⟨qs, hqs, -⟩ := AC.regular_step (sp := sp) A Φ t L.key c hc
    have old (hs : A.saved s = some x) : ∃ q ∈ ((epbsAC sp).step L.key A Φ t c).1.tallies,
        q.kind = .regular ∧ q.slot = s ∧
          Confirmation.getConfirmation q.frame s q.heads = some x := by
      obtain ⟨q, hq, hk, hs', hconf⟩ := h hs
      exact ⟨q, hqs ▸ List.mem_append_right _ hq, hk, hs', hconf⟩
    rw [AC.step_saved (sp := sp) A Φ t L.key c] at hx'
    split at hx'
    · rename_i hreg
      rw [AC.regular_saved_tally] at hx'
      by_cases hs : sp.slot t - 1 = s
      · rw [hs, Function.update_self] at hx'
        have hsl : sp.slot t = s + 1 := by have := hreg.2.2.1; omega
        obtain ⟨_, hnew⟩ := AC.tick_regular_tally (sp := sp) (A := eraseState A)
          (Φ := eraseFrame Φ) L.key hreg.2.1 hsl hreg.2.2.2
        rcases hreg.1 with rfl
        exact ⟨_, hnew ▸ List.mem_append_right _ (List.mem_cons_self ..), rfl, rfl, hx'⟩
      · rw [Function.update_of_ne (by exact_mod_cast Ne.symm hs)] at hx'
        exact old hx'
    · exact old hx'
  change NodeLiftOn ok (fun _ => True) Q
  exact (by
    refine ⟨?_, fun L U _ _ h _ he => ?_,
      fun L U _ _ h _ _ ⟨_, _, _, _, _, he⟩ => ?_,
      fun L m _ _ h _ _ => acStep L L.time (.message m) nofun h,
      fun L B _ _ h _ _ => ?_, fun _ _ _ _ h _ => h,
      fun L t _ _ h _ => acStep L t .tick nofun h, fun _ _ _ _ _ h => h⟩
    · intro _ _ h
      change (none : Option Node) = some x at h
      cases h
    · intro hx'
      change U.node.ac.saved s = some x at hx'
      rw [he] at hx'
      simpa only [Q, he] using (h hx')
    · intro hx'
      change U.node.ac.saved s = some x at hx'
      rw [he] at hx'
      obtain ⟨q, hq, hk, hs, hconf⟩ := h hx'
      exact ⟨q, by rw [he]; exact List.mem_append_right _ hq, hk, hs, hconf⟩
    · unfold Goldilocks.Node.onBlock
      split
      · exact h
      split
      · exact h
      rename_i fg' _
      exact acStep {L with node := {L.node with fg := fg'}} L.time (.block B) nofun h)

/-- A nonempty saved row has its regular confirmation tally in the read history at the cut. -/
theorem savedRow_regularTally_atCut {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]
    (r : (epbsSystem ep V).Run) (v : V) (i s : Nat) {x : Node}
    (hx : (Reads.atCut r v i).node.ac.saved s = some x) :
    ∃ q ∈ (Reads.atCut r v i).node.ac.tallies, q.kind = .regular ∧ q.slot = s ∧
      Confirmation.getConfirmation q.frame s q.heads = some x :=
  (Family.nodeLiftOn_atCut r (savedRow_lift _ s x) v i (fun _ _ _ _ _ _ => ⟨trivial, trivial⟩)).1 hx

/-- A nonempty saved row of an honest holder comes from an earlier honest regular read. -/
theorem regularRead_of_savedRow {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]
    {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r) {v : V} {i s : Nat}
    (hi : i ≤ r.2.events.length) (hHon : r.2.point.HonestAt v (r.2.cutTime i))
    {x : Node} (hx : (Reads.atCut r v i).node.ac.saved s = some x) :
    ∃ j < i, ∃ q, RegularRead r v j q s x := by
  obtain ⟨q, hq, hk, hs, hc⟩ := savedRow_regularTally_atCut r v i s hx
  obtain ⟨j, hj, hRead⟩ := exists_talliesAt_of_mem v i q hq
  have hHon' : r.2.point.HonestAt v (r.2.cutTime (j + 1)) :=
    fun hf => hHon (r.2.point.faultyAt_mono (cutTime_le hv (by omega) hi) hf)
  exact ⟨j, hj, q, regularRead_iff.mpr ⟨by omega, hHon', hRead, hk, hs, hc⟩⟩

open Family in
/-- A stored slow lock is below each regular result in its creation window. -/
theorem slowLock_window_atCut {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]
    (r : (epbsSystem ep V).Run) (v : V) (i : Nat) {l : Lock}
    (hl : l ∈ (Reads.atCut r v i).node.ac.locks) (hf : l.fast = false)
    {s : Nat} (hlo : (l.slot : Int) - ep.k < s) (hhi : s ≤ l.slot) :
    ∃ q ∈ (Reads.atCut r v i).node.ac.tallies, ∃ x, q.kind = .regular ∧ q.slot = s ∧
      Confirmation.getConfirmation q.frame s q.heads = some x ∧
      LocalExtends (Reads.atCut r v i) l.target x := by
  let Q : Local ep (Model.pubOf r.1) → Prop := fun L => ∀ k ∈ L.node.ac.locks,
    k.fast = false → (k.slot : Int) - ep.k < s → s ≤ k.slot →
      ∃ q ∈ L.node.ac.tallies, ∃ x, q.kind = .regular ∧ q.slot = s ∧
        Confirmation.getConfirmation q.frame s q.heads = some x ∧ LocalExtends L k.target x
  have acStep (L : Local ep (Model.pubOf r.1)) (t : Time) (c : (epbsAC (params L)).Call)
      (hc : c ≠ .restart) (hChain : AC.NodeChain L.node) (h : Q L)
      (hSaved : ∀ x, L.node.ac.saved s = some x →
        ∃ q ∈ L.node.ac.tallies, q.kind = .regular ∧ q.slot = s ∧
          Confirmation.getConfirmation q.frame s q.heads = some x) :
      Q {L with node := (Goldilocks.Node.acCall L.key L.node t c).1} := by
    let sp := params L
    let A := L.node.ac
    let Φ := Goldilocks.Node.frame L.node
    let U : Local ep (Model.pubOf r.1) :=
      {L with node := (Goldilocks.Node.acCall L.key L.node t c).1}
    have hAnch := AC.erase_anchored (AC.nodeChain_iff.mp hChain).2.1
    obtain ⟨qs, hqs, -⟩ := AC.regular_step (sp := sp) A Φ t L.key c hc
    have keep {q : Tally sp.n} (hq : q ∈ A.tallies) : q ∈ U.node.ac.tallies :=
      hqs ▸ List.mem_append_right _ hq
    have path {x y : Node} (hxy : Extends (eraseFrame Φ) x y) : LocalExtends U x y :=
      LocalExtends.congr (L := L) (U := U) rfl (LocalExtends.of_erase (L := L) hxy)
    intro k hk hkf hks hsk
    have inherited (hOld : ∃ old ∈ A.locks, old.fast = false ∧ old.slot = k.slot ∧
        Extends (eraseFrame Φ) k.target old.target) :
        ∃ q ∈ U.node.ac.tallies, ∃ x, q.kind = .regular ∧ q.slot = s ∧
          Confirmation.getConfirmation q.frame s q.heads = some x ∧ LocalExtends U k.target x := by
      obtain ⟨old, ho, hof, hos, hPath⟩ := hOld
      obtain ⟨q, hq, x, hKind, hSlot, hC, hLine⟩ := h old ho hof (hos.symm ▸ hks) (hos.symm ▸ hsk)
      exact ⟨q, keep hq, x, hKind, hSlot, hC,
        (path hPath).trans (LocalExtends.congr (L := L) (U := U) rfl hLine)⟩
    by_cases hTick : c = .tick
    · subst c
      rcases AC.tick_slow_locks (sp := sp) (eraseState A) (eraseFrame Φ) t L.key hAnch hk hkf with
        hOld | ⟨hj, hp, ht, hSlot, x, hConf, hLine, hRows⟩
      · exact inherited hOld
      rcases hsk.lt_or_eq with hlt | hEq
      · obtain ⟨w, hw, hwPath⟩ := hRows s (by exact hks) (by exact_mod_cast hlt)
        obtain ⟨q, hq, hKind, hs, hC⟩ := hSaved w hw
        exact ⟨q, keep hq, w, hKind, hs, hC, path hwPath⟩
      · have hsl : sp.slot t = s + 1 := by omega
        obtain ⟨_, hnew⟩ := AC.tick_regular_tally (sp := sp) (A := eraseState A) L.key hj hsl ht
        exact ⟨_, hnew ▸ List.mem_append_right _ (List.mem_cons_self ..), x, rfl, rfl,
          hEq.symm ▸ hConf, path hLine⟩
    · exact inherited (AC.step_slow_locks_of_ne_tick (sp := sp) A Φ t L.key c hTick hAnch hk hkf)
  let Saved : Local ep (Model.pubOf r.1) → Prop := fun L => ∀ x, L.node.ac.saved s = some x →
    ∃ q ∈ L.node.ac.tallies, q.kind = .regular ∧ q.slot = s ∧
      Confirmation.getConfirmation q.frame s q.heads = some x
  let ok : Wire.Object (Model.pubOf r.1).n → Prop := fun a =>
    ∃ w τ o, (r.2.releases w o τ ∨ r.2.receives w o τ) ∧ a ∈ o.parts
  have hSaved (x : Node) := savedRow_lift (ep := ep) ok s x
  have fgStep {L U : Local ep (Model.pubOf r.1)} (h : Q L)
      (hl : U.node.ac.locks = L.node.ac.locks) (hq : L.node.ac.tallies ⊆ U.node.ac.tallies)
      (ht : L.node.fg.tree ⊆ U.node.fg.tree) : Q U := by
    intro k hk hkf hks hsk
    obtain ⟨q, hq', x, hk', hs, hc, hp⟩ := h k (hl ▸ hk) hkf hks hsk
    exact ⟨q, hq hq', x, hk', hs, hc, hp.mono ht⟩
  have lift : NodeLiftOn (ep := ep) ok (fun _ => True) (fun L => Q L ∧ Saved L) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k own
      refine ⟨?_, fun x => (hSaved x).init k own⟩
      intro k' hk'
      change k' ∈ ([] : List Lock) at hk'
      cases hk'
    · intro L U hC ho h hkey he
      refine ⟨fgStep h.1 (by rw [he]) (by rw [he]) (by rw [he]),
        fun x => (hSaved x).frame L U hC ho (h.2 x) hkey he⟩
    · intro L U hC ho h hkey hf he
      refine ⟨?_, fun x => (hSaved x).keep L U hC ho (h.2 x) hkey hf he⟩
      obtain ⟨_, _, _, _, _, he⟩ := he
      exact fgStep h.1 (by rw [he]) (by rw [he]; exact fun _ hq => List.mem_append_right _ hq)
        (by rw [hf])
    · intro L m hC ho h hG he
      refine ⟨?_, fun x => (hSaved x).message L m hC ho (h.2 x) hG he⟩
      let U := Family.transition L (Goldilocks.Node.onMessage L.key L.node L.time m)
      let W : Local ep (Model.pubOf r.1) :=
        {L with node := (Goldilocks.Node.acCall L.key L.node L.time (.message m)).1}
      exact fgStep (U := U) (L := W) (acStep L L.time (.message m) nofun hC h.1 h.2)
        rfl (fun _ hm => hm) (fun _ hB => hB)
    · intro L B hC ho h hG hb
      refine ⟨?_, fun x => (hSaved x).block L B hC ho (h.2 x) hG hb⟩
      unfold Goldilocks.Node.onBlock
      split
      · exact h.1
      split
      · exact h.1
      rename_i fg' hfg
      let W : Local ep (Model.pubOf r.1) := {L with node := {L.node with fg := fg'}}
      have hTree := (Goldilocks.Store.tree_grows _ _ _ L.node.fg (AC.nodeChain_iff.mp hC).1).1
        B fg' hfg
      refine acStep W L.time (.block B) nofun (AC.nodeChain_fgBlock hC hfg hb) ?_ h.2
      apply fgStep (U := W) h.1 rfl (fun _ hq => hq)
      change L.node.fg.tree ⊆ fg'.tree
      rw [hTree]
      exact Set.subset_insert _ _
    · intro L a hC ho h hG
      refine ⟨fgStep h.1 rfl (fun _ hq => hq) ?_,
        fun x => (hSaved x).attestation L a hC ho (h.2 x) hG⟩
      change L.node.fg.tree ⊆ (L.node.fg.onAttestation a).tree
      rw [(Goldilocks.Store.tree_grows _ _ _ L.node.fg (AC.nodeChain_iff.mp hC).1).2 a]
    · intro L t hC ho h hG
      exact ⟨acStep L t .tick nofun hC h.1 h.2,
        fun x => (hSaved x).tick L t hC ho (h.2 x) hG⟩
    · intro L k t hC ho h
      exact ⟨fgStep h.1 rfl (fun _ hq => hq) (fun _ hB => hB),
        fun x => (hSaved x).restart L k t hC ho (h.2 x)⟩
  exact (nodeLiftOn_atCut r lift v i (fun _ _ _ _ _ _ => ⟨trivial, trivial⟩)).1.1 l hl hf hlo hhi

/-- The saved window of a slow lock held by an honest node gives honest reads
above its current (possibly clipped) target. -/
theorem slowLock_window_reads {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]
    {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {v : V} {i : Nat} {l : Lock} (hi : i ≤ r.2.events.length)
    (hHon : r.2.point.HonestAt v (r.2.cutTime i))
    (hl : l ∈ (Reads.atCut r v i).node.ac.locks) (hf : l.fast = false)
    {s : Nat} (hlo : (l.slot : Int) - ep.k < s) (hhi : s ≤ l.slot) :
    ∃ j < i, ∃ q x, RegularRead r v j q s x ∧ RunExtends r l.target x := by
  obtain ⟨q, hq, x, hk, hs, hc, hp⟩ := slowLock_window_atCut r v i hl hf hlo hhi
  obtain ⟨j, hj, hRead⟩ := exists_talliesAt_of_mem v i q hq
  have hHon' : r.2.point.HonestAt v (r.2.cutTime (j + 1)) :=
    fun he => hHon (r.2.point.faultyAt_mono (cutTime_le hv (by omega) hi) he)
  have hsub := store_subset_honestBlocks hv hi hHon
  obtain ⟨B, hB, -⟩ := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r v i)).2.2.1 l hl
  exact ⟨j, hj, q, x, regularRead_iff.mpr ⟨by omega, hHon', hRead, hk, hs, hc⟩,
    runExtends_of_local hsub (hsub hB) hp⟩

/-- A slow source carries the regular reads of its entire creation window.
Neither fast joint constructor can witness this source. -/
theorem slowSource_window_reads {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]
    {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {σ i : Nat} {l : Lock} (hl : SourceLock r σ l i) (hf : l.fast = false)
    {s : Nat} (hlo : (l.slot : Int) - ep.k < s) (hhi : s ≤ l.slot) :
    ∃ v, ∃ j < i, ∃ q x, RegularRead r v j q s x ∧ RunExtends r l.target x := by
  rcases sourceLock_iff.mp hl with hj | ⟨hi, v, hHon, hLock, -⟩
  · have hFast : l.fast = true := by
      rcases jointLock_iff.mp hj with h | ⟨_, _, _, _, _, _, _, _, _, _, _, hFast, _⟩
      · obtain ⟨_, _, _, _, hFast, _⟩ := honestFastLock_iff.mp h
        exact hFast
      · exact hFast
    cases hf.symm.trans hFast
  · obtain ⟨j, hj, q, x, hRead, hPath⟩ :=
      slowLock_window_reads hv hi hHon hLock hf hlo hhi
    exact ⟨v, j, hj, q, x, hRead, hPath⟩

/-- At the first successor, every older lock still live is in the slow writer's
saved window, provided its expiry is at most its label plus `k`. -/
theorem firstSuccessor_olderLock_in_window {k s : Nat} {l : Lock}
    (hl : l.slot ≤ s) (hLive : s + 1 ≤ l.expiry) (hExpiry : l.expiry ≤ l.slot + k) :
    (s : Int) - k < l.slot ∧ (l.slot : Int) ≤ s := by omega

open Family in
/-- A nonempty saved row of positive label has a unique earlier gate. The preservation input
is `saved_eq_between_cuts` from the saved-row timing layer. Unlike awake-window gate existence,
this implication only needs the presence of the saved row. -/
theorem savedRead_gate_of_some {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
    {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r) {v : V} {s n : Nat}
    {x : Node} (hs : 0 < s) (hn : n ≤ r.2.events.length)
    (hPreserve : ∀ a b, a ≤ b → b ≤ r.2.events.length →
      (∀ i, a ≤ i → i < b → ∀ t, r.2.events[i]? = some (.tick v t) →
        let sp := params (Reads.atCut r v i)
        t = sp.ts (sp.slot t) + 2 * sp.Δ → ↑(sp.slot t - 1) ≠ (s : Int)) →
      (Reads.atCut r v b).node.ac.saved s = (Reads.atCut r v a).node.ac.saved s)
    (hx : (Reads.atCut r v n).node.ac.saved s = some x) :
    ∃ i < n, r.2.events[i]? = some (.tick v (4 * r.1.ΔAC * s + 6 * r.1.ΔAC)) ∧
      (Reads.atCut r v (i + 1)).node.ac.saved s = some x := by
  have phase {i : Nat} {t : Time}
      (ht : t = (params (Reads.atCut r v i)).ts ((params (Reads.atCut r v i)).slot t) +
        2 * (params (Reads.atCut r v i)).Δ)
      (he : ↑((params (Reads.atCut r v i)).slot t - 1) = (s : Int)) :
      t = 4 * r.1.ΔAC * s + 6 * r.1.ΔAC := by
    have h : (params (Reads.atCut r v i)).slot t = s + 1 := by
      have h' : (params (Reads.atCut r v i)).slot t - 1 = s := by exact_mod_cast he
      omega
    rw [h] at ht
    change t = 4 * r.1.ΔAC * ↑(s + 1 : Nat) + 2 * r.1.ΔAC at ht
    rw [ht]
    push_cast
    ring
  classical
  by_cases hex : ∃ i < n, r.2.events[i]? = some (.tick v (4 * r.1.ΔAC * s + 6 * r.1.ΔAC))
  · obtain ⟨i, hi, he⟩ := hex
    refine ⟨i, hi, he, ?_⟩
    rw [← hPreserve (i + 1) n hi hn ?_]
    · exact hx
    · intro j hij _ t hj _ ht hslot
      rw [phase ht hslot] at hj
      obtain ⟨hil, hie⟩ := List.getElem?_eq_some_iff.mp he
      obtain ⟨hjl, hje⟩ := List.getElem?_eq_some_iff.mp hj
      have := (List.Nodup.getElem_inj_iff hv.nodup (hi := hil) (hj := hjl)).mp (hie.trans hje.symm)
      omega
  · have hInit := hPreserve 0 n (Nat.zero_le n) hn (by
      intro i _ hi t he sp ht hslot
      exact hex ⟨i, hi, phase ht hslot ▸ he⟩)
    rw [hInit] at hx
    cases hx

open Family in
/-- Turn a saved row at its writing gate into an honest regular read. The exact tally
membership comes from `regularTally_mem_talliesAt`; the cut's saved row comes from the
first-call saved-row equation. The latter is about `saved`, not `latestConfirmed`. -/
theorem regularRead_of_saved_gate {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
    {r : (epbsSystem ep V).Run} {v : V} {i s : Nat} {t : Time} {x : Node}
    (hi : i < r.2.events.length) (hv : r.2.point.HonestAt v (r.2.cutTime (i + 1)))
    (hx : (Reads.atCut r v (i + 1)).node.ac.saved s = some x)
    (hGate : let L := Reads.atCut r v i
      let sp := params L
      let A := eraseState L.node.ac
      let Φ := eraseFrame (Goldilocks.Node.frame L.node)
      (Reads.atCut r v (i + 1)).node.ac.saved s = (AC.regular sp A Φ t s).saved s)
    (hTally : let L := Reads.atCut r v i
      let sp := params L
      let A := eraseState L.node.ac
      let Φ := eraseFrame (Goldilocks.Node.frame L.node)
      (⟨.regular, Φ, t, s, { A.headView Φ s ⊤ with support :=
        (A.headView Φ s (.of (sp.ts s + 2 * sp.Δ))).support }, none, none, none⟩ : Tally sp.n)
        ∈ Reads.talliesAt r v i) :
    let L := Reads.atCut r v i
    let sp := params L
    let A := eraseState L.node.ac
    let Φ := eraseFrame (Goldilocks.Node.frame L.node)
    ∃ q, RegularRead r v i q s x ∧
      q.heads.support = (A.headView Φ s (.of (sp.ts s + 2 * sp.Δ))).support := by
  let L := Reads.atCut r v i
  let A := eraseState L.node.ac
  let Φ := eraseFrame (Goldilocks.Node.frame L.node)
  let sp := params L
  let q : Tally sp.n := ⟨.regular, Φ, t, s, { A.headView Φ s ⊤ with support :=
    (A.headView Φ s (.of (sp.ts s + 2 * sp.Δ))).support }, none, none, none⟩
  refine ⟨q, regularRead_iff.mpr ⟨hi, hv, hTally, rfl, rfl, ?_⟩, rfl⟩
  change _ = (AC.regular sp A Φ t s).saved s at hGate
  rwa [hGate, AC.regular_saved_tally, Function.update_self] at hx

open Family in
/-- A saved row at a joined native regular gate supplies a regular read with its
exact early support, independently of whether that gate changed `latestConfirmed`. -/
theorem regularRead_of_native_saved {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
    {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {v : V} {i s : Nat} {t : Time} {x : Node}
    (he : r.2.events[i]? = some (.tick v t))
    (hHon : r.2.point.HonestAt v (r.2.cutTime (i + 1)))
    (hj : AC.joined (params (Reads.atCut r v i)) (Reads.atCut r v i).node.ac t)
    (hs : (params (Reads.atCut r v i)).slot t = s + 1)
    (ht : let sp := params (Reads.atCut r v i); t = sp.ts (sp.slot t) + 2 * sp.Δ)
    (hx : (Reads.atCut r v (i + 1)).node.ac.saved s = some x)
    (hGate : let L := Reads.atCut r v i
      (Reads.atCut r v (i + 1)).node.ac.saved s = (AC.regular (params L)
        (eraseState L.node.ac) (eraseFrame (Goldilocks.Node.frame L.node)) t s).saved s) :
    let L := Reads.atCut r v i
    ∃ q, RegularRead r v i q s x ∧ q.heads.support =
      ((eraseState L.node.ac).headView (eraseFrame (Goldilocks.Node.frame L.node)) s
        (.of (4 * r.1.ΔAC * s + 2 * r.1.ΔAC))).support := by
  exact regularRead_of_saved_gate (List.getElem?_eq_some_iff.mp he).1 hHon hx hGate
    (regularTally_mem_talliesAt hv he hj hs ht)

/-- A slow source lies below the confirmation of its honest regular writer. An optimistic
write cannot account for it, even if its target has since moved to an ancestor. -/
theorem slowSource_regularRead {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
    {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {σ : Nat} {l : Lock} {n : Nat} (hl : SourceLock r σ l n) (hf : l.fast = false) :
    ∃ v j q x, j < n ∧ RegularRead r v j q l.slot x ∧ RunExtends r l.target x := by
  obtain ⟨v, j, q, x, hw, hopt⟩ := sourceLock_writer hv hl
  obtain ⟨hjn, hj, hvj, hq, hslot, -, hconf, hx⟩ := writtenBy_iff.mp hw
  rcases Compat.confirms_iff.mp hconf with ⟨hreg, hget⟩ | ⟨hkind, -⟩
  · exact ⟨v, j, q, x, hjn, regularRead_iff.mpr ⟨hj, hvj, hq, hreg, hslot, hslot ▸ hget⟩, hx⟩
  · exact (Bool.false_ne_true (hf.symm.trans (hopt hkind))).elim

/-- A slow source held by the service horizon was written by that horizon, even though
its first successor may have cast before the write. -/
theorem slowSource_regularRead_by {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
    {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {σ : Nat} {l : Lock} {n : Nat} {z : Time} (hl : SourceLock r σ l n)
    (hnz : r.2.cutTime n ≤ z) (hf : l.fast = false) :
    ∃ v j q x, r.2.cutTime (j + 1) ≤ z ∧ RegularRead r v j q l.slot x ∧
      RunExtends r l.target x := by
  have hn : n ≤ r.2.events.length := by
    rcases sourceLock_iff.mp hl with hj | ⟨hn, -⟩
    · rcases jointLock_iff.mp hj with hh | ⟨_, j, _, _, _, heq, he, _, _, _, _, _, _⟩
      · exact (honestFastLock_iff.mp hh).1
      · exact heq ▸ (List.getElem?_eq_some_iff.mp he).1
    · exact hn
  obtain ⟨v, j, q, x, hj, hq, hx⟩ := slowSource_regularRead hv hl hf
  exact ⟨v, j, q, x, (cutTime_le hv (by omega) hn).trans hnz, hq, hx⟩

open Family in
/-- The source writer's early support is the pre-cut view, not an arbitrary
subset of the support visible after the event. -/
theorem regularRead_exact_support {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {v : V} {i s : Nat}
    {q : Tally (Fintype.card V)} {x : Node} (hR : RegularRead r v i q s x) :
    let L := Reads.atCut r v i
    q.heads.support = ((eraseState L.node.ac).headView (eraseFrame (Goldilocks.Node.frame L.node)) s
      (.of (4 * r.1.ΔAC * s + 2 * r.1.ΔAC))).support := by
  obtain ⟨-, -, hq, hk, hs, -⟩ := regularRead_iff.mp hR
  have hIndex := mem_talliesAt_iff hv (y := v) (j := i) (q := q)
  obtain ⟨t, k, -, -, -, -, he⟩ :=
    regularTally_native (by simpa only [tallyDelta_eq] using hIndex)
      (eventLog_ac_step r hv) hq hk
  have hks : k = s := (congrArg Tally.slot he).symm.trans hs
  rw [he, ← hks]
  rfl

/-- Compare an older lock against a slow source through the source writer's saved result.
The saved result need not have written a lock, and the other lock's writer may be optimistic. -/
theorem olderLock_comparable_of_savedRead {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z : Time} (hnet : NetService r g z)
    {l : Lock} {n i j : Nat} {v w : V} {q p : Tally (Fintype.card V)} {x y b : Node}
    (hl : WrittenBy r l n v i q x) (hRead : RegularRead r w j p l.slot y)
    (hb : RunExtends r b y) (hg : g ≤ 4 * r.1.ΔAC * l.slot)
    (hz : 4 * r.1.ΔAC * l.slot + 3 * r.1.ΔAC ≤ z) : NodesComparable r b l.target := by
  obtain ⟨-, hi, hvi, hq, hqs, -, hc, hlx⟩ := writtenBy_iff.mp hl
  rcases Compat.confirms_iff.mp hc with ⟨hk, hconf⟩ | ⟨hk, _⟩
  · have hRead' : RegularRead r v i q l.slot x :=
      regularRead_iff.mpr ⟨hi, hvi, hq, hk, hqs, hqs ▸ hconf⟩
    rcases nodesComparable_iff.mp
      (regularReads_comparable_of_relayed hv hnc (regularRelayed_of_netService hv hnet)
        hRead hRead' hg hz) with h | h
    · exact nodesComparable_of_common hv hnc (runExtends_trans hb h) hlx
    · exact nodesComparable_of_common hv hnc hb (runExtends_trans hlx h)
  · obtain ⟨hj, hwj, hp', hk', hps, hy⟩ := regularRead_iff.mp hRead
    obtain ⟨-, -, -, -, _, hReg, -, hPool, -, -⟩ := Family.regular_event hv w hp' hk'
    obtain ⟨-, -, -, hSupport, hHeld, -⟩ := AC.regTally_iff.mp hReg
    have hPooled : ReadPooled r w j p := readPooled_iff.mpr fun a ha => by
      rcases Finset.mem_union.mp ha with ha | ha
      · obtain ⟨t, ht, hs⟩ := hHeld a ha
        exact ⟨hs, t, hPool _ ht⟩
      · obtain ⟨t, -, ht, hs⟩ := hSupport a ha
        exact ⟨hs, t, hPool _ ht⟩
    let l' : Lock := ⟨b, l.slot, false, l.slot⟩
    have hWrite : WrittenBy r l' (j + 1) w j p y := writtenBy_iff.mpr
      ⟨Nat.lt_succ_self j, hj, hwj, hp', hps, hPooled,
        Compat.confirms_iff.mpr (Or.inl ⟨hk', hps.symm ▸ hy⟩), hb⟩
    rcases nodesComparable_iff.mp (optimistic_regular_comparable hv hnc
      (optimisticRelayed_of_netService hv hnet) hl hWrite hk hk' rfl hg hz) with h | h
    · exact nodesComparable_iff.mpr (Or.inr h)
    · exact nodesComparable_iff.mpr (Or.inl h)

open Family in
/-- A non-genesis supporter uses an actual accepting event as its block stamp.
Equality of erased headers identifies the accepted block by root coherence. -/
theorem slowCarry_block_stamp {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {w : V} {i : Nat}
    {B : Beacon (Fintype.card V)} (hB : B ∈ (Reads.atCut r w i).node.fg.tree)
    (hBg : B.root ≠ ep.genesisRoot) {t : Time}
    (ht : (eraseBlock B, t) ∈ (Reads.atCut r w i).node.ac.blocks) :
    ∃ e < i, AcceptAt r w e B ∧ evtTime r e = t := by
  rcases block_entry_inserted r hv w i _ ht with h | ⟨e, he, ht, D, hD, hA⟩
  · change (eraseBlock B, t) ∈ [((params (Reads.atCut r w 0)).toParams.genesisBlock
      (epbsAC (params (Reads.atCut r w 0))).genesisPayload, (0 : Time))] at h
    have hroot := congrArg (fun x : Beacon (Fintype.card V) × Time => x.1.root)
      (List.mem_singleton.mp h)
    exact (hBg hroot).elim
  · have hEq : D = B := (heldBlocks_coherent hv hnc).1
      (FGProjection.RunCuts.mem_heldBlocks.mpr ⟨w, e + 1, accept_tree hv hA⟩)
      (FGProjection.RunCuts.mem_heldBlocks.mpr ⟨w, i, hB⟩) (congrArg (·.root) hD)
    exact ⟨e, he, hEq ▸ hA, ht.symm⟩

open Family in
/-- Support extending a non-genesis confirmation cannot resolve to genesis.
Consequently its stored block stamps have acceptance provenance. -/
theorem slowCarry_support_stamp {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {w : V} {i s : Nat}
    {R : Tally (Fintype.card V)} {x : Node} (hR : RegularRead r w i R s x)
    {X : Beacon (Fintype.card V)} (hX : X ∈ HonestBlocks r) (hXr : X.root = x.root)
    (hxg : x.root ≠ ep.genesisRoot) {a : HeadVote (Fintype.card V)}
    (ha : Extends R.frame x a.target)
    {B : Beacon (Fintype.card V)} (hB : B ∈ (Reads.atCut r w i).node.fg.tree)
    (hBr : B.root = a.target.root) {t : Time}
    (ht : (eraseBlock B, t) ∈ (Reads.atCut r w i).node.ac.blocks) :
    ∃ e < i, AcceptAt r w e B ∧ evtTime r e = t := by
  obtain ⟨hi, hHon, hRead, -, -, -⟩ := regularRead_iff.mp hR
  obtain ⟨C, -, hPath⟩ := runExtends_of_tally hv hi hHon hRead ha
  have hinj := (heldBlocks_coherent hv hnc).1.mono (honestBlocks_subset_held (r := r))
  have hPath' : Extends ⟨HonestBlocks r, C, ∅⟩ ⟨X.root, x.status⟩ a.target := by
    cases x
    cases hXr
    exact hPath
  obtain ⟨D, hD, hDr, hXD⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, C, ∅⟩) hinj hX hPath'
  have hBH := store_subset_honestBlocks hv hi hHon (fg_blocks_mono hv w (Nat.le_succ i) hB)
  have hDB : D = B := hinj hD hBH (hDr.trans hBr.symm)
  subst D
  apply slowCarry_block_stamp hv hnc hB _ ht
  intro hBg
  obtain ⟨-, -, hG, _⟩ := Goldilocks.Store.accepted_tree _ _ _ _
    (AC.nodeChain_iff.mp (Family.nodeChain_atCut r w i)).1
  have hEq := (heldBlocks_coherent hv hnc).1
    (FGProjection.RunCuts.mem_heldBlocks.mpr ⟨w, i, hB⟩)
    (FGProjection.RunCuts.mem_heldBlocks.mpr ⟨w, i, hG⟩) hBg
  have hParent : B.parent = none := by rw [hEq]; rfl
  rcases Relation.ReflTransGen.cases_tail hXD with h | ⟨_, -, hEdge⟩
  · exact hxg (hXr.symm.trans ((congrArg (·.root) h.symm).trans hBg))
  · have h := hParent.symm.trans hEdge.2.2
    cases h

open Family in
/-- The genesis case needs no receipt relay: every honest cast is above its
reachable store's finalized block, which is itself above genesis. -/
theorem ballotAbove_genesis {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {b : HeadVote (Fintype.card V)} {j : Nat} (hb : EmittedAt r b j) :
    BallotAbove r ep.genesisRoot b := by
  obtain ⟨Q, hQ, hQb, hHon⟩ := emittedAt_iff.mp hb
  obtain ⟨e, he, ht⟩ := cast_event r hv hQ hQb
  have hcut : r.2.cutTime (j + 1) = Q.time := by
    simp only [Model.Run.cutTime, he]
    exact ht
  have hsub := store_subset_honestBlocks hv (emittedAt_lt_length hv hb) (hcut ▸ hHon)
  obtain ⟨st, hr, -, hst, -, hStore, -⟩ := castStore_of_cast hQ hQb
  obtain ⟨-, -, hG, hAnc⟩ := Goldilocks.Store.accepted_tree _ _ _ _ hr
  have hF := (Goldilocks.Store.cache_invariants _ _ _ _ hr).1
  exact ballotAbove_of_le_castF hv hQ hQb hHon hst hStore (hsub (hStore hG))
    (Goldilocks.Anc.mono (fun _ h => hsub (hStore h)) (hAnc st.F hF))

/-- Every label in the clean slow source's saved window starts after GST. The first reset
signature must be after the reset cut: before then its height would be in the snapshot. -/
theorem slowSource_window_after_gst {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
    {r : (epbsSystem ep V).Run} {g aR z : Time} {u σ : Nat}
    (hD : DrainedAt ep r g aR u z) (hσ : (aR / (4 * r.1.ΔAC)).toNat + ep.k + 5 ≤ σ)
    {l : Lock} {n q : Nat} (hl : SourceLock r σ l n) (hq : (l.slot : Int) - ep.k < q) :
    1 ≤ q ∧ g ≤ 4 * r.1.ΔAC * q := by
  obtain ⟨v, j, a, hv, hs, hh, hj⟩ := hD.2.2.2.1.2.1.1
  have ha : resetCut r g < aR := by
    by_contra! h
    have ht : evtTime r j ≤ resetCut r g := hj ▸ h
    have hv' : r.2.point.HonestAt v (resetCut r g) := by
      rwa [max_eq_left ht] at hv
    have := signed_height_le_at_resetCut hv' hs ht
    omega
  let d := 4 * r.1.ΔAC
  have hd : 0 < d := Int.mul_pos (by decide) r.1.ΔAC_pos
  have hcut : d * ((g / d).toNat + 3 : Nat) ≤ aR := (resetCut_eq g).symm.trans_le ha.le
  have hfloor : (g / d).toNat + 3 ≤ (aR / d).toNat := by
    have h : ((g / d).toNat + 3 : Nat) ≤ (aR / d : Int) := by
      apply (Int.le_ediv_iff_mul_le hd).2
      rwa [mul_comm]
    exact_mod_cast Int.toNat_le_toNat h
  change (aR / d).toNat + ep.k + 5 ≤ σ at hσ
  have hls := hl.slot_ge
  refine ⟨by omega, (g_le_floor g d hd).trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ hd.le
  exact_mod_cast (show (g / d).toNat + 3 ≤ q by omega)

/-- The slot preceding a clean slow source's slot starts after GST. -/
theorem slowSource_prevSlot_after_gst {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
    {r : (epbsSystem ep V).Run} {g aR z : Time} {u σ : Nat}
    (hD : DrainedAt ep r g aR u z) (hσ : (aR / (4 * r.1.ΔAC)).toNat + ep.k + 5 ≤ σ)
    {l : Lock} {n : Nat} (hl : SourceLock r σ l n) :
    1 ≤ l.slot ∧ g ≤ 4 * r.1.ΔAC * (l.slot - 1 : Nat) := by
  have hk := ep.two_le_k
  have h := slowSource_window_after_gst hD hσ hl (q := l.slot - 1) (by omega)
  exact ⟨by omega, h.2⟩

/-- A lock of at most the source label still live at a later cast is comparable
with the slow source, by the regular read saved for the lock's label. -/
theorem firstSuccessor_olderLock_comparable {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {u σ : Nat}
    (hD : DrainedAt ep r g aR u z)
    {n m i j : Nat} {l old : Lock} {v : V} {q : Tally (Fintype.card V)} {x : Node}
    (hl : SourceLock r σ l n) (hf : l.fast = false)
    (hg : g ≤ 4 * r.1.ΔAC * old.slot)
    (hw : WrittenBy r old m v i q x)
    {b : HeadVote (Fintype.card V)} (hb : EmittedAt r b j) (hbs : l.slot < b.slot)
    (hjz : r.2.cutTime (j + 1) ≤ z)
    (hOld : old.slot ≤ l.slot) (hLive : b.slot ≤ old.slot + ep.k) :
    NodesComparable r l.target old.target := by
  have hlo : (l.slot : Int) - ep.k < old.slot := by omega
  have hΔ := r.1.ΔAC_pos
  obtain ⟨w, k, -, p, y, hr, hy⟩ := slowSource_window_reads hv hl hf hlo hOld
  have hGap : (old.slot : Int) + 1 ≤ b.slot := by omega
  have htime := mul_le_mul_of_nonneg_left hGap (show 0 ≤ 4 * r.1.ΔAC by positivity)
  have hz : 4 * r.1.ΔAC * old.slot + 3 * r.1.ΔAC ≤ z :=
    (by linarith : 4 * r.1.ΔAC * old.slot + 3 * r.1.ΔAC ≤ 4 * r.1.ΔAC * b.slot).trans
      ((emittedAt_time hv hb).1.trans hjz)
  exact olderLock_comparable_of_savedRead hv hnc hD.2.2.2.1.1 hw hr hy hg hz

open Family in
/-- Compare an inherited live older lock directly with the slow source, using
the source writer's saved read of the older label. This does not recurse into
the older lock's carry at the source's counted ballot. -/
theorem slowSource_comparable_with_live_olderLock {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {u σ : Nat}
    (hD : DrainedAt ep r g aR u z) {L old : Lock} {n j : Nat}
    (hL : SourceLock r σ L n) (hf : L.fast = false)
    {b : HeadVote (Fintype.card V)} (hb : EmittedAt r b j) (hjz : r.2.cutTime (j + 1) ≤ z)
    (hbs : L.slot < b.slot) (hOld : old.slot ≤ L.slot)
    (hHeld : old ∈ (Reads.atCut r (r.2.key b.signer) j).node.ac.locks)
    (hLive : b.slot ≤ old.slot + ep.k) (hg : g ≤ 4 * r.1.ΔAC * old.slot) :
    NodesComparable r L.target old.target := by
  have hj := emittedAt_lt_length hv hb
  obtain ⟨Q, hQ, hQb, hHon⟩ := emittedAt_iff.mp hb
  have ht := (head_cast_sends hv hQ hQb).2.1
  have hHon' : r.2.point.HonestAt (r.2.key b.signer) (r.2.cutTime j) := by
    intro hFault
    exact (ht ▸ hHon) (r.2.point.faultyAt_mono (cutTime_le hv (Nat.le_succ j) hj) hFault)
  obtain ⟨v, i, q, x, hw, -⟩ := lock_writer_atCut hv hj.le hHon' hHeld
  exact firstSuccessor_olderLock_comparable hv hnc hD hL hf hg hw hb hbs hjz hOld hLive

open Family in
/-- A pre-cast lock has an honest writing read, whether it came from the cut
before the event or from a regular or optimistic call within the event. -/
theorem castLock_writtenBy {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {v : V} {j : Nat} (hj : j < r.2.events.length)
    (hh : r.2.point.HonestAt v (r.2.cutTime (j + 1))) {l : Lock}
    (hOrigin :
      (∃ l₀ ∈ (Reads.atCut r v j).node.ac.locks, l₀.slot = l.slot ∧ l₀.fast = l.fast ∧
        l₀.expiry = l.expiry ∧ LocalExtends (Reads.atCut r v (j + 1)) l.target l₀.target) ∨
      ∃ q ∈ Reads.talliesAt r v j, q.slot = l.slot ∧ ReadPooled r v j q ∧
        ∃ x, Compat.Confirms (params (Reads.atCut r v j)) q x ∧
          LocalExtends (Reads.atCut r v (j + 1)) l.target x) :
    ∃ i q x, WrittenBy r l (j + 1) v i q x := by
  have hsub := store_subset_honestBlocks hv hj hh
  have hF := (Goldilocks.Store.cache_invariants _ _ _ _
    (AC.nodeChain_iff.mp (Family.nodeChain_atCut r v (j + 1))).1).1
  have toRun {x y : Node} (h : LocalExtends (Reads.atCut r v (j + 1)) x y) :
      RunExtends r x y := runExtends_of_local hsub (hsub hF) h
  rcases hOrigin with ⟨l₀, hl₀, hs, -, -, hp⟩ | ⟨q, hq, hs, hPool, x, hc, hp⟩
  · have hh₀ : r.2.point.HonestAt v (r.2.cutTime j) :=
      fun h => hh (r.2.point.faultyAt_mono (cutTime_le hv (Nat.le_succ j) hj) h)
    obtain ⟨i, hi, q, hq, hqs, hPool, -, x, hc, hx⟩ := writer_atCut v j l₀ hl₀
    have hsub₀ := store_subset_honestBlocks hv hj.le hh₀
    obtain ⟨R, hR, -⟩ := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r v j)).2.2.1 l₀ hl₀
    have hih : r.2.point.HonestAt v (r.2.cutTime (i + 1)) :=
      fun h => hh₀ (r.2.point.faultyAt_mono (cutTime_le hv hi hj.le) h)
    exact ⟨i, q, x, writtenBy_iff.mpr ⟨by omega, by omega, hih, hq, hqs.trans hs, hPool, hc,
      runExtends_trans (toRun hp) (runExtends_of_local hsub₀ (hsub₀ hR) hx)⟩⟩
  · exact ⟨j, q, x, writtenBy_iff.mpr ⟨Nat.lt_succ_self j, hj, hh, hq, hs, hPool, hc, toRun hp⟩⟩

open Family in
/-- A lower-label lock in the pre-cast state came from the preceding cut.
An optimistic read in the cast event has the cast label. A regular read of the
preceding label is too late; a regular read of any older label is too early. -/
theorem olderCastLock_from_cut {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {v : V} {j : Nat} {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {b : HeadVote (Fintype.card V)} (hb : q.emittedHead = some b)
    {l : Lock} (hOld : l.slot < b.slot)
    (hOrigin :
      (∃ l₀ ∈ (Reads.atCut r v j).node.ac.locks, l₀.slot = l.slot ∧ l₀.fast = l.fast ∧
        l₀.expiry = l.expiry ∧ LocalExtends (Reads.atCut r v (j + 1)) l.target l₀.target) ∨
      ∃ q' ∈ Reads.talliesAt r v j, q'.slot = l.slot ∧
        ∃ x, Compat.Confirms (params (Reads.atCut r v j)) q' x) :
    ∃ l₀ ∈ (Reads.atCut r v j).node.ac.locks, l₀.slot = l.slot ∧ l₀.fast = l.fast ∧
      l₀.expiry = l.expiry ∧ LocalExtends (Reads.atCut r v (j + 1)) l.target l₀.target := by
  rcases hOrigin with h | ⟨q', hq', hs, x, hx⟩
  · exact h
  exfalso
  obtain ⟨e, he, ht⟩ := cast_event r hv hq hb
  have hj : j < r.2.events.length := (List.getElem?_eq_some_iff.mp he).1
  have hcut : r.2.cutTime (j + 1) = q.time := by
    simpa only [Model.Run.cutTime, he] using ht
  have htime := (tally_frame_retained r.2 hv v j hj q' hq').1.trans hcut
  rcases Compat.confirms_iff.mp hx with ⟨hReg, -⟩ | ⟨hOpt, -⟩
  · obtain ⟨-, -, -, hq't, A, hA, -⟩ := regular_event hv v hq' hReg
    have hgate := (AC.regTally_iff.mp hA).1
    change q'.time = 4 * r.1.ΔAC * ((q'.slot + 1 : Nat) : Int) + 2 * r.1.ΔAC at hgate
    obtain ⟨-, htev, hlo, hhi⟩ := head_cast_sends hv hq hb
    have hΔ := r.1.ΔAC_pos
    by_cases h : q'.slot + 1 = b.slot
    · rw [h] at hgate
      linarith
    · have hGap : ((q'.slot + 1 : Nat) : Int) + 1 ≤ b.slot := by omega
      have hmul := mul_le_mul_of_nonneg_left hGap (show 0 ≤ 4 * r.1.ΔAC by positivity)
      linarith
  · obtain ⟨A, -, hSlot, -, -⟩ := walkInput_of_head_cast r hv hq hb
    have hOptSlot := (AC.optTally_iff.mp (optimistic_event hv v hq' hOpt)).1
    rw [htime, ← hSlot, hs] at hOptSlot
    omega

open Family in
/-- The later cast's older live locks are on the slow source's line.
Only locks inherited from the preceding cut can have such an old label, so
the expiry bound at that cut suffices. -/
theorem firstSuccessor_olderCastLocks_comparable {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {u σ : Nat}
    (hD : DrainedAt ep r g aR u z)
    {n j : Nat} {l old : Lock} (hl : SourceLock r σ l n) (hf : l.fast = false)
    {b : HeadVote (Fintype.card V)} {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r (r.2.key b.signer) j) (hqb : q.emittedHead = some b)
    (hHon : r.2.point.HonestAt (r.2.key b.signer) q.time)
    (hbs : l.slot < b.slot) (hjz : r.2.cutTime (j + 1) ≤ z)
    (hOld : old.slot ≤ l.slot) (hLive : b.slot ≤ old.expiry)
    (hLabels : ∀ l₀ ∈ (Reads.atCut r (r.2.key b.signer) j).node.ac.locks,
      b.slot ≤ l₀.expiry → l₀.slot ≤ l.slot → g ≤ 4 * r.1.ΔAC * l₀.slot)
    (hOrigin : let v := r.2.key b.signer
      (∃ l₀ ∈ (Reads.atCut r v j).node.ac.locks, l₀.slot = old.slot ∧ l₀.fast = old.fast ∧
        l₀.expiry = old.expiry ∧ LocalExtends (Reads.atCut r v (j + 1)) old.target l₀.target) ∨
      ∃ q' ∈ Reads.talliesAt r v j, q'.slot = old.slot ∧
        ∃ x, Compat.Confirms (params (Reads.atCut r v j)) q' x) :
    NodesComparable r l.target old.target := by
  have hb : EmittedAt r b j := emittedAt_iff.mpr ⟨q, hq, hqb, hHon⟩
  have hj := emittedAt_lt_length hv hb
  obtain ⟨e, he, ht⟩ := cast_event r hv hq hqb
  have hcut : r.2.cutTime (j + 1) = q.time := by
    simpa only [Model.Run.cutTime, he] using ht
  have hp := olderCastLock_from_cut hv hq hqb (l := old) (by omega) hOrigin
  obtain ⟨i, p, x, hw⟩ := castLock_writtenBy hv hj (hcut ▸ hHon) (Or.inl hp)
  obtain ⟨l₀, hl₀, hs, -, hexp, -⟩ := hp
  have hExpiry := lockExpiry_atCut r (r.2.key b.signer) j l₀ hl₀
  change l₀.expiry ≤ l₀.slot + ep.k at hExpiry
  have hg := hs.symm ▸ hLabels l₀ hl₀ (hexp ▸ hLive) (hs ▸ hOld)
  exact firstSuccessor_olderLock_comparable hv hnc hD hl hf hg hw hb hbs hjz hOld
    (hLive.trans (hexp ▸ hs ▸ hExpiry))

open Classical in
/-- The first-transfer walk needs a strict majority of its participants, not half of the
committee, once the saved-window argument supplies compatibility of all live stored locks. -/
theorem AC.tryHead_carry_of_live_comparable {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} (hTree : Φ.tree.Finite)
    (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree) (hF : Φ.F ∈ Φ.tree)
    {b : Beacon sp.n} (hb : b ∈ Φ.tree) (hbs : b.slot < sp.slot t)
    (hFb : Extends Φ ⟨Φ.F.root, .pending⟩ ⟨b.root, .pending⟩)
    (S : Finset (Fin sp.n)) (hCount : (views sp A Φ t false).participants.card < 2 * S.card)
    (hS : ∀ k ∈ S, ∃ a ∈ (views sp A Φ t false).held, a.signer = k ∧
      a ∈ (views sp A Φ t false).support ∧ Extends Φ ⟨b.root, .pending⟩ a.target ∧
      ∀ c ∈ (views sp A Φ t false).held, c.signer = k → c = a)
    (hLocks : ∀ l ∈ live sp A Φ t,
      Extends Φ ⟨b.root, .pending⟩ l.target ∨ Extends Φ l.target ⟨b.root, .pending⟩)
    (hWalk : ∀ a d, (walk sp A Φ t false).1.tallies.head?.bind Tally.walkDomain = some (a, d) →
      ∀ x, Extends Φ ⟨Φ.F.root, .pending⟩ x → Extends Φ x ⟨b.root, .pending⟩ → d x)
    (hAnch : ∀ x, (∃ B ∈ Φ.tree, B.root = x.root) → Extends Φ ⟨Φ.F.root, .pending⟩ x)
    (hReady : ∀ C ∈ Φ.tree, Extends Φ ⟨C.root, .full⟩ ⟨b.root, .pending⟩ →
      ReadyPayload C A.holds (fun p => ∃ u < sp.ts (sp.slot t) + sp.Δ,
        (⟨p.slot, p.root, p.payload⟩, u) ∈ A.observations) id)
    (self : Fin sp.n) :
    ∀ e ∈ (tryHead sp A Φ t self).2, ∀ a, e.msg = .head a →
      Extends Φ ⟨b.root, .pending⟩ a.target := by
  let V := views sp A Φ t false
  let U := unlock sp A Φ t V (sp.slot t - 1)
  have hpart : S ⊆ V.participants := by
    intro k hk
    obtain ⟨a, ha, hak, -⟩ := hS k hk
    exact Finset.mem_image.mpr ⟨a, ha, hak⟩
  have hcount : (V.participants.filter fun k => k ∉ S ∨
      1 < (V.held.filter fun (v : HeadVote sp.n) => v.signer = k).card).card < S.card := by
    have hsub : (V.participants.filter fun k => k ∉ S ∨
        1 < (V.held.filter fun (v : HeadVote sp.n) => v.signer = k).card) ⊆
        V.participants \ S := by
      intro k hk
      obtain ⟨hp, h | h⟩ := Finset.mem_filter.mp hk
      · exact Finset.mem_sdiff.mpr ⟨hp, h⟩
      · refine Finset.mem_sdiff.mpr ⟨hp, fun hkS => ?_⟩
        obtain ⟨a, -, -, -, -, hu⟩ := hS k hkS
        exact (not_le_of_gt h) (Finset.card_le_one.mpr fun c hc d hd =>
          (hu c (Finset.mem_filter.mp hc).1 (Finset.mem_filter.mp hc).2).trans
            (hu d (Finset.mem_filter.mp hd).1 (Finset.mem_filter.mp hd).2).symm)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_sdiff_of_subset hpart] at hle
    change V.participants.card < 2 * S.card at hCount
    omega
  have hanchor : Extends Φ ⟨b.root, .pending⟩ (anchor sp U Φ t) ∨
      Extends Φ (anchor sp U Φ t) ⟨b.root, .pending⟩ := by
    apply anchor_comparable hFb
    intro l hl
    obtain ⟨l₁, hl₁, -, -, -, -, -, -, hx⟩ := mem_live hl
    obtain ⟨l₀, hl₀, -, -, -, hkeep, hmove⟩ := unlock_locks hl₁
    apply comparable_of_extends hRoot _ hx
    by_cases h : sp.slot t - 1 ≤ l₀.slot
    · rw [hkeep h]
      exact hLocks l₀ hl₀
    · rcases hmove (Nat.lt_of_not_ge h) with hF' | ⟨x, htarget, -, hxl, -⟩
      · exact Or.inr (hF'.symm ▸ hFb)
      · rw [htarget]
        exact comparable_of_extends hRoot (hLocks l₀ hl₀) hxl
  apply tryHead_target_of_walk hTree hRoot hF hb hFb _ hReady self
  unfold walk at hWalk ⊢
  dsimp only at hWalk ⊢
  have hDom := hWalk _ _ rfl
  simp only [Bool.false_eq_true, ↓reduceIte] at hDom ⊢
  have hLine x (hx : Extends Φ x ⟨b.root, .pending⟩) :=
    hDom x (hAnch x (root_of_extends_left ⟨b, hb, rfl⟩ hx)) hx
  have hroot := anchor_root (sp := sp) (A := U) (t := t) hF
  generalize anchor sp (unlock sp A Φ t (views sp A Φ t false) (sp.slot t - 1)) Φ t = a
    at hanchor hroot hLine ⊢
  obtain ⟨hB, hBr⟩ := beacon_spec (sp := sp) hroot
  have ha : (⟨(beacon sp Φ a).root, a.status⟩ : Node) = a := by rw [hBr]
  rcases hanchor with h | h
  · refine h.trans ?_
    nth_rewrite 1 [← ha]
    exact headWalk_extends _ _ _ _ _ _ _ _ _ _ hB
  · rw [← ha] at h
    exact headWalk_cover hTree hRoot hb hbs S
      (fun k hk => ⟨hpart hk, Or.inr ((hS k hk).imp fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩)⟩)
      hcount hLine hB h

open Family Goldilocks.AC in
/-- The first-successor relay only needs the block before freeze; the samples
needed along its FULL line then precede the cast's observation deadline. -/
theorem slowCarry_full_line_ready {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {b : HeadVote (Fintype.card V)} {j k : Nat} {Q : Tally (Fintype.card V)}
    (hQ : Q ∈ Reads.talliesAt r (r.2.key b.signer) j) (hQb : Q.emittedHead = some b)
    (hHon : r.2.point.HonestAt (r.2.key b.signer) Q.time) (hs : 0 < b.slot)
    {P : Beacon (Fintype.card V)} (hkj : k ≤ j)
    (hP : P ∈ (Reads.atCut r (r.2.key b.signer) k).node.fg.tree)
    (hk : r.2.cutTime k < 4 * r.1.ΔAC * (b.slot - 1 : Nat) + 3 * r.1.ΔAC)
    {A : State (Fintype.card V)}
    (hEnv : ∀ x ∈ (Reads.atCut r (r.2.key b.signer) j).node.ac.envelopes, x ∈ A.envelopes)
    (hObs : ∀ x ∈ (Reads.atCut r (r.2.key b.signer) j).node.ac.observations, x ∈ A.observations) :
    let sp := params (Reads.atCut r (r.2.key b.signer) j)
    ∀ B ∈ Q.frame.tree, Extends Q.frame ⟨B.root, .full⟩ ⟨P.root, .pending⟩ →
      ReadyPayload B A.holds (fun p => ∃ τ < sp.ts (sp.slot Q.time) + sp.Δ,
        (⟨p.slot, p.root, p.payload⟩, τ) ∈ A.observations) id := by
  intro sp B hB hpath
  obtain ⟨-, hfreeze, hdl⟩ := cast_times hv hQ hQb hs
  have hj := emittedAt_lt_length hv (emittedAt_iff.mpr ⟨Q, hQ, hQb, hHon⟩)
  obtain ⟨-, -, P', u, τ, hBind, hP', -, hτ, hτle⟩ :=
    full_line_observations hv hj hkj hQ hP hEnv hObs hB hpath
  exact ⟨P', ⟨u, hP'⟩, hBind, τ, hτle.trans_lt ((hk.trans_eq hfreeze.symm).trans hdl), hτ⟩

open Family in
/-- An ancestor of a relayed supporter is already stored at that supporter's early cut.
It does not need its own acceptance stamp or a separate relay. -/
theorem slowCarry_ancestor_before_freeze {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {v : V} {j s : Nat}
    {P B : Beacon (Fintype.card V)} (hPB : Goldilocks.Anc (HonestBlocks r) P B)
    (hB : ∃ k ≤ j, B ∈ (Reads.atCut r v k).node.fg.tree ∧
      r.2.cutTime k < 4 * r.1.ΔAC * s + 3 * r.1.ΔAC) :
    ∃ k ≤ j, P ∈ (Reads.atCut r v k).node.fg.tree ∧
      r.2.cutTime k < 4 * r.1.ΔAC * s + 3 * r.1.ΔAC := by
  obtain ⟨k, hkj, hkB, hkt⟩ := hB
  have hAnc := store_anc_of_held_anc (heldBlocks_coherent hv hnc)
    (Goldilocks.Anc.mono honestBlocks_subset_held hPB) hkB
  by_cases h : P = B
  · exact ⟨k, hkj, h ▸ hkB, hkt⟩
  · exact ⟨k, hkj, (Goldilocks.Anc.mem hAnc h).1, hkt⟩

open Family in
/-- A non-genesis confirmation below the cast's support is itself in the
successor's pre-freeze store: relay one early resolved supporter and take its ancestor. -/
theorem regularConfirmation_before_successor {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z : Time} (hnet : NetService r g z)
    {w : V} {i j s : Nat} {R Q : Tally (Fintype.card V)}
    {b : HeadVote (Fintype.card V)} {x : Node} (hR : RegularRead r w i R s x)
    (hg : g ≤ 4 * r.1.ΔAC * s) (hb : EmittedAt r b j) (hbs : b.slot = s + 1)
    (hjz : r.2.cutTime (j + 1) ≤ z) (hQ : Q ∈ Reads.talliesAt r (r.2.key b.signer) j)
    (hQb : Q.emittedHead = some b)
    (hHon : r.2.point.HonestAt (r.2.key b.signer) (r.2.cutTime (j + 1)))
    (hEarly : let L := Reads.atCut r w i
      R.heads.support ⊆ ((eraseState L.node.ac).headView
        (eraseFrame (Goldilocks.Node.frame L.node)) s
        (.of (4 * r.1.ΔAC * s + 2 * r.1.ΔAC))).support)
    {X : Beacon (Fintype.card V)} (hX : X ∈ HonestBlocks r) (hXr : X.root = x.root)
    (hxg : x.root ≠ ep.genesisRoot)
    (hF : ∀ F ∈ (Reads.atCut r (r.2.key b.signer) (j + 1)).node.fg.tree,
      F.root = Q.frame.F.root → Goldilocks.Anc (HonestBlocks r) F X) :
    ∃ k ≤ j, X ∈ (Reads.atCut r (r.2.key b.signer) k).node.fg.tree ∧
      r.2.cutTime k < 4 * r.1.ΔAC * s + 3 * r.1.ΔAC := by
  obtain ⟨hi, hih, hRead, -, -, hx⟩ := regularRead_iff.mp hR
  obtain ⟨S, hSc, -, hS⟩ := Compat.exists_score_set (D := R.heads) (P := Extends R.frame x)
  have hpos : 0 < S.card := by
    have := (Confirmation.deepest_spec hx).1.2
    omega
  obtain ⟨a, -, -, ha, hxa, -⟩ := hS _ (Finset.card_pos.mp hpos).choose_spec
  obtain ⟨B, hB, hBr, -, -, ⟨t, ht, hEntry⟩, -⟩ := regularSupport_early_receipts hv hnc (hEarly ha)
  have hBH := store_subset_honestBlocks hv hi hih (fg_blocks_mono hv w (Nat.le_succ i) hB)
  obtain ⟨hPre, _⟩ := regularSupport_above_castFinalized hv hnc hR hQ hQb
    (emittedAt_lt_length hv hb) hHon hX hXr hBH hBr hxa hF
  obtain ⟨e, he, hAcc, heq⟩ := slowCarry_support_stamp hv hnc hR hX hXr hxg hxa hB hBr hEntry
  obtain ⟨hBefore, _⟩ :=
    readBlock_before_successor hv hnet hi hih hg hb hbs hjz he hAcc (heq ▸ ht) hPre
  obtain ⟨C, -, hPath⟩ := runExtends_of_tally hv hi hih hRead hxa
  have hinj := (heldBlocks_coherent hv hnc).1.mono (honestBlocks_subset_held (r := r))
  have hPath' : Extends ⟨HonestBlocks r, C, ∅⟩ ⟨X.root, x.status⟩ a.target := by
    cases x
    cases hXr
    exact hPath
  obtain ⟨D, hD, hDr, hXD⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, C, ∅⟩) hinj hX hPath'
  exact slowCarry_ancestor_before_freeze hv hnc (hinj hD hBH (hDr.trans hBr.symm) ▸ hXD) hBefore

open Family in
/-- The confirmation beacon is retained at the honest read, and a resolved
supporter's slot bounds it even when the confirmation selects PENDING. -/
theorem regularRead_beacon {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {w : V} {i s : Nat}
    {R : Tally (Fintype.card V)} {x : Node} (hR : RegularRead r w i R s x) :
    ∃ X ∈ (Reads.atCut r w (i + 1)).node.fg.tree, X.root = x.root ∧ X.slot ≤ s := by
  obtain ⟨hi, hih, hRead, hKind, hSlot, hx⟩ := regularRead_iff.mp hR
  obtain ⟨D, hD, -, hDr, -⟩ := (Confirmation.deepest_spec hx).1.1
  obtain ⟨-, hRet⟩ := tally_frame_retained r.2 hv w i hi R hRead
  obtain ⟨X, hX, rfl⟩ := hRet hD
  refine ⟨X, hX, hDr, ?_⟩
  obtain ⟨S, hSc, -, hS⟩ := Compat.exists_score_set (D := R.heads) (P := Extends R.frame x)
  have hpos : 0 < S.card := by
    have := (Confirmation.deepest_spec hx).1.2
    omega
  obtain ⟨a, -, -, ha, hxa, -⟩ := hS _ (Finset.card_pos.mp hpos).choose_spec
  obtain ⟨-, -, -, -, _, hReg, -⟩ := regular_event hv w hRead hKind
  obtain ⟨_, -, -, haSlot⟩ := (AC.regTally_iff.mp hReg).2.2.2.1 a ha
  have haEarly := regularRead_exact_support hv hR ▸ ha
  obtain ⟨B, hB, hBr, hBs, -⟩ := regularSupport_early_receipts hv hnc haEarly
  have hSub := store_subset_honestBlocks hv hi hih
  have hBH := hSub (fg_blocks_mono hv w (Nat.le_succ i) hB)
  have hXH := hSub hX
  obtain ⟨C, -, hPath⟩ := runExtends_of_tally hv hi hih hRead hxa
  have hinj := (heldBlocks_coherent hv hnc).1.mono (honestBlocks_subset_held (r := r))
  obtain ⟨Y, hY, hYr, hXY⟩ := slot_le_of_extends (Φ := ⟨HonestBlocks r, C, ∅⟩)
    hinj hPath hXH hDr
  rw [hinj hY hBH (hYr.trans hBr.symm)] at hXY
  exact hXY.trans (hBs.trans (haSlot.trans hSlot).le)

open Family in
/-- The source beacon is held at its writer's regular read and lies below that
read's confirmation both in beacon ancestry and from its PENDING refined node. -/
theorem slowSource_beacon_line {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {w : V} {i s : Nat}
    {R : Tally (Fintype.card V)} {x y : Node} (hR : RegularRead r w i R s x)
    (hyx : RunExtends r y x) {X : Beacon (Fintype.card V)}
    (hX : X ∈ (Reads.atCut r w (i + 1)).node.fg.tree) (hXr : X.root = x.root) :
    ∃ P ∈ (Reads.atCut r w (i + 1)).node.fg.tree, P.root = y.root ∧
      Goldilocks.Anc (HonestBlocks r) P X ∧ RunExtends r ⟨P.root, .pending⟩ x := by
  obtain ⟨hi, hHon, -, -, -, -⟩ := regularRead_iff.mp hR
  obtain ⟨C, hC, hPath⟩ := runExtends_iff.mp hyx
  let Φ : Frame (Fintype.card V) := ⟨HonestBlocks r, C, ∅⟩
  have hcoh := heldBlocks_coherent hv hnc
  have hroot := hcoh.1.mono (honestBlocks_subset_held (r := r))
  have hXH := store_subset_honestBlocks hv hi hHon hX
  obtain ⟨P, hP, hPr⟩ := root_of_extends_left (Φ := Φ) ⟨X, hXH, hXr⟩ hPath
  have hPY : Extends Φ ⟨P.root, y.status⟩ x := by
    cases y
    cases hPr
    exact hPath
  obtain ⟨D, hD, hDr, hPD⟩ := anc_of_extends (Φ := Φ) hroot hP hPY
  have hPX : Goldilocks.Anc (HonestBlocks r) P X := hroot hD hXH (hDr.trans hXr.symm) ▸ hPD
  have hPh : P ∈ (Reads.atCut r w (i + 1)).node.fg.tree := by
    by_cases h : P = X
    · exact h ▸ hX
    · exact (Goldilocks.Anc.mem
        (store_anc_of_held_anc hcoh (hPX.mono honestBlocks_subset_held) hX) h).1
  exact ⟨P, hPh, hPr, hPX, C, hC, (split_extends hP .pending y.status (by simp)).trans hPY⟩

/-- Refinement of a lock in the cast frame preserves its run-level line comparison. -/
theorem live_comparable_in_cast {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {v : V} {j : Nat} {Q : Tally (Fintype.card V)}
    {b : HeadVote (Fintype.card V)} (hQ : Q ∈ Reads.talliesAt r v j) (hQb : Q.emittedHead = some b)
    (hj : j + 1 ≤ r.2.events.length) (hHon : r.2.point.HonestAt v (r.2.cutTime (j + 1)))
    {x : Node} (hx : ∃ B ∈ Q.frame.tree, B.root = x.root)
    {A : State (Fintype.card V)}
    (hLocks : ∀ l ∈ A.locks, (Family.params (Reads.atCut r v j)).slot Q.time ≤ l.expiry →
      (∃ B ∈ Q.frame.tree, B.root = l.target.root) → NodesComparable r x l.target) :
    ∀ l ∈ AC.live (Family.params (Reads.atCut r v j)) A Q.frame Q.time,
      Extends Q.frame x l.target ∨ Extends Q.frame l.target x := by
  intro l hl
  obtain ⟨k, hk, hExpiry, hRoot, _, _, _, _, hPath⟩ := AC.mem_live hl
  obtain ⟨-, -, -, -, -, hFrame, -, -⟩ := castFrame_facts hv hQ hQb
  refine comparable_of_extends hFrame ?_ hPath
  rcases nodesComparable_iff.mp (hLocks k hk hExpiry hRoot) with h | h
  · exact Or.inl (runExtends_in_cast hv hnc hQ hQb hj hHon h hx hRoot)
  · exact Or.inr (runExtends_in_cast hv hnc hQ hQb hj hHon h hRoot hx)

open Family Goldilocks.AC in
private theorem earlyCastEntry {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {v : V} {j k : Nat} (hj : j < r.2.events.length) (hkj : k ≤ j)
    {B : Beacon (Fintype.card V)} (hB : B ∈ (Reads.atCut r v k).node.fg.tree)
    {A : State (Fintype.card V)}
    (hBlocks : ∀ e ∈ (Reads.atCut r v j).node.ac.blocks,
      e ∈ A.blocks ∨ (eraseBlock e.1, e.2) ∈ A.blocks) :
    ∃ t ≤ r.2.cutTime k, (eraseBlock B, t) ∈ A.blocks := by
  have h : ∃ t ≤ r.2.cutTime k, (eraseBlock B, t) ∈ (Reads.atCut r v j).node.ac.blocks := by
    cases k with
    | zero =>
      obtain ⟨t, ht⟩ := (blockCorrespondence_iff.mp (blockCorrespondence_atCut r v 0)).1 B hB
      change (eraseBlock B, t) ∈ [((params (Reads.atCut r v 0)).toParams.genesisBlock
        (epbsAC (params (Reads.atCut r v 0))).genesisPayload, (0 : Time))] at ht
      exact ⟨t, (Prod.mk.inj (List.mem_singleton.mp ht)).2.le, blocks_persist hv v hkj ht⟩
    | succ k =>
      obtain ⟨t, ht, htk⟩ := stored_block_entry hv v (by omega) hkj hB
      exact ⟨t, htk, ht⟩
  obtain ⟨t, ht, hEntry⟩ := h
  rcases hBlocks _ hEntry with h | h
  · exact ⟨t, ht, h⟩
  · rw [blocks_erased hv v j _ hEntry] at h
    exact ⟨t, ht, h⟩

open Goldilocks.AC in
private theorem slowCarry_stamp_lt {α : Type} {entries : List (α × Time)} {ok : α → Prop}
    {e : α × Time} {d : Time} (he : e ∈ entries) (hok : ok e.1) (ht : e.2 < d) :
    State.stamp entries ok < ETime.of d := by
  classical
  have htime : ETime.of e.2 < ETime.of d := WithBot.coe_lt_coe.mpr (WithTop.coe_lt_coe.mpr ht)
  unfold State.stamp
  suffices ∀ acc : ETime,
      entries.foldl (fun u x => if ok x.1 then min u (ETime.of x.2) else u) acc < ETime.of d
    from this ⊤
  intro acc
  induction entries generalizing acc with
  | nil => cases he
  | cons x xs ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp he with rfl | he
    · rw [ite_eq_left hok]
      exact List.foldlRecOn (motive := fun v => v < ETime.of d) xs _
        ((min_le_right _ _).trans_lt htime) (fun u hu x _ => by
          split
          · exact (min_le_left _ _).trans_lt hu
          · exact hu)
    · exact ih he _

open Family Goldilocks Goldilocks.AC in
/-- A pre-freeze line at its frame-window height belongs to the actual voter walk domain. -/
theorem slowCarry_domain_of_frameWindow {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} (hc : CleanRun r)
    {lo hi : Time} {M : Nat} {top : Prop} {J P : Beacon (Fintype.card V)}
    (hW : FrameWindow r lo hi M top J) (hL : LineHeight r lo hi M top J P)
    (hMargin :
      ({k | r.2.point.HonestAt (r.2.key k) r.2.horizon} : Set (Fin (Fintype.card V)))ᶜ.ncard <
        2 * ((2 * Fintype.card V + 2) / 3) - Fintype.card V)
    {v : V} {j k : Nat} {Q : Tally (Fintype.card V)} {b : HeadVote (Fintype.card V)}
    (hQ : Q ∈ Reads.talliesAt r v j) (hQb : Q.emittedHead = some b)
    (hHon : r.2.point.HonestAt v (evtTime r j)) (hlo : lo ≤ evtTime r j) (hhi : evtTime r j ≤ hi)
    (hkj : k ≤ j) (hPk : P ∈ (Reads.atCut r v k).node.fg.tree) (hs : 0 < b.slot)
    (hPs : P.slot < b.slot) {A : State (Fintype.card V)}
    (hBlocks : ∀ e ∈ (Reads.atCut r v j).node.ac.blocks,
      e ∈ A.blocks ∨ (eraseBlock e.1, e.2) ∈ A.blocks)
    (hEnv : ∀ e ∈ (Reads.atCut r v j).node.ac.envelopes, e ∈ A.envelopes)
    (hObs : ∀ e ∈ (Reads.atCut r v j).node.ac.observations, e ∈ A.observations) :
    let sp := params (Reads.atCut r v j)
    r.2.cutTime k < freeze sp (sp.slot Q.time) →
      ∀ a d, (AC.walk sp A Q.frame Q.time false).1.tallies.head?.bind Tally.walkDomain =
        some (a, d) → ∀ y, Extends Q.frame ⟨Q.frame.F.root, .pending⟩ y →
          Extends Q.frame y ⟨P.root, .pending⟩ → d y := by
  intro sp hk
  let f := freeze sp (sp.slot Q.time)
  obtain ⟨p, -, hframe, hV⟩ :=
    fgAtCast_of_frameWindow hc.1 hW hc hL hMargin hQ hQb hHon hlo hhi
  let st := fgBeforeCall r v j p
  obtain ⟨hPre, hPost⟩ := fgBeforeCall_tree_bounds (r := r) v j p
  have hP : P ∈ st.tree := hPre (fg_blocks_mono hc.1 v hkj hPk)
  obtain ⟨-, -, hFP, hLine⟩ := hV hP
  have hr := reachable_fgBeforeCall (r := r) v j p
  have hF : st.F ∈ st.toFrame.tree := ⟨(Store.cache_invariants _ _ _ _ hr).1, .refl⟩
  have hPt : P ∈ st.toFrame.tree := ⟨hP, hFP⟩
  have hRoot₀ := (Store.accepted_tree _ _ _ _ hr).2.1.1.mono
    (fun _ (h : _ ∈ st.toFrame.tree) => h.1)
  obtain ⟨-, -, -, -, hTree, hRoot, hFmem, -⟩ := castFrame_facts hc.1 hQ hQb
  have hj := (head_cast_sends hc.1 hQ hQb).1.2.1
  have stamp {B : Beacon (Fintype.card V)} (hB : B ∈ (Reads.atCut r v k).node.fg.tree) :
      A.targetStamp ⟨B.root, .pending⟩ < ETime.of f := by
    obtain ⟨t, ht, he⟩ := earlyCastEntry hc.1 hj hkj hB hBlocks
    exact slowCarry_stamp_lt (ok := fun C : Beacon _ => C.root = B.root) he rfl (ht.trans_lt hk)
  have hPB : eraseBlock P ∈ Q.frame.tree := hframe ▸ ⟨P, hPt, rfl⟩
  refine (AC.walkDomain_of_line (sp := sp) (A := A) (t := Q.time)
    hTree hRoot hFmem (b := eraseBlock P) hPB ?_ ?_)
  · intro B hB hFB hBP
    rw [hframe] at hB hFB hBP ⊢
    obtain ⟨C, hC, rfl⟩ := hB
    obtain ⟨D, hD, hDC, hCD⟩ := anc_of_anc_erase hRoot₀ hC hBP
    have hDP : D = P := hRoot₀ hD hPt (root_of_erase hDC)
    subst D
    have hCk := anc_stored hc.1 v (show k ≤ j + 1 by omega) hPk
      (hCD.mono fun _ h => hPost h.1)
    let S : Set (Beacon (Fintype.card V)) := {B ∈ (eraseFrame st.toFrame).tree |
      A.targetStamp ⟨B.root, .pending⟩ < ETime.of f ∨
        ∃ D ∈ (eraseFrame st.toFrame).tree, D.slot = sp.slot Q.time ∧
          (eraseFrame st.toFrame).Anc B D}
    refine viableTree_erase (S := S) hRoot₀ hF hPt (fun X hX hFX hXP => ?_)
      ⟨C, hC, rfl⟩ ⟨⟨C, hC, rfl⟩, Or.inl (stamp (B := C) hCk)⟩ hFB hBP
    exact hLine {X ∈ st.toFrame.tree | eraseBlock X ∈ S}
      ⟨hPt, ⟨⟨P, hPt, rfl⟩, Or.inl (stamp (B := P) hPk)⟩⟩ X hX
      (hFX.mono fun _ h => h.1) (hXP.mono fun _ h => h.1)
  · intro B hB hBP
    obtain ⟨hBs, ⟨C, hC, rfl⟩, E, t, τ, hE, ht, htf, hτ, -⟩ :=
      full_line_observations hc.1 hj hkj hQ hPk hEnv hObs hB hBP
    obtain ⟨w, hw, hEntry⟩ := earlyCastEntry hc.1 hj hkj hC hBlocks
    refine ⟨⟨E, ⟨t, ht⟩, hE, τ, hτ⟩, Or.inl ?_, ?_⟩
    · simp only [State.targetStamp, ↓reduceIte, max_lt_iff]
      exact ⟨slowCarry_stamp_lt hEntry rfl (hw.trans_lt hk),
        slowCarry_stamp_lt ht ⟨_, w, hEntry, rfl, hE⟩ (htf.trans_lt hk)⟩
    · intro D hD hDs hEq
      have hDC := hRoot hD hB (congrArg Node.root hEq).symm
      rw [hDC, (cast_times hc.1 hQ hQb hs).1] at hDs
      omega

open Family Classical in
/-- Once finalization is below the confirmation, the first successor carries its
requested ancestor using the strict regular majority and the pre-freeze FULL line.
Old live locks use the saved window; recent locks use earlier emitted ballots,
including an honest supporter of any optimistic lock installed within the cast. -/
theorem regularConfirmation_carried_by_successor {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {u σ : Nat}
    (hD : DrainedAt ep r g aR u z) {w : V} {i j s : Nat} {R Q : Tally (Fintype.card V)}
    {b : HeadVote (Fintype.card V)} {x : Node}
    {n : Nat} {l : Lock} (hl : SourceLock r σ l n) (hf : l.fast = false) (hls : l.slot = s)
    (hR : RegularRead r w i R s x) (hiz : r.2.cutTime (i + 1) ≤ z)
    (hg : g ≤ 4 * r.1.ΔAC * s) (hbs : b.slot = s + 1) (hjz : r.2.cutTime (j + 1) ≤ z)
    (hLabels : ∀ l₀ ∈ (Reads.atCut r (r.2.key b.signer) j).node.ac.locks,
      b.slot ≤ l₀.expiry → l₀.slot ≤ l.slot → g ≤ 4 * r.1.ΔAC * l₀.slot)
    (hQ : Q ∈ Reads.talliesAt r (r.2.key b.signer) j) (hQb : Q.emittedHead = some b)
    (hHon : r.2.point.HonestAt (r.2.key b.signer) Q.time)
    (hEarly : let L := Reads.atCut r w i
      R.heads.support ⊆ ((eraseState L.node.ac).headView
        (eraseFrame (Goldilocks.Node.frame L.node)) s
        (.of (4 * r.1.ΔAC * s + 2 * r.1.ΔAC))).support)
    {X : Beacon (Fintype.card V)} (hX : X ∈ HonestBlocks r) (hXr : X.root = x.root)
    (hxg : x.root ≠ ep.genesisRoot)
    {P : Beacon (Fintype.card V)} (hP : P ∈ HonestBlocks r) (hPs : P.slot ≤ s)
    (hPr : P.root = l.target.root)
    (hPX : Goldilocks.Anc (HonestBlocks r) P X)
    (hExt : RunExtends r ⟨P.root, .pending⟩ x)
    (hFP : ∀ F ∈ (Reads.atCut r (r.2.key b.signer) (j + 1)).node.fg.tree,
      F.root = Q.frame.F.root → Goldilocks.Anc (HonestBlocks r) F P)
    (hFhalf : CommitteeHonestHalf r b.slot)
    (hLine : ∀ a jc, jc < j → EmittedAt r a jc →
      r.2.point.HonestAt (r.2.key a.signer) r.2.horizon → a.signer ∈ r.2.sel (.c1 a.slot) →
      b.slot ≤ a.slot → NodesComparable r ⟨P.root, .pending⟩ a.target)
    (hDomain : ∀ A : State (Fintype.card V), CastState r (r.2.key b.signer) j Q b A →
      let sp := params (Reads.atCut r (r.2.key b.signer) j)
      ∀ a d, (AC.walk sp A Q.frame Q.time false).1.tallies.head?.bind Tally.walkDomain =
        some (a, d) → ∀ y, Extends Q.frame ⟨Q.frame.F.root, .pending⟩ y →
          Extends Q.frame y ⟨P.root, .pending⟩ → d y) : BallotAbove r P.root b := by
  have hb : EmittedAt r b j := emittedAt_iff.mpr ⟨Q, hQ, hQb, hHon⟩
  have hcut : r.2.cutTime (j + 1) = Q.time := by
    obtain ⟨e, he, ht⟩ := cast_event r hv hQ hQb
    simp only [Model.Run.cutTime, he]; exact ht
  have hHon' := hcut ▸ hHon
  have hnet := hD.2.2.2.1.1
  have hF := fun F hFm hFr => (hFP F hFm hFr).trans hPX
  have hXbefore := regularConfirmation_before_successor hv hnc hnet hR hg hb hbs hjz
    hQ hQb hHon' hEarly hX hXr hxg hF
  obtain ⟨k, hkj, hPk, hk⟩ := slowCarry_ancestor_before_freeze hv hnc hPX hXbefore
  have hPj := fg_blocks_mono hv _ hkj hPk
  have hPB := relayedBlock_mem_castFrame hQ hQb hPj (fun F hFm hFr =>
    store_anc_of_held_anc (heldBlocks_coherent hv hnc)
      ((hFP F hFm hFr).mono honestBlocks_subset_held) (fg_blocks_mono hv _ (Nat.le_succ j) hPj))
  obtain ⟨A, hOwn, hKeep, hk, hSlot, hd, hJoined, hRoot, hWalk, hHeads', hPtc, hFrameBlocks,
    hKeyed, hEmit, hRec, hEnv', hObs', hDecl, -, hOrigins, -⟩ :=
      walkInput_of_head_cast_locks_own hv hQ hQb hHon'
  have hA : CastState r (r.2.key b.signer) j Q b A :=
    castState_iff.mpr ⟨hKeep, hk, hSlot, hd, hJoined, hRoot, hWalk, hHeads', hPtc, hFrameBlocks,
      hKeyed, hEmit, hRec, hEnv', hObs', hDecl⟩
  obtain ⟨hHeads, hBlocks, hEnv, hObs⟩ := hKeep
  obtain ⟨self, e, he, hm⟩ := hEmit
  obtain ⟨S, hCount, hS⟩ := regularMajority_in_successor hv hnc hD hR hiz hg hb hbs hjz hQ hQb
    hHeads hHeads' hBlocks hEnv hKeyed hSlot hEarly
    (fun _ _ h _ hB hBr _ hEntry => slowCarry_support_stamp hv hnc hR hX hXr hxg h hB hBr hEntry)
    hX hXr hF hExt ⟨_, hPB, rfl⟩
  obtain ⟨-, -, -, -, hTree, hRoot, hFmem, hAnch⟩ := castFrame_facts hv hQ hQb
  have hj := emittedAt_lt_length hv hb
  have hLocks := live_comparable_in_cast hv hnc hQ hQb hj hHon' (x := ⟨P.root, .pending⟩)
    ⟨eraseBlock P, hPB, rfl⟩ (A := A) (by
      intro old ho hexp _
      by_cases hs : old.slot ≤ s
      · have hComp := firstSuccessor_olderCastLocks_comparable hv hnc hD hl hf hQ hQb hHon
          (by omega) hjz (hls ▸ hs) (hSlot ▸ hexp) hLabels (by
            rcases hOrigins old ho with h | ⟨q', hq', hqs', -, ⟨y, hy, -⟩, -, -⟩
            · exact Or.inl h
            · exact Or.inr ⟨q', hq', hqs', y, hy⟩)
        have hBelow : RunExtends r ⟨P.root, .pending⟩ l.target := by
          refine ⟨P, hP, ?_⟩
          have hEq : l.target = ⟨P.root, l.target.status⟩ := by
            conv_lhs => rw [show l.target = ⟨l.target.root, l.target.status⟩ by cases l.target; rfl]
            rw [hPr]
          exact hEq ▸ (split_extends hP .pending l.target.status (by simp))
        rcases nodesComparable_iff.mp hComp with h | h
        · exact nodesComparable_iff.mpr (Or.inl (runExtends_trans hBelow h))
        · exact nodesComparable_of_common hv hnc hBelow h
      · apply slowCarry_higherCastLock_comparable hv hnc hQ hQb rfl hHon' hFhalf hLine hOwn
          (by omega)
        rcases hOrigins old ho with ⟨l₀, hl₀, hs₀, -, -, hp⟩ | ⟨q', hq', hs', -, hp, -, hPool⟩
        · exact Or.inl ⟨l₀, hl₀, hs₀, hp⟩
        · exact Or.inr ⟨q', hq', hs', hp, fun c hc => (hPool c (Finset.mem_union_right _ hc)).2⟩)
  let sp := params (Reads.atCut r (r.2.key b.signer) j)
  have hSlot' : (eraseBlock P).slot < sp.slot Q.time := by
    change P.slot < (params (Reads.atCut r (r.2.key b.signer) j)).slot Q.time
    omega
  exact ballotAbove_of_cast hv hnc hQ hQb hHon hP hPB rfl
    (AC.tryHead_carry_of_live_comparable (sp := sp) (A := A) (Φ := Q.frame) (t := Q.time)
      (b := eraseBlock P) hTree hRoot hFmem hPB hSlot'
      (hAnch _ ⟨_, hPB, rfl⟩)
      S hCount hS hLocks (hDomain A hA) hAnch
      (slowCarry_full_line_ready hv hQ hQb hHon (by omega) hkj hPk
        (by rwa [hbs, Nat.add_sub_cancel]) hEnv hObs) self e he b hm)

end Consensus.EpbsGoldilocks

end
