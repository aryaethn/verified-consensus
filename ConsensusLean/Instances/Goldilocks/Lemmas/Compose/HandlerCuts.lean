module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Cuts

public section

/-! # Delivery cuts and their originating events

Delivery consumers use cut shapes and the cut law, without depending on the labels' frames,
emissions or the executable handler branches. -/

namespace Consensus.Goldilocks.Node

variable {P : Params} {A : NodeAC P}

/-- A block is dropped as future, refused by the FG, or accepted and passed to the AC. -/
theorem onBlock_cuts (self : Fin P.n) (st : NodeState A) (t : Time) (B : A.Blk) :
    (P.slotOf t < B.slot ∧ onBlock self st t B = (st, [])) ∨
      (B.slot ≤ P.slotOf t ∧
        ((st.fg.onBlock B = none ∧ onBlock self st t B = (st, [.fg (.block B false)])) ∨
          ∃ fg', ∃ ℓ : ACLabel A, st.fg.onBlock B = some fg' ∧ ℓ.call = .block B ∧
            (onBlock self st t B).2 = [.fg (.block B true), .ac ℓ])) := by
  unfold onBlock
  split_ifs with hf
  · exact Or.inl ⟨hf, rfl⟩
  · refine Or.inr ⟨Nat.le_of_not_lt hf, ?_⟩
    split
    · rename_i h
      exact Or.inl ⟨h, rfl⟩
    · rename_i fg' h
      exact Or.inr ⟨fg', _, h, rfl, rfl⟩

/-- A message delivery makes exactly its AC call. -/
theorem onMessage_cuts (self : Fin P.n) (st : NodeState A) (t : Time) (m : A.Msg) :
    ∃ ℓ : ACLabel A, ℓ.call = .message m ∧ (onMessage self st t m).2 = [.ac ℓ] :=
  ⟨_, rfl, rfl⟩

/-- A restart makes exactly its AC call. -/
theorem restart_cuts (self : Fin P.n) (st : NodeState A) (t : Time) :
    ∃ ℓ : ACLabel A, ℓ.call = .restart ∧ (restart self st t).2 = [.ac ℓ] :=
  ⟨_, rfl, rfl⟩

/-- Every block cut in a delivery processes the delivered block. -/
theorem mem_onBlock_block (self : Fin P.n) (st : NodeState A) (t : Time) (B : A.Blk)
    {B' : A.Blk} {acc : Bool} (h : Cut.fg (.block B' acc) ∈ (onBlock self st t B).2) :
    B' = B := by
  rcases onBlock_cuts self st t B with ⟨_, he⟩ | ⟨_, ⟨_, he⟩ | ⟨_, ℓ, _, _, he⟩⟩ <;>
    simp_all

/-- The cuts of a block delivery obey the component cut law. -/
theorem onBlock_chain (self : Fin P.n) (st : NodeState A) (t : Time) (B : A.Blk) :
    CutChain self t st (onBlock self st t B).2 (onBlock self st t B).1 :=
  Compose.exec_is_cut_chain (fun _ => self) (fun _ _ _ _ _ => 0) self st t (.block B)

/-- The cuts of a message delivery obey the component cut law. -/
theorem onMessage_chain (self : Fin P.n) (st : NodeState A) (t : Time) (m : A.Msg) :
    CutChain self t st (onMessage self st t m).2 (onMessage self st t m).1 :=
  Compose.exec_is_cut_chain (fun _ => self) (fun _ _ _ _ _ => 0) self st t (.message m)

/-- The cuts of a restart obey the component cut law. -/
theorem restart_chain (self : Fin P.n) (st : NodeState A) (t : Time) :
    CutChain self t st (restart self st t).2 (restart self st t).1 :=
  Compose.exec_is_cut_chain (fun _ => self) (fun _ _ _ _ _ => 0) self st t .restart

/-- A single AC call obeys the component cut law. -/
theorem acCall_chain (self : Fin P.n) (st : NodeState A) (t : Time) (c : A.Call) :
    CutChain self t st [(acCall self st t c).2] (acCall self st t c).1 :=
  .cons (st₁ := (acCall self st t c).1) ⟨rfl, rfl, rfl, rfl⟩ (.nil _)

/-- Acceptance supplies a non-future slot and the post-delivery FG state. -/
theorem mem_onBlock_accepted (self : Fin P.n) (st : NodeState A) (t : Time) (B : A.Blk)
    (h : Cut.fg (.block B true) ∈ (onBlock self st t B).2) :
    B.slot ≤ P.slotOf t ∧ ∃ fg', st.fg.onBlock B = some fg' ∧
      (onBlock self st t B).1.fg = fg' := by
  rcases onBlock_cuts self st t B with ⟨_, he⟩ | ⟨ht, ⟨_, he⟩ | ⟨fg', ℓ, hf, _, he⟩⟩
  · simp_all
  · simp_all
  · have hc := onBlock_chain self st t B
    rw [he] at hc
    cases hc with
    | cons hs hc =>
      cases hc with
      | cons hs' hc =>
        cases hc
        exact ⟨ht, _, hs.2.1, hs'.2.2.1⟩

/-- A block delivery that did not accept leaves the whole node state unchanged. -/
theorem onBlock_eq_of_not_accepted (self : Fin P.n) (st : NodeState A) (t : Time) (B : A.Blk)
    (h : Cut.fg (.block B true) ∉ (onBlock self st t B).2) :
    (onBlock self st t B).1 = st := by
  rcases onBlock_cuts self st t B with ⟨_, he⟩ | ⟨_, ⟨_, he⟩ | ⟨_, ℓ, _, _, he⟩⟩ <;>
    simp_all

/-- The frame depends only on the FG component. -/
theorem frame_congr {st st' : NodeState A} (h : st.fg = st'.fg) : frame st = frame st' := by
  exact congrArg Store.toFrame h

end Consensus.Goldilocks.Node

namespace Consensus.Goldilocks.Compose

open Node

variable {P : Params} {A : NodeAC P}

/-- A cut identifies its delivery event, or belongs to the tick pipeline. -/
theorem event_of_mem_exec (proposer : Nat → Fin P.n)
    (dg : Digest (List (FG.Att P.n)) A.Payload) (self : Fin P.n)
    (st : NodeState A) (t : Time) (e : Event A) {c : Cut A}
    (h : c ∈ (exec proposer dg self st t e).2) :
    match c with
    | .fg (.attestation a) => e = .attestation a
    | .fg (.block B _) => e = .block B ∨ ∃ x due, e = .tick x due
    | .fg (.attest _ _) => ∃ x due, e = .tick x due
    | .ac ℓ => match ℓ.call with
      | .message m => e = .message m
      | .restart => e = .restart
      | .block B => e = .block B ∨ ∃ x due, e = .tick x due
      | .tick | .proposal | .toFG => ∃ x due, e = .tick x due := by
  cases e with
  | tick x due =>
    obtain ⟨ℓ, pc, uc, hl, he, hp, hu⟩ := tick_order proposer dg self st t x due
    change c ∈ (onTick proposer dg self st t x due).2 at h
    rw [he] at h
    rcases hp with ⟨_, rfl⟩ | ⟨_, ℓp, hlp, rfl | ⟨B, _, _, rfl | ⟨ℓb, hlb, rfl⟩⟩⟩ <;>
      cases due <;> simp only [Bool.false_eq_true, ↓reduceIte] at hu
    all_goals
      first
      | subst uc
      | rcases hu with ⟨ℓu, hlu, rfl | ⟨C, rfl⟩ | ⟨C, a, rfl⟩⟩
    all_goals
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil,
        false_or, or_false, or_assoc] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp_all
  | block B =>
    change c ∈ (onBlock self st t B).2 at h
    rcases onBlock_cuts self st t B with ⟨_, he⟩ | ⟨_, ⟨_, he⟩ | ⟨_, ℓ, _, hl, he⟩⟩
    · rw [he] at h
      cases h
    · simp only [he, List.mem_singleton] at h
      subst c
      exact Or.inl rfl
    · simp only [he, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> simp_all
  | message m =>
    obtain ⟨ℓ, hl, he⟩ := onMessage_cuts self st t m
    change c ∈ (onMessage self st t m).2 at h
    rw [he, List.mem_singleton] at h
    subst c
    simp [hl]
  | attestation a =>
    simp only [exec, onAttestation, List.mem_singleton] at h
    subst c
    rfl
  | restart =>
    obtain ⟨ℓ, hl, he⟩ := restart_cuts self st t
    change c ∈ (restart self st t).2 at h
    rw [he, List.mem_singleton] at h
    subst c
    simp [hl]

end Consensus.Goldilocks.Compose

end
