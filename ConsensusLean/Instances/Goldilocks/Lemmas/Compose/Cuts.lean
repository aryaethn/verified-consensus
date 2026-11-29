module
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Compose.Node
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Contract.Proposal

public section

/-! # Goldilocks Compose/AnyAC: the cuts of the handlers (C0.2 restart, C0.4, C0.5 cut law)

Every handler is a fixed sequence of component calls: the restart keeps `Σ` and `Λ`; a tick's
cuts are the AC's tick, the proposal cuts and the FG update cuts (C0.4); only a tick signs; and
the cuts of every handler form a `CutChain` (each AC cut executes the AC at the frame
`fg_to_ac(Σ)` and changes only `𝒜`, each FG cut executes its FG call). -/

namespace Consensus.Goldilocks.Compose

open Node

variable {P : Params} {A : NodeAC P} (proposer : Nat → Fin P.n)
  (dg : Digest (List (FG.Att P.n)) A.Payload) (self : Fin P.n)

/-- **C0.2, the restart half.** -/
theorem restart_keeps_fg : RestartKeepsFG (A := A) self :=
  fun _ _ => ⟨rfl, rfl, rfl⟩

/-! ### C0.4 -/

private theorem proposal_cuts (st : NodeState A) (t : Time) (x : Nat) :
    ProposalCuts proposer self t (tickStep proposer dg self st t x .proposal).2 := by
  simp only [tickStep]
  split_ifs with hp
  · refine Or.inr ⟨hp, ⟨.proposal, frame st, []⟩, rfl, ?_⟩
    split
    · exact Or.inl rfl
    · rename_i d p _
      refine Or.inr ?_
      simp only [proposeBlock, onBlock]
      split_ifs with hf
      · exact absurd hf (by simp [mkBlock])
      · refine ⟨mkBlock dg self (Node.acProposal st t).1.fg t x d.head p, rfl, rfl, ?_⟩
        split
        · exact Or.inl rfl
        · exact Or.inr ⟨_, rfl, rfl⟩
  · exact Or.inl ⟨hp, rfl⟩

private theorem update_cuts (st : NodeState A) (t : Time) (x : Nat) :
    UpdateCuts (tickStep proposer dg self st t x .fgUpdate).2 := by
  refine ⟨⟨.toFG, frame st, []⟩, rfl, ?_⟩
  simp only [tickStep]
  split
  · exact Or.inl rfl
  · rename_i C _
    simp only [attest]
    split
    · exact Or.inr (Or.inl ⟨C, rfl⟩)
    · exact Or.inr (Or.inr ⟨C, _, rfl⟩)

/-- **C0.4.** -/
theorem tick_order : TickOrder proposer dg self := by
  intro st t x fgDue
  cases fgDue
  · simp only [onTick, runSteps, tickSteps, Bool.false_eq_true, ↓reduceIte, List.foldl_cons,
      List.foldl_nil, List.nil_append]
    exact ⟨⟨.tick, frame st, _⟩, _, [], rfl, by rw [List.append_nil]; rfl,
      proposal_cuts proposer dg self _ t x, rfl⟩
  · simp only [onTick, runSteps, tickSteps, ↓reduceIte, List.foldl_cons, List.foldl_nil,
      List.nil_append]
    exact ⟨⟨.tick, frame st, _⟩, _, _, rfl, rfl, proposal_cuts proposer dg self _ t x,
      update_cuts proposer dg self _ t x⟩

/-! ### C0.5 (c), signing -/

/-- **C0.5 (c), signing.** -/
theorem signed_only_in_ticks : SignedOnlyInTicks proposer dg self := by
  intro st t e C a h
  cases e with
  | tick x fgDue =>
    cases fgDue
    · exfalso
      simp only [exec, onTick, runSteps, tickSteps, Bool.false_eq_true, ↓reduceIte,
        List.foldl_cons, List.foldl_nil, List.nil_append, List.mem_append] at h
      rcases h with h | h
      · simp [tickStep, acCall] at h
      · simp only [tickStep] at h
        split_ifs at h
        · split at h
          · simp [Node.acProposal_eq] at h
          · simp only [proposeBlock, onBlock] at h
            split_ifs at h
            · simp [Node.acProposal_eq] at h
            · split at h <;> simp [acCall, Node.acProposal_eq] at h
        · simp at h
    · exact ⟨x, rfl⟩
  | block B =>
    simp only [exec, onBlock, acCall] at h
    split_ifs at h
    · simp at h
    · split at h <;> simp at h
  | message m => simp [exec, onMessage, acCall] at h
  | attestation a' => simp [exec, onAttestation] at h
  | restart => simp [exec, restart, acCall] at h

/-! ### C0.5, the cut law -/

/-- Cut chains compose. -/
theorem chain_append {t : Time} {st st₁ st₂ : NodeState A} {cs cs' : List (Cut A)}
    (h : CutChain self t st cs st₁) (h' : CutChain self t st₁ cs' st₂) :
    CutChain self t st (cs ++ cs') st₂ := by
  induction h with
  | nil => exact h'
  | cons hs _ ih => exact .cons hs (ih h')

private theorem chain_single {t : Time} {st st' : NodeState A} {c : Cut A}
    (h : CutStep self t st c st') : CutChain self t st [c] st' :=
  .cons h (.nil _)

private theorem acCall_chain (st : NodeState A) (t : Time) (c : A.Call) :
    CutChain self t st [(acCall self st t c).2] (acCall self st t c).1 :=
  chain_single self ⟨rfl, rfl, rfl, rfl⟩

private theorem onBlock_chain (st : NodeState A) (t : Time) (B : A.Blk) :
    CutChain self t st (onBlock self st t B).2 (onBlock self st t B).1 := by
  unfold onBlock
  split_ifs with hf
  · exact .nil _
  · split
    · rename_i h
      exact chain_single self ⟨h, rfl⟩
    · rename_i fg' h
      exact .cons (st₁ := { st with fg := fg' }) ⟨Nat.le_of_not_lt hf, h, rfl, rfl⟩
        (acCall_chain self _ t _)

private theorem attest_chain (st : NodeState A) (t : Time) (C : A.Blk) :
    CutChain self t st (attest self st C).2 (attest self st C).1 := by
  unfold attest
  split
  · rename_i h
    exact chain_single self ⟨h, rfl⟩
  · rename_i a Λ' h
    exact chain_single self ⟨h, rfl, rfl⟩

/-- The cuts of a tick step form a cut chain. -/
theorem tickStep_chain (st : NodeState A) (t : Time) (x : Nat) (s : TickStep) :
    CutChain self t st (tickStep proposer dg self st t x s).2
      (tickStep proposer dg self st t x s).1 := by
  cases s with
  | acTick => exact acCall_chain self st t .tick
  | proposal =>
    simp only [tickStep]
    split_ifs
    · split
      · exact chain_single self ⟨rfl, rfl, rfl, rfl⟩
      · rename_i d p _
        exact .cons (st₁ := (Node.acProposal st t).1) ⟨rfl, rfl, rfl, rfl⟩
          (onBlock_chain self (Node.acProposal st t).1 t
            (mkBlock dg self (Node.acProposal st t).1.fg t x d.head p))
    · exact .nil _
  | fgUpdate =>
    simp only [tickStep]
    split
    · exact chain_single self ⟨rfl, rfl, rfl, rfl⟩
    · rename_i C _
      exact .cons (st₁ := (Node.acToFG st t).1) ⟨rfl, rfl, rfl, rfl⟩
        (attest_chain self (Node.acToFG st t).1 t C)

private theorem runSteps_chain (st : NodeState A) (t : Time) (x : Nat) (steps : List TickStep) :
    CutChain self t st (runSteps proposer dg self st t x steps).2
      (runSteps proposer dg self st t x steps).1 := by
  unfold runSteps
  suffices h : ∀ (acc : NodeState A × List (Cut A)), CutChain self t st acc.2 acc.1 →
      CutChain self t st (steps.foldl (fun acc step =>
        let r := tickStep proposer dg self acc.1 t x step; (r.1, acc.2 ++ r.2)) acc).2
        (steps.foldl (fun acc step =>
        let r := tickStep proposer dg self acc.1 t x step; (r.1, acc.2 ++ r.2)) acc).1 from
    h _ (.nil _)
  induction steps with
  | nil => exact fun _ h => h
  | cons s l ih =>
    intro acc h
    exact ih _ (chain_append self h (tickStep_chain proposer dg self _ t x s))

/-- **C0.5, the cut law.** -/
theorem exec_is_cut_chain : ExecIsCutChain proposer dg self := by
  intro st t e
  cases e with
  | tick x _ => exact runSteps_chain proposer dg self st t x _
  | block B => exact onBlock_chain self st t B
  | message m => exact acCall_chain self st t _
  | attestation a => exact chain_single self ⟨rfl, rfl, rfl⟩
  | restart => exact acCall_chain self st t _

/-- A block cut of a tick is a rooted, non-genesis proposal by the ticking key, after the AC cut. -/
theorem tick_block_cut_fields (st : NodeState A) (t : Time) (x : Nat) (fgDue : Bool)
    {b : A.Blk} {acc : Bool} {k : Nat}
    (hc : (exec proposer dg self st t (.tick x fgDue)).2[k]? = some (.fg (.block b acc))) :
    b.proposer = self ∧ b.RootOk dg ∧ b.parent ≠ none ∧ k ≠ 0 := by
  have hzero : k ≠ 0 := by
    intro h
    subst k
    cases fgDue <;> simp [exec, onTick, runSteps, tickSteps, tickStep, acCall] at hc
  have hm := List.mem_of_getElem? hc
  change Cut.fg (.block b acc) ∈ (onTick proposer dg self st t x fgDue).2 at hm
  have hprop : Cut.fg (.block b acc) ∈ (tickStep proposer dg self
      (tickStep proposer dg self st t x .acTick).1 t x .proposal).2 →
      b.proposer = self ∧ b.RootOk dg ∧ b.parent ≠ none ∧ k ≠ 0 := by
    intro hm
    simp only [tickStep] at hm
    split_ifs at hm
    · split at hm
      · simp [Node.acProposal_eq] at hm
      · simp only [proposeBlock, onBlock] at hm
        split_ifs at hm
        · simp [Node.acProposal_eq] at hm
        · split at hm <;> simp [acCall, Node.acProposal_eq] at hm <;>
            obtain ⟨rfl, _⟩ := hm <;> exact ⟨rfl, rfl, by simp [mkBlock], hzero⟩
    · simp at hm
  cases fgDue
  · simp only [onTick, runSteps, tickSteps, Bool.false_eq_true, ↓reduceIte, List.foldl_cons,
      List.foldl_nil, List.nil_append] at hm
    rcases List.mem_append.mp hm with hm | hm
    · simp [tickStep, acCall] at hm
    · exact hprop hm
  simp only [onTick, runSteps, tickSteps, ↓reduceIte, List.foldl_cons, List.foldl_nil,
    List.nil_append] at hm
  rcases List.mem_append.mp hm with hm | hm
  · rcases List.mem_append.mp hm with hm | hm
    · simp [tickStep, acCall] at hm
    · exact hprop hm
  · simp only [tickStep] at hm
    split at hm
    · simp [acToFG] at hm
    · simp only [attest, List.mem_cons, acToFG, reduceCtorEq, false_or] at hm
      split at hm <;> simp at hm

end Consensus.Goldilocks.Compose

end
