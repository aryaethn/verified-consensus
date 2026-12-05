module
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Dynasty.Store

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

variable {P : Params} {A : NodeAC P} {R : Registry P.n}
  (encode : A.Payload → Nat) (acp₀ : A.Payload)

/-- Dynasty admission, unlike stock FG reachability, follows the registry-indexed handler. -/
theorem onBlock_reachable (self : Fin P.n) (st : NodeState A R) (t : Time) (B : A.Blk)
    (h : Store.Reachable encode acp₀ st.fg) :
    Store.Reachable encode acp₀ (Node.onBlock encode self st t B).1.fg := by
  classical
  unfold Node.onBlock
  split
  · exact h
  · split
    · exact h
    · rename_i fg' he
      exact h.tail (Or.inl ⟨B, he⟩)

/-- Attestation admission is the other constructor of dynasty store reachability. -/
theorem onAttestation_reachable (st : NodeState A R) (a : FG.Att P.n)
    (h : Store.Reachable encode acp₀ st.fg) :
    Store.Reachable encode acp₀ (Node.onAttestation st a).1.fg :=
  h.tail (Or.inr ⟨a, rfl⟩)

/-- Shared AC operations do not alter the dynasty store. -/
theorem acCall_fg (self : Fin P.n) (st : NodeState A R) (t : Time) (c : A.Call) :
    (Node.acCall self st t c).1.fg = st.fg := by
  rfl

theorem onMessage_fg (self : Fin P.n) (st : NodeState A R) (t : Time) (m : A.Msg) :
    (Node.onMessage self st t m).1.fg = st.fg := by
  rfl

theorem restart_fg (self : Fin P.n) (st : NodeState A R) (t : Time) :
    (Node.restart self st t).1.fg = st.fg := by
  rfl

end Consensus.Goldilocks.Dynasty.Simulation

end
