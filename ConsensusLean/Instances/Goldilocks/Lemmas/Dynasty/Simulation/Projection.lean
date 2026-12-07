module
public import ConsensusLean.Instances.Goldilocks.Dynasty.AsChainShape
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Node.Handlers

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

variable {P : Params} {A : NodeAC P} {R : Registry P.n}

/-- Forget registry bookkeeping, retaining the actual FG frame, AC and durable record. -/
def project (st : NodeState A R) : Goldilocks.NodeState A :=
  ⟨st.fg.toStore, st.ac, st.record⟩

theorem project_eq (st : NodeState A R) :
    project st = ⟨st.fg.toStore, st.ac, st.record⟩ := by rfl

/-- AC calls see exactly the dynasty store's frame; no FG transition is replaced. -/
theorem acCall_project (self : Fin P.n) (st : NodeState A R) (t : Time) (c : A.Call) :
    (project (Node.acCall self st t c).1, (Node.acCall self st t c).2) =
      Goldilocks.Node.acCall self (project st) t c := by rfl

theorem onMessage_project (self : Fin P.n) (st : NodeState A R) (t : Time) (m : A.Msg) :
    (project (Node.onMessage self st t m).1, (Node.onMessage self st t m).2) =
      Goldilocks.Node.onMessage self (project st) t m := by rfl

theorem onAttestation_project (st : NodeState A R) (a : FG.Att P.n) :
    (project (Node.onAttestation st a).1, (Node.onAttestation st a).2) =
      Goldilocks.Node.onAttestation (project st) a := by rfl

theorem restart_project (self : Fin P.n) (st : NodeState A R) (t : Time) :
    (project (Node.restart self st t).1, (Node.restart self st t).2) =
      Goldilocks.Node.restart self (project st) t := by rfl

theorem mkBlock_project (dg : Digest (List (FG.Att P.n)) A.Payload) (self : Fin P.n)
    (st : NodeState A R) (t : Time) (x : Nat) (H : A.Blk) (p : A.Payload) :
    Node.mkBlock dg self st t x H p =
      Goldilocks.Node.mkBlock dg self st.fg.toStore t x H p := by rfl

theorem attest_project (self : Fin P.n) (st : NodeState A R) (C : A.Blk) :
    (project (Node.attest self st C).1, (Node.attest self st C).2) =
      Goldilocks.Node.attest self (project st) C := by
  classical
  unfold Node.attest Goldilocks.Node.attest project
  dsimp only
  split <;> simp_all only

end Consensus.Goldilocks.Dynasty.Simulation

end
