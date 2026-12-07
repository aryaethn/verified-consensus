module
public import ConsensusLean.Instances.Goldilocks.Spec.Node.Handlers
public import ConsensusLean.Instances.Goldilocks.Dynasty.Spec.Node.State
public import ConsensusLean.Instances.Goldilocks.Dynasty.Spec.FG.Store.Handlers
public import ConsensusLean.Instances.Goldilocks.Dynasty.Spec.Block

/-! # Dynasty extension -/

@[expose] public section
namespace Consensus.Goldilocks.Dynasty.Node

variable {P : Params} {A : NodeAC P} {R : Registry P.n}

/-- Dynasty block delivery uses the registry-indexed FG handler and then the unchanged
AC handler with the post-acceptance frame. Future blocks consume no quorum tests. -/
noncomputable def onBlock (encode : A.Payload → Nat) (self : Fin P.n)
    (st : NodeState A R) (t : Time) (B : A.Blk) :
    NodeState A R × List (Cut A) :=
  if P.slotOf t < B.slot then (st, [])
  else
    match st.fg.onBlock encode B with
    | none => (st, [.fg (.block B false)])
    | some fg' =>
        let r := acCall self { st with fg := fg' } t (.block B)
        (r.1, [.fg (.block B true), r.2])

/-- Authenticated tests of this delivery, including failures, read from the same
pre-state as `onBlock`; outer admission failures yield the empty list. -/
noncomputable def blockTests (encode : A.Payload → Nat) (st : NodeState A R)
    (t : Time) (B : A.Blk) : List (QuorumTest P.n) :=
  if P.slotOf t < B.slot then [] else st.fg.blockTests encode B

/-- Pool admission preserves the configuration and certificate archives. -/
def onAttestation (st : NodeState A R) (a : FG.Att P.n) : NodeState A R × List (Cut A) :=
  ({ st with fg := { st.fg with toStore := st.fg.toStore.onAttestation a } },
    [.fg (.attestation a)])

/-- An AC message changes only the shared AC state. -/
noncomputable def onMessage (self : Fin P.n) (st : NodeState A R) (t : Time) (m : A.Msg) :
    NodeState A R × List (Cut A) :=
  let r := acCall self st t (.message m)
  (r.1, [r.2])

/-- A restart preserves all dynasty state and the durable validator record. -/
noncomputable def restart (self : Fin P.n) (st : NodeState A R) (t : Time) :
    NodeState A R × List (Cut A) :=
  let r := acCall self st t .restart
  (r.1, [r.2])

/-- Honest proposals carry exactly the engine input, unchanged. -/
noncomputable def mkBlock (dg : Digest (List (FG.Att P.n)) A.Payload) (self : Fin P.n)
    (st : NodeState A R) (t : Time) (x : Nat) (H : A.Blk) (p : A.Payload) : A.Blk :=
  let atts := st.fg.toStore.proposalAttestations H
  ⟨dg (some H.root) (P.slotOf t) x atts p, some H.root, P.slotOf t, self, x, atts, p⟩

/-- FG signing uses the unchanged stock validator record and the source's entry state. -/
def attest (self : Fin P.n) (st : NodeState A R) (C : A.Blk) :
    NodeState A R × List (Cut A) :=
  match st.fg.toStore.attest st.record self C with
  | none => (st, [.fg (.attest C none)])
  | some (a, record) => ({ st with record := record }, [.fg (.attest C (some a))])

/-- The trusted dynasty tick has the stock order: AC tick, proposal, then FG signing.
The own block runs through the same registry-indexed handler as a received block. -/
noncomputable def onTick (encode : A.Payload → Nat) (proposer : Nat → Fin P.n)
    (dg : Digest (List (FG.Att P.n)) A.Payload) (self : Fin P.n)
    (st : NodeState A R) (t : Time) (x : Nat) (fgDue : Bool) :
    NodeState A R × List (Cut A) :=
  let tick := acCall self st t .tick
  let proposal : NodeState A R × List (Cut A) :=
    if 0 < P.slotOf t ∧ t = P.slotTime (P.slotOf t) ∧ proposer (P.slotOf t) = self then
      let Φ := tick.1.fg.toStore.toFrame
      let r := A.proposal tick.1.ac Φ t
      let st' := { tick.1 with ac := r.1 }
      let cuts := [tick.2, Cut.ac ⟨.proposal, Φ, []⟩]
      match r.2 with
      | none => (st', cuts)
      | some (d, p) =>
          let own := onBlock encode self st' t (mkBlock dg self st' t x d.head p)
          (own.1, cuts ++ own.2)
    else (tick.1, [tick.2])
  if fgDue then
    let Φ := proposal.1.fg.toStore.toFrame
    let r := A.toFG proposal.1.ac Φ t
    let st' := { proposal.1 with ac := r.1 }
    let cuts := proposal.2 ++ [Cut.ac ⟨.toFG, Φ, []⟩]
    match r.2 with
    | none => (st', cuts)
    | some C =>
        let signed := attest self st' C
        (signed.1, cuts ++ signed.2)
  else proposal

/-- Dispatch of actual node events; stock event and cut types are shared. -/
noncomputable def exec (encode : A.Payload → Nat) (proposer : Nat → Fin P.n)
    (dg : Digest (List (FG.Att P.n)) A.Payload) (self : Fin P.n)
    (st : NodeState A R) (t : Time) : Goldilocks.Node.Event A →
    NodeState A R × List (Cut A)
  | .tick x fgDue => onTick encode proposer dg self st t x fgDue
  | .block B => onBlock encode self st t B
  | .message m => onMessage self st t m
  | .attestation a => onAttestation st a
  | .restart => restart self st t

end Consensus.Goldilocks.Dynasty.Node

end
