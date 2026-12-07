module
public import ConsensusLean.Instances.Goldilocks.NodeAsChainShape
public import ConsensusLean.Instances.Goldilocks.Dynasty.Spec.Node.Handlers

/-! # Dynasty extension -/

@[expose] public section
namespace Consensus.Goldilocks.Dynasty.NodeAsChainShape

open Blocks Shape
open Goldilocks.NodeAsChainShape (WireCodec canonEvent parentRef rootOf blockOf)

variable {P : Params} {A : NodeAC P} {R : Registry P.n} {K I B S : Type}

/-- Dynasty-specific node access; the codec and publication policy remain shared. -/
structure Adapter (A : NodeAC P) (R : Registry P.n) (K I B S : Type) where
  self : S → Fin P.n
  node : S → Dynasty.NodeState A R
  now : S → Time
  setNode : S → Dynasty.NodeState A R → S
  setDue : S → Bool → S
  wake : S → Fin P.n → Time → S
  applyCuts : S → Option (ShapeObj P.n K I B) →
    (Dynasty.NodeState A R × List (Cut A)) → S
  relayIf : S → (c : Prop) → [Decidable c] → ShapeObj P.n K I B → S
  attest : S → Dynasty.NodeState A R → FG.Att P.n → S
  encodeAC : A.Payload → Nat
  sign : Fin P.n → Time → Bool
  /-- Record authenticated tests before the block handler, including failed quorums. -/
  noteBlock : S → NodeBlock P A.Payload → S

variable [DecidableEq I] (C : WireCodec A K I B) (D : Adapter A R K I B S)

open Classical in
/-- Dispatch the canonical object through the registry-indexed node. -/
noncomputable def processOne (hs : List (Header I × Nat)) (st : S)
    (o : ShapeObj P.n K I B) : S :=
  match canonEvent C hs o with
  | some (.block b) =>
      let r := Dynasty.Node.onBlock D.encodeAC (D.self st) (D.node st) (D.now st) b
      D.relayIf (D.applyCuts (D.noteBlock st b) none r)
        ((D.node st).fg.blocks b.root ≠ some b ∧ r.1.fg.blocks b.root = some b) o
  | some (.message m) =>
      D.applyCuts st (some o) (Dynasty.Node.onMessage (D.self st) (D.node st) (D.now st) m)
  | some (.attestation a) =>
      D.relayIf (D.applyCuts st none (Dynasty.Node.onAttestation (D.node st) a)) True o
  | _ => st

/-- Refused blocks stop traversal of their carried objects, as in the stock codec. -/
def Refuses (hs : List (Header I × Nat)) (st : S) (o : ShapeObj P.n K I B) : Prop :=
  Goldilocks.NodeAsChainShape.BlockShaped o ∧
    ∀ b, canonEvent C hs o = some (.block b) →
      P.slotOf (D.now st) < b.slot ∨ (D.node st).fg.onBlock D.encodeAC b = none

open Classical in
mutual
noncomputable def visit (hs : List (Header I × Nat)) :
    S → ShapeObj P.n K I B → S
  | st, .mk a m cs =>
      if Refuses C D hs st (.mk a m cs) then processOne C D hs st (.mk a m cs)
      else visitList hs (processOne C D hs st (.mk a m cs)) cs

noncomputable def visitList (hs : List (Header I × Nat)) :
    S → List (ShapeObj P.n K I B) → S
  | st, [] => st
  | st, c :: cs => visitList hs (visit hs st c) cs
end

/-- Receipt processing retains preorder and threads the state through carried objects. -/
noncomputable def process (st : S) (o : ShapeObj P.n K I B)
    (hs : List (Header I × Nat)) : S := visit C D hs st o

open Classical in
/-- Public clock tick, independent of proposal selection. -/
noncomputable def nodeTick (st : S) : S :=
  if P.IsPublic (D.now st) then
    let r := Dynasty.Node.acCall (D.self st) (D.node st) (D.now st) .tick
    D.setDue (D.applyCuts st none (r.1, [r.2])) (D.sign (D.self st) (D.now st))
  else st

/-- Read-only proposal supplies payloads; the engine supplies slot, input and digest. -/
noncomputable def propose (st : S) (_s : Slot) :
    S × Option (ParentRef × I × List (ShapeObj P.n K I B)) :=
  let node := D.node st
  let r := A.proposal node.ac node.fg.toStore.toFrame (D.now st)
  let st' := D.setNode st { node with ac := r.1 }
  match r.2 with
  | none => (st', none)
  | some (d, p) =>
      let atts := node.fg.toStore.proposalAttestations d.head
      (st', some (parentRef P.genesisRoot (some d.head.root), C.encode atts p, C.carried atts p))

/-- The own published header re-enters exactly the ordinary dynasty block handler. -/
noncomputable def recordBlock (st : S) (k : Fin P.n) (h : Header I)
    (hs : List (Header I × Nat)) : S :=
  match C.decode h.info, rootOf hs h with
  | some (atts, p), some d =>
      let b := blockOf (P := P) d h k atts p
      D.applyCuts (D.noteBlock st b) none
        (Dynasty.Node.onBlock D.encodeAC (D.self st) (D.node st) (D.now st) b)
  | _, _ => st

/-- Sign from the current source, preserving the stock late-release admission rule. -/
noncomputable def fgUpdate (st : S) : S :=
  let node := D.node st
  let r := A.toFG node.ac node.fg.toStore.toFrame (D.now st)
  let next := { node with ac := r.1 }
  let st' := D.setDue (D.setNode st next) false
  match r.2 with
  | none => st'
  | some b =>
      match next.fg.toStore.attest next.record (D.self st) b with
      | none => st'
      | some (a, record) => D.attest st' { next with record := record } a

/-- Restart preserves the entire registry-indexed FG state and publication envelope. -/
noncomputable def restore (k : Fin P.n) (st : S) (t : Time) : S :=
  D.setDue (D.applyCuts (D.wake st k t) none
    (Dynasty.Node.restart k (D.node st) t)) false

end Consensus.Goldilocks.Dynasty.NodeAsChainShape

end
