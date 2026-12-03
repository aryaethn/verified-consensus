module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.CallLog
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.Reads
public import Mathlib.Order.Lattice.Nat

@[expose] public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] (r : (epbsSystem ep V).Run)

/-- Event `k` ends at cut `k+1`, not cut `k`. Predicates of actual calls bound `k`. -/
noncomputable def evtTime (k : Nat) := r.2.cutTime (k+1)

def IsCall (y : V) (k : Nat) := k < r.2.events.length ∧ eventLog r y k ≠ []

def CallAt (y : V) (k : Nat) (c : Goldilocks.Cut (epbsAC (Family.params (Reads.atCut r y k)))) :=
  k < r.2.events.length ∧ ∃ e ∈ eventLog r y k, e.cut = c

def RestartAt (y : V) (k : Nat) := ∃ ℓ, CallAt r y k (.ac ℓ) ∧ ℓ.call = .restart

def AcceptAt (y : V) (k : Nat) (B : Beacon (Fintype.card V)) := CallAt r y k (.fg (.block B true))

def BlockCallAt (y : V) (k : Nat) (B : Beacon (Fintype.card V)) :=
  ∃ acc, CallAt r y k (.fg (.block B acc))

def OwnBlockAt (y : V) (k : Nat) (B : Beacon (Fintype.card V)) :=
  k < r.2.events.length ∧ ∃ e ∈ eventLog r y k, ∃ o i s acc,
    e.origin = .own (some (.propose s)) o true ∧ o.msg = .item i ∧
    i.beacon ep.genesisRoot (r.2.hash i) (r.2.ownKey y) = B ∧ e.cut = .fg (.block B acc)

def SignAt (y : V) (k : Nat) (a : Goldilocks.FG.Att (Fintype.card V)) :=
  ∃ B, CallAt r y k (.fg (.attest B (some a)))

def AttCallAt (y : V) (k : Nat) (a : Goldilocks.FG.Att (Fintype.card V)) :=
  CallAt r y k (.fg (.attestation a))

def ProcessAttAt (y : V) (k : Nat) (a : Goldilocks.FG.Att (Fintype.card V)) :=
  AttCallAt r y k a ∨ ∃ B, AcceptAt r y k B ∧ a ∈ B.fgPayload

def MsgCallAt (y : V) (k : Nat) (m : Message (Fintype.card V)) :=
  ∃ ℓ, CallAt r y k (.ac ℓ) ∧ (ℓ.call = .message m ∨ ∃ em ∈ ℓ.emits, em.msg = m)

def Networked {n} : Message n → Prop
  | .head _ | .ptc _ | .bid _ | .envelope _ => True
  | .observation _ => False

def SendOrAdmitAt (x : V) (k : Nat) (m : Message (Fintype.card V)) :=
  Networked m ∧ k < r.2.events.length ∧ ∃ e ∈ eventLog r x k, ∃ ℓ, e.cut = .ac ℓ ∧
    ((∃ em ∈ ℓ.emits, em.msg = m) ∨ (ℓ.call ≠ .restart ∧
      let ac := epbsAC (Family.params (Reads.atCut r x k))
      ¬ ac.holdsMsg e.acPre m ∧ ac.holdsMsg e.acPost m))

open Classical in
noncomputable def lastRestart (y : V) (k : Nat) : Option Time :=
  ((List.range (k+1)).filter (fun j => decide (RestartAt r y j))).getLast?.map (evtTime r)

noncomputable def deadline (y : V) (k : Nat) (τ δ : Time) :=
  (lastRestart r y k).elim τ (fun w => max τ w) + δ

def HonestBlocks : Set (Beacon (Fintype.card V)) := {B | ∃ y i t, i ≤ r.2.events.length ∧
  0 ≤ t ∧ (∀ k < i, evtTime r k ≤ t) ∧ r.2.point.HonestAt y t ∧
  B ∈ (Reads.atCut r y i).node.fg.tree}

/-- Synchrony of actual processing through `z`, assumed independently of raw delivery.
Ancestry uses the receiver's pre-event `F`; an earlier call in the same event may advance it. -/
structure NetService (g z : Time) : Prop where
  deltaF : 0 < r.1.ΔFG
  message : ∀ x i m, r.2.point.HonestAt x (evtTime r i) → SendOrAdmitAt r x i m →
    ∀ y j, r.2.point.HonestAt y (evtTime r j) → IsCall r y j → evtTime r j ≤ z →
      deadline r y j (max (evtTime r i) g) r.1.ΔAC ≤ evtTime r j →
      ∃ k ≤ j, (MsgCallAt r y k m ∨ (epbsAC (Family.params (Reads.atCut r y k))).holdsMsg
        (Reads.atCut r y k).node.ac m) ∧ evtTime r k < deadline r y k (max (evtTime r i) g) r.1.ΔAC
  block : ∀ x i B, r.2.point.HonestAt x (evtTime r i) → (AcceptAt r x i B ∨ OwnBlockAt r x i B) →
    ∀ y j, r.2.point.HonestAt y (evtTime r j) → IsCall r y j → evtTime r j ≤ z →
      deadline r y j (max (evtTime r i) g) r.1.ΔAC ≤ evtTime r j →
      Goldilocks.Anc (HonestBlocks r) (Reads.atCut r y j).node.fg.F B →
      ∃ k ≤ j, AcceptAt r y k B ∧ evtTime r k < deadline r y k (max (evtTime r i) g) r.1.ΔAC
  signedRow : ∀ x i a, r.2.point.HonestAt x (evtTime r i) → SignAt r x i a →
    ∀ y j, r.2.point.HonestAt y (evtTime r j) → IsCall r y j → evtTime r j ≤ z →
      deadline r y j (max (evtTime r i) g) r.1.ΔFG ≤ evtTime r j →
      ∃ k ≤ j, ProcessAttAt r y k a ∧ evtTime r k < deadline r y k (max (evtTime r i) g) r.1.ΔFG

/-- Post-GST relay through `z` is an instance of the block row, not another premise. -/
theorem NetService.relay {g z} (h : NetService r g z) {x i B}
    (hx : r.2.point.HonestAt x (evtTime r i))
    (hb : AcceptAt r x i B) (_hg : g ≤ evtTime r i) {y j} (hy : r.2.point.HonestAt y (evtTime r j))
    (hc : IsCall r y j) (hz : evtTime r j ≤ z)
    (hd : deadline r y j (max (evtTime r i) g) r.1.ΔAC ≤ evtTime r j)
    (ha : Goldilocks.Anc (HonestBlocks r) (Reads.atCut r y j).node.fg.F B) :
    ∃ k ≤ j, AcceptAt r y k B ∧ evtTime r k < deadline r y k (max (evtTime r i) g) r.1.ΔAC :=
  h.block x i B hx (Or.inl hb) y j hy hc hz hd ha

def resetCut (g : Time) : Time := 4*r.1.ΔAC*(((max g 0)/(4*r.1.ΔAC)).toNat + 3 : Nat)

noncomputable def resetHeight (g : Time) := sSup {h | ∃ y, r.2.point.HonestAt y (resetCut r g) ∧
  (Reads.atCut r y (((epbsSystem ep V).trace r).endCut (resetCut r g))).node.fg.hmax = h}

def IsReset (g a : Time) :=
  (∃ y k att, r.2.point.HonestAt y (max (resetCut r g) (evtTime r k)) ∧ SignAt r y k att ∧
    att.h = resetHeight r g + 1 ∧ evtTime r k = a) ∧
  ∀ y k att, r.2.point.HonestAt y (max (resetCut r g) (evtTime r k)) → SignAt r y k att →
    att.h = resetHeight r g + 1 → a ≤ evtTime r k

def FirstEventFrom (j : Nat) (t : Time) :=
  j < r.2.events.length ∧ t ≤ evtTime r j ∧ ∀ k < j, evtTime r k < t

def CatchRun (g κ : Time) := ∀ x i B, r.2.point.HonestAt x (evtTime r i) → AcceptAt r x i B →
  evtTime r i < max g 0 → ∀ y j, r.2.point.HonestAt y (max g 0 + κ) →
    FirstEventFrom r j (max g 0 + κ) →
    Goldilocks.Anc (HonestBlocks r) (Reads.atCut r y j).node.fg.F B → ∃ k < j, AcceptAt r y k B

end Consensus.EpbsGoldilocks

end
