module
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Protocol

@[expose] public section

/-! # Waiting-builder economics

The spent bit of the ledger folded over the current read represents exactly one debit and
the corresponding credit at the reserved bid value. No global balance survives a reorg. -/

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] (ep : EpbsParams)

/-- Distinct exact HEAD signatures usable at the recipient's read. -/
noncomputable def heldHeads (r : (epbsSystem ep V).Run) (v : V) (t : Time)
    (B : Beacon (Fintype.card V)) :=
  let L := localAt ep r v t
  exactSigners B (r.2.sel (.c1 B.slot)) (fun w => Family.backed L.seen (.head w))
    (L.node.ac.headView (Goldilocks.Node.frame L.node) B.slot ⊤).support

/-- An exact signature has been disclosed in this execution, including inside another object. -/
def Disclosed (r : (epbsSystem ep V).Run) (m : Message (Fintype.card V)) : Prop :=
  ∃ v t o, (r.2.releases v o t ∨ r.2.receives v o t) ∧ Family.backed o.parts m

/-- A proposal observed directly or nested in a forwarded object, including a Byzantine
proposal delivered without any execution of the signer's local proposer duty. -/
def WireProposal (r : (epbsSystem ep V).Run) (B : Beacon (Fintype.card V)) : Prop := ∃ v t outer,
  (r.2.releases v outer t ∨ r.2.receives v outer t) ∧ ∃ o ∈ outer.parts, SignedProposal ep r o B

open Classical in
/-- All assigned keys whose exact signatures occur anywhere in the represented execution. -/
noncomputable def eventualKeys (r : (epbsSystem ep V).Run) (B : Beacon (Fintype.card V)) :=
  (r.2.sel (.c1 B.slot)).filter fun k => ∃ a : HeadVote (Fintype.card V), a.slot = B.slot ∧
    a.target.root = B.root ∧ a.signer = k ∧ Disclosed ep r (.head a)

/-- Waiting, external and honest throughout this run; G2 needs no network regime. -/
def Waiting (r : (epbsSystem ep V).Run) (B : Beacon (Fintype.card V)) : Prop :=
  B.acPayload.bid.builder ≠ B.proposer ∧
  ep.eager B.acPayload.bid.builder.val = false ∧
  Disclosed ep r (.bid B.acPayload.bid) ∧ B.slot = B.acPayload.bid.slot ∧
  r.2.point.HonestAt (r.2.key B.acPayload.bid.builder) r.2.horizon

/-- A transfer for this reservation, as opposed to a change in an unrelated balance. -/
def PaidOn (r : (epbsSystem ep V).Run) (v : V) (t : Time) (o : Output)
    (B : Beacon (Fintype.card V)) : Prop :=
  let i := ((epbsSystem ep V).trace r).endCut t
  (∃ status, OnChain ep r o v t B status) ∧
    B.acPayload.bid ∈ (Reads.ledger r v i o).spent

/-- Scope premise, not a persistence theorem: after receiving the proposal and until the
regular deadline each ready honest recipient keeps the proposal viable. -/
def RetainedViable (r : (epbsSystem ep V).Run) (B : Beacon (Fintype.card V)) (endTime : Time) :
    Prop :=
  ∀ v u, 4*r.1.ΔAC*B.slot ≤ u → u ≤ endTime → ReadyRead ep r v u →
    (∃ stamp ≤ u, (B, stamp) ∈ (localAt ep r v u).node.ac.blocks) →
    let Φ := Goldilocks.Node.frame (localAt ep r v u).node
    B ∈ Φ.viableTree Φ.tree

/-- Strict before-2Δ usable handoff to every awake honest PTC member. -/
def FastHop (r : (epbsSystem ep V).Run) (B : Beacon (Fintype.card V)) : Prop :=
  let t : Time := 4*r.1.ΔAC*B.slot
  ∀ k ∈ r.2.sel (.ptc B.slot), let v := r.2.key k
    HonestRead r v (t+2*r.1.ΔAC) → ∃ z, t ≤ z ∧ z < t+2*r.1.ΔAC ∧
      let L := localAt ep r v z
      B ∈ (Goldilocks.Node.frame L.node).tree ∧
      ReadyPayload B L.node.ac.holds L.node.ac.sampled id ∧
      releaseCount (r.2.sel (.c1 B.slot)).card ≤ (heldHeads ep r v z B).card

open Classical in
/-- Count honest releases at the duty against all distinct votes disclosed by the next split. -/
def PtcHonestMajority (r : (epbsSystem ep V).Run) (s : Nat) : Prop :=
  let t := 4*r.1.ΔAC*s+2*r.1.ΔAC
  let participants := (r.2.sel (.ptc s)).filter fun k =>
    ∃ a : PtcVote (Fintype.card V), a.slot = s ∧ a.signer = k ∧ ∃ w τ o, τ ≤ t+2*r.1.ΔAC ∧
      (r.2.releases w o τ ∨ r.2.receives w o τ) ∧ Family.backed o.parts (.ptc a)
  participants.card < 2*(participants.filter fun k => r.2.point.HonestAt (r.2.key k) t ∧
    ∃ a : PtcVote (Fintype.card V), a.slot = s ∧ a.signer = k ∧ ∃ o,
      r.2.releases (r.2.key k) o t ∧ o.msg = .data (.ac (.ptc a)) ∧ Wire.authentic o (.ptc a)).card

/-- G1: prompt reveal needs no successor block. FG finality is not asserted. -/
def WaitingRevealCanonicalFull : Prop := ∀ (r : (epbsSystem ep V).Run) avail,
  (epbsSystem ep V).Valid r →
  ¬ (epbsSystem ep V).Excuse r → Admissible ep r avail → ∀ candidate, WireProposal ep r candidate →
  let Δ := r.1.ΔAC
  let s := candidate.slot
  let bid := candidate.acPayload.bid
  let t : Time := 4*Δ*s
  let cutoff := t+Δ+min Δ (ep.builderDelay : Time)
  let builder := r.2.key bid.builder
  let R := releaseCount (r.2.sel (.c1 s)).card
  let eligible := fun (B : Beacon (Fintype.card V)) =>
    B.slot = s ∧ B.acPayload.bid = bid ∧ WireProposal ep r B
  let checks := Reads.releaseChecksAt r builder
  let qualifies := fun (q : Family.ReleaseCheck (Fintype.card V)) => q.slot = s ∧
    t ≤ q.time ∧ q.time ≤ cutoff ∧ R ≤ q.signers.card
  Waiting ep r candidate → AlignedStart ep r s → HeadFaultBound ep r s 5 (t+Δ) →
  (∃ i < r.2.events.length, ∃ q ∈ checks i, q.root = candidate.root ∧ qualifies q) →
  ∃ B, eligible B ∧ ∃ i j : Nat, ∃ q, (checks i)[j]? = some q ∧ q.root = B.root ∧ qualifies q ∧
    (∀ i' j' : Nat, ∀ c, i' < i ∨ (i' = i ∧ j' < j) → (checks i')[j']? = some c →
      ∀ C, eligible C → c.root = C.root → ¬ qualifies c) ∧ q.fired = true ∧
    (∃ P : Envelope (Fintype.card V), ∃ o ∈ r.2.releasesAt i, P.Binds B id ∧
      o.msg = .data (.ac (.envelope P)) ∧ Wire.authentic o (.envelope P)) ∧
  (RetainedViable ep r B (t+10*Δ) → PtcHonestMajority ep r s → FastHop ep r B →
    OptimisticFullRead ep r B ∧ ∀ v u, t+10*Δ ≤ u → ReadyRead ep r v u →
    FGDrained ep r (s+1) u → OnChain ep r .confirmed v u B .full ∧ PaidOn ep r v u .confirmed B)

/-- Key erasure: every disclosed signature by a then-honest key for this slot had already
been released by that key's owner by the vote deadline. It does not assert builder receipt. -/
def HeadKeysErased (r : (epbsSystem ep V).Run) (s : Nat) (deadline : Time) : Prop :=
  ∀ a : HeadVote (Fintype.card V), a.slot = s → r.2.point.HonestAt (r.2.key a.signer) deadline →
    Disclosed ep r (.head a) → ∃ o τ, τ ≤ deadline ∧ r.2.releases (r.2.key a.signer) o τ ∧
      Family.backed o.parts (.head a)

/-- Timely honest exact signatures are usable here by the cutoff, even at zero ingress delay. -/
def TimelyIngress (r : (epbsSystem ep V).Run) (B : Beacon (Fintype.card V)) (v : V)
    (deadline cutoff : Time) : Prop :=
  ∀ a : HeadVote (Fintype.card V), a.slot = B.slot → a.target.root = B.root →
    r.2.point.HonestAt (r.2.key a.signer) deadline → ∀ o τ, τ ≤ deadline →
    r.2.releases (r.2.key a.signer) o τ → Family.backed o.parts (.head a) →
    a.signer ∈ heldHeads ep r v cutoff B

/-- G2: synchronous honest-signature ingress only to the waiting builder, not global Healthy. -/
def WaitingNoReleaseNoCharge : Prop := ∀ (r : (epbsSystem ep V).Run), (epbsSystem ep V).Valid r →
  ¬ (epbsSystem ep V).Excuse r → ∀ B, WireProposal ep r B →
  let Δ := r.1.ΔAC
  let deadline : Time := 4*Δ*B.slot+Δ
  let cutoff := deadline+min Δ (ep.builderDelay : Time)
  let v := r.2.key B.acPayload.bid.builder
  let n := (r.2.sel (.c1 B.slot)).card
  let f := (((r.2.sel (.c1 B.slot)).map r.2.key.toEmbedding) ∩ r.2.faultyAt deadline).card
  Waiting ep r B → HeadKeysErased ep r B.slot deadline → 5*f < n →
  TimelyIngress ep r B v deadline cutoff →
  (∀ i < r.2.events.length, ∀ q ∈ Reads.releaseChecksAt r v i,
    q.time ≤ cutoff → q.slot = B.slot → q.root = B.root →
    q.signers.card < releaseCount n) →
  (¬ ∃ P : Envelope (Fintype.card V), P.Binds B id ∧ Disclosed ep r (.envelope P)) ∧
  (eventualKeys ep r B).card ≤ releaseCount n - 1 + f ∧ releaseCount n - 1 + f < paymentCount n ∧
  ∀ w u, HonestRead r w u → ∀ o, ¬ PaidOn ep r w u o B

/-- G3: an eligible carrier opportunity requires an honest canonical carrier with room and
evidence; it does not require the carrier to extend the original proposal. -/
def HonestProposerPaid : Prop := ∀ (r : (epbsSystem ep V).Run),
  (epbsSystem ep V).Valid r → ¬ (epbsSystem ep V).Excuse r →
  ∀ i B, Proposed ep r i B →
  let Δ := r.1.ΔAC
  let t : Time := 4*Δ*B.slot
  let cutoff := t+Δ+min Δ (ep.builderDelay : Time)
  let n := (r.2.sel (.c1 B.slot)).card
  ReadyRead ep r (r.2.key B.proposer) t → AlignedStart ep r B.slot →
  HeadFaultBound ep r B.slot 5 (t+Δ) →
  (∀ C, WireProposal ep r C → C.slot = B.slot → C = B) → B.proposer ≠ B.acPayload.bid.builder →
  B.acPayload.bid.value ≤ ep.collateral B.acPayload.bid.builder.val →
  ∀ receiver, HonestRead r receiver cutoff → TimelyIngress ep r B receiver (t+Δ) cutoff →
  ∀ j C, Proposed ep r j C → B.slot < C.slot → C.slot ≤ B.slot+2 →
  ReadyRead ep r (r.2.key C.proposer) (4*Δ*C.slot) →
  (∃ w z status, z ≤ t+14*Δ ∧ ReadyRead ep r w z ∧ OnChain ep r .confirmed w z C status) →
  (∀ a : HeadVote (Fintype.card V), a.slot = B.slot → a.target.root = B.root →
    r.2.point.HonestAt (r.2.key a.signer) (t+Δ) → ∀ o τ, τ ≤ t+Δ →
    r.2.releases (r.2.key a.signer) o τ → Family.backed o.parts (.head a) →
    Family.backed (Reads.atCut r (r.2.key C.proposer) j).seen (.head a)) →
  paymentCount n ≤ (eventualKeys ep r B).card ∧
    releaseCount n ≤ (heldHeads ep r receiver cutoff B).card ∧
    (Goldilocks.Node.frame (Reads.atCut r (r.2.key C.proposer) (j+1)).node).Anc B C ∧
    ∀ v u, t+14*Δ ≤ u → HonestRead r v u → FGDrained ep r (B.slot+1) u →
      PaidOn ep r v u .confirmed B

end Consensus.EpbsGoldilocks

end
