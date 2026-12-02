module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.Family
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.Store.Trace
public import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Cuts

public section

/-! # ePBS runs: the FG calls of the family handlers

The ePBS family calls the stock node handlers (`Node.onBlock`, `Node.onMessage`,
`Node.onAttestation`, the AC calls and the FG update) but keeps only their states. For the FG
trace of a run we record, for every family step, the FG calls it makes, in order (`ingestCalls`,
`retryCalls`, `processCalls`, `recordOwnCalls`, `actCalls`), and show that they form an FG chain
(`FGChain`: each call executes the FG on the state the earlier calls left) from the node's
`(Σ, Λ)` before the step to its `(Σ, Λ)` after it. -/

namespace Consensus.EpbsGoldilocks.FGProjection

open Goldilocks

variable {P : Goldilocks.Params} {ACP : Type}

/-- The FG calls `ℓs` of validator `v`, in order, from `s` to `s'`, each by `FGLabel.Step`. -/
inductive FGChain (v : Fin P.n) : FGState P ACP → List (FGLabel P ACP) → FGState P ACP → Prop
  | nil (s : FGState P ACP) : FGChain v s [] s
  | cons {s s₁ s' : FGState P ACP} {ℓ : FGLabel P ACP} {ℓs : List (FGLabel P ACP)} :
      FGLabel.Step v s ℓ s₁ → FGChain v s₁ ℓs s' → FGChain v s (ℓ :: ℓs) s'

namespace FGChain

variable {v : Fin P.n}

theorem append {s s₁ s₂ : FGState P ACP} {ℓs ℓs' : List (FGLabel P ACP)}
    (h : FGChain v s ℓs s₁) (h' : FGChain v s₁ ℓs' s₂) : FGChain v s (ℓs ++ ℓs') s₂ := by
  induction h with
  | nil => exact h'
  | cons hs _ ih => exact .cons hs (ih h')

theorem of_eq {s s' : FGState P ACP} (h : s = s') : FGChain v s [] s' := h ▸ .nil s

theorem of_start {s s₀ s' : FGState P ACP} {ℓs : List (FGLabel P ACP)} (hs : s = s₀)
    (h : FGChain v s ℓs s') : FGChain v s₀ ℓs s' := hs ▸ h

end FGChain

/-- The FG calls among the cuts of a node handler. -/
def fgCalls {A : NodeAC P} (cs : List (Cut A)) : List (FGLabel P A.Payload) :=
  cs.filterMap fun c => match c with
    | .fg ℓ => some ℓ
    | .ac _ => none

/-- The FG state of a node state. -/
abbrev fgPart {A : NodeAC P} (st : NodeState A) : FGState P A.Payload := (st.fg, st.record)

/-- The FG calls of a cut chain form an FG chain. -/
theorem fgChain_of_cutChain {A : NodeAC P} {self : Fin P.n} {t : Time} {st st' : NodeState A}
    {cs : List (Cut A)} (h : Node.CutChain self t st cs st') :
    FGChain self (fgPart st) (fgCalls cs) (fgPart st') := by
  induction h with
  | nil => exact .nil _
  | @cons st st₁ st' c cs hs _ ih =>
    cases c with
    | ac ℓ =>
      obtain ⟨-, -, hf, hr⟩ := hs
      change FGChain self (st.fg, st.record) (fgCalls cs) _
      rw [← hf, ← hr]
      exact ih
    | fg ℓ =>
      refine .cons ?_ ih
      cases ℓ with
      | block B acc =>
        cases acc with
        | true => exact Or.inl ⟨rfl, hs.2.1, hs.2.2.2⟩
        | false => obtain ⟨hn, rfl⟩ := hs; exact Or.inr ⟨rfl, hn, rfl⟩
      | attestation a =>
        obtain ⟨hf, -, hr⟩ := hs
        change (st₁.fg, st₁.record) = (st.fg.onAttestation a, st.record)
        rw [hf, hr]
      | attest C signed =>
        cases signed with
        | none =>
          obtain ⟨hn, rfl⟩ := hs
          refine ⟨rfl, ?_⟩
          dsimp only [fgPart]
          rw [hn]; exact ⟨rfl, rfl⟩
        | some a =>
          obtain ⟨hs', hf, -⟩ := hs
          refine ⟨hf, ?_⟩
          dsimp only [fgPart]
          rw [hs']; exact ⟨rfl, rfl⟩

section Chains

variable {P : Goldilocks.Params} {A : NodeAC P}

private def dg0 : Digest (List (FG.Att P.n)) A.Payload := fun _ _ _ _ _ => 0

theorem onBlock_fgChain (self : Fin P.n) (st : NodeState A) (t : Time) (B : A.Blk) :
    FGChain self (fgPart st) (fgCalls (Node.onBlock self st t B).2)
      (fgPart (Node.onBlock self st t B).1) :=
  fgChain_of_cutChain (Compose.exec_is_cut_chain (fun _ => self) dg0 self st t (.block B))

theorem onMessage_fgChain (self : Fin P.n) (st : NodeState A) (t : Time) (m : A.Msg) :
    FGChain self (fgPart st) (fgCalls (Node.onMessage self st t m).2)
      (fgPart (Node.onMessage self st t m).1) :=
  fgChain_of_cutChain (Compose.exec_is_cut_chain (fun _ => self) dg0 self st t (.message m))

theorem onAttestation_fgChain (self : Fin P.n) (st : NodeState A) (t : Time) (a : FG.Att P.n) :
    FGChain self (fgPart st) (fgCalls (Node.onAttestation st a).2)
      (fgPart (Node.onAttestation st a).1) :=
  fgChain_of_cutChain (Compose.exec_is_cut_chain (fun _ => self) dg0 self st t (.attestation a))

end Chains

/-! ## The FG calls of the family steps -/

namespace Calls

open Wire Consensus.EpbsGoldilocks.Family

variable {ep : EpbsParams} {p : Model.Public}

/-- The FG labels of the ePBS node of public parameters `p` (its clock does not depend on the key
beyond the positivity of `p.n`). -/
abbrev Label (ep : EpbsParams) (p : Model.Public) (hn : 0 < p.n) :=
  FGLabel (clock ep p hn).toParams (Header p.n)

/-- The FG state of a family node, at the clock of a fixed `hn : 0 < p.n` (so its type does not
depend on the node). -/
abbrev fgState (hn : 0 < p.n) (L : Local ep p) : FGState (clock ep p hn).toParams (Header p.n) :=
  (L.node.fg, L.node.record)

/-- The node's key, as a validator of the clock at `hn`. -/
def key' (hn : 0 < p.n) (L : Local ep p) : Fin (clock ep p hn).toParams.n := L.key

theorem fgState_cert (hn : 0 < p.n) {c : Prop} [Decidable c] (U : Local ep p)
    (x : List (Nat × PaymentEvidence p.n)) (y : List (Bid p.n × Nat)) :
    fgState hn (if c then {U with certificates := x, reservations := y} else U) = fgState hn U := by
  split <;> rfl

open Classical in
/-- The FG calls of `ingest L o ds`: those of the node handler it runs, if any. -/
noncomputable def ingestCalls (L : Local ep p) (o : Object p.n) (ds : List (Item p.n × Nat)) :
    List (Label ep p (Nat.zero_lt_of_lt L.key.isLt)) :=
  if o ∈ L.seen then [] else
  if futureSlot L o then [] else
  if missingDependency L o then [] else
  match o.msg with
  | .data (.ac m) => if authentic o m then
      fgCalls (Goldilocks.Node.onMessage L.key L.node L.time m).2 else []
  | .data (.fg a) => if o.auth = .signed a.val .fg ∧ a.WellFormed then
      fgCalls (Goldilocks.Node.onAttestation L.node a).2 else []
  | .data .forwarded => []
  | .item i => match o.auth, ds.lookup i with
    | .signed k (.proposer s), some digest =>
      let B := i.beacon ep.genesisRoot digest k
      let root := B.root
      if (L.node.fg.blocks root).isNone ∧ i.slot = s ∧ i.header.bid.slot = s ∧
          (∃ P, L.node.fg.blocks (parentRoot ep.genesisRoot i.parent) = some P ∧
            (i.header.parentPayload = none ∨
              i.header.parentPayload = some P.acPayload.bid.digest)) ∧
          (∀ a ∈ i.atts, a.WellFormed ∧ ∃ x ∈ o.parts,
            x.auth = .signed a.val .fg ∧ x.msg = .data (.fg a)) ∧
          (i.header.bid.builder = k ∨ Family.backed o.parts (.bid i.header.bid)) then
        let screened {α : Type} (msg : Ballot p.n α → Message p.n) (d : Declaration p.n α) :=
          let held := d.held.filter fun v => v.slot+1 = s ∧ Family.backed o.parts (msg v)
          (⟨held,d.support ∩ held⟩ : Declaration p.n α)
        let decl := (screened .head i.header.heads, screened .ptc i.header.payloads)
        let A := {L.node.ac with declarations := Function.update L.node.ac.declarations root decl}
        let L := {L with node := {L.node with ac := A}}
        fgCalls (Goldilocks.Node.onBlock L.key L.node L.time B).2
      else []
    | _,_ => []

/-- Admission makes exactly the FG calls `ingestCalls`. -/
theorem ingest_fgChain (hn : 0 < p.n) (L : Local ep p) (o : Object p.n)
    (ds : List (Item p.n × Nat)) :
    FGChain (key' hn L) (fgState hn L) (ingestCalls L o ds) (fgState hn (ingest L o ds)) := by
  classical
  by_cases hs : o ∈ L.seen
  · simp only [ingest, ingestCalls, hs, ↓reduceIte]
    exact .nil _
  by_cases hf : futureSlot L o
  · simp only [ingest, ingestCalls, hs, hf, ↓reduceIte]
    exact .nil _
  by_cases hmd : missingDependency L o
  · simp only [ingest, ingestCalls, hs, hf, hmd, ↓reduceIte]
    exact .nil _
  simp only [ingest, ingestCalls, hs, hf, hmd, ↓reduceIte]
  rcases hm : o.msg with i | (m | a | _) <;> try simp only []
  · rcases ha : o.auth with ⟨k, (_ | _ | s | _ | _ | _)⟩ | _ <;> (try simp only []) <;>
      try exact .nil _
    rcases hd : ds.lookup i with _ | d <;> (try simp only [])
    · exact .nil _
    split
    next h1 =>
      simp only [eq_true h1, ↓reduceIte]
      rw [fgState_cert]
      refine FGChain.of_start ?_ (onBlock_fgChain (A := epbsAC (params L)) L.key _ L.time _)
      rfl
    next h1 =>
      simp only [eq_false h1, ↓reduceIte]
      exact .nil _
  · by_cases hau : authentic o m
    · simp only [eq_true hau, ↓reduceIte]
      refine FGChain.of_start ?_ (onMessage_fgChain (A := epbsAC (params L)) L.key _ L.time _)
      rfl
    · simp only [eq_false hau, ↓reduceIte]
      exact .nil _
  · by_cases hau : o.auth = .signed a.val .fg ∧ a.WellFormed
    · simp only [eq_true hau, ↓reduceIte]
      refine FGChain.of_start ?_
        (onAttestation_fgChain (A := epbsAC (params L)) L.key _ L.time _)
      rfl
    · simp only [eq_false hau, ↓reduceIte]
      exact .nil _
  · exact .nil _

end Calls

end Consensus.EpbsGoldilocks.FGProjection

end
