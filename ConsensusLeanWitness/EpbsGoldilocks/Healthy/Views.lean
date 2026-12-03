module
public import ConsensusLeanWitness.EpbsGoldilocks.Healthy.Chain

@[expose] public section

/-! # Healthy kit: computable views on chain frames

Computable forms of the AC reads that the spec writes with classical decisions: stamps, pool
reads, declaration scores, the beacon lookup, the viable tree and the domain, on a chain frame.
Each `fooC` comes with `foo_eq`, so a concrete state is evaluated by the kernel. -/

namespace Consensus.EpbsGoldilocks.Healthy

open Goldilocks Goldilocks.AC

deriving instance DecidableEq for Declaration, PaymentEvidence, Header, Goldilocks.Block

/-- Close an equation between a classical definition and its computable copy: the two differ only
in their (subsingleton) decidability instances. -/
macro "inst_congr" : tactic =>
  `(tactic| first | rfl | (congr! <;> (try dsimp only) <;> (try congr!)) | (dsimp only; congr!))

/-- Close `if c then none else l.find? p = if c then none else l.find? q` where `p` and `q` decide
definitionally equal propositions with different instances. -/
macro "find_congr" : tactic =>
  `(tactic| (dsimp only; congr 1; congr 1; funext; exact decide_eq_decide.mpr Iff.rfl))

variable {n : Nat}

/-! ## Stamps, pools and declarations -/

/-- `State.stamp` with a decidable predicate. -/
def stampC {α : Type} (entries : List (α × Time)) (p : α → Prop) [DecidablePred p] : ETime :=
  entries.foldl (fun u e => if p e.1 then min u (ETime.of e.2) else u) ⊤

theorem stamp_eq {α : Type} (entries : List (α × Time)) (p : α → Prop) [DecidablePred p] :
    State.stamp entries p = stampC entries p := by
  unfold State.stamp stampC
  inst_congr

/-- `Pool.read` with standard instances. -/
def readC {α : Type} [DecidableEq α] (pool : Pool n α) (slot : Nat) (cut : ETime)
    (resolved : Ballot n α → ETime) : Declaration n α :=
  let held := ((pool.filter fun (v, t) => v.slot = slot ∧ ETime.of t < cut).map Prod.fst).toFinset
  ⟨held, held.filter fun v => resolved v < cut⟩

theorem read_eq {α : Type} [DecidableEq α] (pool : Pool n α) (slot : Nat) (cut : ETime)
    (resolved : Ballot n α → ETime) :
    pool.read slot cut resolved = readC pool slot cut resolved := by
  unfold Pool.read readC
  inst_congr

/-- `Declaration.participants` with standard instances. -/
def participantsC {α : Type} (d : Declaration n α) : Finset (Fin n) := d.held.image Ballot.signer

theorem participants_eq {α : Type} (d : Declaration n α) : d.participants = participantsC d := by
  unfold Declaration.participants participantsC
  inst_congr

/-- `Declaration.score` with a decidable positive set. -/
def scoreC {α : Type} [DecidableEq α] (d : Declaration n α) (positive : α → Prop)
    [DecidablePred positive] (wildcard : Bool := false) : Nat :=
  ((participantsC d).filter fun i =>
    let own := d.held.filter fun v => v.signer = i
    if 1 < own.card then wildcard = true
    else ∃ v ∈ own, v ∈ d.support ∧ positive v.target).card

theorem score_eq {α : Type} [DecidableEq α] (d : Declaration n α) (positive : α → Prop)
    [DecidablePred positive] (wildcard : Bool) :
    d.score positive wildcard = scoreC d positive wildcard := by
  unfold Declaration.score scoreC
  rw [participants_eq]
  inst_congr

/-- `Declaration.merge` with standard instances. -/
def mergeC {α : Type} [DecidableEq α] (base : Declaration n α) (slot : Nat)
    (decls : List (Declaration n α)) (verifiedAssigned resolved : Ballot n α → Prop)
    [DecidablePred verifiedAssigned] [DecidablePred resolved] : Declaration n α :=
  decls.foldl (fun acc d =>
    let backed := d.held.filter fun v => v.slot = slot ∧ verifiedAssigned v
    ⟨acc.held ∪ backed, acc.support ∪ ((backed ∩ d.support).filter resolved)⟩) base

theorem merge_eq {α : Type} [DecidableEq α] (base : Declaration n α) (slot : Nat)
    (decls : List (Declaration n α)) (verifiedAssigned resolved : Ballot n α → Prop)
    [DecidablePred verifiedAssigned] [DecidablePred resolved] :
    base.merge slot decls verifiedAssigned resolved =
      mergeC base slot decls verifiedAssigned resolved := by
  unfold Declaration.merge mergeC
  inst_congr

theorem stamp_congr {α : Type} (entries : List (α × Time)) {p q : α → Prop} (h : ∀ a, p a ↔ q a) :
    State.stamp entries p = State.stamp entries q := by
  rw [show p = q from funext fun a => propext (h a)]

instance (P : Envelope n) (B : Beacon n) (d : Nat → Nat) : Decidable (P.Binds B d) := by
  unfold Envelope.Binds; infer_instance

/-! ## Stamps and views of a state on a chain -/

variable (A : State n) (c : List (Beacon n)) (F : Beacon n) (hr : List Nat)

/-- `State.targetStamp`, computable. -/
def targetStampC (x : Node) : ETime :=
  let b := stampC A.blocks (fun B => B.root = x.root)
  if x.status = .full then max b (stampC A.envelopes fun p =>
    ∃ e ∈ A.blocks, e.1.root = x.root ∧ p.Binds e.1 id) else b

theorem targetStamp_eq (x : Node) : A.targetStamp x = targetStampC A x := by
  unfold State.targetStamp targetStampC
  rw [stamp_eq, stamp_congr A.envelopes (q := fun p => ∃ e ∈ A.blocks, e.1.root = x.root ∧
    p.Binds e.1 id) (fun p => ⟨fun ⟨B, t, h, h'⟩ => ⟨(B, t), h, h'⟩,
      fun ⟨⟨B, t⟩, h, h'⟩ => ⟨B, t, h, h'⟩⟩), stamp_eq]

/-- `State.headStamp`, computable. -/
def headStampC (v : HeadVote n) : ETime :=
  if ∃ B ∈ c, B.root = v.target.root ∧ B.slot ≤ v.slot ∧
      (B.slot = v.slot → v.target.status = .pending) then targetStampC A v.target else ⊤

theorem headStamp_eq (v : HeadVote n) :
    A.headStamp (chainFrame c F hr) v = headStampC A c v := by
  unfold State.headStamp headStampC
  rw [targetStamp_eq]
  inst_congr

/-- `State.ptcStamp`, computable. -/
def ptcStampC (v : PtcVote n) : ETime :=
  let bound := fun (B : Beacon n) => B ∈ c ∧ B.root = v.target.root ∧ B.slot ≤ v.slot ∧
    B.acPayload.bid.digest = v.target.digest
  let b := stampC A.blocks bound
  if v.target.yes then max b (stampC A.envelopes fun p => ∃ B ∈ c, bound B ∧ p.Binds B id) else b

theorem ptcStamp_eq (v : PtcVote n) :
    A.ptcStamp (chainFrame c F hr) v = ptcStampC A c v := by
  unfold State.ptcStamp ptcStampC
  simp only [mem_tree]
  rw [stamp_eq, stamp_congr A.envelopes (q := fun p => ∃ B ∈ c, (B ∈ c ∧ B.root = v.target.root ∧
    B.slot ≤ v.slot ∧ B.acPayload.bid.digest = v.target.digest) ∧ p.Binds B id)
    (fun p => ⟨fun ⟨B, h, h'⟩ => ⟨B, h.1, h, h'⟩, fun ⟨B, _, h, h'⟩ => ⟨B, h, h'⟩⟩), stamp_eq]

/-- `State.headView`, computable. -/
def headViewC (s : Nat) (cut : ETime) : Declaration n Node := readC A.heads s cut (headStampC A c)

theorem headView_eq (s : Nat) (cut : ETime) :
    A.headView (chainFrame c F hr) s cut = headViewC A c s cut := by
  unfold State.headView headViewC
  rw [read_eq]
  congr 1
  funext v
  exact headStamp_eq A c F hr v

/-- `State.ptcView`, computable. -/
def ptcViewC (s : Nat) (cut : ETime) : PtcDeclaration n := readC A.ptc s cut (ptcStampC A c)

theorem ptcView_eq (s : Nat) (cut : ETime) :
    A.ptcView (chainFrame c F hr) s cut = ptcViewC A c s cut := by
  unfold State.ptcView ptcViewC
  rw [read_eq]
  congr 1
  funext v
  exact ptcStamp_eq A c F hr v

end Consensus.EpbsGoldilocks.Healthy

end
