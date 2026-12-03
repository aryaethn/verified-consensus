module
public import ConsensusLeanWitness.EpbsGoldilocks.Healthy.Duty

@[expose] public section

/-! # Healthy kit: admitting a block

`ingest_item`: a new signed item whose admission checks pass and whose FG acceptance is known
(`S.fg.onBlock B = some fg'`, with the new frame a chain frame) is admitted by `blockS`: the
declarations it carries are screened, the store becomes `fg'`, the AC runs `on_block`, and the
payment evidence it carries is recorded. -/

namespace Consensus.EpbsGoldilocks.Healthy

open Goldilocks Model

deriving instance DecidableEq for Message, Wire.Item, Wire.Body

instance decItemH : DecidableEq (Wire.Item N) := inferInstance
instance decBodyH : DecidableEq (Wire.Body N) := inferInstance

/-- Decidable equality of objects from the derived instances, not the family's classical ones. -/
instance decObj : DecidableEq Obj :=
  @Obj.instDecidableEq N Role (Wire.Item N) (Wire.Body N) instDecidableEqRole decItemH decBodyH

noncomputable instance : DecidableEq PH.Object := decObj

instance (o : Obj) (m : Message N) : Decidable (Wire.authentic o m) := by
  cases m <;> unfold Wire.authentic <;> infer_instance


/-- The carried part backs the message, decidably. -/
def backedC (parts : List Obj) (m : Message N) : Prop :=
  ∃ x ∈ parts, x.msg = .data (.ac m) ∧ Wire.authentic x m

instance (parts : List Obj) (m : Message N) : Decidable (backedC parts m) := by
  unfold backedC; infer_instance

theorem backed_iff (parts : List Obj) (m : Message N) : Family.backed parts m ↔ backedC parts m :=
  Iff.rfl

/-- `backedC` on the parts of `o`, by structural recursion (`anyPart`). -/
def backedO (o : Obj) (m : Message N) : Bool :=
  anyPart (fun x => decide (x.msg = .data (.ac m) ∧ Wire.authentic x m)) o

theorem backedO_iff (o : Obj) (m : Message N) : backedO o m = true ↔ backedC o.parts m := by
  unfold backedO backedC
  rw [anyPart_iff]
  simp only [decide_eq_true_eq]

/-- The declaration a proposal of slot `s` carries, screened against its carried parts. -/
def screenC {α : Type} [DecidableEq α] (s : Nat) (keep : Ballot N α → Prop) [DecidablePred keep]
    (d : Declaration N α) : Declaration N α :=
  let held := d.held.filter fun v => v.slot + 1 = s ∧ keep v
  ⟨held, d.support ∩ held⟩

/-- The AC state after `on_block` of `B` at the current time, on the new chain frame. -/
noncomputable def acBlock (S : Sym) (A : State spH.n) (B : Blk) (c : List Blk) (F : Blk)
    (hr : List Nat) : State spH.n × List (AC.Em spH) :=
  let A := eraseState A
  let B := eraseBlock B
  let U := if ∃ e ∈ A.blocks, e.1.root = B.root then A else
    {A with blocks := (B, S.time) :: A.blocks}
  tryHeadC spH (optimisticC spH U c F hr S.time) c F hr S.time S.key

open Classical in
/-- The node after recording a new item and its screened declarations, as the spec writes it. -/
noncomputable def S1 (S : Sym) (o : Obj) (i : Wire.Item N) (s d : Nat) (k : Fin N) : Sym :=
  let held := i.header.heads.held.filter fun v => v.slot + 1 = s
  let decl : Declaration N Node := ⟨held, i.header.heads.support ∩ held⟩
  { seeS S o with
    ac := { S.ac with
      declarations := Function.update S.ac.declarations (i.beacon 0 d k).root decl } }

open Classical in
/-- The payment evidence a new block carries, as the spec records it. -/
noncomputable def certsK (o : Obj) (i : Wire.Item N) (root : Nat) :
    List (Nat × PaymentEvidence N) :=
  i.header.paymentEvidence.filterMap fun e => some (root,
    ({e with votes := e.votes.filter fun w => Family.backed o.parts (.head w)} : PaymentEvidence N))

/-- `S1`, computable. -/
noncomputable def S1C (S : Sym) (o : Obj) (i : Wire.Item N) (s d : Nat) (k : Fin N) : Sym :=
  let decl := screenC s (fun _ => True) i.header.heads
  { seeS S o with
    ac := { S.ac with
      declarations := Function.update S.ac.declarations (i.beacon 0 d k).root decl } }

theorem S1_eq (S : Sym) (o : Obj) (i : Wire.Item N) (s d : Nat) (k : Fin N) :
    S1 S o i s d k = S1C S o i s d k := by
  unfold S1 S1C screenC
  simp only [and_true]

/-- `certsK`, computable. -/
def certsC (o : Obj) (i : Wire.Item N) (root : Nat) : List (Nat × PaymentEvidence N) :=
  i.header.paymentEvidence.filterMap fun e => some (root,
    ({e with votes := e.votes.filter fun w => backedO o (.head w)} :
      PaymentEvidence N))

theorem certsK_eq (o : Obj) (i : Wire.Item N) (root : Nat) : certsK o i root = certsC o i root := by
  unfold certsK certsC
  simp [backed_iff, ← backedO_iff]

/-- Admission of a new block from item `i` (digest `d`, signer `k`, slot `s`), signed by `o`,
with new store `fg'` and frame. -/
noncomputable def blockS (S : Sym) (o : Obj) (i : Wire.Item N) (s d : Nat) (k : Fin N)
    (fg' : StoreH) (c : List Blk) (hr : List Nat) (F : Blk) : Sym :=
  let T := S1C S o i s d k
  let r := acBlock T T.ac (i.beacon 0 d k) c F hr
  { T with
    fg := fg'
    ac := r.1
    outbox := T.outbox ++ emitC T.seen r.2
    c := c
    hr := hr
    F := F
    certificates := certsC o i (i.beacon 0 d k).root ++ T.certificates }

theorem transition_block (S : Sym) (rc : List (Family.ReleaseCheck N)) (fg' : StoreH)
    (ℓ : FGLabel spH.toParams (Header N)) (Φ : Frame spH.n) (c : acH.Call) (A : State spH.n)
    (es : List (AC.Em spH)) :
    Family.transition (S.loc rc) (({(S.loc rc).node with fg := fg', ac := A} : NodeState acH),
      [.fg ℓ, .ac ⟨c, Φ, es⟩]) =
      ({S with fg := fg', ac := A, outbox := S.outbox ++ emitC S.seen es} : Sym).loc rc := by
  unfold Family.transition emitC
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append]
  rw [filter_signed]
  rfl

open Classical in
theorem step_block (L : Loc) {c : List Blk} {F : Blk} {hr : List Nat} (hc : Rooted c F)
    {Φ : Frame spH.n} (hΦ : eraseFrame Φ = chainFrame c F hr) (S : Sym) (A : State spH.n)
    (B : Blk) :
    (epbsAC (Family.params L)).step S.key A Φ S.time (.block B) =
      acBlock S A B c F hr := by
  change (let A := eraseState A
      let Φ := eraseFrame Φ
      let B := eraseBlock B
      let U := if ∃ C u, (C,u) ∈ A.blocks ∧ C.root = B.root then A else
        {A with blocks := (B,S.time) :: A.blocks}
      AC.tryHead spH (AC.optimistic spH U Φ S.time) Φ S.time S.key) = _
  dsimp only
  rw [hΦ, hc.optimistic_eq, hc.tryHead_eq]
  unfold acBlock
  have : (∃ C u, (C,u) ∈ (eraseState A).blocks ∧ C.root = (eraseBlock B).root) ↔
      ∃ e ∈ (eraseState A).blocks, e.1.root = (eraseBlock B).root :=
    ⟨fun ⟨C, u, h, h'⟩ => ⟨(C, u), h, h'⟩, fun ⟨⟨C, u⟩, h, h'⟩ => ⟨C, u, h, h'⟩⟩
  simp only [this]
  all_goals inst_congr

/-- The node's `on_block` on an admitted block, from a symbolic state. -/
theorem onBlock_node {S : Sym} (rc : List (Family.ReleaseCheck N)) {B : Blk}
    (hslot : ¬ spH.toParams.slotOf S.time < B.slot) {fg' : StoreH} (hfg : S.fg.onBlock B = some fg')
    {c : List Blk} {hr : List Nat} {F : Blk} (hc : Rooted c F)
    (hok : eraseFrame fg'.toFrame = chainFrame c F hr) :
    Family.transition (S.loc rc) (Goldilocks.Node.onBlock (S.loc rc).key (S.loc rc).node
      (S.loc rc).time B) =
      ({ S with
        fg := fg'
        ac := (acBlock S S.ac B c F hr).1
        outbox := S.outbox ++ emitC S.seen (acBlock S S.ac B c F hr).2 } : Sym).loc rc := by
  unfold Goldilocks.Node.onBlock
  split
  · rename_i h; exact absurd h hslot
  split
  · rename_i h; exact absurd (hfg.symm.trans h) (by simp)
  rename_i fg'' h
  obtain rfl : fg' = fg'' := Option.some.inj (hfg.symm.trans h)
  dsimp only
  unfold Goldilocks.Node.acCall
  dsimp only
  erw [step_block (S.loc rc) hc (Φ := Goldilocks.Node.frame
    ({(S.loc rc).node with fg := fg'} : NodeState acH)) hok S S.ac B]
  exact transition_block S rc fg' _ _ _ _ _

open Classical in
theorem ingest_item {S : Sym} (_hS : S.Ok) (rc : List (Family.ReleaseCheck N)) {o : Obj}
    {i : Wire.Item N} {k : Fin N} {s d : Nat} (ds : List (Wire.Item N × Nat))
    (hn : o ∉ S.seen) (hf : ¬ futC S o) (hm : o.msg = .item i)
    (ha : o.auth = .signed k (.proposer s))
    (hmd : ¬ Family.missingDependency (S.loc rc) o) 
    (hd : ∀ [BEq (Wire.Item N)] [LawfulBEq (Wire.Item N)], ds.lookup i = some d)
    (hcond : (S.fg.blocks (i.beacon 0 d k).root).isNone ∧ i.slot = s ∧ i.header.bid.slot = s ∧
      (∃ P, S.fg.blocks (Wire.parentRoot 0 i.parent) = some P ∧
        (i.header.parentPayload = none ∨ i.header.parentPayload = some P.acPayload.bid.digest)) ∧
      (∀ a ∈ i.atts, a.WellFormed ∧ ∃ x ∈ o.parts, x.auth = .signed a.val .fg ∧
        x.msg = .data (.fg a)) ∧
      (i.header.bid.builder = k ∨ Family.backed o.parts (.bid i.header.bid)))
    (hslot : ¬ spH.toParams.slotOf S.time < (i.beacon 0 d k).slot)
    {fg' : StoreH} (hfg : S.fg.onBlock (i.beacon 0 d k) = some fg')
    {c : List Blk} {hr : List Nat} {F : Blk} (hc : Rooted c F)
    (hok : eraseFrame fg'.toFrame = chainFrame c F hr)
    (hblk : fg'.blocks (i.beacon 0 d k).root = some (i.beacon 0 d k)) :
    Family.ingest (S.loc rc) o ds = (blockS S o i s d k fg' c hr F).loc rc := by
  have hf' : ¬ Family.futureSlot (S.loc rc) o := fun h => hf ((futureSlot_iff S rc o).1 h)
  unfold Family.ingest
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by
    rintro ⟨_, hfw | ⟨_, hfw⟩⟩ <;>
      first | cases hfw | (simp only [hm] at hfw; cases hfw) | simp_all))]
  rw [ite_eq_right (show o ∉ (S.loc rc).seen from hn), ite_eq_right hf', ite_eq_right hmd]
  dsimp only
  split
  · rename_i m hm'; rw [hm] at hm'; cases hm'
  · rename_i a hm'; rw [hm] at hm'; cases hm'
  · rename_i hm'; rw [hm] at hm'; cases hm'
  rename_i i' hm'
  rw [hm] at hm'
  cases hm'
  split
  · rename_i k' s' d' hau hlk
    rw [ha] at hau; cases hau
    obtain rfl : d = d' := Option.some.inj
      ((@hd (@instBEqOfDecidableEq _ (fun a b => Classical.propDecidable
          (a = b))) _).symm.trans hlk)
    split
    swap
    · rename_i h; exact absurd hcond h
    change (fun U : Loc => if U.node.fg.blocks (i.beacon 0 d k).root = some (i.beacon 0 d k) then
        { U with
          certificates := (i.header.paymentEvidence.filterMap fun e => some ((i.beacon 0 d k).root,
            ({e with votes := e.votes.filter fun w => Family.backed o.parts (.head w)} :
              PaymentEvidence N))) ++ U.certificates
          reservations := if epH.eager S.key.val ∧ i.header.bid.builder = S.key ∧
              (U.reservations.lookup i.header.bid).isNone then
            U.reservations ++ [(i.header.bid, (i.beacon 0 d k).root)] else U.reservations }
        else U) (Family.transition ((S1 S o i s d k).loc rc) (Goldilocks.Node.onBlock
          ((S1 S o i s d k).loc rc).key ((S1 S o i s d k).loc rc).node
              ((S1 S o i s d k).loc rc).time
          (i.beacon 0 d k))) = _
    rw [onBlock_node (S := S1 S o i s d k) rc hslot hfg hc hok]
    dsimp only
    split
    swap
    · rename_i h; exact absurd hblk h
    split
    · rename_i h; exact absurd h.1 (by simp [epH])
    unfold blockS
    rw [← S1_eq, ← certsK_eq]
    rfl
  · rename_i hx
    exact (hx k s d ha (@hd (@instBEqOfDecidableEq _ (fun a b => Classical.propDecidable
        (a = b))) _)).elim

end Consensus.EpbsGoldilocks.Healthy

end
