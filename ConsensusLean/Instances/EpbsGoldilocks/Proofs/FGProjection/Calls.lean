module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.Family
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.Store.Trace
public import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Cuts
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.OwnHeadProvenance
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AttestDuty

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

/-! ## Which calls sign -/

/-- No call of `ℓs` is an `attest` call. -/
def NoAttest (ℓs : List (FGLabel P ACP)) : Prop := ∀ src signed, FGLabel.attest src signed ∉ ℓs

/-- Every `attest` call of `ℓs` is at a public time `t`. -/
def AttestPublic (t : Time) (ℓs : List (FGLabel P ACP)) : Prop :=
  ∀ src signed, FGLabel.attest src signed ∈ ℓs → P.IsPublic t

theorem AttestPublic.of_mem {t : Time} {ℓs : List (FGLabel P ACP)} (h : AttestPublic t ℓs)
    {src : NodeBlock P ACP} {signed : Option (FG.Att P.n)} (hm : FGLabel.attest src signed ∈ ℓs) :
    P.IsPublic t := h src signed hm

theorem NoAttest.nil : NoAttest ([] : List (FGLabel P ACP)) := fun _ _ h => by cases h

theorem NoAttest.append {ℓs ℓs' : List (FGLabel P ACP)} (h : NoAttest ℓs) (h' : NoAttest ℓs') :
    NoAttest (ℓs ++ ℓs') := fun src signed hm =>
  (List.mem_append.mp hm).elim (h src signed) (h' src signed)

theorem NoAttest.attestPublic {ℓs : List (FGLabel P ACP)} (h : NoAttest ℓs) (t : Time) :
    AttestPublic t ℓs := fun src signed hm => absurd hm (h src signed)

theorem NoAttest.ite {c : Prop} [Decidable c] {ℓs ℓs' : List (FGLabel P ACP)} (h : NoAttest ℓs)
    (h' : NoAttest ℓs') : NoAttest (if c then ℓs else ℓs') := by
  split
  · exact h
  · exact h'

theorem AttestPublic.append {t : Time} {ℓs ℓs' : List (FGLabel P ACP)} (h : AttestPublic t ℓs)
    (h' : AttestPublic t ℓs') : AttestPublic t (ℓs ++ ℓs') := fun src signed hm =>
  (List.mem_append.mp hm).elim (h src signed) (h' src signed)

section Handlers

variable {P : Goldilocks.Params} {A : NodeAC P}

theorem noAttest_onBlock (self : Fin P.n) (st : NodeState A) (t : Time) (B : A.Blk) :
    NoAttest (fgCalls (Node.onBlock self st t B).2) := by
  intro src signed h
  unfold Node.onBlock at h
  split at h
  · simp [fgCalls] at h
  · split at h <;> simp [fgCalls, Node.acCall] at h

theorem noAttest_onMessage (self : Fin P.n) (st : NodeState A) (t : Time) (m : A.Msg) :
    NoAttest (fgCalls (Node.onMessage self st t m).2) := by
  intro src signed h
  simp [Node.onMessage, Node.acCall, fgCalls] at h

theorem noAttest_onAttestation (st : NodeState A) (a : FG.Att P.n) :
    NoAttest (fgCalls (Node.onAttestation st a).2) := by
  intro src signed h
  simp [Node.onAttestation, fgCalls] at h

end Handlers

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

theorem key'_eq (hn : 0 < p.n) (L : Local ep p) : key' hn L = L.key := by rfl

theorem key'_congr (hn : 0 < p.n) {L U : Local ep p} (h : U.key = L.key) :
    key' hn U = key' hn L := by
  unfold key'; rw [h]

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
        let held := i.header.heads.held.filter fun v => v.slot+1 = s
        let decl : Declaration p.n Node := ⟨held,i.header.heads.support ∩ held⟩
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

/-! ### The builder step and the retry -/

theorem release_node (L : Local ep p) : (release L).node = L.node ∧ (release L).key = L.key ∧
    (release L).time = L.time := by
  classical
  unfold release
  dsimp only
  split <;> exact ⟨rfl, rfl, rfl⟩

theorem fgState_release (hn : 0 < p.n) (L : Local ep p) :
    fgState hn (release L) = fgState hn L := by
  simp only [fgState, (release_node L).1]

theorem key'_release (hn : 0 < p.n) (L : Local ep p) : key' hn (release L) = key' hn L := by
  unfold key'; rw [(release_node L).2.1]

theorem key'_ingest (hn : 0 < p.n) (L : Local ep p) (o : Object p.n) (ds : List (Item p.n × Nat)) :
    key' hn (ingest L o ds) = key' hn L := by
  unfold key'; rw [(Prod.mk.inj (ingest_key_time L o ds)).1]

open Classical in
/-- The FG calls of `retry k L`: those of each admission it retries, in order. -/
noncomputable def retryCalls (hn : 0 < p.n) : Nat → Local ep p → List (Label ep p hn)
  | 0, _ => []
  | k+1, L => match L.pending.find? (fun (o,_) => decide (¬ missingDependency L o)) with
    | none => []
    | some e =>
      let U : Local ep p := {L with pending := L.pending.erase e}
      ingestCalls U e.1 e.2 ++ retryCalls hn k (release (ingest U e.1 e.2))

theorem retry_fgChain (hn : 0 < p.n) (k : Nat) (L : Local ep p) :
    FGChain (key' hn L) (fgState hn L) (retryCalls hn k L) (fgState hn (retry k L)) := by
  classical
  induction k generalizing L with
  | zero => exact .nil _
  | succ k ih =>
    unfold retry retryCalls
    split
    next h =>
      simp only [h]
      exact .nil _
    next e h =>
      simp only [h]
      let U : Local ep p := {L with pending := L.pending.erase e}
      have h1 := ingest_fgChain hn U e.1 e.2
      have h2 := ih (release (ingest U e.1 e.2))
      rw [key'_release, key'_ingest, fgState_release] at h2
      exact h1.append h2

theorem key'_retry (hn : 0 < p.n) (k : Nat) (L : Local ep p) : key' hn (retry k L) = key' hn L := by
  classical
  induction k generalizing L with
  | zero => rfl
  | succ k ih =>
    unfold retry
    split
    · rfl
    · rename_i e _
      rw [ih, key'_release, key'_ingest]
      rfl

/-- The FG calls of processing the parts `xs` in turn, each admitted, then the builder step and
the retry. -/
noncomputable def foldCalls (hn : 0 < p.n) (ds : List (Item p.n × Nat)) :
    List (Object p.n) → Local ep p → List (Label ep p hn)
  | [], _ => []
  | x :: xs, L =>
    let v := release (ingest L x ds)
    ingestCalls L x ds ++ retryCalls hn v.pending.length v ++
      foldCalls hn ds xs (retry v.pending.length v)

theorem fold_fgChain (hn : 0 < p.n) (ds : List (Item p.n × Nat)) (xs : List (Object p.n))
    (L : Local ep p) :
    FGChain (key' hn L) (fgState hn L) (foldCalls hn ds xs L)
      (fgState hn (xs.foldl (fun u x => let v := release (ingest u x ds)
        retry v.pending.length v) L)) := by
  induction xs generalizing L with
  | nil => exact .nil _
  | cons x xs ih =>
    simp only [foldCalls, List.foldl_cons]
    have h1 := ingest_fgChain hn L x ds
    have h2 := retry_fgChain hn (release (ingest L x ds)).pending.length (release (ingest L x ds))
    rw [key'_release, key'_ingest, fgState_release] at h2
    have h3 := ih (retry (release (ingest L x ds)).pending.length (release (ingest L x ds)))
    rw [key'_retry, key'_release, key'_ingest] at h3
    exact (h1.append h2).append h3

/-- The FG calls of `process L o ds`: the parts of `o`, carried ones first. -/
noncomputable def processCalls (hn : 0 < p.n) (L : Local ep p) (o : Object p.n)
    (ds : List (Item p.n × Nat)) : List (Label ep p hn) :=
  foldCalls hn ds o.parts.reverse (noteProposals L o.parts ds)

theorem process_fgChain (hn : 0 < p.n) (L : Local ep p) (o : Object p.n)
    (ds : List (Item p.n × Nat)) :
    FGChain (key' hn L) (fgState hn L) (processCalls hn L o ds) (fgState hn (process L o ds)) :=
  fold_fgChain hn ds _ (noteProposals L o.parts ds)

open Classical in
/-- The FG calls of `recordOwn L o ds`: the admission of `o` alone, its retry (none at a tick),
and for an own envelope the sample (an AC call, no FG call) and its retry (none at a tick). -/
noncomputable def recordOwnCalls (hn : 0 < p.n) (L : Local ep p) (o : Object p.n)
    (ds : List (Item p.n × Nat)) : List (Label ep p hn) :=
  let v := release (ingest (noteProposals L [o] ds) o ds)
  let U := retry (if L.atTick then 0 else v.pending.length) v
  ingestCalls (noteProposals L [o] ds) o ds ++
    retryCalls hn (if L.atTick then 0 else v.pending.length) v ++
  match o.msg with
  | .data (.ac (.envelope e)) =>
    if e.signer = L.key ∧ authentic o (.envelope e) ∧
        (∃ B u, (B,u) ∈ U.node.ac.blocks ∧ e.Binds B id) then
      let V := transition U (Goldilocks.Node.onMessage U.key U.node U.time
        (.observation ⟨e.slot,e.root,e.payload⟩))
      retryCalls hn (if L.atTick then 0 else V.pending.length) V
    else []
  | _ => []

theorem recordOwn_fgChain (hn : 0 < p.n) (L : Local ep p) (o : Object p.n)
    (ds : List (Item p.n × Nat)) :
    FGChain (key' hn L) (fgState hn L) (recordOwnCalls hn L o ds)
      (fgState hn (recordOwn L o ds)) := by
  classical
  let v := release (ingest (noteProposals L [o] ds) o ds)
  let k := if L.atTick then 0 else v.pending.length
  have h1 := ingest_fgChain hn (noteProposals L [o] ds) o ds
  have h2 := retry_fgChain hn k v
  rw [key'_release, key'_ingest, fgState_release] at h2
  have h12 : FGChain (key' hn L) (fgState hn L)
      (ingestCalls (noteProposals L [o] ds) o ds ++ retryCalls hn k v)
      (fgState hn (retry k v)) := h1.append h2
  have hk : (retry k v).key = L.key := by
    have := congrArg (key' hn) (rfl : retry k v = retry k v)
    have h := key'_retry hn k v
    rw [key'_release, key'_ingest] at h
    exact h
  unfold recordOwn recordOwnCalls
  change FGChain _ _ (ingestCalls (noteProposals L [o] ds) o ds ++ retryCalls hn k v ++ _) _
  rcases hm : o.msg with i | (m | a | _)
  · simp only [List.append_nil]; exact h12
  · cases m with
    | envelope e =>
      dsimp only
      by_cases hc : e.signer = L.key ∧ authentic o (.envelope e) ∧
          (∃ B u, (B,u) ∈ (retry (if L.atTick then 0 else
            (release (ingest (noteProposals L [o] ds) o ds)).pending.length)
            (release (ingest (noteProposals L [o] ds) o ds))).node.ac.blocks ∧ e.Binds B id)
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hc), ite_eq_left_of_eq_true _ _ (eq_true hc)]
        refine h12.append ?_
        generalize hR : retry k v = R at hk ⊢
        generalize hV : transition R _ = V
        have hs : fgState hn V = fgState hn R := by rw [← hV]; rfl
        have hkV : key' hn V = key' hn L := by rw [← hV]; unfold key'; exact hk
        have h3 := retry_fgChain hn (if L.atTick then 0 else V.pending.length) V
        rw [hs, hkV] at h3
        exact h3
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hc), ite_eq_right_of_eq_false _ _ (eq_false hc),
          List.append_nil]
        exact h12
    | _ => simp only [List.append_nil]; exact h12
  · simp only [List.append_nil]; exact h12
  · simp only [List.append_nil]; exact h12

/-- The FG calls of processing the delivered objects `es` of the inbox in turn. -/
noncomputable def inboxCalls (hn : 0 < p.n) :
    List (Object p.n × List (Item p.n × Nat)) → Local ep p → List (Label ep p hn)
  | [], _ => []
  | e :: es, L => processCalls hn L e.1 e.2 ++ inboxCalls hn es (process L e.1 e.2)

theorem key'_process (hn : 0 < p.n) (L : Local ep p) (o : Object p.n)
    (ds : List (Item p.n × Nat)) : key' hn (process L o ds) = key' hn L := by
  unfold process
  apply List.foldlRecOn (motive := fun U => key' hn U = key' hn L) _ _
    (show key' hn (noteProposals L o.parts ds) = key' hn L from rfl)
  intro U hU x _
  rw [key'_retry, key'_release, key'_ingest, hU]

theorem inbox_fgChain (hn : 0 < p.n) (es : List (Object p.n × List (Item p.n × Nat)))
    (L : Local ep p) :
    FGChain (key' hn L) (fgState hn L) (inboxCalls hn es L)
      (fgState hn (es.foldl (fun u e => process u e.1 e.2) L)) := by
  induction es generalizing L with
  | nil => exact .nil _
  | cons e es ih =>
    have h1 := process_fgChain hn L e.1 e.2
    have h2 := ih (process L e.1 e.2)
    rw [key'_process] at h2
    exact h1.append h2

open Classical in
/-- The FG calls of a duty: the queued objects at `.receive`, and the FG update at `.attest`
(at a public time, when the AC gives a source). -/
noncomputable def actCalls (hn : 0 < p.n) (L : Local ep p) : Duty → List (Label ep p hn)
  | .retry => retryCalls hn L.pending.length L
  | .receive t => inboxCalls hn L.inbox {L with time := t, inbox := []}
  | .attest =>
    if ¬ (params L).toParams.IsPublic L.time then [] else
    let r := Goldilocks.Node.acToFG L.node L.time
    match r.2.2 with
    | none => []
    | some B => [.attest B ((r.1.fg.attest r.1.record L.key B).map Prod.fst)]
  | _ => []

theorem act_fgChain (hn : 0 < p.n) (L : Local ep p) (d : Duty) :
    FGChain (key' hn L) (fgState hn L) (actCalls hn L d) (fgState hn (act L d).1) := by
  classical
  cases d with
  | retry => exact retry_fgChain hn _ L
  | receive t =>
    exact inbox_fgChain hn L.inbox {L with time := t, inbox := []}
  | tick t => exact .nil _
  | propose s =>
    unfold act
    dsimp only
    split <;> exact .nil _
  | offer s =>
    unfold act
    dsimp only
    split <;> exact .nil _
  | release =>
    unfold act
    exact FGChain.of_eq (fgState_release hn L).symm
  | attest =>
    by_cases hp : (params L).toParams.IsPublic L.time
    · rw [act_attest_of_public L hp]
      simp only [actCalls, eq_false (not_not.2 hp), ↓reduceIte]
      rcases hB : (Goldilocks.Node.acToFG L.node L.time).2.2 with _ | B <;> simp only []
      · exact .nil _
      · rcases ha : (Goldilocks.Node.acToFG L.node L.time).1.fg.attest
            (Goldilocks.Node.acToFG L.node L.time).1.record L.key B with _ | ⟨a, rec⟩ <;>
          simp only []
        · have ha' : L.node.fg.attest L.node.record L.key B = none := ha
          refine FGChain.cons ?_ (FGChain.nil _)
          refine ⟨rfl, ?_⟩
          simp only [key', Option.map_none]
          split
          · rename_i h; exact absurd (h.symm.trans ha') (by simp)
          · exact ⟨trivial, rfl⟩
        · have ha' : L.node.fg.attest L.node.record L.key B = some (a, rec) := ha
          refine FGChain.cons ?_ (FGChain.nil _)
          refine ⟨rfl, ?_⟩
          simp only [key']
          split
          · rename_i a' r' h
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (h.symm.trans ha'))
            exact ⟨rfl, rfl⟩
          · rename_i h; exact absurd (h.symm.trans ha') (by simp)
    · rw [act_attest_of_not_public L hp]
      simp only [actCalls, eq_true hp, ↓reduceIte]
      exact .nil _

/-! ### Which calls sign -/

theorem ingestCalls_noAttest (L : Local ep p) (o : Object p.n) (ds : List (Item p.n × Nat)) :
    NoAttest (ingestCalls L o ds) := by
  classical
  unfold ingestCalls
  repeat' split
  all_goals first
    | exact NoAttest.nil
    | exact NoAttest.ite (noAttest_onMessage _ _ _ _) NoAttest.nil
    | exact NoAttest.ite (noAttest_onAttestation _ _) NoAttest.nil
    | (dsimp only; exact NoAttest.ite (noAttest_onBlock _ _ _ _) NoAttest.nil)

theorem retryCalls_noAttest (hn : 0 < p.n) (k : Nat) (L : Local ep p) :
    NoAttest (retryCalls hn k L) := by
  classical
  induction k generalizing L with
  | zero => exact NoAttest.nil
  | succ k ih =>
    unfold retryCalls
    split
    · exact NoAttest.nil
    · exact (ingestCalls_noAttest _ _ _).append (ih _)

theorem foldCalls_noAttest (hn : 0 < p.n) (ds : List (Item p.n × Nat)) (xs : List (Object p.n))
    (L : Local ep p) : NoAttest (foldCalls hn ds xs L) := by
  induction xs generalizing L with
  | nil => exact NoAttest.nil
  | cons x xs ih =>
    exact ((ingestCalls_noAttest _ _ _).append (retryCalls_noAttest hn _ _)).append (ih _)

theorem processCalls_noAttest (hn : 0 < p.n) (L : Local ep p) (o : Object p.n)
    (ds : List (Item p.n × Nat)) : NoAttest (processCalls hn L o ds) :=
  foldCalls_noAttest hn ds _ _

theorem recordOwnCalls_noAttest (hn : 0 < p.n) (L : Local ep p) (o : Object p.n)
    (ds : List (Item p.n × Nat)) : NoAttest (recordOwnCalls hn L o ds) := by
  classical
  unfold recordOwnCalls
  refine ((ingestCalls_noAttest _ _ _).append (retryCalls_noAttest hn _ _)).append ?_
  split
  · exact NoAttest.ite (retryCalls_noAttest hn _ _) NoAttest.nil
  · exact NoAttest.nil

theorem inboxCalls_noAttest (hn : 0 < p.n) (es : List (Object p.n × List (Item p.n × Nat)))
    (L : Local ep p) : NoAttest (inboxCalls hn es L) := by
  induction es generalizing L with
  | nil => exact NoAttest.nil
  | cons e es ih => exact (processCalls_noAttest hn _ _ _).append (ih _)

/-- Only the `.attest` duty signs. -/
theorem actCalls_noAttest (hn : 0 < p.n) (L : Local ep p) {d : Duty} (hd : d ≠ .attest) :
    NoAttest (actCalls hn L d) := by
  cases d with
  | retry => exact retryCalls_noAttest hn _ _
  | receive t => exact inboxCalls_noAttest hn _ _
  | attest => exact absurd rfl hd
  | _ => exact NoAttest.nil

/-- The `.attest` duty signs only at a public time. -/
theorem actCalls_attestPublic (hn : 0 < p.n) (L : Local ep p) (d : Duty) :
    AttestPublic L.time (actCalls hn L d) := by
  classical
  by_cases hd : d = .attest
  · subst hd
    intro src signed hm
    unfold actCalls at hm
    by_cases hp : (params L).toParams.IsPublic L.time
    · exact hp
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hp)] at hm
      cases hm
  · exact (actCalls_noAttest hn L hd).attestPublic _

end Calls

end Consensus.EpbsGoldilocks.FGProjection

end
