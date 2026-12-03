module
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.FGProjection.Chain
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.Store.Trace
public import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Cuts
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.OwnHeadProvenance
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AttestDuty
import ConsensusLean.Lemmas.Model.Objects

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
    refine attestPublic_iff.mpr fun src signed hm => ?_
    unfold actCalls at hm
    by_cases hp : (params L).toParams.IsPublic L.time
    · exact hp
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hp)] at hm
      cases hm
  · exact (actCalls_noAttest hn L hd).attestPublic _

/-- The calls of admitting a non-FG object: block calls on its own beacon, if it is an item. -/
theorem ingestCalls_block (L : Local ep p) (o : Object p.n) (ds : List (Item p.n × Nat))
    (ho : ∀ a, o.msg ≠ .data (.fg a)) : ∀ ℓ ∈ ingestCalls L o ds, ∃ B acc, ℓ = .block B acc ∧
      ∃ i s, o.msg = .item i ∧ o.auth = .signed B.proposer (.proposer s) ∧ B.slot = i.slot := by
  classical
  intro ℓ hℓ
  by_cases hs : o ∈ L.seen
  · simp only [ingestCalls, hs, ↓reduceIte] at hℓ; cases hℓ
  by_cases hf : futureSlot L o
  · simp only [ingestCalls, hs, hf, ↓reduceIte] at hℓ; cases hℓ
  by_cases hmd : missingDependency L o
  · simp only [ingestCalls, hs, hf, hmd, ↓reduceIte] at hℓ; cases hℓ
  simp only [ingestCalls, hs, hf, hmd, ↓reduceIte] at hℓ
  rcases hm : o.msg with i | (m | a | _) <;> rw [hm] at hℓ <;> try simp only [] at hℓ
  · rcases ha : o.auth with ⟨k, (_ | _ | s | _ | _ | _)⟩ | _ <;> rw [ha] at hℓ <;>
      (try simp only [] at hℓ) <;> try cases hℓ
    rcases hd : ds.lookup i with _ | d <;> rw [hd] at hℓ <;> (try simp only [] at hℓ)
    · cases hℓ
    obtain ⟨acc, rfl⟩ := mem_fgCalls_block (mem_of_mem_ite_nil hℓ)
    exact ⟨_, acc, rfl, i, s, rfl, rfl, rfl⟩
  · have h := mem_of_mem_ite_nil hℓ
    simp only [Node.onMessage, Node.acCall, fgCalls_cons_ac, fgCalls_nil] at h
    cases h
  · exact absurd hm (ho a)
  · cases hℓ

/-- A block call of an admission is on the beacon of an unseen item, signed by the block's
proposer in the proposer role of the item's slot. -/
theorem ingestCalls_block' (L : Local ep p) (o : Object p.n) (ds : List (Item p.n × Nat))
    {B : NodeBlock (params L).toParams (Header p.n)} {acc : Bool}
    (hℓ : FGLabel.block B acc ∈ ingestCalls L o ds) : o ∉ L.seen ∧
      ∃ i, o.msg = .item i ∧ o.auth = .signed B.proposer (.proposer i.slot) ∧ B.slot = i.slot := by
  classical
  by_cases hs : o ∈ L.seen
  · simp only [ingestCalls, hs, ↓reduceIte] at hℓ; cases hℓ
  refine ⟨hs, ?_⟩
  by_cases hf : futureSlot L o
  · simp only [ingestCalls, hs, hf, ↓reduceIte] at hℓ; cases hℓ
  by_cases hmd : missingDependency L o
  · simp only [ingestCalls, hs, hf, hmd, ↓reduceIte] at hℓ; cases hℓ
  simp only [ingestCalls, hs, hf, hmd, ↓reduceIte] at hℓ
  rcases hm : o.msg with i | (m | a | _) <;> rw [hm] at hℓ <;> try simp only [] at hℓ
  · rcases ha : o.auth with ⟨k, (_ | _ | s | _ | _ | _)⟩ | _ <;> rw [ha] at hℓ <;>
      (try simp only [] at hℓ) <;> try cases hℓ
    rcases hd : ds.lookup i with _ | d <;> rw [hd] at hℓ <;> (try simp only [] at hℓ)
    · cases hℓ
    have hc := cond_of_mem_ite_nil hℓ
    obtain ⟨acc', he⟩ := mem_fgCalls_block (mem_of_mem_ite_nil hℓ)
    cases he
    exact ⟨i, rfl, by rw [hc.2.1]; rfl, rfl⟩
  · have h := mem_of_mem_ite_nil hℓ
    simp only [Node.onMessage, Node.acCall, fgCalls_cons_ac, fgCalls_nil] at h
    cases h
  · have h := mem_of_mem_ite_nil hℓ
    simp only [Node.onAttestation, fgCalls_cons_fg, fgCalls_nil] at h
    cases List.mem_singleton.mp h
  · cases hℓ

/-- An admission makes at most one FG call. -/
theorem ingestCalls_length (L : Local ep p) (o : Object p.n) (ds : List (Item p.n × Nat)) :
    (ingestCalls L o ds).length ≤ 1 := by
  classical
  have hite : ∀ {c : Prop} [Decidable c] (l : List (Label ep p (Nat.zero_lt_of_lt L.key.isLt))),
      l.length ≤ 1 → (if c then l else []).length ≤ 1 := by
    intro c _ l hl; split; exacts [hl, by simp]
  by_cases hs : o ∈ L.seen
  · simp only [ingestCalls, hs, ↓reduceIte]; simp
  by_cases hf : futureSlot L o
  · simp only [ingestCalls, hs, hf, ↓reduceIte]; simp
  by_cases hmd : missingDependency L o
  · simp only [ingestCalls, hs, hf, hmd, ↓reduceIte]; simp
  simp only [ingestCalls, hs, hf, hmd, ↓reduceIte]
  rcases hm : o.msg with i | (m | a | _) <;> try simp only []
  · rcases ha : o.auth with ⟨k, (_ | _ | s | _ | _ | _)⟩ | _ <;> (try simp only []) <;>
      try simp
    rcases hd : ds.lookup i with _ | d <;> (try simp only [])
    · simp
    exact hite _ (fgCalls_onBlock_length _ _ _ _)
  · exact hite _ (by
      simp only [Node.onMessage, Node.acCall, fgCalls_cons_ac, fgCalls_nil]; exact Nat.zero_le _)
  · exact hite _ (by simp only [Node.onAttestation, fgCalls_cons_fg, fgCalls_nil]; exact le_refl _)
  · simp

open Classical in
theorem retryCalls_succ (hn : 0 < p.n) (k : Nat) (L : Local ep p) :
    retryCalls hn (k + 1) L =
      match L.pending.find? (fun (o,_) => decide (¬ missingDependency L o)) with
      | none => []
      | some e => ingestCalls {L with pending := L.pending.erase e} e.1 e.2 ++
          retryCalls hn k (release (ingest {L with pending := L.pending.erase e} e.1 e.2)) := by
  rfl

theorem retryCalls_zero (hn : 0 < p.n) (L : Local ep p) : retryCalls hn 0 L = [] := by rfl

theorem foldCalls_nil (hn : 0 < p.n) (ds : List (Item p.n × Nat)) (L : Local ep p) :
    foldCalls hn ds [] L = [] := by rfl

theorem foldCalls_cons (hn : 0 < p.n) (ds : List (Item p.n × Nat)) (x : Object p.n)
    (xs : List (Object p.n)) (L : Local ep p) :
    foldCalls hn ds (x :: xs) L = ingestCalls L x ds ++
      retryCalls hn (release (ingest L x ds)).pending.length (release (ingest L x ds)) ++
      foldCalls hn ds xs (retry (release (ingest L x ds)).pending.length
        (release (ingest L x ds))) := by rfl

theorem processCalls_eq (hn : 0 < p.n) (L : Local ep p) (o : Object p.n)
    (ds : List (Item p.n × Nat)) :
    processCalls hn L o ds = foldCalls hn ds o.parts.reverse (noteProposals L o.parts ds) := by
  rfl

theorem inboxCalls_nil (hn : 0 < p.n) (L : Local ep p) : inboxCalls hn [] L = [] := by rfl

theorem inboxCalls_cons (hn : 0 < p.n) (e : Object p.n × List (Item p.n × Nat))
    (es : List (Object p.n × List (Item p.n × Nat))) (L : Local ep p) :
    inboxCalls hn (e :: es) L = processCalls hn L e.1 e.2 ++ inboxCalls hn es (process L e.1 e.2) :=
  by rfl

open Classical in
theorem recordOwnCalls_eq (hn : 0 < p.n) (L : Local ep p) (o : Object p.n)
    (ds : List (Item p.n × Nat)) : recordOwnCalls hn L o ds =
      ingestCalls (noteProposals L [o] ds) o ds ++
        retryCalls hn (if L.atTick then 0 else
          (release (ingest (noteProposals L [o] ds) o ds)).pending.length)
          (release (ingest (noteProposals L [o] ds) o ds)) ++
      match o.msg with
      | .data (.ac (.envelope e)) =>
        if e.signer = L.key ∧ authentic o (.envelope e) ∧
            (∃ B u, (B,u) ∈ (retry (if L.atTick then 0 else
              (release (ingest (noteProposals L [o] ds) o ds)).pending.length)
              (release (ingest (noteProposals L [o] ds) o ds))).node.ac.blocks ∧ e.Binds B id) then
          let U := retry (if L.atTick then 0 else
            (release (ingest (noteProposals L [o] ds) o ds)).pending.length)
            (release (ingest (noteProposals L [o] ds) o ds))
          let V := transition U (Goldilocks.Node.onMessage U.key U.node U.time
            (.observation ⟨e.slot,e.root,e.payload⟩))
          retryCalls hn (if L.atTick then 0 else V.pending.length) V
        else []
      | _ => [] := by rfl

theorem actCalls_retry (hn : 0 < p.n) (L : Local ep p) :
    actCalls hn L .retry = retryCalls hn L.pending.length L := by rfl

theorem actCalls_receive (hn : 0 < p.n) (L : Local ep p) (t : Time) :
    actCalls hn L (.receive t) = inboxCalls hn L.inbox {L with time := t, inbox := []} := by rfl

theorem actCalls_attest_mem (hn : 0 < p.n) (L : Local ep p) {ℓ : Label ep p hn}
    (h : ℓ ∈ actCalls hn L .attest) : ∃ src signed, ℓ = .attest src signed := by
  classical
  by_cases hp : (params L).toParams.IsPublic L.time
  · simp only [actCalls, eq_false (not_not.2 hp), ↓reduceIte] at h
    split at h
    · cases h
    · obtain rfl := List.mem_singleton.mp h; exact ⟨_, _, rfl⟩
  · simp only [actCalls, eq_true hp, ↓reduceIte] at h; cases h

theorem recordOwnCalls_atTick (hn : 0 < p.n) {L : Local ep p} (h : L.atTick = true)
    (o : Object p.n) (ds : List (Item p.n × Nat)) :
    recordOwnCalls hn L o ds = ingestCalls (noteProposals L [o] ds) o ds := by
  have h0 : ∀ U : Local ep p, retryCalls hn 0 U = [] := fun _ => rfl
  unfold recordOwnCalls
  simp only [h, ↓reduceIte, h0, List.append_nil]
  split
  · exact (List.append_right_eq_self).mpr (ite_self _)
  · exact List.append_nil _

theorem actCalls_eq_nil (hn : 0 < p.n) (L : Local ep p) {d : Duty} (hr : d ≠ .retry)
    (ha : d ≠ .attest) (hi : ∀ t, d = .receive t → L.inbox = []) : actCalls hn L d = [] := by
  cases d with
  | retry => exact absurd rfl hr
  | attest => exact absurd rfl ha
  | receive t => unfold actCalls; rw [hi t rfl]; rfl
  | _ => rfl

theorem actCalls_attest_length (hn : 0 < p.n) (L : Local ep p) :
    (actCalls hn L .attest).length ≤ 1 := by
  classical
  by_cases hp : (params L).toParams.IsPublic L.time
  · simp only [actCalls, eq_false (not_not.2 hp), ↓reduceIte]
    split <;> simp
  · simp only [actCalls, eq_true hp, ↓reduceIte]; simp

end Calls

namespace Calls


open Goldilocks Model Wire Consensus.EpbsGoldilocks.Family

variable {ep : EpbsParams} {p : Model.Public}

/-- An FG attestation object signed by an honest validator carries an attestation of `A`. -/
def FgOk (A : FG.Att p.n → Prop) (hon : Fin p.n → Prop) (x : Object p.n) : Prop :=
  ∀ a, x.msg = .data (.fg a) → x.auth = .signed a.val .fg → hon a.val → A a

/-- Every part of `x` is `FgOk`. -/
def PartsOk (A : FG.Att p.n → Prop) (hon : Fin p.n → Prop) (x : Object p.n) : Prop :=
  ∀ w ∈ x.parts, FgOk A hon w

/-- An output candidate: an FG attestation only of `A`, and carried objects with `FgOk` parts. -/
def OutOk (A : FG.Att p.n → Prop) (hon : Fin p.n → Prop) (c : Candidate p.n) : Prop :=
  (∀ a, c.1 = .data (.fg a) → A a) ∧ ∀ z ∈ c.2, PartsOk A hon z

/-- The node's objects have `FgOk` parts and its output queue holds no FG attestation. -/
def AttInv (A : FG.Att p.n → Prop) (hon : Fin p.n → Prop) (L : Local ep p) : Prop :=
  (∀ z ∈ L.seen, PartsOk A hon z) ∧ (∀ z ∈ L.relay, PartsOk A hon z) ∧
    (∀ e ∈ L.pending ++ L.inbox, PartsOk A hon e.1) ∧
    ∀ c ∈ L.outbox, (∀ a, c.1 ≠ .data (.fg a)) ∧ ∀ z ∈ c.2, PartsOk A hon z

/-- Every attestation that the calls process with an honest signer is in `A`. -/
def CallsOk {P : Goldilocks.Params} {ACP : Type} (A : FG.Att P.n → Prop) (hon : Fin P.n → Prop)
    (ℓs : List (FGLabel P ACP)) : Prop :=
  ∀ ℓ ∈ ℓs, ∀ a ∈ ℓ.processed, hon a.val → A a

/-- The attestations that the calls sign. -/
def signedIn {P : Goldilocks.Params} {ACP : Type} (ℓs : List (FGLabel P ACP)) (a : FG.Att P.n) :
    Prop :=
  ∃ src, FGLabel.attest src (some a) ∈ ℓs

section Basic

variable {A A' : FG.Att p.n → Prop} {hon : Fin p.n → Prop}

theorem PartsOk.part {x w : Object p.n} (h : PartsOk A hon x) (hw : w ∈ x.parts) :
    PartsOk A hon w := fun u hu => h u (Obj.Contains.trans hw hu)

theorem PartsOk.self {x : Object p.n} (h : PartsOk A hon x) : FgOk A hon x :=
  h x (Obj.Contains.refl x)

theorem PartsOk.mono {x : Object p.n} (h : PartsOk A hon x) (hA : ∀ a, A a → A' a) :
    PartsOk A' hon x := fun w hw a hm hs hh => hA a (h w hw a hm hs hh)

theorem PartsOk.mk {a : Auth p.n Role} {m : Msg (Item p.n) (Body p.n)} {cs : List (Object p.n)}
    (hm : ∀ b, m = .data (.fg b) → A b) (hcs : ∀ z ∈ cs, PartsOk A hon z) :
    PartsOk A hon (.mk a m cs) := by
  intro w hw
  rw [Obj.parts_eq, List.mem_cons] at hw
  rcases hw with rfl | hw
  · intro b hb _ _; exact hm b hb
  · obtain ⟨z, hz, hwz⟩ := List.mem_flatMap.mp hw
    exact hcs z hz w hwz

theorem AttInv.mono {L : Local ep p} (h : AttInv A hon L) (hA : ∀ a, A a → A' a) :
    AttInv A' hon L :=
  ⟨fun z hz => (h.1 z hz).mono hA, fun z hz => (h.2.1 z hz).mono hA,
    fun e he => (h.2.2.1 e he).mono hA,
    fun c hc => ⟨(h.2.2.2 c hc).1, fun z hz => ((h.2.2.2 c hc).2 z hz).mono hA⟩⟩

theorem AttInv.of {L U : Local ep p} (h : AttInv A hon L) (hs : ∀ z ∈ U.seen, z ∈ L.seen)
    (hr : ∀ z ∈ U.relay, z ∈ L.relay)
    (hq : ∀ e ∈ U.pending ++ U.inbox, e ∈ L.pending ++ L.inbox)
    (ho : ∀ c ∈ U.outbox, c ∈ L.outbox) : AttInv A hon U :=
  ⟨fun z hz => h.1 z (hs z hz), fun z hz => h.2.1 z (hr z hz), fun e he => h.2.2.1 e (hq e he),
    fun c hc => h.2.2.2 c (ho c hc)⟩

/-- Seen objects, filtered, carry `FgOk` parts. -/
theorem AttInv.seen_filter {L : Local ep p} (h : AttInv A hon L) (f : Object p.n → Bool) :
    ∀ z ∈ L.seen.filter f, PartsOk A hon z := fun z hz => h.1 z (List.mem_filter.mp hz).1

theorem CallsOk.nil {P : Goldilocks.Params} {ACP : Type} {A : FG.Att P.n → Prop}
    {hon : Fin P.n → Prop} : CallsOk (ACP := ACP) A hon [] := fun _ h => by cases h

theorem CallsOk.append {P : Goldilocks.Params} {ACP : Type} {A : FG.Att P.n → Prop}
    {hon : Fin P.n → Prop} {ℓs ℓs' : List (FGLabel P ACP)} (h : CallsOk A hon ℓs)
    (h' : CallsOk A hon ℓs') : CallsOk A hon (ℓs ++ ℓs') := fun ℓ hℓ =>
  (List.mem_append.mp hℓ).elim (h ℓ) (h' ℓ)

theorem CallsOk.ite {P : Goldilocks.Params} {ACP : Type} {A : FG.Att P.n → Prop}
    {hon : Fin P.n → Prop} {c : Prop} [Decidable c] {ℓs ℓs' : List (FGLabel P ACP)}
    (h : CallsOk A hon ℓs) (h' : CallsOk A hon ℓs') : CallsOk A hon (if c then ℓs else ℓs') := by
  split
  · exact h
  · exact h'

theorem CallsOk.dite {P : Goldilocks.Params} {ACP : Type} {A : FG.Att P.n → Prop}
    {hon : Fin P.n → Prop} {c : Prop} [Decidable c] {ℓs ℓs' : List (FGLabel P ACP)}
    (h : c → CallsOk A hon ℓs) (h' : ¬ c → CallsOk A hon ℓs') :
    CallsOk A hon (if c then ℓs else ℓs') := by
  by_cases hc : c
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]; exact h hc
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]; exact h' hc

theorem CallsOk.mono {P : Goldilocks.Params} {ACP : Type} {A A' : FG.Att P.n → Prop}
    {hon : Fin P.n → Prop} {ℓs : List (FGLabel P ACP)} (h : CallsOk A hon ℓs)
    (hA : ∀ a, A a → A' a) : CallsOk A' hon ℓs := fun ℓ hℓ a ha hh => hA a (h ℓ hℓ a ha hh)

end Basic

/-! ## Handlers -/


/-! ## Family steps -/

section Steps

variable {A : FG.Att p.n → Prop} {hon : Fin p.n → Prop}

theorem callsOk_ingest (L : Local ep p) (o : Object p.n) (ds : List (Item p.n × Nat))
    (ho : PartsOk A hon o) : CallsOk A hon (ingestCalls L o ds) := by
  classical
  by_cases hs : o ∈ L.seen
  · simp only [ingestCalls, hs, ↓reduceIte]; exact CallsOk.nil
  by_cases hf : futureSlot L o
  · simp only [ingestCalls, hs, hf, ↓reduceIte]; exact CallsOk.nil
  by_cases hmd : missingDependency L o
  · simp only [ingestCalls, hs, hf, hmd, ↓reduceIte]; exact CallsOk.nil
  simp only [ingestCalls, hs, hf, hmd, ↓reduceIte]
  rcases hm : o.msg with i | (m | a | _) <;> try simp only []
  · rcases ha : o.auth with ⟨k, (_ | _ | s | _ | _ | _)⟩ | _ <;> (try simp only []) <;>
      try exact CallsOk.nil
    rcases hd : ds.lookup i with _ | d <;> (try simp only [])
    · exact CallsOk.nil
    refine CallsOk.dite (fun h1 => ?_) (fun _ => CallsOk.nil)
    intro ℓ hℓ b hb hh
    have hbB := processed_onBlock (Ac := epbsAC (params L)) _ _ _ _ ℓ hℓ b hb
    obtain ⟨-, x, hx, hxa, hxm⟩ := h1.2.2.2.2.1 b hbB
    exact ho x hx b hxm hxa hh
  · refine CallsOk.dite (fun _ => ?_) (fun _ => CallsOk.nil)
    erw [processed_onMessage]; exact CallsOk.nil
  · refine CallsOk.dite (fun hau => ?_) (fun _ => CallsOk.nil)
    erw [processed_onAttestation]
    intro ℓ hℓ b hb hh
    obtain rfl := List.mem_singleton.mp hℓ
    obtain rfl := List.mem_singleton.mp hb
    exact ho.self b hm hau.1 hh
  · exact CallsOk.nil

theorem attInv_transition {L : Local ep p} (h : AttInv A hon L)
    (r : Goldilocks.NodeState (epbsAC (params L)) × List (Goldilocks.Cut (epbsAC (params L)))) :
    AttInv A hon (transition L r) := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun c hc => ?_⟩
  change c ∈ L.outbox ++ _ at hc
  rcases List.mem_append.mp hc with hc | hc
  · exact h.2.2.2 c hc
  · obtain ⟨cut, -, hc⟩ := List.mem_flatMap.mp hc
    cases cut with
    | fg _ => cases hc
    | ac l =>
      obtain ⟨e, -, rfl⟩ := List.mem_map.mp hc
      exact ⟨fun a ha => (by cases ha), h.seen_filter _⟩

theorem attInv_cert_ite {U : Local ep p} (h : AttInv A hon U) {c : Prop} [Decidable c]
    (x : List (Nat × PaymentEvidence p.n)) (y : List (Bid p.n × Nat)) :
    AttInv A hon (if c then {U with certificates := x, reservations := y} else U) := by
  split
  · exact h
  · exact h

theorem attInv_ingest {L : Local ep p} (h : AttInv A hon L) (o : Object p.n)
    (ds : List (Item p.n × Nat)) (ho : PartsOk A hon o) : AttInv A hon (ingest L o ds) := by
  classical
  let U : Local ep p := {L with
    seen := o :: L.seen
    relay := if o.auth = .none then L.relay else o :: L.relay}
  have hU : AttInv A hon U := by
    refine ⟨fun z hz => ?_, fun z hz => ?_, h.2.2.1, h.2.2.2⟩
    · rcases List.mem_cons.mp hz with rfl | hz
      · exact ho
      · exact h.1 z hz
    · change z ∈ (if o.auth = Auth.none then L.relay else o :: L.relay) at hz
      split at hz
      · exact h.2.1 z hz
      · rcases List.mem_cons.mp hz with rfl | hz
        · exact ho
        · exact h.2.1 z hz
  unfold Family.ingest
  split
  · exact h
  split
  · exact h
  split
  · refine ⟨h.1, h.2.1, fun e he => ?_, h.2.2.2⟩
    have he' : e ∈ L.pending ++ L.inbox ∨ e = (o, ds) := by
      change e ∈ (if (o, ds) ∈ L.pending then L.pending else L.pending ++ [(o, ds)]) ++ L.inbox
        at he
      split at he <;> simp only [List.mem_append, List.mem_singleton] at he ⊢ <;> tauto
    rcases he' with he' | rfl
    · exact h.2.2.1 e he'
    · exact ho
  dsimp only
  split
  · split
    · exact attInv_transition hU _
    · exact hU
  · split
    · exact attInv_transition hU _
    · exact hU
  · exact hU
  · split
    · split
      · refine attInv_cert_ite (attInv_transition ?_ _) _ _
        exact hU
      · exact hU
    · exact hU

theorem attInv_release {L : Local ep p} (h : AttInv A hon L) : AttInv A hon (release L) := by
  unfold Family.release
  dsimp only
  split
  · exact h
  · refine ⟨h.1, h.2.1, h.2.2.1, fun c hc => ?_⟩
    rcases List.mem_append.mp hc with hc | hc
    · exact h.2.2.2 c hc
    · obtain rfl := List.mem_singleton.mp hc
      exact ⟨fun a ha => (by cases ha), h.seen_filter _⟩

theorem attInv_retry (hn : 0 < p.n) (k : Nat) {L : Local ep p} (h : AttInv A hon L) :
    CallsOk A hon (retryCalls hn k L) ∧ AttInv A hon (retry k L) := by
  classical
  induction k generalizing L with
  | zero => exact ⟨CallsOk.nil, h⟩
  | succ k ih =>
    unfold retry retryCalls
    split
    next hf =>
      simp only [hf]
      exact ⟨CallsOk.nil, h⟩
    next e he =>
      simp only [he]
      let U : Local ep p := {L with pending := L.pending.erase e}
      have hU : AttInv A hon U := h.of (fun _ h => h) (fun _ h => h) (fun f hf => by
        rcases List.mem_append.mp hf with hf | hf
        · exact List.mem_append_left _ (List.mem_of_mem_erase hf)
        · exact List.mem_append_right _ hf) (fun _ h => h)
      have hp : PartsOk A hon e.1 :=
        h.2.2.1 e (List.mem_append_left _ (List.mem_of_find?_eq_some he))
      obtain ⟨hc, hs⟩ := ih (attInv_release (attInv_ingest hU e.1 e.2 hp))
      exact ⟨(callsOk_ingest U e.1 e.2 hp).append hc, hs⟩

theorem attInv_process (hn : 0 < p.n) {L : Local ep p} (h : AttInv A hon L) (o : Object p.n)
    (ds : List (Item p.n × Nat)) (ho : PartsOk A hon o) :
    CallsOk A hon (processCalls hn L o ds) ∧ AttInv A hon (process L o ds) := by
  suffices H : ∀ (xs : List (Object p.n)) (U : Local ep p), (∀ x ∈ xs, PartsOk A hon x) →
      AttInv A hon U → CallsOk A hon (foldCalls hn ds xs U) ∧
        AttInv A hon (xs.foldl (fun u x => let v := release (ingest u x ds)
          retry v.pending.length v) U) from
    H _ _ (fun x hx => ho.part (List.mem_reverse.mp hx)) h
  intro xs
  induction xs with
  | nil => intro U _ hU; exact ⟨CallsOk.nil, hU⟩
  | cons x xs ih =>
    intro U hxs hU
    have hx := hxs x List.mem_cons_self
    have hI := attInv_release (attInv_ingest hU x ds hx)
    obtain ⟨hc, hs⟩ := attInv_retry hn (release (ingest U x ds)).pending.length hI
    obtain ⟨hc', hs'⟩ := ih _ (fun y hy => hxs y (List.mem_cons_of_mem _ hy)) hs
    exact ⟨((callsOk_ingest U x ds hx).append hc).append hc', hs'⟩

theorem attInv_recordOwn (hn : 0 < p.n) {L : Local ep p} (h : AttInv A hon L) (o : Object p.n)
    (ds : List (Item p.n × Nat)) (ho : PartsOk A hon o) :
    CallsOk A hon (recordOwnCalls hn L o ds) ∧ AttInv A hon (recordOwn L o ds) := by
  classical
  have hR : AttInv A hon (noteProposals L [o] ds) := h
  let v := release (ingest (noteProposals L [o] ds) o ds)
  have hv : AttInv A hon v := attInv_release (attInv_ingest hR o ds ho)
  obtain ⟨hc, hU⟩ := attInv_retry hn (if L.atTick then 0 else v.pending.length) hv
  have hc0 := (callsOk_ingest (noteProposals L [o] ds) o ds ho).append hc
  have hite : ∀ {c : Prop} [Decidable c] {X Y : Local ep p}, AttInv A hon X →
      AttInv A hon Y → AttInv A hon (if c then X else Y) := by
    intro c _ X Y hX hY; split; exacts [hX, hY]
  refine ⟨?_, ?_⟩
  · unfold recordOwnCalls
    refine hc0.append ?_
    split
    · refine CallsOk.ite ?_ CallsOk.nil
      exact (attInv_retry hn _ (attInv_transition hU _)).1
    · exact CallsOk.nil
  · unfold Family.recordOwn
    dsimp only
    split
    · exact hite (attInv_retry hn _ (attInv_transition hU _)).2 hU
    · exact hU


theorem attInv_inbox (hn : 0 < p.n) (es : List (Object p.n × List (Item p.n × Nat)))
    {L : Local ep p} (hes : ∀ e ∈ es, PartsOk A hon e.1) (h : AttInv A hon L) :
    CallsOk A hon (inboxCalls hn es L) ∧
      AttInv A hon (es.foldl (fun u e => process u e.1 e.2) L) := by
  induction es generalizing L with
  | nil => exact ⟨CallsOk.nil, h⟩
  | cons e es ih =>
    obtain ⟨hc, hs⟩ := attInv_process hn h e.1 e.2 (hes e List.mem_cons_self)
    obtain ⟨hc', hs'⟩ := ih (fun x hx => hes x (List.mem_cons_of_mem _ hx)) hs
    exact ⟨hc.append hc', hs'⟩

theorem AttInv.flush {U : Local ep p} (h : AttInv A hon U) :
    AttInv A hon {U with outbox := []} ∧ ∀ c ∈ U.outbox, OutOk A hon c :=
  ⟨⟨h.1, h.2.1, h.2.2.1, fun _ hc => by cases hc⟩,
    fun c hc => ⟨fun a ha => absurd ha ((h.2.2.2 c hc).1 a), (h.2.2.2 c hc).2⟩⟩

/-- A duty processes only attestations of `A` (honest signers), keeps the invariant, and outputs
FG attestations only that it signs itself. -/
theorem attInv_act (hn : 0 < p.n) {L : Local ep p} (h : AttInv A hon L) (d : Duty) :
    CallsOk A hon (actCalls hn L d) ∧ AttInv A hon (act L d).1 ∧
      ∀ c ∈ (act L d).2, OutOk (fun a => A a ∨ signedIn (actCalls hn L d) a) hon c := by
  classical
  have lift : ∀ {c : Candidate p.n}, OutOk A hon c →
      OutOk (fun a => A a ∨ signedIn (actCalls hn L d) a) hon c := fun hc =>
    ⟨fun a ha => Or.inl (hc.1 a ha), fun z hz => (hc.2 z hz).mono fun _ h => Or.inl h⟩
  have noOut : ∀ {X : Local ep p}, AttInv A hon X → (∀ c ∈ ([] : List (Candidate p.n)),
      OutOk (fun a => A a ∨ signedIn (actCalls hn L d) a) hon c) := fun _ _ hc => by cases hc
  cases d with
  | retry =>
    obtain ⟨hc, hs⟩ := attInv_retry hn L.pending.length h
    exact ⟨hc, hs, fun c hc => by cases hc⟩
  | receive t =>
    have hS : AttInv A hon {L with time := t, inbox := []} :=
      h.of (fun _ h => h) (fun _ h => h) (fun e he => by
        simp only [List.append_nil] at he
        exact List.mem_append_left _ he) (fun _ h => h)
    obtain ⟨hc, hU⟩ := attInv_inbox hn L.inbox
      (fun e he => h.2.2.1 e (List.mem_append_right _ he)) hS
    exact ⟨hc, hU.flush.1, fun c hc => lift (hU.flush.2 c hc)⟩
  | tick t =>
    have hU := attInv_transition h ((Goldilocks.Node.acCall L.key L.node t .tick).1,
      [(Goldilocks.Node.acCall L.key L.node t .tick).2])
    exact ⟨CallsOk.nil, hU.flush.1, fun c hc => lift (hU.flush.2 c hc)⟩
  | propose s =>
    refine ⟨CallsOk.nil, ?_⟩
    generalize hX : act L (.propose s) = X
    unfold act at hX
    dsimp only at hX
    split at hX <;> subst hX
    · exact ⟨h, fun c hc => by cases hc⟩
    · refine ⟨h, fun c hc => ?_⟩
      obtain rfl := List.mem_singleton.mp hc
      exact ⟨fun a ha => (by cases ha), fun z hz => (h.seen_filter _ z hz).mono fun _ h => Or.inl h⟩
  | offer s =>
    refine ⟨CallsOk.nil, ?_⟩
    generalize hX : act L (.offer s) = X
    unfold act at hX
    dsimp only at hX
    split at hX <;> subst hX
    · refine ⟨h, fun c hc => ?_⟩
      obtain rfl := List.mem_singleton.mp hc
      exact ⟨fun a ha => (by cases ha), fun z hz => (by cases hz)⟩
    · exact ⟨h, fun c hc => by cases hc⟩
  | release =>
    have hU := attInv_release h
    exact ⟨CallsOk.nil, hU.flush.1, fun c hc => lift (hU.flush.2 c hc)⟩
  | attest =>
    clear lift noOut
    by_cases hp : (params L).toParams.IsPublic L.time
    · rw [act_attest_of_public L hp]
      simp only [actCalls, eq_false (not_not.2 hp), ↓reduceIte]
      rcases hB : (Goldilocks.Node.acToFG L.node L.time).2.2 with _ | B <;> simp only []
      · exact ⟨CallsOk.nil, h, fun c hc => by cases hc⟩
      · have hcalls : ∀ x, CallsOk A hon [(FGLabel.attest B x :
            FGLabel (params L).toParams (Header p.n))] := by
          intro x ℓ hℓ b hb
          obtain rfl := List.mem_singleton.mp hℓ
          cases hb
        rcases ha : (Goldilocks.Node.acToFG L.node L.time).1.fg.attest
            (Goldilocks.Node.acToFG L.node L.time).1.record L.key B with _ | ⟨a, rec⟩ <;>
          simp only []
        · exact ⟨hcalls _, h, fun c hc => by cases hc⟩
        · refine ⟨hcalls _, h, fun c hc => ?_⟩
          obtain rfl := List.mem_singleton.mp hc
          refine ⟨fun b hb => ?_, fun z hz => by cases hz⟩
          cases hb
          exact Or.inr ⟨B, by simp⟩
    · rw [act_attest_of_not_public L hp]
      simp only [actCalls, eq_true hp, ↓reduceIte]
      exact ⟨CallsOk.nil, h, fun c hc => by cases hc⟩

end Steps

theorem signedIn_iff {P : Goldilocks.Params} {ACP : Type} {ℓs : List (FGLabel P ACP)}
    {a : FG.Att P.n} : signedIn ℓs a ↔ ∃ src, FGLabel.attest src (some a) ∈ ℓs := Iff.rfl

theorem callsOk_iff {P : Goldilocks.Params} {ACP : Type} {A : FG.Att P.n → Prop}
    {hon : Fin P.n → Prop} {ℓs : List (FGLabel P ACP)} :
    CallsOk A hon ℓs ↔ ∀ ℓ ∈ ℓs, ∀ a ∈ ℓ.processed, hon a.val → A a := Iff.rfl

section Honest

variable {A : FG.Att p.n → Prop} {hon hon' : Fin p.n → Prop}

theorem fgOk_iff {x : Object p.n} :
    FgOk A hon x ↔ ∀ a, x.msg = .data (.fg a) → x.auth = .signed a.val .fg → hon a.val → A a :=
  Iff.rfl

theorem partsOk_iff {x : Object p.n} : PartsOk A hon x ↔ ∀ w ∈ x.parts, FgOk A hon w := Iff.rfl

theorem attInv_iff {L : Local ep p} :
    AttInv A hon L ↔ (∀ z ∈ L.seen, PartsOk A hon z) ∧ (∀ z ∈ L.relay, PartsOk A hon z) ∧
      (∀ e ∈ L.pending ++ L.inbox, PartsOk A hon e.1) ∧
      ∀ c ∈ L.outbox, (∀ a, c.1 ≠ .data (.fg a)) ∧ ∀ z ∈ c.2, PartsOk A hon z := Iff.rfl

theorem outOk_iff {c : Candidate p.n} :
    OutOk A hon c ↔ (∀ a, c.1 = .data (.fg a) → A a) ∧ ∀ z ∈ c.2, PartsOk A hon z := Iff.rfl

theorem PartsOk.mono_hon {x : Object p.n} (h : PartsOk A hon x) (hh : ∀ k, hon' k → hon k) :
    PartsOk A hon' x := fun w hw a hm hs hk => h w hw a hm hs (hh _ hk)

theorem AttInv.mono_hon {L : Local ep p} (h : AttInv A hon L) (hh : ∀ k, hon' k → hon k) :
    AttInv A hon' L :=
  ⟨fun z hz => (h.1 z hz).mono_hon hh, fun z hz => (h.2.1 z hz).mono_hon hh,
    fun e he => (h.2.2.1 e he).mono_hon hh,
    fun c hc => ⟨(h.2.2.2 c hc).1, fun z hz => ((h.2.2.2 c hc).2 z hz).mono_hon hh⟩⟩

end Honest

/-! ## Own proposals carry attestations of the store

`PayInv K S L`: every item part of an object the node holds, signed by `K` as proposer, carries
only attestations of `S`. With `K` the node's key and `S` its attestations at the start of a step,
the step keeps it, and every own block the step accepts has its payload in `S` (`OwnCalls`). -/

section Payload

/-- Every item part of `x` signed by `K` as proposer carries attestations of `S`. -/
def PayOk (K : Fin p.n) (S : List (FG.Att p.n)) (x : Object p.n) : Prop :=
  ∀ w ∈ x.parts, ∀ (i : Item p.n) (s : Nat), w.msg = .item i → w.auth = .signed K (.proposer s) →
    ∀ a ∈ i.atts, a ∈ S

/-- The objects the node holds are `PayOk`. -/
def PayInv (K : Fin p.n) (S : List (FG.Att p.n)) (L : Local ep p) : Prop :=
  (∀ z ∈ L.seen, PayOk K S z) ∧ (∀ z ∈ L.relay, PayOk K S z) ∧
    (∀ e ∈ L.pending ++ L.inbox, PayOk K S e.1) ∧
    ∀ c ∈ L.outbox, (∀ (i : Item p.n), c.1 ≠ .item i) ∧ ∀ z ∈ c.2, PayOk K S z

/-- Every own block that the calls accept has its payload in `S`. -/
def OwnCalls {P : Goldilocks.Params} {ACP : Type} (K : Fin P.n) (S : List (FG.Att P.n))
    (ℓs : List (FGLabel P ACP)) : Prop :=
  ∀ B, FGLabel.block B true ∈ ℓs → B.proposer = K → ∀ a ∈ B.fgPayload, a ∈ S

variable {K : Fin p.n} {S S' : List (FG.Att p.n)}

theorem payOk_iff {x : Object p.n} : PayOk K S x ↔ ∀ w ∈ x.parts, ∀ (i : Item p.n) (s : Nat),
    w.msg = .item i → w.auth = .signed K (.proposer s) → ∀ a ∈ i.atts, a ∈ S := Iff.rfl

theorem payInv_iff {L : Local ep p} : PayInv K S L ↔
    (∀ z ∈ L.seen, PayOk K S z) ∧ (∀ z ∈ L.relay, PayOk K S z) ∧
      (∀ e ∈ L.pending ++ L.inbox, PayOk K S e.1) ∧
      ∀ c ∈ L.outbox, (∀ (i : Item p.n), c.1 ≠ .item i) ∧ ∀ z ∈ c.2, PayOk K S z := Iff.rfl

theorem ownCalls_iff {P : Goldilocks.Params} {ACP : Type} {K : Fin P.n} {S : List (FG.Att P.n)}
    {ℓs : List (FGLabel P ACP)} : OwnCalls K S ℓs ↔
      ∀ B, FGLabel.block B true ∈ ℓs → B.proposer = K → ∀ a ∈ B.fgPayload, a ∈ S := Iff.rfl

theorem PayOk.part {x w : Object p.n} (h : PayOk K S x) (hw : w ∈ x.parts) : PayOk K S w :=
  fun u hu => h u (Obj.Contains.trans hw hu)

theorem PayOk.mono {x : Object p.n} (h : PayOk K S x) (hS : S ⊆ S') : PayOk K S' x :=
  fun w hw i s hm ha a hai => hS (h w hw i s hm ha a hai)

theorem PayOk.mk {au : Auth p.n Role} {m : Msg (Item p.n) (Body p.n)} {cs : List (Object p.n)}
    (hm : ∀ (i : Item p.n) (s : Nat), m = .item i → au = .signed K (.proposer s) →
      ∀ a ∈ i.atts, a ∈ S) (hcs : ∀ z ∈ cs, PayOk K S z) : PayOk K S (.mk au m cs) := by
  intro w hw
  rw [Obj.parts_eq, List.mem_cons] at hw
  rcases hw with rfl | hw
  · exact hm
  · obtain ⟨z, hz, hwz⟩ := List.mem_flatMap.mp hw
    exact hcs z hz w hwz

theorem PayInv.mono {L : Local ep p} (h : PayInv K S L) (hS : S ⊆ S') : PayInv K S' L :=
  ⟨fun z hz => (h.1 z hz).mono hS, fun z hz => (h.2.1 z hz).mono hS,
    fun e he => (h.2.2.1 e he).mono hS,
    fun c hc => ⟨(h.2.2.2 c hc).1, fun z hz => ((h.2.2.2 c hc).2 z hz).mono hS⟩⟩

theorem PayInv.of {L U : Local ep p} (h : PayInv K S L) (hs : ∀ z ∈ U.seen, z ∈ L.seen)
    (hr : ∀ z ∈ U.relay, z ∈ L.relay)
    (hq : ∀ e ∈ U.pending ++ U.inbox, e ∈ L.pending ++ L.inbox)
    (ho : ∀ c ∈ U.outbox, c ∈ L.outbox) : PayInv K S U :=
  ⟨fun z hz => h.1 z (hs z hz), fun z hz => h.2.1 z (hr z hz), fun e he => h.2.2.1 e (hq e he),
    fun c hc => h.2.2.2 c (ho c hc)⟩

theorem OwnCalls.nil {P : Goldilocks.Params} {ACP : Type} {K : Fin P.n} {S : List (FG.Att P.n)} :
    OwnCalls (ACP := ACP) K S [] := fun _ h => by cases h

theorem OwnCalls.append {P : Goldilocks.Params} {ACP : Type} {K : Fin P.n}
    {S : List (FG.Att P.n)} {ℓs ℓs' : List (FGLabel P ACP)} (h : OwnCalls K S ℓs)
    (h' : OwnCalls K S ℓs') : OwnCalls K S (ℓs ++ ℓs') := fun B hB =>
  (List.mem_append.mp hB).elim (h B) (h' B)

theorem OwnCalls.ite {P : Goldilocks.Params} {ACP : Type} {K : Fin P.n} {S : List (FG.Att P.n)}
    {c : Prop} [Decidable c] {ℓs ℓs' : List (FGLabel P ACP)} (h : OwnCalls K S ℓs)
    (h' : OwnCalls K S ℓs') : OwnCalls K S (if c then ℓs else ℓs') := by
  split
  · exact h
  · exact h'

theorem OwnCalls.dite {P : Goldilocks.Params} {ACP : Type} {K : Fin P.n}
    {S : List (FG.Att P.n)} {c : Prop} [Decidable c] {ℓs ℓs' : List (FGLabel P ACP)}
    (h : c → OwnCalls K S ℓs) (h' : ¬ c → OwnCalls K S ℓs') :
    OwnCalls K S (if c then ℓs else ℓs') := by
  by_cases hc : c
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]; exact h hc
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]; exact h' hc

theorem PayInv.seen_filter {L : Local ep p} (h : PayInv K S L) (f : Object p.n → Bool) :
    ∀ z ∈ L.seen.filter f, PayOk K S z := fun z hz => h.1 z (List.mem_filter.mp hz).1

theorem mem_fgCalls_onBlock {P : Goldilocks.Params} {Ac : NodeAC P} (self : Fin P.n)
    (st : NodeState Ac) (t : Time) (B : Ac.Blk) {B' : Ac.Blk} {acc : Bool}
    (h : FGLabel.block B' acc ∈ fgCalls (Node.onBlock self st t B).2) : B' = B := by
  unfold Node.onBlock at h
  split at h
  · simp at h
  · split at h
    · simp only [fgCalls_cons_fg, fgCalls_nil, List.mem_singleton] at h
      cases h; rfl
    · simp only [Node.acCall, fgCalls_cons_fg, fgCalls_cons_ac, fgCalls_nil,
        List.mem_singleton] at h
      cases h; rfl

theorem ownCalls_ingest (L : Local ep p) (o : Object p.n) (ds : List (Item p.n × Nat))
    (ho : PayOk K S o) (hK : L.key = K) : OwnCalls K S (ingestCalls L o ds) := by
  classical
  by_cases hs : o ∈ L.seen
  · simp only [ingestCalls, hs, ↓reduceIte]; exact OwnCalls.nil
  by_cases hf : futureSlot L o
  · simp only [ingestCalls, hs, hf, ↓reduceIte]; exact OwnCalls.nil
  by_cases hmd : missingDependency L o
  · simp only [ingestCalls, hs, hf, hmd, ↓reduceIte]; exact OwnCalls.nil
  simp only [ingestCalls, hs, hf, hmd, ↓reduceIte]
  rcases hm : o.msg with i | (m | a | _) <;> try simp only []
  · rcases ha : o.auth with ⟨k, (_ | _ | s | _ | _ | _)⟩ | _ <;> (try simp only []) <;>
      try exact OwnCalls.nil
    rcases hd : ds.lookup i with _ | d <;> (try simp only [])
    · exact OwnCalls.nil
    refine OwnCalls.dite (fun _ => ?_) (fun _ => OwnCalls.nil)
    intro B hB hp a hai
    have hBe := mem_fgCalls_onBlock (Ac := epbsAC (params L)) _ _ _ _ hB
    subst hBe
    change k = K at hp
    subst hp
    exact ho o (Obj.Contains.refl o) i s hm ha a hai
  · refine OwnCalls.dite (fun _ => ?_) (fun _ => OwnCalls.nil)
    erw [processed_onMessage]; exact OwnCalls.nil
  · refine OwnCalls.dite (fun _ => ?_) (fun _ => OwnCalls.nil)
    erw [processed_onAttestation]
    intro B hB
    cases List.mem_singleton.mp hB
  · exact OwnCalls.nil

theorem payInv_transition {L : Local ep p} (h : PayInv K S L)
    (r : Goldilocks.NodeState (epbsAC (params L)) × List (Goldilocks.Cut (epbsAC (params L)))) :
    PayInv K S (transition L r) := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun c hc => ?_⟩
  change c ∈ L.outbox ++ _ at hc
  rcases List.mem_append.mp hc with hc | hc
  · exact h.2.2.2 c hc
  · obtain ⟨cut, -, hc⟩ := List.mem_flatMap.mp hc
    cases cut with
    | fg _ => cases hc
    | ac l =>
      obtain ⟨e, -, rfl⟩ := List.mem_map.mp hc
      exact ⟨fun i hi => (by cases hi), h.seen_filter _⟩

theorem payInv_cert_ite {U : Local ep p} (h : PayInv K S U) {c : Prop} [Decidable c]
    (x : List (Nat × PaymentEvidence p.n)) (y : List (Bid p.n × Nat)) :
    PayInv K S (if c then {U with certificates := x, reservations := y} else U) := by
  split
  · exact h
  · exact h

theorem payInv_ingest {L : Local ep p} (h : PayInv K S L) (o : Object p.n)
    (ds : List (Item p.n × Nat)) (ho : PayOk K S o) : PayInv K S (ingest L o ds) := by
  classical
  let U : Local ep p := {L with
    seen := o :: L.seen
    relay := if o.auth = .none then L.relay else o :: L.relay}
  have hU : PayInv K S U := by
    refine ⟨fun z hz => ?_, fun z hz => ?_, h.2.2.1, h.2.2.2⟩
    · rcases List.mem_cons.mp hz with rfl | hz
      · exact ho
      · exact h.1 z hz
    · change z ∈ (if o.auth = Auth.none then L.relay else o :: L.relay) at hz
      split at hz
      · exact h.2.1 z hz
      · rcases List.mem_cons.mp hz with rfl | hz
        · exact ho
        · exact h.2.1 z hz
  unfold Family.ingest
  split
  · exact h
  split
  · exact h
  split
  · refine ⟨h.1, h.2.1, fun e he => ?_, h.2.2.2⟩
    have he' : e ∈ L.pending ++ L.inbox ∨ e = (o, ds) := by
      change e ∈ (if (o, ds) ∈ L.pending then L.pending else L.pending ++ [(o, ds)]) ++ L.inbox
        at he
      split at he <;> simp only [List.mem_append, List.mem_singleton] at he ⊢ <;> tauto
    rcases he' with he' | rfl
    · exact h.2.2.1 e he'
    · exact ho
  dsimp only
  split
  · split
    · exact payInv_transition hU _
    · exact hU
  · split
    · exact payInv_transition hU _
    · exact hU
  · exact hU
  · split
    · split
      · refine payInv_cert_ite (payInv_transition ?_ _) _ _
        exact hU
      · exact hU
    · exact hU

theorem payInv_release {L : Local ep p} (h : PayInv K S L) : PayInv K S (release L) := by
  unfold Family.release
  dsimp only
  split
  · exact h
  · refine ⟨h.1, h.2.1, h.2.2.1, fun c hc => ?_⟩
    rcases List.mem_append.mp hc with hc | hc
    · exact h.2.2.2 c hc
    · obtain rfl := List.mem_singleton.mp hc
      exact ⟨fun i hi => (by cases hi), h.seen_filter _⟩

theorem key_retry (k : Nat) (L : Local ep p) : (retry k L).key = L.key := by
  have h := key'_retry (Nat.zero_lt_of_lt L.key.isLt) k L
  rwa [key'_eq, key'_eq] at h

theorem key_ingest (L : Local ep p) (o : Object p.n) (ds : List (Item p.n × Nat)) :
    (ingest L o ds).key = L.key := (Prod.mk.inj (ingest_key_time L o ds)).1

theorem payInv_retry (hn : 0 < p.n) (k : Nat) {L : Local ep p} (h : PayInv K S L)
    (hK : L.key = K) : OwnCalls K S (retryCalls hn k L) ∧ PayInv K S (retry k L) := by
  classical
  induction k generalizing L with
  | zero => exact ⟨OwnCalls.nil, h⟩
  | succ k ih =>
    unfold retry retryCalls
    split
    next hf =>
      simp only [hf]
      exact ⟨OwnCalls.nil, h⟩
    next e he =>
      simp only [he]
      let U : Local ep p := {L with pending := L.pending.erase e}
      have hU : PayInv K S U := h.of (fun _ h => h) (fun _ h => h) (fun f hf => by
        rcases List.mem_append.mp hf with hf | hf
        · exact List.mem_append_left _ (List.mem_of_mem_erase hf)
        · exact List.mem_append_right _ hf) (fun _ h => h)
      have hp : PayOk K S e.1 :=
        h.2.2.1 e (List.mem_append_left _ (List.mem_of_find?_eq_some he))
      have hK' : (release (ingest U e.1 e.2)).key = K := by
        rw [(release_node _).2.1, key_ingest]; exact hK
      obtain ⟨hc, hs⟩ := ih (payInv_release (payInv_ingest hU e.1 e.2 hp)) hK'
      exact ⟨(ownCalls_ingest U e.1 e.2 hp hK).append hc, hs⟩

theorem payInv_process (hn : 0 < p.n) {L : Local ep p} (h : PayInv K S L) (hK : L.key = K)
    (o : Object p.n) (ds : List (Item p.n × Nat)) (ho : PayOk K S o) :
    OwnCalls K S (processCalls hn L o ds) ∧ PayInv K S (process L o ds) := by
  suffices H : ∀ (xs : List (Object p.n)) (U : Local ep p), (∀ x ∈ xs, PayOk K S x) →
      PayInv K S U → U.key = K → OwnCalls K S (foldCalls hn ds xs U) ∧
        PayInv K S (xs.foldl (fun u x => let v := release (ingest u x ds)
          retry v.pending.length v) U) from
    H _ _ (fun x hx => ho.part (List.mem_reverse.mp hx)) h hK
  intro xs
  induction xs with
  | nil => intro U _ hU _; exact ⟨OwnCalls.nil, hU⟩
  | cons x xs ih =>
    intro U hxs hU hUK
    have hx := hxs x List.mem_cons_self
    have hI := payInv_release (payInv_ingest hU x ds hx)
    have hK' : (release (ingest U x ds)).key = K := by
      rw [(release_node _).2.1, key_ingest]; exact hUK
    obtain ⟨hc, hs⟩ := payInv_retry hn (release (ingest U x ds)).pending.length hI hK'
    obtain ⟨hc', hs'⟩ := ih _ (fun y hy => hxs y (List.mem_cons_of_mem _ hy)) hs
      ((key_retry _ _).trans hK')
    exact ⟨((ownCalls_ingest U x ds hx hUK).append hc).append hc', hs'⟩

theorem key_process (L : Local ep p) (o : Object p.n) (ds : List (Item p.n × Nat)) :
    (process L o ds).key = L.key := by
  have h := key'_process (Nat.zero_lt_of_lt L.key.isLt) L o ds
  rwa [key'_eq, key'_eq] at h

theorem payInv_recordOwn (hn : 0 < p.n) {L : Local ep p} (h : PayInv K S L) (hK : L.key = K)
    (o : Object p.n) (ds : List (Item p.n × Nat)) (ho : PayOk K S o) :
    OwnCalls K S (recordOwnCalls hn L o ds) ∧ PayInv K S (recordOwn L o ds) := by
  classical
  have hR : PayInv K S (noteProposals L [o] ds) := h
  let v := release (ingest (noteProposals L [o] ds) o ds)
  have hv : PayInv K S v := payInv_release (payInv_ingest hR o ds ho)
  have hvK : v.key = K := by
    change (release _).key = K
    rw [(release_node _).2.1, key_ingest]; exact hK
  obtain ⟨hc, hU⟩ := payInv_retry hn (if L.atTick then 0 else v.pending.length) hv hvK
  have hUK : (retry (if L.atTick then 0 else v.pending.length) v).key = K :=
    (key_retry _ _).trans hvK
  have hc0 := (ownCalls_ingest (noteProposals L [o] ds) o ds ho hK).append hc
  have hite : ∀ {c : Prop} [Decidable c] {X Y : Local ep p}, PayInv K S X →
      PayInv K S Y → PayInv K S (if c then X else Y) := by
    intro c _ X Y hX hY; split; exacts [hX, hY]
  refine ⟨?_, ?_⟩
  · unfold recordOwnCalls
    refine hc0.append ?_
    split
    · refine OwnCalls.ite ?_ OwnCalls.nil
      exact (payInv_retry hn _ (payInv_transition hU _) hUK).1
    · exact OwnCalls.nil
  · unfold Family.recordOwn
    dsimp only
    split
    · exact hite (payInv_retry hn _ (payInv_transition hU _) hUK).2 hU
    · exact hU

theorem payInv_inbox (hn : 0 < p.n) (es : List (Object p.n × List (Item p.n × Nat)))
    {L : Local ep p} (hes : ∀ e ∈ es, PayOk K S e.1) (h : PayInv K S L) (hK : L.key = K) :
    OwnCalls K S (inboxCalls hn es L) ∧
      PayInv K S (es.foldl (fun u e => process u e.1 e.2) L) := by
  induction es generalizing L with
  | nil => exact ⟨OwnCalls.nil, h⟩
  | cons e es ih =>
    obtain ⟨hc, hs⟩ := payInv_process hn h hK e.1 e.2 (hes e List.mem_cons_self)
    obtain ⟨hc', hs'⟩ := ih (fun x hx => hes x (List.mem_cons_of_mem _ hx)) hs
      ((key_process _ _ _).trans hK)
    exact ⟨hc.append hc', hs'⟩

/-- A duty accepts own blocks only with payloads of `S`, keeps the invariant, and outputs
candidates whose carried objects are `PayOk` and whose items carry attestations of the node's
store (when the node's own store is in `S`). -/
theorem payInv_act (hn : 0 < p.n) {L : Local ep p} (h : PayInv K S L) (hK : L.key = K)
    (hS : L.node.fg.atts ⊆ S) (d : Duty) :
    OwnCalls K S (actCalls hn L d) ∧ PayInv K S (act L d).1 ∧
      ∀ c ∈ (act L d).2, (∀ (i : Item p.n), c.1 = .item i → ∀ a ∈ i.atts, a ∈ S) ∧
        ∀ z ∈ c.2, PayOk K S z := by
  classical
  have flush : ∀ {U : Local ep p}, PayInv K S U → PayInv K S {U with outbox := []} ∧
      ∀ c ∈ U.outbox, (∀ (i : Item p.n), c.1 = .item i → ∀ a ∈ i.atts, a ∈ S) ∧
        ∀ z ∈ c.2, PayOk K S z := by
    intro U hU
    refine ⟨⟨hU.1, hU.2.1, hU.2.2.1, fun _ hc => by cases hc⟩, fun c hc => ⟨?_, (hU.2.2.2 c hc).2⟩⟩
    intro i hi
    exact absurd hi ((hU.2.2.2 c hc).1 i)
  cases d with
  | retry =>
    obtain ⟨hc, hs⟩ := payInv_retry hn L.pending.length h hK
    exact ⟨hc, hs, fun c hc => by cases hc⟩
  | receive t =>
    have hS0 : PayInv K S {L with time := t, inbox := []} :=
      h.of (fun _ h => h) (fun _ h => h) (fun e he => by
        simp only [List.append_nil] at he
        exact List.mem_append_left _ he) (fun _ h => h)
    obtain ⟨hc, hU⟩ := payInv_inbox hn L.inbox
      (fun e he => h.2.2.1 e (List.mem_append_right _ he)) hS0 hK
    exact ⟨hc, (flush hU).1, (flush hU).2⟩
  | tick t =>
    have hU := payInv_transition h ((Goldilocks.Node.acCall L.key L.node t .tick).1,
      [(Goldilocks.Node.acCall L.key L.node t .tick).2])
    exact ⟨OwnCalls.nil, (flush hU).1, (flush hU).2⟩
  | propose s =>
    refine ⟨OwnCalls.nil, ?_⟩
    generalize hX : act L (.propose s) = X
    unfold act at hX
    dsimp only at hX
    split at hX <;> subst hX
    · exact ⟨h, fun c hc => by cases hc⟩
    · refine ⟨h, fun c hc => ?_⟩
      obtain rfl := List.mem_singleton.mp hc
      refine ⟨fun i hi a ha => ?_, h.seen_filter _⟩
      cases hi
      exact hS (List.mem_filter.mp ha).1
  | offer s =>
    refine ⟨OwnCalls.nil, ?_⟩
    generalize hX : act L (.offer s) = X
    unfold act at hX
    dsimp only at hX
    split at hX <;> subst hX
    · refine ⟨h, fun c hc => ?_⟩
      obtain rfl := List.mem_singleton.mp hc
      exact ⟨fun i hi => (by cases hi), fun z hz => (by cases hz)⟩
    · exact ⟨h, fun c hc => by cases hc⟩
  | release =>
    have hU := payInv_release h
    exact ⟨OwnCalls.nil, (flush hU).1, (flush hU).2⟩
  | attest =>
    clear flush
    by_cases hp : (params L).toParams.IsPublic L.time
    · rw [act_attest_of_public L hp]
      simp only [actCalls, eq_false (not_not.2 hp), ↓reduceIte]
      rcases hB : (Goldilocks.Node.acToFG L.node L.time).2.2 with _ | B <;> simp only []
      · exact ⟨OwnCalls.nil, h, fun c hc => by cases hc⟩
      · have hcalls : ∀ x, OwnCalls K S [(FGLabel.attest B x :
            FGLabel (params L).toParams (Header p.n))] := by
          intro x B' hB'
          simp at hB'
        rcases ha : (Goldilocks.Node.acToFG L.node L.time).1.fg.attest
            (Goldilocks.Node.acToFG L.node L.time).1.record L.key B with _ | ⟨a, rec⟩ <;>
          simp only []
        · exact ⟨hcalls _, h, fun c hc => by cases hc⟩
        · refine ⟨hcalls _, h, fun c hc => ?_⟩
          obtain rfl := List.mem_singleton.mp hc
          exact ⟨fun i hi => (by cases hi), fun z hz => (by cases hz)⟩
    · rw [act_attest_of_not_public L hp]
      simp only [actCalls, eq_true hp, ↓reduceIte]
      exact ⟨OwnCalls.nil, h, fun c hc => by cases hc⟩

end Payload


end Calls

end Consensus.EpbsGoldilocks.FGProjection

end
