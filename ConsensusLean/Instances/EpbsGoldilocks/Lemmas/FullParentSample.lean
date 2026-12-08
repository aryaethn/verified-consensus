module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ProposerTally
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AttestDuty
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes

/-! # A FULL binding in the FG store carries its parent's payload

Blocks enter a node's FG store only through `Store.onBlock`, which the family reaches only from
the item branch of `Family.ingest`, and that branch requires `¬ missingDependency`: a header
binding its parent FULL is admitted only when the node is ready for the parent's payload, so it
holds a binding envelope of the parent and its payload stamp. Every other writer keeps the
blocks, and envelopes and stamps only grow. So every block of every node binds its parent FULL
only when that node has the parent's payload ready (`run_fullParentsSampled`). -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks

section Store

variable {P : Goldilocks.Params} {ACP : Type}

private theorem addAtts_blocks (st : Store P ACP) (l : List (FG.Att P.n)) :
    (st.addAtts l).blocks = st.blocks := by
  induction l generalizing st with
  | nil => rfl
  | cons a l ih =>
    refine (ih (st.onAttestation a)).trans ?_
    unfold Store.onAttestation
    split <;> rfl

private theorem updateFinality_blocks (st : Store P ACP) (σ : FG.ChainState P.n) :
    (st.updateFinality σ).blocks = st.blocks := by
  unfold Store.updateFinality
  dsimp only
  split <;> (try split_ifs) <;> split <;> (try split_ifs) <;> rfl

/-- An accepted block is new, has a held parent, and is the only block the store adds. -/
theorem store_onBlock_blocks {st st' : Store P ACP} {B : NodeBlock P ACP}
    (h : st.onBlock B = some st') : st.blocks B.root = none ∧
      st'.blocks = Function.update st.blocks B.root (some B) := by
  unfold Store.onBlock at h
  split at h
  · cases h
  split_ifs at h with hc
  split at h
  · cases h
  cases h
  refine ⟨?_, (addAtts_blocks ..).trans (updateFinality_blocks ..)⟩
  cases hb : st.blocks B.root with
  | none => rfl
  | some _ => exact (hc (Or.inl (by simp [hb]))).elim


/-- Processing attestations keeps the finalized block and the blocks. -/
theorem addAtts_F_blocks (st : Store P ACP) (l : List (FG.Att P.n)) :
    (st.addAtts l).F = st.F ∧ (st.addAtts l).blocks = st.blocks := by
  induction l generalizing st with
  | nil => exact ⟨rfl, rfl⟩
  | cons a l ih =>
    obtain ⟨h1, h2⟩ := ih (st.onAttestation a)
    refine ⟨h1.trans ?_, h2.trans ?_⟩ <;> (unfold Store.onAttestation; split <;> rfl)

/-- `update_finality` keeps the blocks and moves `F` only to a block it holds at `σ.F`. -/
theorem updateFinality_F_blocks (st : Store P ACP) (σ : FG.ChainState P.n) :
    (st.updateFinality σ).blocks = st.blocks ∧
      ((st.updateFinality σ).F = st.F ∨ st.blocks σ.F = some (st.updateFinality σ).F) := by
  unfold Store.updateFinality
  dsimp only
  split <;> (try split_ifs) <;> split <;> (try split_ifs) <;>
    first | exact ⟨rfl, Or.inl rfl⟩ | (refine ⟨rfl, Or.inr ?_⟩; simp_all)

/-- An accepted block keeps blocks keyed by their roots and the finalized block held. -/
theorem onBlock_keyed_F {st st' : Store P ACP} {B : NodeBlock P ACP}
    (h : st.onBlock B = some st') (hk : ∀ ρ X, st.blocks ρ = some X → X.root = ρ)
    (hF : st.F ∈ st.tree) :
    (∀ ρ X, st'.blocks ρ = some X → X.root = ρ) ∧ st'.F ∈ st'.tree := by
  have hnew : st.blocks B.root = none := (store_onBlock_blocks h).1
  have hbl : st'.blocks = Function.update st.blocks B.root (some B) := (store_onBlock_blocks h).2
  have hk' : ∀ ρ X, st'.blocks ρ = some X → X.root = ρ := by
    intro ρ X hX
    rw [hbl] at hX
    by_cases hρ : ρ = B.root
    · subst hρ
      rw [Function.update_self] at hX
      exact (Option.some.inj hX) ▸ rfl
    · rw [Function.update_of_ne hρ] at hX
      exact hk ρ X hX
  refine ⟨hk', ?_⟩
  have hF' : st'.F = st.F ∨ ∃ ρ, st'.blocks ρ = some st'.F := by
    unfold Store.onBlock at h
    split at h
    · cases h
    split_ifs at h
    split at h
    · cases h
    cases h
    rename_i σ' _
    obtain ⟨hF₁, hb₁⟩ := addAtts_F_blocks (Store.updateFinality _ σ') B.fgPayload
    obtain ⟨hb₂, hF₂⟩ := updateFinality_F_blocks
      { st with blocks := Function.update st.blocks B.root (some B),
                σ := Function.update st.σ B.root σ' } σ'
    rcases hF₂ with e | e
    · exact Or.inl (hF₁.trans e)
    · exact Or.inr ⟨_, by rw [hb₁, hb₂, hF₁]; exact e⟩
  change st'.blocks st'.F.root = some st'.F
  rcases hF' with e | ⟨ρ, e⟩
  · have hF0 : st.blocks st.F.root = some st.F := hF
    have hne : st.F.root ≠ B.root := fun hr => by rw [hr, hnew] at hF0; cases hF0
    rw [e, hbl, Function.update_of_ne hne]
    exact hF0
  · rw [hk' ρ _ e]
    exact e

end Store

section Local

variable {ep : EpbsParams} {p : Model.Public}

/-- The FG store of `L` is keyed by root, and each held block binding its parent FULL has its
parent held, with an observation of the parent's payload in the AC state. -/
def FullParentsSampled (L : Family.Local ep p) : Prop :=
  (∀ r D, L.node.fg.blocks r = some D → D.root = r) ∧
  ∀ r D, L.node.fg.blocks r = some D → D.parent = none ∨ ∃ Q,
    L.node.fg.blocks Q.root = some Q ∧ D.parent = some Q.root ∧
    (D.acPayload.parentPayload = some Q.acPayload.bid.digest →
      ReadyPayload Q L.node.ac.holds L.node.ac.sampled id)

namespace FullParentsSampled

/-- Admission of a held FULL-binding child needs its held parent's payload ready. -/
theorem sampled_of_binding {L : Family.Local ep p} (h : FullParentsSampled L) {B C : Beacon p.n}
    (hB : L.node.fg.blocks B.root = some B) (hC : L.node.fg.blocks C.root = some C)
    (hbind : ChildBinds B C .full) : ReadyPayload B L.node.ac.holds L.node.ac.sampled id := by
  rcases h.2 _ _ hC with hn | ⟨D, hD, hp, hs⟩
  · exact (Option.some_ne_none _ (hbind.1.symm.trans hn)).elim
  have hr := Option.some.inj (hp.symm.trans hbind.1)
  rw [hr] at hD
  obtain rfl := Option.some.inj (hD.symm.trans hB)
  exact hs hbind.2.2

theorem keep {L U : Family.Local ep p} (h : FullParentsSampled L)
    (hb : U.node.fg.blocks = L.node.fg.blocks)
    (ho : L.node.ac.observations ⊆ U.node.ac.observations)
    (hen : L.node.ac.envelopes ⊆ U.node.ac.envelopes) : FullParentsSampled U := by
  refine ⟨fun r D hD => h.1 r D (hb ▸ hD), fun r D hD => ?_⟩
  rcases h.2 r D (hb ▸ hD) with hn | ⟨Q, hQ, hp, hs⟩
  · exact Or.inl hn
  · exact Or.inr ⟨Q, hb ▸ hQ, hp, fun he => ready_mono hen ho (hs he)⟩

private theorem add {L U : Family.Local ep p} (h : FullParentsSampled L) (B : Beacon p.n)
    (hn : L.node.fg.blocks B.root = none)
    (hb : U.node.fg.blocks = Function.update L.node.fg.blocks B.root (some B))
    (ho : L.node.ac.observations ⊆ U.node.ac.observations)
    (hen : L.node.ac.envelopes ⊆ U.node.ac.envelopes)
    (Q : Beacon p.n) (hQ : L.node.fg.blocks Q.root = some Q) (hp : B.parent = some Q.root)
    (hs : B.acPayload.parentPayload = some Q.acPayload.bid.digest →
      ReadyPayload Q L.node.ac.holds L.node.ac.sampled id) : FullParentsSampled U := by
  have old {r : Nat} (hr : L.node.fg.blocks r ≠ none) :
      U.node.fg.blocks r = L.node.fg.blocks r := by
    rw [hb, Function.update_of_ne]
    rintro rfl
    exact hr hn
  have hQ' : U.node.fg.blocks Q.root = some Q :=
    (old (by rw [hQ]; exact Option.some_ne_none _)).trans hQ
  refine ⟨fun r D hD => ?_, fun r D hD => ?_⟩
  · rw [hb] at hD
    by_cases hr : r = B.root
    · subst hr
      rw [Function.update_self] at hD
      cases hD
      rfl
    · rw [Function.update_of_ne hr] at hD
      exact h.1 r D hD
  · rw [hb] at hD
    by_cases hr : r = B.root
    · subst hr
      rw [Function.update_self] at hD
      cases hD
      exact Or.inr ⟨Q, hQ', hp, fun he => ready_mono hen ho (hs he)⟩
    · rw [Function.update_of_ne hr] at hD
      rcases h.2 r D hD with hn' | ⟨X, hX, hpx, hs'⟩
      · exact Or.inl hn'
      · exact Or.inr ⟨X, (old (by rw [hX]; exact Option.some_ne_none _)).trans hX, hpx,
          fun he => ready_mono hen ho (hs' he)⟩

/-- The FG store after a block call is the old one or the old one with exactly `B` added. -/
private theorem node_onBlock_blocks (self : Fin p.n)
    {A : NodeAC (clock ep p (Nat.zero_lt_of_lt self.isLt)).toParams} (st : NodeState A)
    (t : Time) (B : A.Blk) :
    (Node.onBlock self st t B).1.fg.blocks = st.fg.blocks ∨
      (st.fg.blocks B.root = none ∧ (Node.onBlock self st t B).1.fg.blocks =
        Function.update st.fg.blocks B.root (some B)) := by
  unfold Node.onBlock
  split
  · exact Or.inl rfl
  split
  · exact Or.inl rfl
  · rename_i fg hf
    exact Or.inr (store_onBlock_blocks hf)

/-- The blocks after an admission: unchanged, or exactly one new block on an admitted item. -/
private def IngestBlocks (L : Family.Local ep p) (o : Wire.Object p.n)
    (U : Family.Local ep p) : Prop :=
  U.node.fg.blocks = L.node.fg.blocks ∨
    ∃ (i : Wire.Item p.n) (B : Beacon p.n), ¬ Family.missingDependency L o ∧
      o.msg = .item i ∧ B.parent = some (Wire.parentRoot ep.genesisRoot i.parent) ∧
      B.acPayload.parentPayload = i.header.parentPayload ∧
      L.node.fg.blocks B.root = none ∧
      U.node.fg.blocks = Function.update L.node.fg.blocks B.root (some B)

private theorem ingest_blocks (L : Family.Local ep p) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) : IngestBlocks L o (Family.ingest L o ds) := by
  classical
  unfold Family.ingest
  dsimp only
  split
  · exact Or.inl rfl
  split
  · exact Or.inl rfl
  split
  · exact Or.inl rfl
  split
  · exact Or.inl rfl
  rename_i hmiss
  split
  · rename_i m hm
    split <;> exact Or.inl rfl
  · rename_i a ha
    split
    · left
      change (Store.onAttestation L.node.fg a).blocks = _
      unfold Store.onAttestation
      split <;> rfl
    · exact Or.inl rfl
  · exact Or.inl rfl
  · rename_i i hi
    split
    · rename_i k s dg _ _
      split
      · let B := i.beacon ep.genesisRoot dg k
        let held := i.header.heads.held.filter fun v => v.slot + 1 = s
        let decl := Function.update L.node.ac.declarations B.root
          ⟨held, i.header.heads.support ∩ held⟩
        let U : Family.Local ep p := {L with
          seen := o :: L.seen
          node := {L.node with ac := {L.node.ac with declarations := decl}}}
        let W := Family.publish U (some o) (Node.onBlock U.key U.node U.time B)
        have hw : W.node.fg.blocks = L.node.fg.blocks ∨ (L.node.fg.blocks B.root = none ∧
            W.node.fg.blocks = Function.update L.node.fg.blocks B.root (some B)) :=
          node_onBlock_blocks U.key U.node U.time B
        have hW : IngestBlocks L o W := by
          rcases hw with hw | ⟨hn, hw⟩
          · exact Or.inl hw
          · exact Or.inr ⟨i, B, hmiss, hi, rfl, rfl, hn, hw⟩
        change IngestBlocks L o (if W.node.fg.blocks B.root = some B then _ else W)
        split <;> exact hW
      · exact Or.inl rfl
    · exact Or.inl rfl

theorem ingest {L : Family.Local ep p} (h : FullParentsSampled L) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) : FullParentsSampled (Family.ingest L o ds) := by
  have ho := observations_ingest L o ds
  have hen := (receipts_ingest L o ds).2.1
  rcases ingest_blocks L o ds with hb | ⟨i, B, hmiss, hi, hp, hpp, hn, hb⟩
  · exact h.keep hb ho hen
  · unfold Family.missingDependency at hmiss
    have hm := fun h' => hmiss ⟨i, hi, h'⟩
    revert hm
    cases hP : L.node.fg.blocks (Wire.parentRoot ep.genesisRoot i.parent) with
    | none => exact fun hm => (hm trivial).elim
    | some Q =>
      intro hm
      have hr : Q.root = Wire.parentRoot ep.genesisRoot i.parent := h.1 _ _ hP
      refine h.add B hn hb ho hen Q (hr ▸ hP) (hr ▸ hp) fun he => ?_
      by_contra hn'
      exact hm ⟨hpp ▸ he, hn'⟩

private theorem node_release (L : Family.Local ep p) : (Family.release L).node = L.node := by
  simp only [Family.release]
  split <;> rfl

theorem release {L : Family.Local ep p} (h : FullParentsSampled L) :
    FullParentsSampled (Family.release L) :=
  h.keep (by rw [node_release]) (by rw [node_release]) (by rw [node_release])

theorem retry {L : Family.Local ep p} (h : FullParentsSampled L) (k : Nat) :
    FullParentsSampled (Family.retry k L) := by
  classical
  induction k generalizing L with
  | zero => exact h
  | succ k ih =>
    simp only [Family.retry]
    split
    · exact h
    · rename_i e _
      exact ih (release (ingest (L := {L with pending := L.pending.erase e}) h e.1 e.2))

theorem process {L : Family.Local ep p} (h : FullParentsSampled L) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) : FullParentsSampled (Family.process L o ds) := by
  unfold Family.process
  have hr : FullParentsSampled (Family.noteProposals L o.parts ds) := h
  refine List.foldlRecOn (motive := FullParentsSampled) _ _ hr ?_
  intro U hu x _
  exact retry (release (ingest hu x ds)) _

theorem recordOwn {L : Family.Local ep p} (h : FullParentsSampled L) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) : FullParentsSampled (Family.recordOwn L o ds) := by
  let R := Family.noteProposals L [o] ds
  have hr : FullParentsSampled R := h
  let U := Family.release (Family.ingest R o ds)
  have hp := retry (release (ingest hr o ds)) (if L.atTick then 0 else U.pending.length)
  simp only [Family.recordOwn]
  exact hp

theorem act {L : Family.Local ep p} (h : FullParentsSampled L) (d : Duty) :
    FullParentsSampled (Family.act L d).1 := by
  have ho := observations_act L d
  have hen := (receipts_act L d).2.1
  cases d with
  | receive t =>
    have go (xs : List (Wire.Object p.n × List (Wire.Item p.n × Nat))) (U : Family.Local ep p)
        (hU : FullParentsSampled U) :
        FullParentsSampled (xs.foldl (fun u (o, ds) => Family.process u o ds) U) := by
      induction xs generalizing U with
      | nil => exact hU
      | cons x xs ih => exact ih _ (process hU x.1 x.2)
    exact go L.inbox {L with time := t, inbox := []} h
  | tick t => exact h.keep rfl ho hen
  | propose s =>
    refine h.keep ?_ ho hen
    simp only [Family.act]
    split <;> rfl
  | offer s =>
    refine h.keep ?_ ho hen
    simp only [Family.act]
    split_ifs with hc
    · rw [ite_eq_left hc]
    · rw [ite_eq_right hc]
  | release => exact h.keep (by simp only [Family.act, node_release]) ho hen
  | retry => exact retry h _
  | attest =>
    refine h.keep ?_ ho hen
    by_cases hp : (Family.params L).toParams.IsPublic L.time
    · have e := Family.act_attest_of_public L hp
      rw [e]
      dsimp only
      split
      · rfl
      · dsimp only
        split <;> rfl
    · rw [Family.act_attest_of_not_public L hp]

theorem init (k : Fin p.n) (own : Role → Bool) :
    FullParentsSampled (Family.init ep p k own) := by
  refine ⟨fun r D hD => ?_, fun r D hD => ?_⟩ <;>
  · change (if r = ep.genesisRoot then some _ else none) = some D at hD
    split at hD
    · cases hD
      first | exact (by assumption : r = ep.genesisRoot).symm | exact Or.inl rfl
    · cases hD

end FullParentsSampled

end Local

section Run

open Model

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {E : Env V}

/-- Every node at every cut binds a held parent FULL only with an observation of its payload. -/
theorem run_fullParentsSampled (ρ : Run (epbsFamily ep) E) (i : Nat) (v : V) :
    FullParentsSampled (ρ.stateBefore i v).st := by
  induction i with
  | zero => exact FullParentsSampled.init _ _
  | succ i ih =>
    cases he : ρ.events[i]? with
    | none =>
      have h : ρ.events.length ≤ i := List.getElem?_eq_none_iff.mp he
      simp only [Run.stateBefore, List.take_of_length_le h, List.take_of_length_le (by omega :
        ρ.events.length ≤ i + 1)] at ih ⊢
      exact ih
    | some e =>
      rw [ρ.stateBefore_succ he]
      cases e with
      | tick w t =>
        simp only [Run.step]
        by_cases h : v = w
        · subst w
          rw [Function.update_self]
          exact ρ.tick_invariant (fun L => FullParentsSampled L) _ _ _
            (fun _ d _ h => h.act d) (fun _ o ds _ h => h.recordOwn o ds) (ih.keep rfl
              (List.Subset.refl _) (List.Subset.refl _))
        · simpa only [Function.update_of_ne h] using ih
      | deliver w o t =>
        simp only [Run.step]
        by_cases h : v = w
        · subst w
          rw [Function.update_self]
          exact ρ.deliver_invariant (fun L => FullParentsSampled L) _ _ _ _
            (fun _ d _ h => h.act d) (fun _ o' ds _ h => h.recordOwn o' ds)
            (ih.keep rfl (List.Subset.refl _) (List.Subset.refl _))
        · simpa only [Function.update_of_ne h] using ih
      | restart w t =>
        simp only [Run.step]
        by_cases h : v = w
        · subst w
          rw [Function.update_self]
          exact ih.keep rfl (List.Subset.refl _) (List.Subset.refl _)
        · simpa only [Function.update_of_ne h] using ih

variable {r : (epbsSystem ep V).Run} {i : Nat} {B C : Beacon (Fintype.card V)}

private theorem beacon_eq_of_mem {sp : Goldilocks.AC.ACParams} {Φ : Frame sp.n}
    (unique : ∀ B ∈ Φ.tree, ∀ C ∈ Φ.tree, B.root = C.root → B = C)
    {X : Beacon sp.n} {x : Node} (hX : X ∈ Φ.tree) (hx : X.root = x.root) :
    AC.beacon sp Φ x = X := by
  unfold AC.beacon
  split
  · rename_i h
    exact unique _ h.choose_spec.1 X hX (h.choose_spec.2.trans hx.symm)
  · rename_i h
    exact (h ⟨X, hX, hx⟩).elim

/-- Every FULL ancestor, in the proposer's frame, of an honest proposal's parent had its payload
ready at the proposer: either the walk chose the FULL status itself, which needs a ready payload,
or a held block binds it FULL, which the store admitted only with its payload ready. -/
theorem proposed_full_ancestor_ready (hC : Proposed ep r i C) (hpos : 0 < C.slot)
    (q : Tally (Fintype.card V)) (hq : q ∈ Reads.talliesAt r (r.2.key C.proposer) i)
    (hk : q.kind = .proposer) (hB : B ∈ q.frame.tree)
    (hext : Extends q.frame ⟨B.root, .full⟩ ⟨C.parent.getD ep.genesisRoot,
      if C.acPayload.parentPayload.isSome then .full else .empty⟩) :
    let A := (Reads.atCut r (r.2.key C.proposer) (i + 1)).node.ac
    ReadyPayload B A.holds A.sampled id := by
  obtain ⟨L, _, q', _, hwalk, _, huniq, hparent, hheader, hobs, htrans⟩ := proposed_walk hC hpos
  have he := huniq q hq hk
  subst q
  have hd := proposer_tally_domain _ _ _ _ hwalk
  rw [hd.1] at hB hext
  have unique := erased_frame_root_unique L
  have hInv : FullParentsSampled L := htrans _ (fun _ d h => h.act d)
    (fun _ o ds h => h.recordOwn o ds)
    (fun _ _ _ h => h.keep rfl (List.Subset.refl _) (List.Subset.refl _))
    (run_fullParentsSampled r.2 i _)
  suffices h : ReadyPayload B L.node.ac.holds L.node.ac.sampled id from
    ready_mono hobs.2 hobs.1 h
  rcases hext.cases_head with heq | ⟨c, hedge, -⟩
  · -- The parent node itself is `(B, FULL)`: the walk chose FULL inside its domain.
    have hroot := congrArg Node.root heq
    have hstat := congrArg Node.status heq
    dsimp only at hroot hstat
    have hsome : C.acPayload.parentPayload.isSome := by
      by_contra hn
      rw [ite_eq_right hn] at hstat
      cases hstat
    rw [hheader] at hsome
    have hs : (AC.walk (Family.params L) (eraseState L.node.ac)
        (eraseFrame (Goldilocks.Node.frame L.node)) (4 * r.1.ΔAC * C.slot) true).2.1.status =
          .full := by
      by_contra hn
      rw [ite_eq_right hn] at hsome
      cases hsome
    obtain ⟨X, hX, hXr, hrest⟩ := proposal_full_in_domain _ _ _ _ hs
    have hready := (hrest.resolve_left (by rw [hs]; exact Status.noConfusion)).1 hs
    have hhead := beacon_eq_of_mem unique hX.1 hXr
    have hXB : X = B := by
      refine unique X hX.1 B hB ?_
      rw [hroot, hparent]
      exact (congrArg Goldilocks.Block.root hhead).symm
    subst hXB
    exact hready
  · -- A held block binds `B` FULL: the store admitted it with a sample of `B`'s payload.
    obtain ⟨B', hB', hBr, hcase⟩ := hedge
    have hBB : B' = B := unique B' hB' B hB hBr
    subst hBB
    rcases hcase with ⟨hn, -⟩ | ⟨-, D, hD, -, hbind⟩
    · cases hn
    obtain ⟨D0, ⟨hD0, -⟩, rfl⟩ := hD
    obtain ⟨B0, ⟨hB0, -⟩, rfl⟩ := hB'
    exact hInv.sampled_of_binding (B := B0) (C := D0) hB0 hD0 hbind

/-- `proposed_full_ancestor_ready`, as the payload stamp. -/
theorem proposed_full_ancestor_sample (hC : Proposed ep r i C) (hpos : 0 < C.slot)
    (q : Tally (Fintype.card V)) (hq : q ∈ Reads.talliesAt r (r.2.key C.proposer) i)
    (hk : q.kind = .proposer) (hB : B ∈ q.frame.tree)
    (hext : Extends q.frame ⟨B.root, .full⟩ ⟨C.parent.getD ep.genesisRoot,
      if C.acPayload.parentPayload.isSome then .full else .empty⟩) :
    ∃ τ, (payloadId B, τ) ∈ (Reads.atCut r (r.2.key C.proposer) (i + 1)).node.ac.observations :=
  sample_of_ready (proposed_full_ancestor_ready hC hpos q hq hk hB hext)

end Run

end Consensus.EpbsGoldilocks

end
