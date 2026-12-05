module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ProposerTally
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Agree
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AttestDuty
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FullParentSample
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.PayloadReady
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayFrame

/-! # A FULL binding in the FG store carries its parent's ready payload

`FullParentSample`'s argument with the whole readiness of the parent: a header binding its parent
FULL is admitted only when the node is ready for the parent's payload (`¬ missingDependency`),
and envelopes and observations only grow. So every block of every node binds its parent FULL
only when that node holds an envelope binding the parent and a sample of its payload
(`run_fullParentsReady`). -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks

section Local

variable {ep : EpbsParams} {p : Model.Public}

/-- The FG store of `L` is keyed by root, and each held block binding its parent FULL has its
parent held, with the parent's payload ready (a held binding envelope and a sample) in the AC
state. -/
def FullParentsReady (L : Family.Local ep p) : Prop :=
  (∀ r D, L.node.fg.blocks r = some D → D.root = r) ∧
  ∀ r D, L.node.fg.blocks r = some D → D.parent = none ∨ ∃ Q,
    L.node.fg.blocks Q.root = some Q ∧ D.parent = some Q.root ∧
    (D.acPayload.parentPayload = some Q.acPayload.bid.digest →
      ReadyPayload Q L.node.ac.holds L.node.ac.sampled id)

namespace FullParentsReady

/-- Admission of a held FULL-binding child makes its held parent's payload ready. -/
theorem ready_of_binding {L : Family.Local ep p} (h : FullParentsReady L) {B C : Beacon p.n}
    (hB : L.node.fg.blocks B.root = some B) (hC : L.node.fg.blocks C.root = some C)
    (hbind : ChildBinds B C .full) : ReadyPayload B L.node.ac.holds L.node.ac.sampled id := by
  rcases h.2 _ _ hC with hn | ⟨D, hD, hp, hs⟩
  · exact (Option.some_ne_none _ (hbind.1.symm.trans hn)).elim
  have hr := Option.some.inj (hp.symm.trans hbind.1)
  rw [hr] at hD
  obtain rfl := Option.some.inj (hD.symm.trans hB)
  exact hs hbind.2.2

private theorem ready_mono {L U : Family.Local ep p} {Q : Beacon p.n}
    (he : L.node.ac.envelopes ⊆ U.node.ac.envelopes)
    (ho : L.node.ac.observations ⊆ U.node.ac.observations)
    (h : ReadyPayload Q L.node.ac.holds L.node.ac.sampled id) :
    ReadyPayload Q U.node.ac.holds U.node.ac.sampled id := by
  obtain ⟨P, ⟨u, hu⟩, hb, ⟨w, hw⟩⟩ := h
  exact ⟨P, ⟨u, he hu⟩, hb, ⟨w, ho hw⟩⟩

theorem keep {L U : Family.Local ep p} (h : FullParentsReady L)
    (hb : U.node.fg.blocks = L.node.fg.blocks)
    (he : L.node.ac.envelopes ⊆ U.node.ac.envelopes)
    (ho : L.node.ac.observations ⊆ U.node.ac.observations) : FullParentsReady U := by
  refine ⟨fun r D hD => h.1 r D (hb ▸ hD), fun r D hD => ?_⟩
  rcases h.2 r D (hb ▸ hD) with hn | ⟨Q, hQ, hp, hs⟩
  · exact Or.inl hn
  · exact Or.inr ⟨Q, hb ▸ hQ, hp, fun hpp => ready_mono he ho (hs hpp)⟩

private theorem add {L U : Family.Local ep p} (h : FullParentsReady L) (B : Beacon p.n)
    (hn : L.node.fg.blocks B.root = none)
    (hb : U.node.fg.blocks = Function.update L.node.fg.blocks B.root (some B))
    (he : L.node.ac.envelopes ⊆ U.node.ac.envelopes)
    (ho : L.node.ac.observations ⊆ U.node.ac.observations)
    (Q : Beacon p.n) (hQ : L.node.fg.blocks Q.root = some Q) (hp : B.parent = some Q.root)
    (hs : B.acPayload.parentPayload = some Q.acPayload.bid.digest →
      ReadyPayload Q L.node.ac.holds L.node.ac.sampled id) : FullParentsReady U := by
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
      exact Or.inr ⟨Q, hQ', hp, fun hpp => ready_mono he ho (hs hpp)⟩
    · rw [Function.update_of_ne hr] at hD
      rcases h.2 r D hD with hn' | ⟨X, hX, hpx, hs'⟩
      · exact Or.inl hn'
      · exact Or.inr ⟨X, (old (by rw [hX]; exact Option.some_ne_none _)).trans hX, hpx,
          fun hpp => ready_mono he ho (hs' hpp)⟩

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

theorem ingest {L : Family.Local ep p} (h : FullParentsReady L) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) : FullParentsReady (Family.ingest L o ds) := by
  have ho := observations_ingest L o ds
  have he := (receipts_ingest L o ds).2.1
  rcases ingest_blocks L o ds with hb | ⟨i, B, hmiss, hi, hp, hpp, hn, hb⟩
  · exact h.keep hb he ho
  · unfold Family.missingDependency at hmiss
    have hm := fun h' => hmiss ⟨i, hi, h'⟩
    revert hm
    cases hP : L.node.fg.blocks (Wire.parentRoot ep.genesisRoot i.parent) with
    | none => exact fun hm => (hm trivial).elim
    | some Q =>
      intro hm
      have hr : Q.root = Wire.parentRoot ep.genesisRoot i.parent := h.1 _ _ hP
      refine h.add B hn hb he ho Q (hr ▸ hP) (hr ▸ hp) fun hb' => ?_
      by_contra hn'
      exact hm ⟨hpp ▸ hb', hn'⟩

private theorem node_release (L : Family.Local ep p) : (Family.release L).node = L.node := by
  simp only [Family.release]
  split <;> rfl

theorem release {L : Family.Local ep p} (h : FullParentsReady L) :
    FullParentsReady (Family.release L) :=
  h.keep (by rw [node_release]) (by rw [node_release]) (by rw [node_release])

theorem retry {L : Family.Local ep p} (h : FullParentsReady L) (k : Nat) :
    FullParentsReady (Family.retry k L) := by
  classical
  induction k generalizing L with
  | zero => exact h
  | succ k ih =>
    simp only [Family.retry]
    split
    · exact h
    · rename_i e _
      exact ih (release (ingest (L := {L with pending := L.pending.erase e}) h e.1 e.2))

theorem process {L : Family.Local ep p} (h : FullParentsReady L) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) : FullParentsReady (Family.process L o ds) := by
  unfold Family.process
  have hr : FullParentsReady (Family.noteProposals L o.parts ds) := h
  refine List.foldlRecOn (motive := FullParentsReady) _ _ hr ?_
  intro U hu x _
  exact retry (release (ingest hu x ds)) _

theorem recordOwn {L : Family.Local ep p} (h : FullParentsReady L) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) : FullParentsReady (Family.recordOwn L o ds) := by
  let R := Family.noteProposals L [o] ds
  have hr : FullParentsReady R := h
  let U := Family.release (Family.ingest R o ds)
  have hp := retry (release (ingest hr o ds)) (if L.atTick then 0 else U.pending.length)
  simp only [Family.recordOwn]
  split
  · generalize Family.retry (if L.atTick then 0 else U.pending.length) U = W at hp ⊢
    split
    · refine retry ?_ _
      rename_i e _ _
      exact hp.keep rfl (fun x hx => (AC.envelopes_step (sp := Family.params W) W.node.ac
        (Goldilocks.Node.frame W.node) W.time W.key
        (.message (.observation ⟨e.slot, e.root, e.payload⟩)) (by intro h; cases h)).1 x hx)
        (observations_onMessage _ _)
    · exact hp
  · exact hp

theorem act {L : Family.Local ep p} (h : FullParentsReady L) (d : Duty) :
    FullParentsReady (Family.act L d).1 := by
  have ho := observations_act L d
  have he := act_envelopes_subset L d
  cases d with
  | receive t =>
    have go (xs : List (Wire.Object p.n × List (Wire.Item p.n × Nat))) (U : Family.Local ep p)
        (hU : FullParentsReady U) :
        FullParentsReady (xs.foldl (fun u (o, ds) => Family.process u o ds) U) := by
      induction xs generalizing U with
      | nil => exact hU
      | cons x xs ih => exact ih _ (process hU x.1 x.2)
    exact go L.inbox {L with time := t, inbox := []} h
  | tick t => exact h.keep rfl he ho
  | propose s =>
    refine h.keep ?_ he ho
    simp only [Family.act]
    split <;> rfl
  | offer s =>
    refine h.keep ?_ he ho
    simp only [Family.act]
    split_ifs with hc
    · rw [ite_eq_left hc]
    · rw [ite_eq_right hc]
  | release => exact h.keep (by simp only [Family.act, node_release]) he ho
  | retry => exact retry h _
  | attest =>
    refine h.keep ?_ he ho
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
    FullParentsReady (Family.init ep p k own) := by
  refine ⟨fun r D hD => ?_, fun r D hD => ?_⟩ <;>
  · change (if r = ep.genesisRoot then some _ else none) = some D at hD
    split at hD
    · cases hD
      first | exact (by assumption : r = ep.genesisRoot).symm | exact Or.inl rfl
    · cases hD

end FullParentsReady

end Local

section Run

open Model

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {E : Env V}

/-- Every node at every cut binds a held parent FULL only with an observation of its payload. -/
theorem run_fullParentsReady (ρ : Run (epbsFamily ep) E) (i : Nat) (v : V) :
    FullParentsReady (ρ.stateBefore i v).st := by
  induction i with
  | zero => exact FullParentsReady.init _ _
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
          exact ρ.tick_invariant (fun L => FullParentsReady L) _ _ _
            (fun _ d _ h => h.act d) (fun _ o ds _ h => h.recordOwn o ds) (ih.keep rfl
              (List.Subset.refl _) (List.Subset.refl _))
        · simpa only [Function.update_of_ne h] using ih
      | deliver w o t =>
        simp only [Run.step]
        by_cases h : v = w
        · subst w
          rw [Function.update_self]
          exact ρ.deliver_invariant (fun L => FullParentsReady L) _ _ _ _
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

variable {r : (epbsSystem ep V).Run}

/-- **The proposer is ready for every beacon with a FULL child in its read frame.** At an honest
proposal `C` of slot `s + 1` (event `i`), the erased read frame is the cut-`i` store; a FULL
child there was admitted only with its parent ready (`run_fullParentsReady`), and the read keeps
that readiness (`proposalRead_readyPayload`). -/
theorem proposalRead_childReady {i s : Nat} {Cp : Beacon (Fintype.card V)}
    (hC : Proposed ep r i Cp) (hCs : Cp.slot = s + 1) {B C : Beacon (Fintype.card V)}
    (hB : B ∈ (eraseFrame (Goldilocks.Node.frame (proposalRead ep r i (r.2.key Cp.proposer)
      (4 * r.1.ΔAC * (s + 1 : Nat))).node)).tree)
    (hC' : C ∈ (eraseFrame (Goldilocks.Node.frame (proposalRead ep r i (r.2.key Cp.proposer)
      (4 * r.1.ΔAC * (s + 1 : Nat))).node)).tree)
    (hbind : ChildBinds B C .full) :
    ReadyPayload B (eraseState (proposalRead ep r i (r.2.key Cp.proposer)
      (4 * r.1.ΔAC * (s + 1 : Nat))).node.ac).holds
      (eraseState (proposalRead ep r i (r.2.key Cp.proposer)
        (4 * r.1.ΔAC * (s + 1 : Nat))).node.ac).sampled id := by
  let v := r.2.key Cp.proposer
  have hfg := proposalRead_fg_eq_atCut r v i s
  obtain ⟨B0, hB0, rfl⟩ := hB
  obtain ⟨C0, hC0, rfl⟩ := hC'
  replace hB0 : B0 ∈ _ ∧ _ := hB0
  replace hC0 : C0 ∈ _ ∧ _ := hC0
  replace hB0 := hB0.1
  replace hC0 := hC0.1
  change B0 ∈ (proposalRead ep r i v (slotStart r (s + 1))).node.fg.tree at hB0
  change C0 ∈ (proposalRead ep r i v (slotStart r (s + 1))).node.fg.tree at hC0
  rw [hfg] at hB0 hC0
  have hinv : FullParentsReady (Reads.atCut r v i) := run_fullParentsReady r.2 i v
  have hR := FullParentsReady.ready_of_binding hinv hB0 hC0 hbind
  have hpos : 0 < Cp.slot := by omega
  have h := proposalRead_readyPayload hC hpos hR
  rw [hCs] at h
  exact h

end Run

end Consensus.EpbsGoldilocks

end
