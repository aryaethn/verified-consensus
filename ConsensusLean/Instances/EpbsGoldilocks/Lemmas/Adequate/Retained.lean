module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Schedule
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Economics
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Service
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Forwarding
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.OwnHeadProvenance
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ProposerTally
import all ConsensusLean.Instances.EpbsGoldilocks.Lemmas.BuilderRelease

public section

namespace Consensus.EpbsGoldilocks

open Model Family Wire

set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {E : Env V}

/-- Away from the reserved genesis root, a retained AC header is an actual wire proposal. -/
theorem retained_wireProposal (r : (epbsSystem ep V).Run) (v : V) (i : Nat)
    {B : Beacon (Fintype.card V)} {u : Time}
    (hB : (B, u) ∈ (Reads.atCut r v i).node.ac.blocks) (hg : B.root ≠ ep.genesisRoot) :
    WireProposal ep r B := by
  have h := seenFrom_atCut r v i
  obtain ⟨x, hx, src⟩ := h.2.2.2 (B,u) hB (Or.inr hg)
  obtain ⟨w, t, o, ho, hp⟩ := h.1 x hx
  exact ⟨w, t, o, ho, x, hp, src⟩

private def FGHeaders {p : Public} (L : Local ep p) : Prop :=
  Headers L ∧ ∀ root B, L.node.fg.blocks root = some B →
    ∃ u, (eraseBlock B, u) ∈ L.node.ac.blocks

private theorem FGHeaders.keep {p : Public} {L U : Local ep p} (h : FGHeaders L)
    (hh : Headers U) (hf : U.node.fg.blocks = L.node.fg.blocks) (hr : Retains L U) :
    FGHeaders U := ⟨hh, fun root B hm => by
      obtain ⟨u, hu⟩ := h.2 root B (hf ▸ hm)
      exact ⟨u, hr hu⟩⟩

private theorem fgHeaders_onBlock {p : Public} {L : Local ep p} (h : FGHeaders L) (B : Beacon p.n)
    (hslot : B.slot = B.acPayload.bid.slot) :
    FGHeaders {L with node := (Goldilocks.Node.onBlock L.key L.node L.time B).1} := by
  classical
  refine ⟨h.1.onBlock B hslot, ?_⟩
  intro root D hD
  have hr := onBlock_retains L h.1 B
  let M := (Goldilocks.Node.onBlock L.key L.node L.time B).1
  change M.fg.blocks root = some D at hD
  change ∃ u, (eraseBlock D,u) ∈ M.ac.blocks
  change L.node.ac.blocks ⊆ M.ac.blocks at hr
  by_cases ht : (params L).toParams.slotOf L.time < B.slot
  · have he : M = L.node := by simp only [M, Goldilocks.Node.onBlock, ite_eq_left ht]
    rw [he] at hD ⊢
    exact h.2 root D hD
  cases hfg : L.node.fg.onBlock B with
  | none =>
    have he : M = L.node := by simp only [M, Goldilocks.Node.onBlock, ite_eq_right ht, hfg]
    rw [he] at hD ⊢
    exact h.2 root D hD
  | some fg =>
    have he : M = (Goldilocks.Node.acCall L.key {L.node with fg := fg} L.time (.block B)).1 := by
      simp only [M, Goldilocks.Node.onBlock, ite_eq_right ht, hfg]
    obtain ⟨hn, hu⟩ := store_onBlock_blocks hfg
    rw [he] at hD ⊢
    rw [he] at hr
    change fg.blocks root = some D at hD
    rw [hu] at hD
    by_cases he : root = B.root
    · subst root
      rw [Function.update_self] at hD
      cases hD
      refine ⟨L.time, ?_⟩
      change (eraseBlock B, L.time) ∈ (AC.tryHead (params L)
        (AC.optimistic (params L) _ _ L.time) _ L.time L.key).1.blocks
      rw (config := {transparency := .default}) [tryHead_blocks, optimistic_blocks]
      split
      · rename_i hx
        obtain ⟨C,u,hC,hroot⟩ := hx
        rw [h.1.erase] at hC
        have hbad := (h.1 (C,u) hC).2.2
        obtain ⟨X,hX,_⟩ := hbad
        change C.root = B.root at hroot
        rw [hroot, hn] at hX
        cases hX
      · exact List.mem_cons_self
    · rw [Function.update_of_ne he] at hD
      obtain ⟨u, hu⟩ := h.2 root D hD
      exact ⟨u, hr hu⟩

private theorem FGHeaders.ingest {p : Public} {L : Local ep p} (h : FGHeaders L)
    (o : Wire.Object p.n) (ds : List (Wire.Item p.n × Nat)) : FGHeaders (Family.ingest L o ds) := by
  classical
  unfold Family.ingest
  dsimp only
  split
  · exact h
  split
  · exact h
  split
  · exact h
  split
  · exact h
  split
  · rename_i m hm
    split
    · have he := (onMessage_blocks L m).trans h.1.erase
      exact h.keep (h.1.congr he rfl) rfl (fun _ hx => he.symm ▸ hx)
    · exact h
  · rename_i a ha
    split
    · have he : (Goldilocks.Store.onAttestation L.node.fg a).blocks = L.node.fg.blocks := by
        unfold Goldilocks.Store.onAttestation
        split <;> rfl
      exact h.keep (h.1.congr rfl he) he (fun _ hx => hx)
    · exact h
  · exact h
  · rename_i i hi
    split
    · rename_i k s dg hak hd
      split
      · rename_i accepted
        have hs : (i.beacon ep.genesisRoot dg k).slot =
            (i.beacon ep.genesisRoot dg k).acPayload.bid.slot :=
          accepted.2.1.trans accepted.2.2.1.symm
        let held := i.header.heads.held.filter fun v => v.slot + 1 = s
        let B := i.beacon ep.genesisRoot dg k
        let decl := Function.update L.node.ac.declarations B.root
          ⟨held, i.header.heads.support ∩ held⟩
        let U : Local ep p := {L with
          seen := o :: L.seen
          relay := if o.auth = .none then L.relay else o :: L.relay,
          node := {L.node with ac := {L.node.ac with declarations := decl}}}
        let W := publish U (some o) (Goldilocks.Node.onBlock U.key U.node U.time B)
        have hW : FGHeaders W := fgHeaders_onBlock (L := U) h B hs
        change FGHeaders (@ite _ (W.node.fg.blocks B.root = some B) (Classical.propDecidable _) _ W)
        by_cases he : W.node.fg.blocks B.root = some B
        · rw [ite_eq_left he]
          exact hW
        · rw [ite_eq_right he]
          exact hW
      · exact h
    · exact h

private theorem FGHeaders.release {p : Public} {L : Local ep p} (h : FGHeaders L) :
    FGHeaders (Family.release L) := by
  unfold Family.release
  dsimp only
  split <;> exact h

private theorem FGHeaders.retry {p : Public} {L : Local ep p} (h : FGHeaders L) (k : Nat) :
    FGHeaders (Family.retry k L) := by
  classical
  induction k generalizing L with
  | zero => exact h
  | succ k ih =>
    simp only [Family.retry]
    split
    · exact h
    · rename_i e _
      have h' : FGHeaders {L with pending := L.pending.erase e} := h
      exact ih (h'.ingest e.1 e.2).release

private theorem FGHeaders.recordOwn {p : Public} {L : Local ep p} (h : FGHeaders L)
    (o : Wire.Object p.n) (ds : List (Wire.Item p.n × Nat)) :
    FGHeaders (Family.recordOwn L o ds) := by
  let L' := Family.noteProposals L [o] ds
  let R := Family.release (Family.ingest L' o ds)
  have hr : FGHeaders L' := h
  have hu : FGHeaders (Family.retry (if L.atTick then 0 else R.pending.length) R) :=
    (hr.ingest o ds).release.retry _
  unfold Family.recordOwn
  dsimp only
  split
  · generalize Family.retry (if L.atTick then 0 else R.pending.length) R = U at hu ⊢
    split
    · rename_i e hm ha
      let m : Message p.n := .observation ⟨e.slot,e.root,e.payload⟩
      let W := publish U none (Goldilocks.Node.onMessage U.key U.node U.time m)
      have he : W.node.ac.blocks = U.node.ac.blocks := (onMessage_blocks U m).trans hu.1.erase
      have hW : FGHeaders W := hu.keep (hu.1.congr he rfl) rfl (fun _ hx => he.symm ▸ hx)
      exact hW.retry _
    · exact hu
  · exact hu

private theorem FGHeaders.act {p : Public} {L : Local ep p} (h : FGHeaders L) (d : Duty) :
    FGHeaders (Family.act L d).1 := by
  have hh := h.1.act d
  have hr := act_retains h.1 d
  cases d with
  | receive t =>
    let U : Local ep p := {L with time := t, inbox := []}
    have hU : FGHeaders U := h
    refine List.foldlRecOn (motive := FGHeaders) L.inbox _ hU ?_
    intro W hW e _
    unfold Family.process
    have hr : FGHeaders (Family.noteProposals W e.1.parts e.2) := hW
    refine List.foldlRecOn (motive := FGHeaders) _ _ hr ?_
    intro Q hQ x _
    exact ((hQ.ingest x e.2).release).retry _
  | tick t => exact h.keep hh rfl hr
  | propose s =>
    refine h.keep hh ?_ hr
    simp only [Family.act]
    split <;> rfl
  | offer s =>
    unfold Family.act
    dsimp only
    split <;> exact h
  | release => exact h.release
  | retry => exact h.retry _
  | attest =>
    refine h.keep hh ?_ hr
    by_cases hp : (params L).toParams.IsPublic L.time
    · rw [Family.act_attest_of_public L hp]
      dsimp only
      split
      · rfl
      · dsimp only
        split <;> rfl
    · rw [Family.act_attest_of_not_public L hp]

private theorem fgHeaders_atCut (r : Run (epbsFamily ep) E) (i : Nat) (v : V) :
    FGHeaders (r.stateBefore i v).st := by
  induction i with
  | zero =>
    refine ⟨Headers.init _ _, fun root B hB => ?_⟩
    change (if root = ep.genesisRoot then some _ else none) = some B at hB
    split at hB
    · cases hB
      exact ⟨0, List.mem_singleton_self _⟩
    · cases hB
  | succ i ih =>
    cases he : r.events[i]? with
    | none =>
      simpa only [Run.stateBefore, List.take_add_one, he, Option.toList_none, List.append_nil]
        using ih
    | some e =>
      rw [r.stateBefore_succ he]
      cases e with
      | tick w t =>
        by_cases h : v = w
        · subst w
          simp only [Run.step, Function.update_self]
          exact r.tick_invariant FGHeaders _ _ _ (fun _ d _ h => h.act d)
            (fun _ o ds _ h => h.recordOwn o ds) ih
        · simpa only [Run.step, Function.update_of_ne h] using ih
      | deliver w o t =>
        by_cases h : v = w
        · subst w
          simp only [Run.step, Function.update_self]
          exact r.deliver_invariant FGHeaders _ _ _ _ (fun _ d _ h => h.act d)
            (fun _ o ds _ h => h.recordOwn o ds) ih
        · simpa only [Run.step, Function.update_of_ne h] using ih
      | restart w t =>
        by_cases h : v = w
        · subst w
          simp only [Run.step, Function.update_self]
          have he := ih.1.erase
          exact ih.keep (ih.1.congr he rfl) rfl (fun _ hm => he.symm ▸ hm)
        · simpa only [Run.step, Function.update_of_ne h] using ih

/-- Every header in the accepted FG store is retained by AC, with payment evidence erased. -/
theorem eraseBlock_mem_retained (r : (epbsSystem ep V).Run) (v : V) (i : Nat)
    {B : Beacon (Fintype.card V)} (hB : B ∈ (Reads.atCut r v i).node.fg.tree) :
    eraseBlock B ∈ (Reads.atCut r v i).node.ac.blocks.map Prod.fst := by
  obtain ⟨u, hu⟩ := (fgHeaders_atCut r.2 i v).2 B.root B hB
  exact List.mem_map.mpr ⟨(eraseBlock B, u), hu, rfl⟩

/-- Away from genesis, the erased FG store consists of admitted wire proposals. -/
theorem fg_wireProposal (r : (epbsSystem ep V).Run) (v : V) (i : Nat)
    {B : Beacon (Fintype.card V)}
    (hB : B ∈ eraseBlock '' (Reads.atCut r v i).node.fg.tree) (hg : B.root ≠ ep.genesisRoot) :
    WireProposal ep r B := by
  obtain ⟨D, hD, rfl⟩ := hB
  obtain ⟨u, hu⟩ := (fgHeaders_atCut r.2 i v).2 D.root D hD
  exact retained_wireProposal r v i hu hg

private def SelfBuildDigest {n : Nat} (o : Wire.Object n) : Prop :=
  ∀ (i : Wire.Item n) k s, o.msg = .item i → o.auth = .signed k (.proposer s) →
    i.header.bid.builder = k → i.input = i.header.bid.digest

private theorem injected_selfBuildDigest (base : Run (epbsFamily ep) E) (g : Time)
    (hv : (base.injectGST g envelopeObservations).ExecutionValid)
    {v : V} {t : Time} {o x : Wire.Object (Fintype.card V)}
    (h : let r := base.injectGST g envelopeObservations; r.releases v o t ∨ r.receives v o t)
    (hx : x ∈ o.parts) : SelfBuildDigest x := by
  let r := base.injectGST g envelopeObservations
  intro it k s hm ha hb
  obtain ⟨w, u, _, hr⟩ := injected_item_release_of_disclosure base g hv h hx hm
  have hr' : (⟨E, r⟩ : (epbsSystem ep V).Run).2.releases w x u := hr
  obtain ⟨hp, ht, j, hj, hjr⟩ := released_proposer_item_tick hr' hm ha
  subst u
  have hj' : r.events[j]? = some (.tick w (4 * E.ΔAC * s)) := hj
  have hx' : x ∈ (r.tick (r.stateBefore j w) w (4 * E.ΔAC * s)).2 := by
    simpa only [Run.releasesAt, hj'] using hjr
  have hk : k = r.ownKey w := by
    rcases r.tick_auth _ _ _ hx' with hnone | ⟨role, hsign, _⟩
    · rw [ha] at hnone
      cases hnone
    · rw [ha] at hsign
      cases hsign
      rfl
  exact proposal_key_at_release w hp hj hjr hm (hb.trans hk)

private theorem seen_selfBuildDigest {p : Public} {L : Local ep p} {hash : Wire.Item p.n → Nat}
    (h : SeenFrom hash SelfBuildDigest L) {B : Beacon p.n} {u : Time}
    (hB : (B, u) ∈ L.node.ac.blocks) (hself : B.proposer = L.key)
    (hb : B.acPayload.bid.builder = L.key) (hp : B.parent.isSome = true) :
    B.input = B.acPayload.bid.digest := by
  obtain ⟨o, ho, it, hm, ha, he⟩ := h.2.2.2 _ hB (Or.inl hp)
  have hb' : it.header.bid.builder = B.proposer := by
    change (it.beacon ep.genesisRoot (hash it) B.proposer).acPayload.bid.builder = B.proposer
    exact he ▸ hb.trans hself.symm
  have hh := h.1 o ho it B.proposer B.slot hm ha hb'
  have he' : B = it.beacon ep.genesisRoot (hash it) B.proposer := he
  rw [he']
  exact hh

private def BindsIn {p : Public} (L : Local ep p) (P : Envelope p.n) : Prop :=
  P.signer = L.key ∧ ∃ B u, (B,u) ∈ L.node.ac.blocks ∧ P.Binds B id

private theorem BindsIn.keep {p : Public} {L U : Local ep p} {P : Envelope p.n}
    (h : BindsIn L P) (hk : U.key = L.key) (hr : Retains L U) : BindsIn U P := by
  obtain ⟨hs, B, u, hm, hb⟩ := h
  exact ⟨hs.trans hk.symm, B, u, hr hm, hb⟩

private def BoundQueue {p : Public} (L : Local ep p) : Prop :=
  ∀ P cs, (.data (.ac (.envelope P)), cs) ∈ L.outbox → BindsIn L P

private def ReleaseState {p : Public} (hash : Wire.Item p.n → Nat) (L : Local ep p) : Prop :=
  Headers L ∧ SeenFrom hash SelfBuildDigest L ∧ OfferedDigest L ∧ BoundQueue L

private theorem ReleaseState.note {p : Public} {L : Local ep p} {hash : Wire.Item p.n → Nat}
    (h : ReleaseState hash L) (os : List (Wire.Object p.n)) (ds : List (Wire.Item p.n × Nat)) :
    ReleaseState hash (Family.noteProposals L os ds) :=
  ⟨h.1, h.2.1, (offeredDigest_iff _).mpr ((offeredDigest_iff L).mp h.2.2.1), h.2.2.2⟩

private theorem ReleaseState.ingest {p : Public} {L : Local ep p} {hash : Wire.Item p.n → Nat}
    (h : ReleaseState hash L) (o : Wire.Object p.n) (ds : List (Wire.Item p.n × Nat))
    (ho : ∀ x ∈ o.parts, SelfBuildDigest x) (hds : ∀ x ∈ ds, x.2 = hash x.1) :
    ReleaseState hash (Family.ingest L o ds) := by
  refine ⟨h.1.ingest o ds, h.2.1.ingest h.1 o ds (ho o (Obj.Contains.refl o)) ho hds, ?_, ?_⟩
  · rw [offeredDigest_iff, offered_ingest]
    exact (offeredDigest_iff L).mp h.2.2.1
  · intro P cs hm
    exact (h.2.2.2 P cs ((ingest_checks L o ds).2 P cs hm)).keep
      (congrArg Prod.fst (ingest_key_time L o ds)) (ingest_retains h.1 o ds)

private theorem ReleaseState.release {p : Public} {L : Local ep p} {hash : Wire.Item p.n → Nat}
    (h : ReleaseState hash L) : ReleaseState hash (Family.release L) := by
  refine ⟨h.1.release, h.2.1.release, ?_, ?_⟩
  · rw [offeredDigest_iff, offered_release]
    exact (offeredDigest_iff L).mp h.2.2.1
  · intro P cs hm
    have hk : (Family.release L).key = L.key := by simp only [Family.release]; split <;> rfl
    by_cases hold : (.data (.ac (.envelope P)), cs) ∈ L.outbox
    · exact (h.2.2.2 P cs hold).keep hk (release_retains L)
    · have hnew : BindsIn L P := new_queued_envelope_binds L P cs
        (fun _ _ hB => seen_selfBuildDigest h.2.1 hB)
        (fun _ _ => h.2.2.1.lookup) hold hm
      exact hnew.keep hk (release_retains L)

private theorem ReleaseState.retry {p : Public} {L : Local ep p} {hash : Wire.Item p.n → Nat}
    (h : ReleaseState hash L) (k : Nat) : ReleaseState hash (Family.retry k L) := by
  classical
  induction k generalizing L with
  | zero => exact h
  | succ k ih =>
    simp only [Family.retry]
    split
    · exact h
    · rename_i e he
      have hm := List.mem_of_find?_eq_some he
      have h' : ReleaseState hash {L with pending := L.pending.erase e} :=
        ⟨h.1, ⟨h.2.1.1, fun x hx => h.2.1.2.1 x (List.mem_append.mpr
          ((List.mem_append.mp hx).imp List.mem_of_mem_erase id)), h.2.1.2.2⟩,
          (offeredDigest_iff _).mpr ((offeredDigest_iff L).mp h.2.2.1), h.2.2.2⟩
      have hsrc := h.2.1.2.1 e (List.mem_append_left _ hm)
      exact ih (h'.ingest e.1 e.2 hsrc.1 hsrc.2).release

private theorem ReleaseState.process {p : Public} {L : Local ep p} {hash : Wire.Item p.n → Nat}
    (h : ReleaseState hash L) (o : Wire.Object p.n) (ds : List (Wire.Item p.n × Nat))
    (ho : ∀ x ∈ o.parts, SelfBuildDigest x) (hds : ∀ x ∈ ds, x.2 = hash x.1) :
    ReleaseState hash (Family.process L o ds) := by
  unfold Family.process
  have hr := h.note o.parts ds
  refine List.foldlRecOn (motive := ReleaseState hash) _ _ hr ?_
  intro U hU x hx
  have hx' := List.mem_reverse.mp hx
  exact (hU.ingest x ds (fun y hy => ho y (Obj.Contains.trans hx' hy)) hds).release.retry _

private theorem ReleaseState.act {p : Public} {L : Local ep p} {hash : Wire.Item p.n → Nat}
    (h : ReleaseState hash L) (d : Duty) : ReleaseState hash (Family.act L d).1 ∧
      ∀ P cs, (.data (.ac (.envelope P)), cs) ∈ (Family.act L d).2 →
        BindsIn (Family.act L d).1 P := by
  classical
  have hdr := h.1.act d
  have hs := h.2.1.act h.1 d
  have hoff := h.2.2.1.act d
  have keep (P : Envelope p.n) (b : BindsIn L P) : BindsIn (Family.act L d).1 P :=
    b.keep (congrArg Prod.fst (act_key_time L d)) (act_retains h.1 d)
  cases d with
  | release =>
    exact ⟨⟨hdr, hs, hoff, by intro _ _ hm; cases hm⟩,
      fun P cs hm => h.release.2.2.2 P cs (mem_outbox_of_mem_drain hm)⟩
  | retry =>
    exact ⟨⟨hdr, hs, hoff, by intro _ _ hm; cases hm⟩,
      fun P cs hm => (h.retry _).2.2.2 P cs (mem_outbox_of_mem_drain hm)⟩
  | receive t =>
    let U : Local ep p := {L with time := t, inbox := []}
    have hU : ReleaseState hash U := ⟨h.1, ⟨h.2.1.1, fun e he => h.2.1.2.1 e
      (List.mem_append_left _ ((List.mem_append.mp he).resolve_right List.not_mem_nil)),
      h.2.1.2.2⟩,
      (offeredDigest_iff U).mpr ((offeredDigest_iff L).mp h.2.2.1), h.2.2.2⟩
    have hR := List.foldlRecOn (motive := ReleaseState hash) L.inbox
      (fun w e => Family.process w e.1 e.2) hU (fun w hw e he => by
        have hsrc := h.2.1.2.1 e (List.mem_append_right _ he)
        exact hw.process e.1 e.2 hsrc.1 hsrc.2)
    exact ⟨⟨hdr, hs, hoff, by intro _ _ hm; cases hm⟩,
      fun P cs hm => hR.2.2.2 P cs (mem_outbox_of_mem_drain hm)⟩
  | tick t =>
    refine ⟨⟨hdr, hs, hoff, by intro _ _ hm; cases hm⟩, fun P cs hm => keep P ?_⟩
    let c := Goldilocks.Node.acCall L.key L.node t .tick
    apply h.2.2.2 P cs
    apply transition_envelope_old L (c.1, [c.2]) P cs _ (mem_outbox_of_mem_drain hm)
    intro a ha
    have he := Goldilocks.Cut.ac.inj (List.mem_singleton.mp ha)
    subst a
    exact tick_no_envelope (params L) _ _ t L.key P
  | propose s =>
    refine ⟨⟨hdr, hs, hoff, fun P cs hm => keep P (h.2.2.2 P cs ?_)⟩, ?_⟩
    · simp only [Family.act] at hm
      split at hm <;> exact hm
    · intro P cs hm
      simp only [Family.act] at hm
      split at hm <;> simp at hm
  | offer s =>
    refine ⟨⟨hdr, hs, hoff, fun P cs hm => keep P (h.2.2.2 P cs ?_)⟩, ?_⟩
    · simp only [Family.act] at hm
      split at hm <;> exact hm
    · intro P cs hm
      simp only [Family.act] at hm
      split at hm <;> simp at hm
  | attest =>
    refine ⟨⟨hdr, hs, hoff, fun P cs hm => keep P (h.2.2.2 P cs ?_)⟩, ?_⟩
    · simp only [Family.act] at hm
      split at hm <;> first | exact hm | (split at hm <;> first | exact hm |
        (split at hm <;> exact hm))
    · intro P cs hm
      simp only [Family.act] at hm
      split at hm
      · simp at hm
      split at hm
      · simp at hm
      · split at hm <;> simp at hm

private theorem ReleaseState.recordOwn {p : Public} {L : Local ep p} {hash : Wire.Item p.n → Nat}
    (h : ReleaseState hash L) (o : Wire.Object p.n) (ds : List (Wire.Item p.n × Nat))
    (ho : ∀ x ∈ o.parts, SelfBuildDigest x) (hds : ∀ x ∈ ds, x.2 = hash x.1) :
    ReleaseState hash (Family.recordOwn L o ds) := by
  refine ⟨h.1.recordOwn o ds, h.2.1.recordOwn h.1 o ds ho hds, h.2.2.1.recordOwn o ds, ?_⟩
  let L' := Family.noteProposals L [o] ds
  let R := Family.release (Family.ingest L' o ds)
  have hr : ReleaseState hash L' := h.note [o] ds
  have hU : ReleaseState hash (Family.retry (if L.atTick then 0 else R.pending.length) R) :=
    (hr.ingest o ds ho hds).release.retry _
  unfold Family.recordOwn
  dsimp only
  split
  · generalize Family.retry (if L.atTick then 0 else R.pending.length) R = U at hU ⊢
    split
    · rename_i e _ _
      let m : Message p.n := .observation ⟨e.slot,e.root,e.payload⟩
      let W := Family.publish U none (Goldilocks.Node.onMessage U.key U.node U.time m)
      have hb : W.node.ac.blocks = U.node.ac.blocks := (onMessage_blocks U m).trans hU.1.erase
      have hW : ReleaseState hash W := by
        refine ⟨hU.1.congr hb rfl, ⟨hU.2.1.1, hU.2.1.2.1, ?_, ?_⟩,
          (offeredDigest_iff W).mpr ((offeredDigest_iff U).mp hU.2.2.1), ?_⟩
        · rintro P ⟨t, ht⟩
          apply hU.2.1.2.2.1 P
          have ht' : (P,t) ∈ (AC.receive (params U) (eraseState U.node.ac) U.time m).envelopes :=
            onMessage_envelopes U m ▸ ht
          simp only [m, AC.receive] at ht'
          split at ht' <;> exact ⟨t,ht'⟩
        · intro B hB hp
          exact hU.2.1.2.2.2 B (hb ▸ hB) hp
        · intro P cs hm
          exact (hU.2.2.2 P cs (onMessage_envelope_old U _ m P cs hm)).keep rfl
            (fun _ hx => hb.symm ▸ hx)
      exact (hW.retry (if L.atTick then 0 else W.pending.length)).2.2.2
    · exact hU.2.2.2
  · exact hU.2.2.2

private theorem sample_bound_release {p : Public} {L : Local ep p} (hh : Headers L)
    (o : Wire.Object p.n) (ds : List (Wire.Item p.n × Nat))
    (P : Envelope p.n) (hm : o.msg = .data (.ac (.envelope P)))
    (hb : BindsIn L P) (ha : Wire.authentic o (.envelope P)) :
    ∃ u, (envelopePayload P,u) ∈ (Family.recordOwn L o ds).node.ac.observations := by
  obtain ⟨hk, B, u, hB, hbind⟩ := hb
  let R := Family.release (Family.ingest L o ds)
  have hr : Retains L (Family.retry (if L.atTick then 0 else R.pending.length) R) :=
    (ingest_retains hh o ds).trans ((release_retains _).trans
      (retry_retains _ (hh.ingest o ds).release))
  exact recordOwn_sample L o ds P hm hk ha ⟨B, u, hr hB, hbind⟩

private def SampledReleases {p : Public} (L : Local ep p) (os : List (Wire.Object p.n)) : Prop :=
  ∀ o ∈ os, ∀ P : Envelope p.n, o.msg = .data (.ac (.envelope P)) →
    (∃ u, (envelopePayload P,u) ∈ L.node.ac.observations) ∧
      ∃ B u, (B,u) ∈ L.node.ac.blocks ∧ P.Binds B id

private theorem sampled_releaseAll (r : (epbsSystem ep V).Run) (v : V)
    (nd : Model.Node (RunProto r)) (cs : List (RunProto r).Object)
    (h : ReleaseState r.2.hash nd.st)
    (hsrc : ∀ o ∈ (releaseAll (RunProto r) r.2.hash (r.2.ownKey v) nd cs).2,
      ∀ x ∈ o.parts, SelfBuildDigest x)
    (hready : ∀ o ∈ cs, ∀ P : Envelope (Fintype.card V), o.msg = .data (.ac (.envelope P)) →
      BindsIn nd.st P ∧ Wire.authentic o (.envelope P)) :
    let result := releaseAll (RunProto r) r.2.hash (r.2.ownKey v) nd cs
    ReleaseState r.2.hash result.1.st ∧
      nd.st.node.ac.observations ⊆ result.1.st.node.ac.observations ∧
      Retains nd.st result.1.st ∧ SampledReleases result.1.st result.2 := by
  induction cs generalizing nd with
  | nil => exact ⟨h, List.Subset.refl _, List.Subset.refl _, fun _ hm => nomatch hm⟩
  | cons c cs ih =>
    change (let result := releaseAll (RunProto r) r.2.hash (r.2.ownKey v) nd (c :: cs)
      ReleaseState r.2.hash result.1.st ∧ (∀ x ∈ nd.st.node.ac.observations,
        x ∈ result.1.st.node.ac.observations) ∧ Retains nd.st result.1.st ∧
        SampledReleases result.1.st result.2)
    unfold releaseAll at hsrc ⊢
    split_ifs at hsrc ⊢ with hfire
    · dsimp only at hsrc ⊢
      let ds := digests (P := RunProto r) r.2.hash c
      let U : Model.Node (RunProto r) := ⟨Family.recordOwn nd.st c ds, nd.seen ++ [c]⟩
      have hU : ReleaseState r.2.hash U.st := h.recordOwn c ds
        (hsrc c List.mem_cons_self) (fun _ hx => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; rfl)
      have htail := ih U hU (fun o ho => hsrc o (List.mem_cons_of_mem _ ho)) (by
        intro o ho P hm
        obtain ⟨hb, ha⟩ := hready o (List.mem_cons_of_mem _ ho) P hm
        exact ⟨hb.keep (congrArg Prod.fst (recordOwn_key_time nd.st c ds))
          (recordOwn_retains h.1 c ds), ha⟩)
      have hkeep := (recordOwn_retains h.1 c ds).trans htail.2.2.1
      refine ⟨htail.1, List.Subset.trans (samples_recordOwn nd.st c ds) htail.2.1, hkeep,
        fun o ho P hm => ?_⟩
      rcases List.mem_cons.mp ho with rfl | ho
      · obtain ⟨hb, ha⟩ := hready o List.mem_cons_self P hm
        obtain ⟨u, hu⟩ := sample_bound_release h.1 o ds P hm hb ha
        obtain ⟨_, B, t, hB, hbind⟩ := hb
        exact ⟨⟨u, htail.2.1 hu⟩, B, t, hkeep hB, hbind⟩
      · exact htail.2.2.2 o ho P hm
    · exact ih nd h hsrc (fun o ho => hready o (List.mem_cons_of_mem _ ho))

private theorem sampled_runDuties (r : (epbsSystem ep V).Run) (v : V)
    (nd : Model.Node (RunProto r)) (ds : List (RunProto r).Duty)
    (h : ReleaseState r.2.hash nd.st) (hk : nd.st.key = r.2.ownKey v)
    (hsrc : ∀ o ∈ (r.2.runDuties v nd ds).2, ∀ x ∈ o.parts, SelfBuildDigest x) :
    let result := r.2.runDuties v nd ds
    ReleaseState r.2.hash result.1.st ∧ result.1.st.key = r.2.ownKey v ∧
      nd.st.node.ac.observations ⊆ result.1.st.node.ac.observations ∧
      Retains nd.st result.1.st ∧ SampledReleases result.1.st result.2 := by
  induction ds generalizing nd with
  | nil => exact ⟨h, hk, List.Subset.refl _, List.Subset.refl _, fun _ hm => nomatch hm⟩
  | cons d ds ih =>
    dsimp only
    rw [r.2.runDuties_cons]
    rw [r.2.runDuties_cons] at hsrc
    let U := (r.2.dutyStep v nd d).1
    have hstep : ReleaseState r.2.hash U.st ∧ U.st.key = r.2.ownKey v ∧
        (∀ x ∈ nd.st.node.ac.observations, x ∈ U.st.node.ac.observations) ∧
        Retains nd.st U.st ∧ SampledReleases U.st (r.2.dutyStep v nd d).2 := by
      dsimp only [U]
      rw [r.2.dutyStep_eq]
      split_ifs with hrole
      · let start : Model.Node (RunProto r) := ⟨(Family.act nd.st d).1, nd.seen⟩
        let cs := r.2.signedCandidate v d (Family.act nd.st d).2
        have hsrc' (o) (ho : o ∈ (releaseAll (RunProto r) r.2.hash
            (r.2.ownKey v) start cs).2) : ∀ x ∈ o.parts, SelfBuildDigest x := by
          apply hsrc o (List.mem_append_left _ ?_)
          rw [r.2.dutyStep_eq]
          split
          · exact ho
          · contradiction
        have ha := h.act d
        have hsk : start.st.key = r.2.ownKey v :=
          (congrArg Prod.fst (act_key_time nd.st d)).trans hk
        have hs := sampled_releaseAll r v start cs ha.1 hsrc' (by
          intro o ho P hm
          obtain ⟨msg, parts, hm', _, _, rfl⟩ := r.2.mem_signedCandidate.mp ho
          change msg = _ at hm
          subst msg
          have hb := ha.2 P parts hm'
          refine ⟨hb, ?_⟩
          change Auth.signed (r.2.ownKey v) Role.builder = Auth.signed P.signer Role.builder
          exact congrArg (fun k => Auth.signed k Role.builder) (hsk.symm.trans hb.1.symm))
        have hpost := releaseAll_invariant (P := RunProto r) (fun L => L.key = r.2.ownKey v)
          r.2.hash (r.2.ownKey v) start cs (fun L o ds _ hL =>
            (congrArg Prod.fst (recordOwn_key_time L o ds)).trans hL) hsk
        refine ⟨hs.1, hpost, ?_, ?_, hs.2.2.2⟩
        · intro x hx
          rw [ite_eq_left hrole]
          exact hs.2.1 (observations_act nd.st d hx)
        · dsimp only [U]
          exact (act_retains h.1 d).trans hs.2.2.1
      · refine ⟨h, hk, ?_, ?_, fun _ hm => nomatch hm⟩
        · intro x hx
          rw [ite_eq_right hrole]
          exact hx
        · dsimp only [U]
          exact List.Subset.refl _
    have htail := ih U hstep.1 hstep.2.1
      (fun o ho => hsrc o (List.mem_append_right _ ho))
    refine ⟨htail.1, htail.2.1, fun _ hx => htail.2.2.1 (hstep.2.2.1 _ hx),
      hstep.2.2.2.1.trans htail.2.2.2.1, fun o ho P hm => ?_⟩
    rcases List.mem_append.mp ho with ho | ho
    · obtain ⟨⟨u, hu⟩, B, t, hB, hb⟩ := hstep.2.2.2.2 o ho P hm
      exact ⟨⟨u, htail.2.2.1 hu⟩, B, t, htail.2.2.2.1 hB, hb⟩
    · exact htail.2.2.2.2 o ho P hm

private theorem sampled_duties_gossip (r : (epbsSystem ep V).Run) (v : V)
    (nd : Model.Node (RunProto r)) (ds : List (RunProto r).Duty) (t : Time)
    (h : ReleaseState r.2.hash nd.st) (hk : nd.st.key = r.2.ownKey v)
    (hsrc : let R := r.2.runDuties v nd ds
      let S := releaseAll (RunProto r) r.2.hash (r.2.ownKey v) R.1
        (gossipCandidates (RunProto r) R.1.st t)
      ∀ o ∈ R.2 ++ S.2, ∀ x ∈ o.parts, SelfBuildDigest x) :
    let R := r.2.runDuties v nd ds
    let S := releaseAll (RunProto r) r.2.hash (r.2.ownKey v) R.1
      (gossipCandidates (RunProto r) R.1.st t)
    ReleaseState r.2.hash S.1.st ∧ S.1.st.key = r.2.ownKey v ∧
      SampledReleases S.1.st (R.2 ++ S.2) := by
  let R := r.2.runDuties v nd ds
  let cs := gossipCandidates (RunProto r) R.1.st t
  have hr := sampled_runDuties r v nd ds h hk
    (fun o ho => hsrc o (List.mem_append_left _ ho))
  have hs := sampled_releaseAll r v R.1 cs hr.1
    (fun o ho => hsrc o (List.mem_append_right _ ho)) (by
      intro o ho P hm
      obtain ⟨mc, hc, rfl⟩ := mem_gossipCandidates.mp ho
      change mc.1 = _ at hm
      change mc ∈ (if R.1.st.relay.isEmpty then [] else [(.data .forwarded, R.1.st.relay)]) at hc
      split at hc
      · cases hc
      · cases List.mem_singleton.mp hc
        cases hm)
  have hpost := releaseAll_invariant (P := RunProto r) (fun L => L.key = r.2.ownKey v)
    r.2.hash (r.2.ownKey v) R.1 cs (fun L o ds _ hL =>
      (congrArg Prod.fst (recordOwn_key_time L o ds)).trans hL) hr.2.1
  refine ⟨hs.1, hpost, fun o ho P hm => ?_⟩
  rcases List.mem_append.mp ho with ho | ho
  · obtain ⟨⟨u, hu⟩, B, t, hB, hb⟩ := hr.2.2.2.2 o ho P hm
    exact ⟨⟨u, hs.2.1 hu⟩, B, t, hs.2.2.1 hB, hb⟩
  · exact hs.2.2.2 o ho P hm

private theorem releaseState_atCut (base : Run (epbsFamily ep) E) (g : Time)
    (hv : (base.injectGST g envelopeObservations).ExecutionValid) (v : V) :
    let r := base.injectGST g envelopeObservations
    ∀ i, ReleaseState r.hash (Reads.atCut ⟨E, r⟩ v i) ∧
      (Reads.atCut (ep := ep) ⟨E, r⟩ v i).key = r.ownKey v ∧
      ∀ j, i = j+1 → (∃ t, r.SendsAt v j t) →
        SampledReleases (Reads.atCut ⟨E, r⟩ v i) (r.releasesAt j) := by
  classical
  let r := base.injectGST g envelopeObservations
  let R : (epbsSystem ep V).Run := ⟨E,r⟩
  change ∀ i, ReleaseState r.hash (Reads.atCut R v i) ∧ _
  intro i
  induction i with
  | zero =>
    refine ⟨⟨Headers.init _ _, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩, rfl, ?_⟩
    · intro _ h; cases h
    · intro _ h; cases h
    · rintro P ⟨_, h⟩; cases h
    · intro e he hp
      change e ∈ [_] at he
      cases List.mem_singleton.mp he
      exact (hp.elim (fun h => by cases h) (fun h => h rfl)).elim
    · apply (offeredDigest_iff _).mpr; intro _ h; cases h
    · intro _ _ h; cases h
    · intro _ h; cases h
  | succ i ih =>
    rcases ih with ⟨h, hk, _⟩
    have wrap {L : Local ep (pubOf E)} (hL : ReleaseState r.hash L)
        (hk : L.key = r.ownKey v)
        (hS : (∃ t, r.SendsAt v i t) → SampledReleases L (r.releasesAt i)) :
        ReleaseState r.hash L ∧ L.key = r.ownKey v ∧
          ∀ j, i+1 = j+1 → (∃ t, r.SendsAt v j t) → SampledReleases L (r.releasesAt j) := by
      refine ⟨hL, hk, fun j hj hs => ?_⟩
      obtain rfl : i = j := Nat.succ.inj hj
      exact hS hs
    cases he : r.events[i]? with
    | none =>
      have hEq : r.stateBefore (i+1) v = r.stateBefore i v := by
        simp only [Run.stateBefore, List.take_add_one, he, Option.toList_none, List.append_nil]
      change ReleaseState r.hash (r.stateBefore (i+1) v).st ∧
        (r.stateBefore (i+1) v).st.key = r.ownKey v ∧
        ∀ j, i+1 = j+1 → (∃ t, r.SendsAt v j t) →
          SampledReleases (r.stateBefore (i+1) v).st (r.releasesAt j)
      rw [hEq]
      exact wrap h hk (by
        intro _ o ho
        simp only [Run.releasesAt, he] at ho
        cases ho)
    | some e =>
      dsimp only [Reads.atCut] at h hk ⊢
      rw [r.stateBefore_succ he]
      by_cases hw : e.node = v
      · have hd := (offeredDigest_iff (r.stateBefore i v).st).mp h.2.2.1
        have hsrc (t : Time) (hs : r.SendsAt v i t) (o) (ho : o ∈ r.releasesAt i) :
            ∀ x ∈ o.parts, SelfBuildDigest x := fun x hx =>
          injected_selfBuildDigest base g hv (Or.inl ⟨i, hs, ho⟩) hx
        cases e with
        | tick w t =>
          change w = v at hw
          subst w
          simp only [Run.step, Function.update_self]
          let nd := r.stateBefore i v
          let start : Model.Node (RunProto R) :=
            ⟨(RunProto R).clock nd.st t (mempool r.inbox v t), nd.seen⟩
          have hstart : ReleaseState r.hash start.st := by
            exact ⟨h.1, h.2.1, (offeredDigest_iff _).mpr hd, h.2.2.2⟩
          have hsrc' := hsrc t (Or.inl he)
          simp only [Run.releasesAt, he] at hsrc'
          cases ha : E.awake v t
          · rw [r.tick_of_asleep nd v t ha]
            exact wrap hstart hk (by
              intro _ o ho
              simp only [Run.releasesAt, he, r.tick_of_asleep _ _ _ ha] at ho
              cases ho)
          · rw [r.tick_of_awake nd v t ha] at hsrc' ⊢
            have H := sampled_duties_gossip R v start _ t hstart hk hsrc'
            exact wrap H.1 H.2.1 (fun _ => by
              simpa only [Run.releasesAt, he, r.tick_of_awake _ _ _ ha] using H.2.2)
        | deliver w o t =>
          change w = v at hw
          subst w
          simp only [Run.step, Function.update_self]
          let nd := r.stateBefore i v
          let start : Model.Node (RunProto R) :=
            ⟨(RunProto R).process nd.st o (digests r.hash o), nd.seen ++ [o]⟩
          have hstart : ReleaseState r.hash start.st := by
            refine ⟨h.1, ⟨h.2.1.1, ?_, h.2.1.2.2⟩,
              (offeredDigest_iff _).mpr hd, h.2.2.2⟩
            intro entry hentry
            let pair : Wire.Object (pubOf E).n × List (Wire.Item (pubOf E).n × Nat) :=
              (o, digests (P := RunProto R) r.hash o)
            change entry ∈ nd.st.pending ++ (nd.st.inbox ++ [pair]) at hentry
            rw [← List.append_assoc] at hentry
            rcases List.mem_append.mp hentry with hm | hm
            · exact h.2.1.2.1 entry hm
            · obtain rfl := List.mem_singleton.mp hm
              exact ⟨fun x hx => injected_selfBuildDigest base g hv (Or.inr ⟨i, he⟩) hx,
                fun _ hx => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; rfl⟩
          have hsrc' := hsrc t (Or.inr ⟨o, he⟩)
          simp only [Run.releasesAt, he] at hsrc'
          rw [r.deliver_eq] at hsrc' ⊢
          have H := sampled_duties_gossip R v start _ t hstart hk hsrc'
          exact wrap H.1 H.2.1 (fun _ => by
            simpa only [Run.releasesAt, he, r.deliver_eq] using H.2.2)
        | restart w t =>
          change w = v at hw
          subst w
          simp only [Run.step, Function.update_self]
          refine wrap ⟨h.1.congr h.1.erase rfl, ⟨h.2.1.1, ?_, h.2.1.2.2.1, ?_⟩,
            (offeredDigest_iff _).mpr hd, ?_⟩ hk ?_
          · intro _ hm; cases hm
          · intro B hB hp
            exact h.2.1.2.2.2 B (h.1.erase ▸ hB) hp
          · intro _ _ hm; cases hm
          · intro _ o ho
            simp only [Run.releasesAt, he] at ho
            cases ho
      · have hS (hs : ∃ t, r.SendsAt v i t) : False := by
          obtain ⟨_, hs⟩ := hs
          obtain ⟨e', he', hn, _⟩ := hs.exists_event
          exact hw ((Option.some.inj (he'.symm.trans he)) ▸ hn)
        cases e <;> simp only [Event.node] at hw <;>
          simp only [Run.step, Function.update_of_ne (Ne.symm hw)] <;>
          exact wrap h hk (fun hs => (hS hs).elim)

/-- Every root envelope released by the engine also records a sample at its sender. -/
theorem injected_own_samples (base : Run (epbsFamily ep) E) (g : Time)
    (hv : (base.injectGST g envelopeObservations).ExecutionValid) :
    let r := base.injectGST g envelopeObservations
    ∀ v i t o P, r.SendsAt v i t → o ∈ r.releasesAt i →
      o.msg = .data (.ac (.envelope P)) →
      ∃ u, (envelopePayload P, u) ∈ (Reads.atCut ⟨E, r⟩ v (i+1)).node.ac.observations := by
  intro r v i t o P hs ho hm
  exact ((releaseState_atCut base g hv v (i+1)).2.2 i rfl ⟨t, hs⟩ o ho P hm).1

/-- A released envelope binds to the same header the sender retained at release. -/
theorem injected_released_binds (base : Run (epbsFamily ep) E) (g : Time)
    (hv : (base.injectGST g envelopeObservations).ExecutionValid) :
    let r := base.injectGST g envelopeObservations
    ∀ v o t P, r.releases v o t → o.msg = .data (.ac (.envelope P)) →
      ∃ B, WireProposal ep ⟨E, r⟩ B ∧ P.Binds B id := by
  intro r v o t P hr hm
  obtain ⟨C, hC, _, _, hroot, _⟩ := Family.released_envelope_check ⟨E,r⟩ v o t P hm hr
  obtain ⟨i, hs, ho⟩ := hr
  obtain ⟨B, u, hB, hb⟩ := ((releaseState_atCut base g hv v (i+1)).2.2 i rfl ⟨t, hs⟩ o ho P hm).2
  refine ⟨B, retained_wireProposal ⟨E,r⟩ v (i+1) hB ?_, hb⟩
  rw [← hb.2.2.1, ← hroot]
  obtain ⟨_, _, _, _, _, _, item, _, _, hC⟩ := hC
  rw [hC]
  change taggedRoot ep.genesisRoot (r.hash item) ≠ ep.genesisRoot
  unfold taggedRoot
  split <;> omega

/-- No hash collision: a released payload at the root of a retained FG block is that
block's declared payload. -/
theorem injected_released_at_root (base : Run (epbsFamily ep) E) (g : Time)
    (hv : (base.injectGST g envelopeObservations).ExecutionValid)
    (hn : ¬(base.injectGST g envelopeObservations).HashCollision) :
    let r : (epbsSystem ep V).Run := ⟨E, base.injectGST g envelopeObservations⟩
    ∀ v i B, B ∈ eraseBlock '' (Reads.atCut r v i).node.fg.tree →
      ∀ b t, b.root = B.root → ReleasedPayload r b t → ReleasedPayload r (payloadId B) t := by
  intro r v i B hB b t hroot hrel
  obtain ⟨w, o, P, u, hr, hm, hp, ht⟩ := (releasedPayload_iff r b t).mp hrel
  obtain ⟨C, hC, hc⟩ := injected_released_binds base g hv w o u P hr hm
  have hr' : C.root = B.root := by
    calc
      C.root = (payloadId C).root := rfl
      _ = b.root := congrArg PayloadId.root ((payloadId_of_binds hc).trans hp)
      _ = B.root := hroot
  have hg : B.root ≠ ep.genesisRoot := by
    rw [← hr']
    obtain ⟨_, _, _, _, _, _, item, _, _, hC⟩ := hC
    rw [hC]
    change taggedRoot ep.genesisRoot (r.2.hash item) ≠ ep.genesisRoot
    unfold taggedRoot
    split <;> omega
  have he := Family.wire_proposal_unique r hv hn hC (fg_wireProposal r v i hB hg) hr'
  exact ReleasedPayload.intro_release hr hm (payloadId_of_binds (he ▸ hc)).symm ht

end Consensus.EpbsGoldilocks

end
