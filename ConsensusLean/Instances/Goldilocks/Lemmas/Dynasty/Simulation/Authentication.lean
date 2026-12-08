module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.View
import ConsensusLean.Lemmas.Model.DutyFold

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

/-- Admission authenticates the tagged header hash from the actual received object's
digest list. Mere membership of its canonical object in a view is not sufficient. -/
theorem decoded_root_auth {o : Wire (Fintype.card V) S.vote}
    {B : Blk (S.params (pubOf E) hn)}
    (hc : Model.Obj.Contains o (blockObj (S.params (pubOf E) hn) B))
    (hd : decodeBlock (S.params (pubOf E) hn) (binding := S.vote)
      (Model.digests rho.hash o) (blockObj (S.params (pubOf E) hn) B) = some B) :
    B.root = taggedRoot S.genesisRoot (rho.hash (headerOf (S.params (pubOf E) hn) B)) ∧
      B.parent ≠ none := by
  obtain ⟨hroot, hpar, _, _⟩ := Goldilocks.Simulation.decodeBlock_wire hd
  have hh : rootOf (Model.digests rho.hash o) (headerOf (S.params (pubOf E) hn) B) =
      some (rho.hash (headerOf (S.params (pubOf E) hn) B)) :=
    Goldilocks.Simulation.find?_map_pair rho.hash _ _
      (List.mem_filterMap.mpr ⟨_, hc, rfl⟩)
  rw [hh] at hroot
  simp only [Option.map_some, Option.some.injEq] at hroot
  exact ⟨hroot.symm, hpar⟩

/-- Own admission uses the released object's header, hashed by the same engine map. -/
theorem own_root_auth {o : Wire (Fintype.card V) S.vote} {h : Blocks.Header Info}
    (hh : h ∈ o.parts.filterMap Model.Obj.item?) {d : Nat}
    (hd : rootOf (Model.digests rho.hash o) h = some d)
    (k : Fin (Fintype.card V)) (atts : List (FG.Att (Fintype.card V)))
    (p : AC.Payload (Fintype.card V)) :
    (blockOf (S.params (pubOf E) hn) d h k atts p).root =
      taggedRoot S.genesisRoot (rho.hash h) := by
  have hx := Goldilocks.Simulation.find?_map_pair rho.hash h _ hh
  have he : d = rho.hash h := Option.some.inj (hd.symm.trans hx)
  rw [he]
  rfl

section Store

variable {sp : AC.ACParams} {R : Registry sp.n}

/-- Admission invariants are about the block including its root, not its root-erasing wire. -/
def Authenticated (hash : Blocks.Header Info → Nat)
    (st : Store sp.toParams (AC.Payload sp.n) R) : Prop :=
  ∀ B ∈ st.tree, B.root ≠ sp.genesisRoot →
    B.root = taggedRoot sp.genesisRoot (hash (headerOf sp B)) ∧ B.parent ≠ none

theorem authenticated_iff (hash : Blocks.Header Info → Nat)
    (st : Store sp.toParams (AC.Payload sp.n) R) : Authenticated hash st ↔
      ∀ B ∈ st.tree, B.root ≠ sp.genesisRoot →
        B.root = taggedRoot sp.genesisRoot (hash (headerOf sp B)) ∧ B.parent ≠ none := by rfl

theorem authenticated_onBlock {hash : Blocks.Header Info → Nat}
    {st next : Store sp.toParams (AC.Payload sp.n) R} {b : Blk sp}
    (h : Authenticated hash st)
    (hb : b.root = taggedRoot sp.genesisRoot (hash (headerOf sp b)) ∧ b.parent ≠ none)
    (ha : st.onBlock AsChainShape.encodeAC b = some next) : Authenticated hash next := by
  classical
  unfold Store.onBlock at ha
  split at ha
  · cases ha
  · split at ha
    · cases ha
    · dsimp only at ha
      split at ha
      · cases ha
      · cases ha
        rw [authenticated_iff] at h ⊢
        intro c hc hg
        change ((Goldilocks.Store.updateFinality _ _).addAtts b.fgPayload).blocks c.root =
          some c at hc
        rw (config := { transparency := .default }) [(Goldilocks.Store.addAtts_fields _ _).1,
          (Goldilocks.Store.updateFinality_spec _ _).1] at hc
        change Function.update st.blocks b.root (some b) c.root = some c at hc
        by_cases he : c.root = b.root
        · rw [he, Function.update_self] at hc
          cases Option.some.inj hc
          exact hb
        · rw [Function.update_of_ne he] at hc
          exact h c hc hg

theorem authenticated_onAttestation {hash : Blocks.Header Info → Nat}
    {st : Store sp.toParams (AC.Payload sp.n) R} (h : Authenticated hash st)
    (a : FG.Att sp.n) :
    Authenticated hash { st with toStore := st.toStore.onAttestation a } := by
  rw [authenticated_iff] at h ⊢
  intro b hb hg
  apply h b _ hg
  change (st.toStore.onAttestation a).blocks b.root = some b at hb
  rwa [(Goldilocks.Store.onAttestation_fields _ _).1] at hb

theorem authenticated_node_onBlock {hash : Blocks.Header Info → Nat}
    (st : NodeState (goldilocksNode sp) R) self t b
    (h : Authenticated hash st.fg)
    (hb : b.root = taggedRoot sp.genesisRoot (hash (headerOf sp b)) ∧ b.parent ≠ none) :
    Authenticated hash (Node.onBlock AsChainShape.encodeAC self st t b).1.fg := by
  classical
  unfold Node.onBlock
  split
  · exact h
  · split
    · exact h
    · rename_i next ha
      exact authenticated_onBlock h hb ha

variable {binding : VoteBinding}

set_option maxHeartbeats 800000 in
-- Reducing the shared adapter through registry-indexed state requires additional elaboration.
theorem authenticated_processOne {hash : Blocks.Header Info → Nat}
    (io : VoteAuth sp.n binding) hs (st : AsChainShape.State sp R binding) o
    (h : Authenticated hash st.fg)
    (hh : ∀ hd ∈ o.parts.filterMap Model.Obj.item?, rootOf hs hd = some (hash hd)) :
    Authenticated hash (NodeAsChainShape.processOne (wireCodec sp binding io)
      (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st o).fg := by
  classical
  unfold NodeAsChainShape.processOne
  split
  · rename_i b he
    have hd := Goldilocks.Simulation.decodeBlock_of_canonEvent he
    have ho := Goldilocks.Simulation.eq_blockObj_of_decodeBlock hd
    obtain ⟨hr, hp, _, _⟩ := Goldilocks.Simulation.decodeBlock_wire hd
    have hm : headerOf sp b ∈ o.parts.filterMap Model.Obj.item? := by
      rw [ho]
      exact List.mem_filterMap.mpr ⟨_, Model.Obj.Contains.refl _, rfl⟩
    rw [hh _ hm, Option.map_some, Option.some.injEq] at hr
    exact authenticated_node_onBlock st.node _ _ b h ⟨hr.symm, hp⟩
  · exact h
  · exact authenticated_onAttestation h _
  · exact h

mutual
theorem authenticated_visit {hash : Blocks.Header Info → Nat}
    (io : VoteAuth sp.n binding) hs (st : AsChainShape.State sp R binding)
    (o : Wire sp.n binding) (h : Authenticated hash st.fg)
    (hh : ∀ hd ∈ o.parts.filterMap Model.Obj.item?, rootOf hs hd = some (hash hd)) :
    Authenticated hash (NodeAsChainShape.visit (wireCodec sp binding io)
      (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st o).fg := by
  classical
  cases o with
  | mk a m cs =>
    rw [NodeAsChainShape.visit]
    split
    · exact authenticated_processOne io hs st _ h hh
    · apply authenticated_visitList io hs _ cs
        (authenticated_processOne io hs st _ h hh)
      intro c hc hd hhd
      apply hh hd
      obtain ⟨w, hw, hwi⟩ := List.mem_filterMap.mp hhd
      exact List.mem_filterMap.mpr ⟨w, Model.Obj.Contains.step hc hw, hwi⟩

theorem authenticated_visitList {hash : Blocks.Header Info → Nat}
    (io : VoteAuth sp.n binding) hs (st : AsChainShape.State sp R binding)
    (os : List (Wire sp.n binding)) (h : Authenticated hash st.fg)
    (hh : ∀ o ∈ os, ∀ hd ∈ o.parts.filterMap Model.Obj.item?,
      rootOf hs hd = some (hash hd)) :
    Authenticated hash (NodeAsChainShape.visitList (wireCodec sp binding io)
      (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st os).fg := by
  cases os with
  | nil => exact h
  | cons o os =>
    rw [NodeAsChainShape.visitList]
    exact authenticated_visitList io hs _ os
      (authenticated_visit io hs st o h (hh o List.mem_cons_self))
      (fun c hc => hh c (List.mem_cons_of_mem _ hc))
end

theorem authenticated_process (hash : Blocks.Header Info → Nat)
    (st : AsChainShape.State sp R binding) (o : Wire sp.n binding)
    (h : Authenticated hash st.fg) :
    Authenticated hash (AsChainShape.process st o
      ((o.parts.filterMap Model.Obj.item?).map fun hd => (hd, hash hd))).fg :=
  authenticated_visit _ _ st o h (fun hd hm =>
    Goldilocks.Simulation.find?_map_pair hash hd _ hm)

theorem authenticated_recordOwn (hash : Blocks.Header Info → Nat)
    (st : AsChainShape.State sp R binding) (o : Wire sp.n binding)
    (h : Authenticated hash st.fg) (hc : CanonicalOwn o) :
    Authenticated hash (AsChainShape.recordOwn st o
      ((o.parts.filterMap Model.Obj.item?).map fun hd => (hd, hash hd))).fg := by
  classical
  unfold AsChainShape.recordOwn
  split
  · exact h
  · rename_i k s hd cs
    unfold NodeAsChainShape.recordBlock
    split
    · rename_i atts p d hdec hroot
      have hm : hd ∈ (Model.Obj.mk (.signed k (.proposer s)) (.item hd) cs :
          Wire sp.n binding).parts.filterMap Model.Obj.item? :=
        List.mem_filterMap.mpr ⟨_, Model.Obj.Contains.refl _, rfl⟩
      have he := Goldilocks.Simulation.find?_map_pair hash hd _ hm
      have hd' : d = hash hd := Option.some.inj (hroot.symm.trans he)
      have ho := (canonicalOwn_iff _).mp hc k s hd cs rfl atts p d hdec
      have hh := congrArg (fun o => o.item?) ho
      have hh' : headerOf sp (blockOf sp d hd k atts p) = hd := Option.some.inj hh
      apply authenticated_node_onBlock st.node _ _ _ h
      change (blockOf sp d hd k atts p).root =
        taggedRoot sp.genesisRoot (hash (headerOf sp (blockOf sp d hd k atts p))) ∧
        (blockOf sp d hd k atts p).parent ≠ none
      constructor
      · rw [hh', hd']
        rfl
      · simp only [blockOf_eq]
        cases hd.parent <;> simp [parentRoot_eq]
    · exact h
  · exact h

theorem authenticated_fgUpdate {hash : Blocks.Header Info → Nat}
    (st : AsChainShape.State sp R binding) sign release (h : Authenticated hash st.fg) :
    Authenticated hash (NodeAsChainShape.fgUpdate (AsChainShape.adapter sign release) st).fg := by
  unfold NodeAsChainShape.fgUpdate
  dsimp only
  split
  · exact h
  · split
    · exact h
    · dsimp only [AsChainShape.adapter]
      split
      · exact authenticated_onAttestation h _
      · exact h

theorem authenticated_pollBatch {hash : Blocks.Header Info → Nat}
    (st : AsChainShape.State sp R binding) release t (h : Authenticated hash st.fg) :
    Authenticated hash (AsChainShape.pollBatch release st t).1.fg := by
  have fold : ∀ (as : List (FG.Att sp.n)) (node : NodeState (goldilocksNode sp) R),
      Authenticated hash node.fg → Authenticated hash
        (as.foldl (fun n a => (Node.onAttestation n a).1) node).fg := by
    intro as
    induction as with
    | nil => exact fun _ h => h
    | cons a as ih =>
      exact fun node h => ih _ (authenticated_onAttestation h a)
  have hf := fold st.envelope.held st.node h
  unfold AsChainShape.pollBatch
  dsimp only
  split <;> split
  · exact authenticated_fgUpdate _ _ _ hf
  · exact hf
  · exact authenticated_fgUpdate _ _ _ h
  · exact h

end Store

section Engine

variable [DecidableEq V]

private abbrev Auth
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
        E)) :=
  Authenticated rho.hash (nd.st.1 hn).fg

omit [DecidableEq V] in
private theorem release_auth (k : Fin (Fintype.card V))
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
        cs
    (h : Auth S epochOf rho hn nd)
    (hc : ∀ o ∈ cs, CanonicalOwn (sp := S.params (pubOf E) hn) o) :
    Auth S epochOf rho hn (Model.releaseAll _ rho.hash k nd cs).1 := by
  apply Model.releaseAll_pres_node rho.hash k (Auth S epochOf rho hn) nd cs _ h
  intro n c hc' hn'
  exact authenticated_recordOwn rho.hash (n.st.1 hn) c hn' (hc c hc')

omit [DecidableEq V] in
private theorem act_auth
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (d : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Duty)
    (h : Auth S epochOf rho hn nd) : Auth S epochOf rho hn
      ⟨((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).act nd.st
          d).1,
          nd.seen⟩ := by
  cases d with
  | act s k => exact h
  | propose s hs =>
    dsimp only [Auth, protoOf, compiled, compile, withMempool,
      Shape.unweighted, AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
      Goldilocks.NodeAsChainShape.familyOps]
    rw [dite_eq_left hn]
    simp only [AsChainShape.nodeOps, propose_fg]
    exact h
  | pollPropose t =>
    dsimp only [Auth, protoOf, compiled, compile, withMempool,
      Shape.unweighted, AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
      Goldilocks.NodeAsChainShape.familyOps]
    rw [dite_eq_left hn]
    simp only [AsChainShape.nodeOps, nodeTick_fg]
    exact h
  | poll t =>
    dsimp only [Auth, protoOf, compiled, compile,
      Shape.unweighted, AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
      Goldilocks.NodeAsChainShape.familyOps]
    rw [dite_eq_left hn]
    exact authenticated_pollBatch _ _ (t : Time) h

omit [DecidableEq V] in
private theorem duties_auth (v : V)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
        ds
    (h : Auth S epochOf rho hn nd) : Auth S epochOf rho hn (rho.runDuties v nd ds).1 := by
  induction ds generalizing nd with
  | nil => exact h
  | cons d ds ih =>
    rw [rho.runDuties_cons]
    apply ih
    unfold Model.Run.dutyStep
    split
    · exact release_auth S epochOf rho hn _ _ _ (act_auth S epochOf rho hn nd d h)
        (candidate_canonical S epochOf rho hn v nd d)
    · exact h

omit [DecidableEq V] in
private theorem gossip_auth (v : V)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
        t
    (h : Auth S epochOf rho hn nd) : Auth S epochOf rho hn
      (Model.releaseAll _ rho.hash (rho.ownKey v) nd (Model.gossipCandidates _ nd.st t)).1 := by
  apply release_auth S epochOf rho hn _ nd _ h
  intro o ho
  obtain ⟨mc, _, rfl⟩ := Model.mem_gossipCandidates.mp ho
  rw (config := { transparency := .default }) [canonicalOwn_iff]
  intro k s hd cs he
  cases he

/-- Every held non-genesis root authenticates its header using the actual engine hash.
The proof follows receipt and own admissions, not publication membership. -/
theorem held_root_auth (v : V) (i : Nat) {B : Blk (S.params (pubOf E) hn)}
    (hB : B ∈ (stateAt S epochOf rho hn v i).fg.tree)
    (hg : B.root ≠ (S.params (pubOf E) hn).genesisRoot) :
    B.root = taggedRoot S.genesisRoot (rho.hash (headerOf (S.params (pubOf E) hn) B)) ∧
      B.parent ≠ none := by
  have inv : ∀ i, Auth S epochOf rho hn (rho.stateBefore i v) := by
    intro i
    induction i with
    | zero =>
      rw (config := { transparency := .default }) [Auth, authenticated_iff]
      intro b hb hgen
      change (if b.root = (S.params (pubOf E) hn).genesisRoot then _ else none) = some b at hb
      rw [ite_eq_right hgen] at hb
      cases hb
    | succ i ih =>
      cases he : rho.events[i]? with
      | none =>
        simpa only [Model.Run.stateBefore, List.take_add_one, he,
          Option.toList_none, List.append_nil] using ih
      | some ev =>
        rw [rho.stateBefore_succ he]
        cases ev with
        | tick u t =>
          by_cases huv : u = v
          · subst u
            simp only [Model.Run.step, Function.update_self, Model.Run.tick]
            split
            · exact gossip_auth S epochOf rho hn v _ t (duties_auth S epochOf rho hn v _ _ ih)
            · exact ih
          · simpa only [Model.Run.step, Function.update_of_ne (Ne.symm huv)] using ih
        | deliver u o t =>
          by_cases huv : u = v
          · subst u
            simp only [Model.Run.step, Function.update_self, Model.Run.deliver]
            apply gossip_auth S epochOf rho hn v _ t
            apply duties_auth S epochOf rho hn v
            exact authenticated_process rho.hash _ o ih
          · simpa only [Model.Run.step, Function.update_of_ne (Ne.symm huv)] using ih
        | restart u t =>
          by_cases huv : u = v
          · subst u
            simp only [Model.Run.step, Function.update_self]
            exact ih
          · simpa only [Model.Run.step, Function.update_of_ne (Ne.symm huv)] using ih
  exact (authenticated_iff _ _).mp (inv i) B hB hg

/-- The native authentication invariant also supplies the stock digest vocabulary. -/
theorem held_rootOk (v : V) (i : Nat) {B : Blk (S.params (pubOf E) hn)}
    (hB : B ∈ (stateAt S epochOf rho hn v i).fg.tree)
    (hg : B.root ≠ (S.params (pubOf E) hn).genesisRoot) :
    B.RootOk (Goldilocks.Simulation.dgOf rho.hash S.genesisRoot) := by
  obtain ⟨hb, hp⟩ := held_root_auth S epochOf rho hn v i hB hg
  obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.mp hp
  change B.root = Goldilocks.Simulation.dgOf rho.hash S.genesisRoot
    B.parent B.slot B.input B.fgPayload B.acPayload
  rw (config := { transparency := .default }) [Goldilocks.Simulation.dgOf_eq, hr]
  simpa only [headerOf_eq, hr] using hb

/-- Collision freedom identifies headers across two honest readers' stores. It does not
identify proposer fields: credentials, rather than a header hash, authenticate the signer. -/
theorem held_header_eq (hcol : ¬ rho.HashCollision)
    (v w : V) (i j : Nat) (hi : i ≤ rho.events.length) (hj : j ≤ rho.events.length)
    (hv : rho.point.HonestAt v (rho.cutTime i))
    (hw : rho.point.HonestAt w (rho.cutTime j))
    {B C : Blk (S.params (pubOf E) hn)}
    (hB : B ∈ (stateAt S epochOf rho hn v i).fg.tree)
    (hC : C ∈ (stateAt S epochOf rho hn w j).fg.tree)
    (hg : B.root ≠ (S.params (pubOf E) hn).genesisRoot) (hr : B.root = C.root) :
    headerOf (S.params (pubOf E) hn) B = headerOf (S.params (pubOf E) hn) C := by
  have hgC : C.root ≠ (S.params (pubOf E) hn).genesisRoot := hr ▸ hg
  have hb := (held_root_auth S epochOf rho hn v i hB hg).1
  have hc := (held_root_auth S epochOf rho hn w j hC hgC).1
  have hh : rho.hash (headerOf (S.params (pubOf E) hn) B) =
      rho.hash (headerOf (S.params (pubOf E) hn) C) := by
    have ht := congrArg (rawRoot S.genesisRoot) (hb.symm.trans (hr.trans hc))
    simpa only [Goldilocks.Simulation.rawRoot_taggedRoot] using ht
  by_contra he
  apply hcol
  refine ⟨_, _, he, ?_, ?_, hh⟩
  · exact ⟨blockObj (S.params (pubOf E) hn) B,
      ⟨v, i, hi, hv, held_in_view_at S epochOf rho hn v i hB hg⟩, rfl⟩
  · exact ⟨blockObj (S.params (pubOf E) hn) C,
      ⟨w, j, hj, hw, held_in_view_at S epochOf rho hn w j hC hgC⟩, rfl⟩

end Engine

end Consensus.Goldilocks.Dynasty.Simulation

end
