module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FutureSlot
public import ConsensusLeanTest.EpbsGoldilocks.RequirementsRejection
public import ConsensusLeanTest.EpbsGoldilocks.RunKit.Store

@[expose] public section

/-! # A FULL child waits for its parent's envelope and sample

The node holds the slot-1 block `midBlk` (on genesis EMPTY) in its store. A slot-2 item binding
`midBlk` FULL is queued until the node holds `midBlk`'s envelope and its sample, and retry then
admits it. -/

namespace Consensus.EpbsGoldilocks.Singleton.Dependency

open Goldilocks Wire

/-- The store after admitting `midBlk` on genesis. -/
noncomputable abbrev stM : Store sp1.toParams (Header sp1.n) := (st0.onBlock midBlk).getD st0

theorem stM_onBlock : st0.onBlock midBlk = some stM ∧ Store1 midBlk stM := by
  obtain ⟨st1, hon, hs1⟩ := onBlock_init (B := midBlk) (by decide) rfl rfl rfl []
  rw [show ({st0 with atts := []} : Store sp1.toParams (Header sp1.n)) = st0 from rfl] at hon
  have h : stM = st1 := by change Option.getD _ st0 = st1; rw [hon]; rfl
  exact ⟨h ▸ hon, h ▸ hs1⟩

theorem stM_mid : stM.blocks 1 = some midBlk := by
  rw [stM_onBlock.2.1]; exact Function.update_self ..

theorem stM_two : stM.blocks 2 = none := by
  rw [stM_onBlock.2.1, blocks1, Function.update_of_ne (by decide)]; rfl

/-- The store holding `midBlk` accepts `fullGrand`, which binds `midBlk` FULL. -/
theorem onBlock_grand : ∃ st, stM.onBlock fullGrand = some st ∧ st.blocks 2 = some fullGrand := by
  classical
  obtain ⟨pr, σM, hp, ht, -, hσ⟩ := Kit.onBlock_fields stM_onBlock.1 rfl
  obtain rfl : pr = 0 := (Option.some.inj hp).symm
  obtain ⟨σ', ht', hs'⟩ := Kit.transition_empty sp1.toParams.fg (σ := st0.σ 0)
    (B := midBlk.fgView) (by decide) rfl
  have hσs : (stM.σ 1).s = 1 := by
    have e := hσ.trans (Option.some.inj (ht.symm.trans ht'))
    erw [e]
    exact hs'
  obtain ⟨σG, htG, -⟩ := Kit.transition_empty sp1.toParams.fg (σ := stM.σ 1)
    (B := fullGrand.fgView) (by rw [hσs]; decide) rfl
  have hG : stM.blocks 0 = some G1 := by rw [stM_onBlock.2.1]; exact blocks1_G1 (by decide)
  have hanc : Goldilocks.Anc (insert fullGrand stM.tree) stM.F fullGrand := by
    rw [stM_onBlock.2.2]
    have hGm : G1 ∈ insert fullGrand stM.tree := Set.mem_insert_of_mem _ hG
    have hMm : midBlk ∈ insert fullGrand stM.tree := Set.mem_insert_of_mem _ stM_mid
    exact (Relation.ReflTransGen.single ⟨hGm, hMm, rfl⟩).tail ⟨hMm, Set.mem_insert _ _, rfl⟩
  have hsome : ∃ st, stM.onBlock fullGrand = some st := by
    unfold Store.onBlock
    dsimp only
    rw [ite_eq_right_iff.2 (fun h => absurd h (by
      simp only [stM_two, stM_mid, Option.isSome_none, Option.isNone_some, Bool.false_eq_true,
        false_or, not_not]
      exact hanc))]
    rw [show sp1.toParams.fg.stateTransition (stM.σ 1) fullGrand.fgView = some σG from htG]
    exact ⟨_, rfl⟩
  obtain ⟨st, hst⟩ := hsome
  obtain ⟨_, _, _, _, hb, _⟩ := Kit.onBlock_fields hst rfl
  exact ⟨st, hst, by rw [hb]; exact Function.update_self _ _ _⟩

noncomputable abbrev start : Family.Local ep1 pub1 :=
  let L := Family.init ep1 pub1 G1.proposer (fun _ => false)
  {L with
    time := 11
    node := {L.node with fg := stM}}
noncomputable abbrev item : Item sp1.n := ⟨some 0, 2, 0, [], fullGrand.acPayload⟩
noncomputable abbrev env : Object sp1.n :=
  .mk (.signed midEnv.signer .builder) (.data (.ac (.envelope midEnv))) []
noncomputable abbrev child (cs : List (Object sp1.n)) : Object sp1.n :=
  .mk (.signed G1.proposer (.proposer 2)) (.item item) cs
noncomputable abbrev ds := [(item, 1)]

private theorem current (L : Family.Local ep1 pub1) (cs : List (Object sp1.n)) (ht : L.time = 11) :
    ¬ Family.futureSlot L (child cs) :=
  Family.not_futureSlot_item L rfl (by rw [ht]; change 2 ≤ sp1.toParams.slotOf 11; decide)

private theorem parent_mid (L : Family.Local ep1 pub1) (hf : L.node.fg = stM) :
    L.node.fg.blocks (parentRoot ep1.genesisRoot item.parent) = some midBlk := by
  rw [hf]; exact stM_mid

private theorem waiting (cs : List (Object sp1.n)) : Family.missingDependency start (child cs) :=
  ⟨item, rfl, by
    rw [parent_mid start rfl]
    exact ⟨rfl, by rintro ⟨_, ⟨_, h⟩, _⟩; cases h⟩⟩

/-- No envelope: the clean child is queued, not seen, and changes neither store. -/
theorem missing_envelope_deferred :
    Family.ingest start (child []) ds = {start with pending := [(child [],ds)]} := by
  classical
  unfold Family.ingest
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by
    rintro ⟨_, hfw | ⟨_, hfw⟩⟩ <;>
      cases hfw))]
  rw [ite_eq_right (by apply List.not_mem_nil), ite_eq_right (current start [] rfl),
    ite_eq_left (waiting [])]
  rw [show start.pending = [] from rfl, ite_eq_right (by apply List.not_mem_nil)]; rfl

private theorem release_fields (L : Family.Local ep1 pub1) :
    (Family.release L).node = L.node ∧ (Family.release L).pending = L.pending ∧
      (Family.release L).seen = L.seen ∧ (Family.release L).time = L.time := by
  classical
  unfold Family.release; dsimp only; split <;> exact ⟨rfl,rfl,rfl,rfl⟩

private theorem consumed (L : Family.Local ep1 pub1) (cs : List (Object sp1.n))
    (hf : L.node.fg = stM) (ht : L.time = 11)
    (he : ReadyPayload midBlk L.node.ac.holds L.node.ac.sampled id)
    (hn : child cs ∉ L.seen) :
    (Family.ingest L (child cs) ds).node.fg.blocks 2 = some fullGrand ∧
    (Family.ingest L (child cs) ds).pending = L.pending := by
  classical
  have hp := parent_mid L hf
  have hd : ¬ Family.missingDependency L (child cs) := by
    rintro ⟨i, hi, h⟩; cases hi; rw [hp] at h; exact h.2 he
  have hv : (L.node.fg.blocks (item.beacon ep1.genesisRoot 1 G1.proposer).root).isNone = true ∧
      item.slot = 2 ∧ item.header.bid.slot = 2 ∧
      (∃ P, L.node.fg.blocks (parentRoot ep1.genesisRoot item.parent) = some P ∧
        (item.header.parentPayload = none ∨
          item.header.parentPayload = some P.acPayload.bid.digest)) ∧
      (∀ a ∈ item.atts, a.WellFormed ∧ ∃ x ∈ (child cs).parts,
        x.auth = .signed a.val .fg ∧ x.msg = .data (.fg a)) ∧
      (item.header.bid.builder = G1.proposer ∨
        Family.backed (child cs).parts (.bid item.header.bid)) :=
    ⟨by rw [hf]; change (stM.blocks 2).isNone = true; rw [stM_two]; rfl, rfl, rfl,
      ⟨midBlk,hp,Or.inr rfl⟩, by simp, Or.inl rfl⟩
  obtain ⟨s,hs,hb⟩ := onBlock_grand
  have hs' : L.node.fg.onBlock fullGrand = some s := by rw [hf]; exact hs
  have hfut := current L cs ht
  generalize hW : Family.ingest L (child cs) ds = W
  unfold Family.ingest at hW
  erw [ite_eq_right_of_eq_false _ _ (eq_false (by rintro ⟨_, h | ⟨_, h⟩⟩ <;> cases h))] at hW
  erw [ite_eq_right_of_eq_false _ _ (eq_false hn)] at hW
  erw [ite_eq_right_of_eq_false _ _ (eq_false hfut)] at hW
  erw [ite_eq_right_of_eq_false _ _ (eq_false hd)] at hW
  dsimp only [Model.Obj.msg, Model.Obj.auth, child] at hW
  erw [show ds.lookup item = some 1 by simp [List.lookup]] at hW
  dsimp only at hW
  erw [ite_eq_left_of_eq_true _ _ (eq_true hv)] at hW
  have hsl : ¬ sp1.toParams.slotOf L.time < fullGrand.slot := by rw [ht]; decide
  have accept (K : Family.Local ep1 pub1) (hf' : K.node.fg = L.node.fg) (ht' : K.time = L.time) :
      (Family.transition K (Node.onBlock K.key K.node K.time fullGrand)).node.fg.blocks 2 =
        some fullGrand := by
    unfold Family.transition Node.onBlock
    erw [ht', ite_eq_right_of_eq_false _ _ (eq_false hsl), hf', hs']; exact hb
  split at hW <;> subst hW <;> exact ⟨accept _ rfl rfl, rfl⟩

private noncomputable abbrev recv (queue := start.pending) (L := start) :=
  Family.release (Family.ingest {L with pending := queue} env ds)

private theorem recv_fields (queue := start.pending) (os : List (Object sp1.n) := []) :
    let L := Family.noteProposals start os ds
    (recv queue L).node.fg = stM ∧
    ((recv queue L).node.ac.holds midEnv ∧ (recv queue L).node.ac.observations = []) ∧
    (recv queue L).seen = [env] ∧ (recv queue L).time = 11 ∧ (recv queue L).pending = queue := by
  classical
  let L := Family.noteProposals start os ds
  change (recv queue L).node.fg = _ ∧ _
  obtain ⟨hn,hp,hs,ht⟩ := release_fields (Family.ingest {L with pending := queue} env ds)
  unfold recv; rw [hn,hp,hs,ht]
  unfold Family.ingest
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by
    rintro ⟨_, hfw | ⟨_, hfw⟩⟩ <;>
      cases hfw))]
  rw [ite_eq_right (by apply List.not_mem_nil)]
  erw [ite_eq_right (Family.not_futureSlot_of_msg _ (fun _ h => by cases h) (fun _ h => by cases h)
      (fun _ h => by cases h))]
  rw [ite_eq_right (by rintro ⟨_, h, _⟩; cases h)]
  dsimp only [env, Model.Obj.msg, Model.Obj.auth]
  erw [ite_eq_left_of_eq_true _ _ (eq_true (show authentic env (.envelope midEnv) from rfl))]
  refine ⟨rfl, ?_, rfl,rfl,rfl⟩
  let R := AC.receive sp1 (eraseState L.node.ac) 11 (.envelope midEnv)
  let Φ := eraseFrame (Node.frame start.node)
  change (AC.tryHead sp1 (AC.optimistic sp1 R Φ 11) Φ 11 _).1.holds midEnv ∧ _
  change _ ∧ (AC.tryHead sp1 (AC.optimistic sp1 R Φ 11) Φ 11 _).1.observations = []
  unfold AC.tryHead; dsimp only
  rw [ite_eq_left (Or.inr (Or.inr (by decide)))]
  unfold AC.optimistic Confirmation.optimisticSelect; dsimp only
  have late : ¬ (AC.joined sp1 R 11 ∧ 0 < sp1.slot 11 ∧ 11 < sp1.ts (sp1.slot 11) + 2 * sp1.Δ) :=
    fun h => (by decide : ¬ (11 < sp1.ts (sp1.slot 11) + 2 * sp1.Δ)) h.2.2
  rw [ite_eq_right late, ite_eq_right late]; dsimp only
  have hg : ¬ midEnv.root = sp1.genesisRoot := by decide
  simp only [R, AC.receive, State.holds, show (eraseState L.node.ac).envelopes = [] from rfl,
    List.not_mem_nil, exists_false, hg, or_self, ite_false, List.mem_singleton, Prod.mk.injEq,
    true_and, show (eraseState L.node.ac).observations = [] from rfl]
  exact ⟨⟨11,rfl⟩,trivial⟩

/-- The envelope without a sample leaves the FULL child queued, outside the store. -/
theorem bundled_envelope_deferred :
    let L := Family.process start (child [env]) ds
    L.node.fg = stM ∧ L.pending = [(child [env],ds)] := by
  classical
  let U := Family.noteProposals start (child [env]).parts ds
  let W := recv start.pending U
  obtain ⟨hf,he,hs,ht,hp⟩ := recv_fields (os := (child [env]).parts)
  change W.seen = [env] at hs
  have hn : child [env] ∉ W.seen := by
    rw [hs]; intro h; cases List.mem_singleton.mp h
  have miss (L : Family.Local ep1 pub1) (hf' : L.node.fg = stM)
      (ho : L.node.ac.observations = []) : Family.missingDependency L (child [env]) := by
    refine ⟨item,rfl,?_⟩; rw [parent_mid L hf']; refine ⟨rfl,?_⟩
    rintro ⟨P,_,_,t,h⟩; rw [ho] at h; cases h
  let V := Family.release (Family.ingest W (child [env]) ds)
  have hi : Family.ingest W (child [env]) ds = {W with pending := [(child [env],ds)]} := by
    unfold Family.ingest; split
    · rename_i hw; obtain ⟨_, h | ⟨_, h⟩⟩ := hw <;> cases h
    split
    · contradiction
    split
    · exact absurd ‹_› (current W [env] ht)
    split
    · rw [hp, show start.pending = [] from rfl, ite_eq_right (by apply List.not_mem_nil)]; rfl
    · exact absurd (miss W hf he.2) (by assumption)
  obtain ⟨hv,hq,-⟩ := release_fields (Family.ingest W (child [env]) ds)
  have hv' : V.node = W.node := hv.trans (hi ▸ rfl)
  have hq' : V.pending = [(child [env],ds)] := hq.trans (hi ▸ rfl)
  change (let U := Family.retry W.pending.length W
          let W := Family.release (Family.ingest U (child [env]) ds)
          let L := Family.retry W.pending.length W
          L.node.fg = stM ∧ L.pending = _)
  rw [hp]; dsimp only [List.length_nil, Family.retry]
  change (Family.retry V.pending.length V).node.fg = stM ∧
    (Family.retry V.pending.length V).pending = [(child [env],ds)]
  have hm := miss V (hv' ▸ hf) (hv' ▸ he.2)
  have eqV : Family.retry V.pending.length V = V := by
    rw [hq']; change Family.retry (0+1) V = V
    unfold Family.retry; rw [hq']; erw [List.find?_cons]
    dsimp only; erw [decide_eq_false (not_not_intro hm)]; rfl
  rw [eqV, hv', hf, hq']; exact ⟨rfl,rfl⟩

/-- Once the matching sample is buffered alongside the envelope, retry admits the waiting child. -/
theorem buffered_sample_admits_deferred :
    let L := Family.release (Family.ingest {start with pending := [(child [],ds)]} env ds)
    let U := {L with node := {L.node with ac := {L.node.ac with
      observations := [(⟨midEnv.slot, midEnv.root, midEnv.payload⟩,11)]}}}
    let W := Family.retry U.pending.length U
    W.node.fg.blocks 2 = some fullGrand ∧ W.pending = [] := by
  classical
  let e : Object pub1.n × List (Item pub1.n × Nat) := (child [], ds)
  let L := recv [e]
  let U := {L with node := {L.node with ac := {L.node.ac with
    observations := [(⟨midEnv.slot, midEnv.root, midEnv.payload⟩,11)]}}}
  obtain ⟨hf,hE,hs,ht,hp⟩ := recv_fields [e]
  have he : ReadyPayload midBlk U.node.ac.holds U.node.ac.sampled id :=
    ⟨midEnv,hE.1,⟨rfl,rfl,rfl,rfl⟩,11,List.mem_cons_self⟩
  have hd : ¬ Family.missingDependency U (child []) := by
    rintro ⟨i, hi, h⟩; cases hi; rw [parent_mid U hf] at h; exact h.2 he
  have hn : child [] ∉ U.seen := by
    rw [show U.seen = [env] from hs]; intro h; cases List.mem_singleton.mp h
  change (Family.retry U.pending.length U).node.fg.blocks 2 = _ ∧
    (Family.retry U.pending.length U).pending = []
  have hp' : U.pending = [e] := hp
  rw [hp']; simp only [List.length_cons, List.length_nil, Family.retry]; rw [hp']
  simp only [e, List.find?_cons, hd, not_false_eq_true, decide_true, List.erase_cons_head]
  erw [decide_eq_true hd]; dsimp only; rw [List.erase_cons_head]
  let K := ({U with pending := []} : Family.Local ep1 pub1)
  have h := consumed K [] hf ht he hn
  have hv := release_fields (Family.ingest K (child []) ds)
  change (Family.release (Family.ingest K (child []) ds)).node.fg.blocks 2 = _ ∧ _
  exact ⟨hv.1 ▸ h.1, hv.2.1.trans h.2⟩

end Consensus.EpbsGoldilocks.Singleton.Dependency
end
