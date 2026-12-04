module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FutureSlot
public import ConsensusLeanTest.EpbsGoldilocks.RequirementsRejection

@[expose] public section

namespace Consensus.EpbsGoldilocks.Singleton.Dependency

open Goldilocks Wire

noncomputable abbrev start : Family.Local ep1 pub1 :=
  {Family.init ep1 pub1 G1.proposer (fun _ => false) with time := 7}
noncomputable abbrev item : Item sp1.n := ⟨none,1,0,[],fullChild.acPayload⟩
noncomputable abbrev env : Object sp1.n :=
  .mk (.signed genesisEnv.signer .builder) (.data (.ac (.envelope genesisEnv))) []
noncomputable abbrev child (cs : List (Object sp1.n)) : Object sp1.n :=
  .mk (.signed G1.proposer (.proposer 1)) (.item item) cs
noncomputable abbrev ds := [(item, 0)]

private theorem cert_node {c : Prop} [Decidable c] (U : Family.Local ep1 pub1)
    (x : List (Nat × PaymentEvidence pub1.n)) (y : List (Bid pub1.n × Nat)) :
    (if c then {U with certificates := x, reservations := y} else U).node = U.node := by
  cases ‹Decidable c› <;> rfl

private theorem cert_pending {c : Prop} [Decidable c] (U : Family.Local ep1 pub1)
    (x : List (Nat × PaymentEvidence pub1.n)) (y : List (Bid pub1.n × Nat)) :
    (if c then {U with certificates := x, reservations := y} else U).pending = U.pending := by
  cases ‹Decidable c› <;> rfl

private theorem current (L : Family.Local ep1 pub1) (cs : List (Object sp1.n)) (ht : L.time = 7) :
    ¬ Family.futureSlot L (child cs) :=
  Family.not_futureSlot_item L rfl (by rw [ht]; change 1 ≤ sp1.toParams.slotOf 7; decide)

private theorem waiting (cs : List (Object sp1.n)) : Family.missingDependency start (child cs) :=
  ⟨item, rfl, rfl, by rintro ⟨_, ⟨_, h⟩, _⟩; cases h⟩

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
    (hf : L.node.fg = st0) (ht : L.time = 7)
    (he : ReadyPayload G1 L.node.ac.holds L.node.ac.sampled id)
    (hn : child cs ∉ L.seen) :
    (Family.ingest L (child cs) ds).node.fg.blocks 1 = some fullChild ∧
    (Family.ingest L (child cs) ds).pending = L.pending := by
  classical
  have hp : L.node.fg.blocks (parentRoot ep1.genesisRoot item.parent) = some G1 := by rw [hf]; rfl
  have hd : ¬ Family.missingDependency L (child cs) := by
    rintro ⟨i, hi, h⟩; cases hi; rw [hp] at h; exact h.2 he
  have hv : (L.node.fg.blocks (item.beacon ep1.genesisRoot 0 G1.proposer).root).isNone = true ∧
      item.slot = 1 ∧ item.header.bid.slot = 1 ∧
      (∃ P, L.node.fg.blocks (parentRoot ep1.genesisRoot item.parent) = some P ∧
        (item.header.parentPayload = none ∨
          item.header.parentPayload = some P.acPayload.bid.digest)) ∧
      (∀ a ∈ item.atts, a.WellFormed ∧ ∃ x ∈ (child cs).parts,
        x.auth = .signed a.val .fg ∧ x.msg = .data (.fg a)) ∧
      (item.header.bid.builder = G1.proposer ∨
        Family.backed (child cs).parts (.bid item.header.bid)) :=
    ⟨by rw [hf]; rfl, rfl, rfl, ⟨G1,hp,Or.inr rfl⟩, by simp, Or.inl rfl⟩
  obtain ⟨s,hs,h1⟩ := onBlock_init (B := fullChild) (by decide) rfl rfl rfl []
  have hs' : L.node.fg.onBlock fullChild = some s := by rw [hf]; exact hs
  have hfut := current L cs ht
  generalize hW : Family.ingest L (child cs) ds = W
  unfold Family.ingest at hW
  erw [ite_eq_right_of_eq_false _ _ (eq_false (by rintro ⟨_, h | ⟨_, h⟩⟩ <;> cases h))] at hW
  erw [ite_eq_right_of_eq_false _ _ (eq_false hn)] at hW
  erw [ite_eq_right_of_eq_false _ _ (eq_false hfut)] at hW
  erw [ite_eq_right_of_eq_false _ _ (eq_false hd)] at hW
  dsimp only [Model.Obj.msg, Model.Obj.auth, child] at hW
  erw [show ds.lookup item = some 0 by simp [List.lookup]] at hW
  dsimp only at hW
  erw [ite_eq_left_of_eq_true _ _ (eq_true hv)] at hW
  have hsl : ¬ sp1.toParams.slotOf L.time < fullChild.slot := by rw [ht]; decide
  have hb : s.blocks 1 = some fullChild := by rw [h1.1, blocks1, Function.update_self]
  have accept (K : Family.Local ep1 pub1) (hf' : K.node.fg = L.node.fg) (ht' : K.time = L.time) :
      (Family.transition K (Node.onBlock K.key K.node K.time fullChild)).node.fg.blocks 1 =
        some fullChild := by
    unfold Family.transition Node.onBlock
    erw [ht', ite_eq_right_of_eq_false _ _ (eq_false hsl), hf', hs']; exact hb
  rw [← hW, cert_node, cert_pending]
  exact ⟨accept _ rfl rfl, rfl⟩

private noncomputable abbrev recv (queue := start.pending) (L := start) :=
  Family.release (Family.ingest {L with pending := queue} env ds)

private theorem recv_fields (queue := start.pending) (os : List (Object sp1.n) := []) :
    let L := Family.noteProposals start os ds
    (recv queue L).node.fg = st0 ∧
    ((recv queue L).node.ac.holds genesisEnv ∧ (recv queue L).node.ac.observations = []) ∧
    (recv queue L).seen = [env] ∧ (recv queue L).time = 7 ∧ (recv queue L).pending = queue := by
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
  erw [ite_eq_left_of_eq_true _ _ (eq_true (show authentic env (.envelope genesisEnv) from rfl))]
  refine ⟨rfl, ?_, rfl,rfl,rfl⟩
  let R := AC.receive sp1 (eraseState L.node.ac) 7 (.envelope genesisEnv)
  let Φ := eraseFrame (Node.frame start.node)
  change (AC.tryHead sp1 (AC.optimistic sp1 R Φ 7) Φ 7 _).1.holds genesisEnv ∧ _
  change _ ∧ (AC.tryHead sp1 (AC.optimistic sp1 R Φ 7) Φ 7 _).1.observations = []
  unfold AC.tryHead; dsimp only
  rw [ite_eq_left (Or.inr (Or.inr (by decide)))]
  unfold AC.optimistic Confirmation.optimisticSelect; dsimp only
  have late : ¬ (AC.joined sp1 R 7 ∧ 0 < sp1.slot 7 ∧ 7 < sp1.ts (sp1.slot 7) + 2 * sp1.Δ) :=
    fun h => (by decide : ¬ (7 < sp1.ts (sp1.slot 7) + 2 * sp1.Δ)) h.2.2
  rw [ite_eq_right late, ite_eq_right late]; dsimp only
  simp only [R, AC.receive, State.holds, show (eraseState L.node.ac).envelopes = [] from rfl,
    List.not_mem_nil, exists_false, ite_false, List.mem_singleton, Prod.mk.injEq, true_and,
    show (eraseState L.node.ac).observations = [] from rfl]
  exact ⟨⟨7,rfl⟩,trivial⟩

/-- The envelope without a sample leaves the FULL child queued, outside the store. -/
theorem bundled_envelope_deferred :
    let L := Family.process start (child [env]) ds
    L.node.fg = st0 ∧ L.pending = [(child [env],ds)] := by
  classical
  let U := Family.noteProposals start (child [env]).parts ds
  let W := recv start.pending U
  obtain ⟨hf,he,hs,ht,hp⟩ := recv_fields (os := (child [env]).parts)
  change W.seen = [env] at hs
  have hn : child [env] ∉ W.seen := by
    rw [hs]; intro h; cases List.mem_singleton.mp h
  have miss (L : Family.Local ep1 pub1) (hf' : L.node.fg = st0)
      (ho : L.node.ac.observations = []) : Family.missingDependency L (child [env]) := by
    refine ⟨item,rfl,?_⟩; rw [hf']; refine ⟨rfl,?_⟩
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
          L.node.fg = st0 ∧ L.pending = _)
  rw [hp]; dsimp only [List.length_nil, Family.retry]
  change (Family.retry V.pending.length V).node.fg = st0 ∧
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
    let U := {L with node := {L.node with ac := {L.node.ac with observations := [(⟨0,0,0⟩,7)]}}}
    let W := Family.retry U.pending.length U
    W.node.fg.blocks 1 = some fullChild ∧ W.pending = [] := by
  classical
  let e : Object pub1.n × List (Item pub1.n × Nat) := (child [], ds)
  let L := recv [e]
  let U := {L with node := {L.node with ac := {L.node.ac with observations := [(⟨0,0,0⟩,7)]}}}
  obtain ⟨hf,hE,hs,ht,hp⟩ := recv_fields [e]
  have he : ReadyPayload G1 U.node.ac.holds U.node.ac.sampled id :=
    ⟨genesisEnv,hE.1,⟨rfl,rfl,rfl,rfl⟩,7,List.mem_cons_self⟩
  have hd : ¬ Family.missingDependency U (child []) := by
    rintro ⟨i, hi, h⟩; cases hi; rw [show U.node.fg = st0 from hf] at h; exact h.2 he
  have hn : child [] ∉ U.seen := by
    rw [show U.seen = [env] from hs]; intro h; cases List.mem_singleton.mp h
  change (Family.retry U.pending.length U).node.fg.blocks 1 = _ ∧
    (Family.retry U.pending.length U).pending = []
  have hp' : U.pending = [e] := hp
  rw [hp']; simp only [List.length_cons, List.length_nil, Family.retry]; rw [hp']
  simp only [e, List.find?_cons, hd, not_false_eq_true, decide_true, List.erase_cons_head]
  erw [decide_eq_true hd]; dsimp only; rw [List.erase_cons_head]
  let K := ({U with pending := []} : Family.Local ep1 pub1)
  have h := consumed K [] hf ht he hn
  have hv := release_fields (Family.ingest K (child []) ds)
  change (Family.release (Family.ingest K (child []) ds)).node.fg.blocks 1 = _ ∧ _
  exact ⟨hv.1 ▸ h.1, hv.2.1.trans h.2⟩

end Consensus.EpbsGoldilocks.Singleton.Dependency
