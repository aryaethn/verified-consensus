module
public import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Run
public import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Entries
public import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.StepBits
public import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Client
public import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.StoreExecution

/-! Mirrors reusable declarations from the Goldilocks `Lemmas` tree:
* `Compose/Sleepy/Provenance.lean`
-/

public section

namespace Consensus.ProtocolBlocks

open Consensus.Goldilocks

variable {ι : Type} {gp : FG.FGParams} {K : QuorumFamily ι gp.n}

/-- A naming quorum at an actual pre-step configuration on this replayed chain. -/
def NamedQuorum (E : FGExecution gp K) (c : List E.Block) (T : Nat) : Prop :=
  ∃ pre B suf s t Q, c = pre ++ B :: suf ∧ E.replay pre = some s ∧ E.step s B = some t ∧
    (K.model (E.index s)).Q Q ∧
    (E.view s).Th = T ∧ (E.view t).hj = (E.view s).h ∧
    Q = ((E.block B).atts.foldl FG.ChainState.processAtt
      { E.view s with s := (E.block B).slot }).target ∧
    ∀ v ∈ Q, ∃ a ∈ gp.chainAtts (c.map E.block), a.val = v ∧ a.T = T

theorem namedQuorum_iff (E : FGExecution gp K) (c : List E.Block) (T : Nat) :
    NamedQuorum E c T ↔
      ∃ pre B suf s t Q, c = pre ++ B :: suf ∧ E.replay pre = some s ∧ E.step s B = some t ∧
        (K.model (E.index s)).Q Q ∧
        (E.view s).Th = T ∧ (E.view t).hj = (E.view s).h ∧
        Q = ((E.block B).atts.foldl FG.ChainState.processAtt
          { E.view s with s := (E.block B).slot }).target ∧
        ∀ v ∈ Q, ∃ a ∈ gp.chainAtts (c.map E.block), a.val = v ∧ a.T = T := by rfl

/-- The justified and finalized roots of a chain state and its pending pairs are genesis or named
by a quorum of attestations on the chain; its progress bits by attestations on its entry. -/
private structure Named (E : FGExecution gp K) (c : List E.Block)
    (σ : FG.ChainState gp.n) : Prop where
  prog : ∀ v ∈ σ.prog, ∃ a ∈ gp.chainAtts (c.map E.block), a.val = v ∧ a.T = σ.Th
  pending : ∀ p ∈ σ.pending, NamedQuorum E c p.2
  J : σ.J = gp.genesis ∨ NamedQuorum E c σ.J
  F : σ.F = gp.genesis ∨ NamedQuorum E c σ.F

private theorem named_step (E : FGExecution gp K) {c : List E.Block}
    {s s' : E.State} {b : E.Block} (hc : E.replay c = some s)
    (hN : Named E c (E.view s)) (h : E.step s b = some s') :
    Named E (c ++ [b]) (E.view s') := by
  classical
  let σ := E.view s
  let B := E.block b
  have hatts : gp.chainAtts ((c ++ [b]).map E.block) =
      gp.chainAtts (c.map E.block) ++ B.atts := by
    simp [FG.FGParams.chainAtts, B]
  have liftA : ∀ {a}, a ∈ gp.chainAtts (c.map E.block) →
      a ∈ gp.chainAtts ((c ++ [b]).map E.block) := fun h => by
    rw [hatts]; exact List.mem_append_left _ h
  have liftQ : ∀ {T}, NamedQuorum E c T → NamedQuorum E (c ++ [b]) T := by
    rintro T ⟨pre, B, suf, s, t, Q, he, hs, ht, hQ, hT, hj, heQ, hv⟩
    exact ⟨pre, B, suf ++ [b], s, t, Q, by simp [he], hs, ht, hQ, hT, hj, heQ,
      fun v hv' => let ⟨a, ha, h1⟩ := hv v hv'; ⟨a, liftA ha, h1⟩⟩
  have hts := (E.invariant hc).target_subset
  rw [(E.step_sound s b s' h).2.2]
  have hsub := FG.ChainState.foldl_processAtt_target_subset { σ with s := B.slot } B.atts hts
  have hP := fun v => @Store.mem_foldl_prog _ { σ with s := B.slot } B.atts v
  obtain ⟨f, p, t, he⟩ := FG.ChainState.foldl_processAtt_eq { σ with s := B.slot } B.atts
  rw [he] at hsub hP ⊢
  dsimp only at hsub hP ⊢
  have hprog : ∀ v ∈ p, ∃ a ∈ gp.chainAtts ((c ++ [b]).map E.block),
      a.val = v ∧ a.T = σ.Th := by
    intro v hv
    rcases hP v hv with hv | ⟨a, ha, h1, h2⟩
    · obtain ⟨a, ha, h'⟩ := hN.prog v hv
      exact ⟨a, liftA ha, h'⟩
    · exact ⟨a, by rw [hatts]; exact List.mem_append_right _ ha, h1, h2⟩
  obtain ⟨F, hF, σ₁, rfl, hFc, hcase⟩ := FG.QuorumStep.heightEvents_cases
    (K.model (E.index s)).Q gp.δt
    { σ with s := B.slot, L := B.root, fin := f, prog := p, target := t }
  have hpend : ∀ r ∈ σ.pending.filter (fun p => hF < p.1), NamedQuorum E (c ++ [b]) r.2 :=
    fun r hr => liftQ (hN.pending r (List.mem_of_mem_filter hr))
  have hF₁ : F = gp.genesis ∨ NamedQuorum E (c ++ [b]) F := by
    rcases hFc with ⟨rfl, -⟩ | ⟨hm, -⟩
    · exact hN.F.imp_right liftQ
    · exact Or.inr (liftQ (hN.pending _ hm))
  rcases hcase with ⟨hj, he'⟩ | ⟨-, -, he'⟩ | ⟨-, -, he'⟩ <;> rw [he']
  · have hQ : NamedQuorum E (c ++ [b]) σ.Th :=
      ⟨c, b, [], s, s', t, by simp, hc, h, (FG.QuorumStep.justifies_iff _ _).mp hj |>.1,
        rfl, by rw [(E.step_sound s b s' h).2.2, he, he']; rfl,
        by rw [he],
        fun v hv => hprog v (hsub hv)⟩
    refine ⟨by simp [FG.ChainState.advance], fun r hr => ?_, Or.inr hQ, hF₁⟩
    simp only [FG.ChainState.advance] at hr
    rcases List.mem_append.1 (List.mem_of_mem_drop hr) with hr | hr
    · exact hpend r hr
    · rw [List.mem_singleton] at hr
      subst hr
      exact hQ
  · exact ⟨by simp [FG.ChainState.advance], hpend, hN.J.imp_right liftQ, hF₁⟩
  · exact ⟨hprog, hpend, hN.J.imp_right liftQ, hF₁⟩

private theorem named (E : FGExecution gp K) {c : List E.Block} {s : E.State}
    (h : E.replay c = some s) : Named E c (E.view s) := by
  refine E.replay_induction (P := fun c s => Named E c (E.view s)) ?_ ?_ h
  · rw [E.initial_view]
    exact ⟨by simp [FG.ChainState.init], by simp [FG.ChainState.init], Or.inl rfl, Or.inl rfl⟩
  · exact fun _ _ _ _ hc hN hB => named_step E hc hN hB

/-- The two caches of any successfully replayed chain have actual naming certificates. -/
theorem replay_cache_quorum (E : FGExecution gp K) {c : List E.Block} {s : E.State}
    (h : E.replay c = some s) :
    ((E.view s).J = gp.genesis ∨ NamedQuorum E c (E.view s).J) ∧
    ((E.view s).F = gp.genesis ∨ NamedQuorum E c (E.view s).F) :=
  ⟨(named E h).J, (named E h).F⟩

/-- A native cache certificate keeps the exact counting candidate and the same signer
set as its successful justification, even when the cache is later finalized. -/
theorem dynasty_replay_cache_quorum (gp : Dynasty.FGParams)
    {c : List (Dynasty.FGBlock gp.n)} {out : Dynasty.ChainState gp.n gp.registry.App}
    (h : Dynasty.replay gp c = some out) {T : Nat} (hT : out.J = T ∨ out.F = T) :
    T = gp.genesis ∨ ∃ pre B suf s t Q, c = pre ++ B :: suf ∧
      Dynasty.replay gp pre = some s ∧ Dynasty.stateTransition gp s B = some t ∧
      Dynasty.CountedAt gp c s.h s.cfg Q (pre ++ [B]) ∧
      (let post := Dynasty.finalizedCountingState s.cfg (Dynasty.countingState s B)
       Dynasty.JustificationGuard s.cfg post ∧ post.Th = T ∧ Q = post.target) ∧
      ∀ v ∈ Q, ∃ a ∈ gp.toFGParams.chainAtts (c.map Dynasty.FGBlock.toFGBlock),
        a.val = v ∧ a.T = T := by
  classical
  have hr : (FGExecution.dynasty gp).replay c = some out :=
    (FGExecution.dynasty_replay gp c).trans h
  have hn := replay_cache_quorum (FGExecution.dynasty gp) hr
  have hN : T = gp.genesis ∨ NamedQuorum (FGExecution.dynasty gp) c T := by
    rcases hT with rfl | rfl
    · exact hn.1
    · exact hn.2
  rcases hN with hg | ⟨pre, B, suf, s, t, Q, he, hs, ht, hQ, hTh, hj, heQ, hv⟩
  · exact Or.inl hg
  have hlt := ((FGExecution.dynasty gp).invariant hs).hj_lt_h
  change s.hj < s.h at hlt
  rw [FGExecution.dynasty_replay] at hs
  change Dynasty.stateTransition gp s B = some t at ht
  change s.Th = T at hTh
  change t.hj = s.h at hj
  rw [QuorumFamily.installed_quorum] at hQ
  change Dynasty.dualQuorum s.cfg Q at hQ
  let post := Dynasty.finalizedCountingState s.cfg (Dynasty.countingState s B)
  have fields : post.h = s.h ∧ post.Th = s.Th ∧ post.hj = s.hj ∧
      post.target = (Dynasty.countingState s B).target := by
    obtain ⟨f, p, q, hf⟩ := FG.ChainState.foldl_processAtt_eq
      { s.toChainState with s := B.slot } B.atts
    dsimp [post, Dynasty.countingState]
    rw [hf]
    unfold Dynasty.finalizedCountingState
    cases Dynasty.bestFinal s.cfg _ <;> exact ⟨rfl, rfl, rfl, rfl⟩
  have hguard : Dynasty.JustificationGuard s.cfg post := by
    obtain ⟨_, ht'⟩ := (Dynasty.stateTransition_eq_some gp).mp ht
    by_contra hn
    have htj := congrArg (fun u : Dynasty.ChainState gp.n gp.registry.App => u.hj) ht'
    dsimp only at htj
    unfold Dynasty.heightEvents at htj
    change (if Dynasty.JustificationGuard s.cfg post then _ else _ : FG.ChainState gp.n).hj =
      t.hj at htj
    rw [ite_eq_right hn] at htj
    split_ifs at htj <;> change post.hj = t.hj at htj <;>
      rw [fields.2.2.1, hj] at htj <;> omega
  have hheight : s.h < t.h := by
    obtain ⟨_, ht'⟩ := (Dynasty.stateTransition_eq_some gp).mp ht
    have hth := congrArg (fun u : Dynasty.ChainState gp.n gp.registry.App => u.h) ht'
    dsimp only at hth
    unfold Dynasty.heightEvents at hth
    change (if Dynasty.JustificationGuard s.cfg post then _ else _ : FG.ChainState gp.n).h =
      t.h at hth
    rw [ite_eq_left hguard] at hth
    change post.h + 1 = t.h at hth
    omega
  have heQ' : Q = post.target := heQ.trans fields.2.2.2.symm
  refine Or.inr ⟨pre, B, suf, s, t, Q, he, hs, ht, ?_,
    ⟨hguard, fields.2.1.trans hTh, heQ'⟩, hv⟩
  exact ⟨pre, B, suf, s, t, he, rfl, hs, ht, rfl, hQ,
    Or.inr ⟨rfl, hheight, Or.inl ⟨hguard, heQ'⟩⟩⟩

/-- A projected store cache retains the actual pre-step quorum index and held-chain
provenance, rather than choosing an index from the node's latest configuration. -/
theorem cache_quorum_of_execution {P : Goldilocks.Params} {ACP : Type} {ι : Type}
    {K : QuorumFamily ι P.n} {E : FGExecution P.fg K} {acp₀ : ACP} {st : Store P ACP}
    (hs : FGStoreExecution E acp₀ st) {B : NodeBlock P ACP} (hB : B ∈ st.tree) {T : Nat}
    (hT : (st.σ B.root).J = T ∨ (st.σ B.root).F = T) :
    T = P.genesisRoot ∨
      ∃ pre b suf s t Q, (hs.chains B.root).map hs.embed = pre ++ b :: suf ∧
        E.replay pre = some s ∧ E.step s b = some t ∧ (K.model (E.index s)).Q Q ∧
        ∀ v ∈ Q, ∃ Z ∈ st.tree, ∃ a ∈ Z.fgPayload, a.val = v ∧ a.T = T := by
  have hn := replay_cache_quorum E (hs.replay B hB)
  rw [hs.view_stateAt] at hn
  have lift : NamedQuorum E ((hs.chains B.root).map hs.embed) T →
      ∃ pre b suf s t Q, (hs.chains B.root).map hs.embed = pre ++ b :: suf ∧
        E.replay pre = some s ∧ E.step s b = some t ∧ (K.model (E.index s)).Q Q ∧
        ∀ v ∈ Q, ∃ Z ∈ st.tree, ∃ a ∈ Z.fgPayload, a.val = v ∧ a.T = T := by
    rintro ⟨pre, b, suf, s, t, Q, he, hr, ht, hQ, -, -, -, hv⟩
    refine ⟨pre, b, suf, s, t, Q, he, hr, ht, hQ, fun v hv' => ?_⟩
    obtain ⟨a, ha, hav, haT⟩ := hv v hv'
    change a ∈ (((hs.chains B.root).map hs.embed).map E.block).flatMap FG.FGBlock.atts at ha
    obtain ⟨fb, hfb, ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨eb, heb, he⟩ := List.mem_map.mp hfb
    rw [← he] at ha
    obtain ⟨Z, hZ, heZ⟩ := List.mem_map.mp heb
    rw [← heZ] at ha
    rw [hs.block_view] at ha
    exact ⟨Z, hs.held B hB Z hZ, a, ha, hav, haT⟩
  rcases hT with rfl | rfl
  · exact hn.1.imp_right lift
  · exact hn.2.imp_right lift

/-- In an honest store, `Σ.J` and `Σ.F` are genesis or named by a quorum of attestations that
blocks of the tree carry. -/
theorem cache_quorum {P : Goldilocks.Params} {ACP : Type} {acp₀ : ACP} {st : Store P ACP}
    (hr : st.Reachable acp₀) :
    ∀ X ∈ ({st.J, st.F} : Set (NodeBlock P ACP)), X.root = P.genesisRoot ∨
      ∃ Q : Finset (Fin P.n), P.fg.q ≤ Q.card ∧ ∀ v ∈ Q,
        ∃ Z ∈ st.tree, ∃ a ∈ Z.fgPayload, a.val = v ∧ a.T = X.root := by
  obtain ⟨-, -, -, ⟨BJ, hBJ, hJ, -⟩, -, -, BF, hBF, hF⟩ := Store.cache_invariants _ _ _ _ hr
  have key : ∀ B ∈ st.tree, ∀ T, ((st.σ B.root).J = T ∨ (st.σ B.root).F = T) →
      T = P.genesisRoot ∨ ∃ Q : Finset (Fin P.n), P.fg.q ≤ Q.card ∧ ∀ v ∈ Q,
        ∃ Z ∈ st.tree, ∃ a ∈ Z.fgPayload, a.val = v ∧ a.T = T := by
    intro B hB T hT
    rcases cache_quorum_of_execution (FGStoreExecution.stock hr) hB hT with hg | hq
    · exact Or.inl hg
    · obtain ⟨pre, b, suf, s, t, Q, _, _, _, hQ, hv⟩ := hq
      rw [QuorumFamily.stock_model] at hQ
      exact Or.inr ⟨Q, (QuorumModel.stock_quorum P.fg Q).mp hQ, hv⟩
  rintro X (rfl | rfl)
  · exact key BJ hBJ _ (Or.inl hJ)
  · exact key BF hBF _ (Or.inr hF)


end Consensus.ProtocolBlocks

end
