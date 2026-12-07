module
public import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.CacheQuorum
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.FG.Execution

public section

/-! # Named cache quorums of native dynasty replay -/

namespace Consensus.ProtocolBlocks

open Consensus.Goldilocks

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
  rw [namedQuorum_iff] at hN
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

end Consensus.ProtocolBlocks

end
