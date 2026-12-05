module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Endpoint.SourcePaths

public section
namespace Consensus.Goldilocks.Dynasty

/-- Restricting a successful history beyond an opening preserves the opening
test, its frozen source pair, and its divergence from the opposite history. -/
theorem read_opening_counted (gp : FGParams)
    {c d read : List (FGBlock gp.n)} {r : ChainState gp.n gp.registry.App}
    {j root : Nat} {f : ChainState gp.n gp.registry.App} {p : Snapshot (Fin gp.n)}
    (hr : replay gp read = some r) (hread : read.IsPrefix c)
    (hj : 2 ≤ j) (hh : j ≤ r.h)
    (hf : entryState gp c (j - 1) = some f) (hp : Uses f.cfg p)
    (ho : Origin gp c j root) (hn : ∀ B ∈ d, B.root ≠ root) :
    ∃ pre B suf s votes,
      read = pre ++ B :: suf ∧ replay gp pre = some s ∧
      CountedAt gp read (j - 1) s.cfg votes (pre ++ [B]) ∧
      Uses s.cfg p ∧ Captured gp read p ∧ ¬ (pre ++ [B]).IsPrefix d := by
  obtain ⟨tail, hread⟩ := hread
  obtain ⟨e, he⟩ := entryState_exists gp hr j (by omega) hh
  obtain ⟨u, hu, hur⟩ := (origin_iff gp c j root).mp ho
  have hec : entryState gp c j = some e := by
    rw [← hread]; exact entryState_append gp he tail
  have heu : e = u := Option.some.inj (hec.symm.trans hu)
  obtain ⟨pre, B, suf, s, votes, heq, hs, hstep, hheight, hroot,
    hcount, g, hg, hprev, hcur⟩ := opening_counted gp hr hj he
  have hgc : entryState gp c (j - 1) = some g := by
    rw [← hread]; exact entryState_append gp hg tail
  have hgf : g = f := Option.some.inj (hgc.symm.trans hf)
  have use : Uses s.cfg p := by
    rcases hp with hp | hp
    · exact Or.inl (hp.trans (hgf ▸ hprev))
    · exact Or.inr (hp.trans (hgf ▸ hcur))
  have caps := countedAt_snapshots gp hcount
  have cap : Captured gp read p := by
    rcases use with rfl | rfl
    · exact caps.2.2.1
    · exact caps.2.2.2.1
  have broot : B.root = root := by
    have latest := (stateTransition_entry gp hstep)
    rcases latest with ⟨heh, _⟩ | ⟨_, heT⟩
    · have heheight := (entryState_mem gp he).2; omega
    · exact heT.symm.trans (heu ▸ hur)
  refine ⟨pre, B, suf, s, votes, heq, hs, hcount, use, cap, ?_⟩
  intro hprefix
  exact hn B (hprefix.subset (by simp)) broot

namespace Simulation
open Shape Goldilocks.AsChainShape
open Model (pubOf)

/-- The opening test on a held read prefix was consumed at a real earlier
reader event. Its exact candidate is the prefix through that opening block. -/
theorem read_opening_receipt {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
    (S : Setup) (P : ∀ n, Valset.FGPolicy n)
    (rho : Model.Run (compiled (AsChainShape.goldilocks S P)) E)
    (hn : 1 ≤ Fintype.card V) (v : V) (i : Nat)
    {c d read : List (FGBlock (Fintype.card V))}
    {r : ChainState (Fintype.card V) (policyRegistry (P (Fintype.card V))).App}
    {j root : Nat} {f : ChainState (Fintype.card V) (policyRegistry (P _)).App}
    {p : Snapshot (Fin (Fintype.card V))}
    (hr : replay { (S.params (pubOf E) hn).toParams.fg with
      registry := policyRegistry (P _) } read = some r)
    (hread : read.IsPrefix c) (hj : 2 ≤ j) (hh : j ≤ r.h)
    (hf : entryState { (S.params (pubOf E) hn).toParams.fg with
      registry := policyRegistry (P _) } c (j - 1) = some f) (hp : Uses f.cfg p)
    (ho : Origin { (S.params (pubOf E) hn).toParams.fg with
      registry := policyRegistry (P _) } c j root)
    (hn' : ∀ B ∈ d, B.root ≠ root)
    (hl : ParentLinked (S.params (pubOf E) hn).genesisRoot read)
    (hm : ∀ b ∈ read, ∃ B ∈ (stateAt S P rho hn v i).fg.toStore.tree,
      Store.blockView AsChainShape.encodeAC B = b) :
    ∃ pre B suf k receipt,
      read = pre ++ B :: suf ∧ k < i ∧
      receipt ∈ (stateAt S P rho hn v (k + 1)).consumed.drop
        (stateAt S P rho hn v k).consumed.length ∧
      receipt.candidate = pre ++ [B] ∧ receipt.test.passed = true ∧
      (p = receipt.test.previous ∨ p = receipt.test.current) ∧
      Captured { (S.params (pubOf E) hn).toParams.fg with
        registry := policyRegistry (P _) } read p ∧
      ¬ (pre ++ [B]).IsPrefix d := by
  obtain ⟨pre, B, suf, s, votes, heq, _, hc, use, cap, missing⟩ :=
    read_opening_counted _ hr hread hj hh hf hp ho hn'
  obtain ⟨k, hk, receipt, hreceipt, hcan, _, hprev, hcur, _, hpass⟩ :=
    countedAt_consumed S P rho hn v i hc hl hm
  refine ⟨pre, B, suf, k, receipt, heq, hk, hreceipt, hcan, hpass, ?_, cap, missing⟩
  rcases use with use | use
  · exact Or.inl (use.trans hprev.symm)
  · exact Or.inr (use.trans hcur.symm)

end Simulation
end Consensus.Goldilocks.Dynasty
end
