module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.Acceptance
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.ReceiptTraversal

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Goldilocks.AsChainShape

variable {sp : AC.ACParams} {R : Registry sp.n}

/-- An ancestor in the coherent consumer universe of a held block is already
linked through the actual native store's parents. -/
theorem held_anc_of_universe {st : Store sp.toParams (AC.Payload sp.n) R}
    {acp₀ : AC.Payload sp.n} (hs : Store.Reachable AsChainShape.encodeAC acp₀ st)
    {U : Set (Blk sp)} (hU : Goldilocks.Coherent U) (hsub : st.tree ⊆ U)
    {A B : Blk sp} (hab : Goldilocks.Anc U A B) (hb : B ∈ st.tree) :
    Goldilocks.Anc st.tree A B := by
  induction hab with
  | refl => exact .refl
  | @tail X B hax hxb ih =>
    rcases Store.block_origin hs hb with ⟨hg, _⟩ | ⟨pr, hp, hpr, _⟩
    · rw [hg] at hxb
      cases hxb.2.2
    · have hroot : pr = X.root := Option.some.inj (hp.symm.trans hxb.2.2)
      obtain ⟨Y, hy⟩ := Option.isSome_iff_exists.mp hpr
      have hyr := Store.root_eq_key hs hy
      have hyt : Y ∈ st.tree := by change st.blocks Y.root = some Y; rwa [hyr]
      have he := hU.1 (hsub hyt) hxb.1 (hyr.trans hroot)
      subst Y
      exact (ih hyt).tail ⟨hyt, hb, hxb.2.2⟩

/-- Reader ancestry discharges the native admission guard once the carrier
traversal has supplied the actual parent. -/
theorem held_or_accepts_of_reader_anc
    {src dst : Store sp.toParams (AC.Payload sp.n) R} {acp₀ : AC.Payload sp.n}
    (hs : Store.Reachable AsChainShape.encodeAC acp₀ src)
    (hd : Store.Reachable AsChainShape.encodeAC acp₀ dst)
    {U : Set (Blk sp)} (hU : Goldilocks.Coherent U)
    (hsrc : src.tree ⊆ U) (hdst : dst.tree ⊆ U)
    {A H B : Blk sp} (ha : A ∈ src.tree)
    (hab : Goldilocks.Anc U A B) (hfb : Goldilocks.Anc U dst.F B)
    (hp : A.parent = some H.root) (hh : H ∈ dst.tree) :
    A ∈ dst.tree ∨ ∃ post, dst.onBlock AsChainShape.encodeAC A = some post := by
  rcases Goldilocks.Simulation.receipt_ancestry hU (Store.cache_invariants hd).1
      hab hfb ⟨hdst hh, hsrc ha, hp⟩ hh (held_anc_of_universe hd hU hdst) with h | h
  · exact Or.inl h
  · exact onBlock_of_held hs hd
      (fun X hx Y hy he => hU.1 (hsrc hx) (hdst hy) he) ha hp hh h

end Consensus.Goldilocks.Dynasty.Simulation

end
