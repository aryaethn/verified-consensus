module
public import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant

/-! Mirrors reusable declarations from the Goldilocks `Lemmas` tree:
* `Healing/Retention/Prefix.lean`
-/

public section

namespace Consensus.ProtocolBlocks

open Consensus.Goldilocks

/-- **The entry of every height of a chain**: for a held `C` and `1 ≤ h ≤ σ[C].h`, an ancestor of
`C` has state height `h` and is its own entry. -/
theorem entry_at_height {P : Goldilocks.Params} {ACP : Type} {acp₀ : ACP} {st : Store P ACP}
    (hr : st.Reachable acp₀) {C : NodeBlock P ACP} (hC : C ∈ st.tree) {h : Nat} (h1 : 1 ≤ h)
    (hle : h ≤ (st.σ C.root).h) :
    ∃ Z ∈ st.tree, st.Anc Z C ∧ (st.σ Z.root).h = h ∧ (st.σ Z.root).Th = Z.root :=
  Goldilocks.Store.entry_at_height P ACP hr hC h1 hle

/-- **A chain that left an entry carries an honest attestation naming it** (the contrapositive of
`Store.entry_kept`, G0.2 (f)): fewer than `q` faulty validators cannot leave a height. -/
theorem honest_att_of_left {P : Goldilocks.Params} {ACP : Type} {acp₀ : ACP} {st : Store P ACP}
    (hr : st.Reachable acp₀) {H : Set (Fin P.n)} (hq : Hᶜ.ncard < P.fg.q)
    {E C : NodeBlock P ACP} (hET : (st.σ E.root).Th = E.root) (hEC : st.Anc E C)
    (hlt : (st.σ E.root).h < (st.σ C.root).h) :
    ∃ W ∈ st.tree, ∃ att ∈ W.fgPayload, att.T = E.root ∧ att.val ∈ H := by
  by_contra hn
  push Not at hn
  have := (Goldilocks.Store.entry_kept P ACP hr hq hn hEC hET).1
  omega


end Consensus.ProtocolBlocks

end
