module
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Run.Projection
import ConsensusLean.ProtocolBlocks.Lemmas.Frame.Ancestry

public section

/-! # Seeded witnesses from held-store geometry

The domain need not be ancestor closed. Row sources and their crossing transport
are supplied at heights above the reset seed, independently of quorum arithmetic.
-/

namespace Consensus.Goldilocks.Compose.Growing

/-- A low justification uses an actual held seed; a high justification uses a
covered row. Both yield either finalized ancestry or a viable domain extension. -/
theorem seeded_witness_of_geometry {P : Params} {A : NodeAC P}
    {U : Set A.Blk} (hU : Coherent U) (st : Store P A.Payload)
    (hsU : st.tree ⊆ U)
    (hheight : ∀ E W, st.Anc E W → (st.σ E.root).h ≤ (st.σ W.root).h)
    (hheld : ∀ E W, Anc U E W → W ∈ st.tree → st.Anc E W)
    (hJ : st.J ∈ st.tree) (hFJ : st.Anc st.F st.J) (hjm : st.hj < st.hmax)
    (hmax : ∃ X ∈ st.tree, (st.σ X.root).h = st.hmax)
    {Q : A.Blk → Nat → Prop} {h₀ : Nat} {B : A.Blk}
    (hjust : h₀ + 1 ≤ st.hj → (st.σ st.J.root).h = st.hj ∧
      ∃ C l, Q C l ∧ Anc U st.J C)
    (hcross : ∀ X, B ∈ st.tree → X ∈ st.tree → ∀ j,
      h₀ + 1 ≤ j → 1 ≤ j → (st.σ B.root).h < j → j < (st.σ X.root).h →
      ∃ E ∈ st.tree, st.Anc E X ∧ (st.σ E.root).h = j ∧ st.Anc B E ∧
        ∃ C l, Q C l ∧ Anc U E C)
    {domain : Set A.Blk} (hdom : domain ⊆ st.tree)
    (hGB : ∀ C l, Q C l → Compatible U C B)
    (hseed : st.hj ≤ h₀ → ∃ S ∈ domain, h₀ + 1 ≤ (st.σ S.root).h ∧
      Anc U st.F S ∧ Compatible U S B)
    (hlift : ∀ E C l X, Q C l → Anc U E C → Anc U st.F E →
      X ∈ st.tree → st.Anc E X → ∃ W ∈ domain, Anc U E W)
    (htarget : Anc U st.F B → ∃ W ∈ domain, Anc U B W) :
    Anc U B st.F ∨ (Anc U st.F B ∧
      ∃ W ∈ domain, Anc U B W ∧ st.IsViable W) := by
  have compatible : ∀ {E C}, Anc U E C → Compatible U C B → Compatible U E B := by
    intro E C hEC hCB
    rcases hCB with hCB | hBC
    · exact Or.inl (hEC.trans hCB)
    · exact Anc.total hU hEC hBC
  have hFJ' := hFJ.mono hsU
  obtain ⟨X, hX, hXh⟩ := hmax
  have height : ∀ {E W}, Anc U E W → W ∈ st.tree →
      (st.σ E.root).h ≤ (st.σ W.root).h :=
    fun h hW => hheight _ _ (hheld _ _ h hW)
  have above : ∀ {E}, st.hmax - 1 ≤ (st.σ E.root).h →
      (st.hj + 1 < st.hmax ∨ Anc U st.J E) →
      ∀ {W}, W ∈ domain → Anc U E W → st.IsViable W := by
    intro E hh hJor W hW hEW
    have hhW := hh.trans (height hEW (hdom hW))
    by_cases hm : st.hmax ≤ (st.σ W.root).h
    · exact Or.inl hm
    · exact Or.inr ⟨by omega,
        hJor.imp_right fun h => hheld _ _ (h.trans hEW) (hdom hW)⟩
  have cross : Anc U st.F B → h₀ + 1 ≤ st.hmax - 1 →
      (st.hj + 1 < st.hmax ∨ Anc U st.J B) →
      ∃ W ∈ domain, Anc U B W ∧ st.IsViable W := by
    intro hFB hhigh hJor
    obtain ⟨W, hW, hBW⟩ := htarget hFB
    by_cases hh : st.hmax - 1 ≤ (st.σ B.root).h
    · exact ⟨W, hW, hBW, above hh hJor hW hBW⟩
    have hB : B ∈ st.tree := by
      by_cases he : B = W
      · exact he ▸ hdom hW
      · exact (Anc.mem (hheld _ _ hBW (hdom hW)) he).1
    obtain ⟨E, _, hEX, hEh, hBE, C, l, hC, hEC⟩ :=
      hcross X hB hX (st.hmax - 1) hhigh (by omega) (by omega) (by omega)
    have hBE' := hBE.mono hsU
    obtain ⟨V, hV, hEV⟩ := hlift E C l X hC hEC (hFB.trans hBE') hX hEX
    exact ⟨V, hV, hBE'.trans hEV,
      above hEh.ge (hJor.imp_right (·.trans hBE')) hV hEV⟩
  by_cases hlow : st.hj ≤ h₀
  · obtain ⟨S, hS, hSh, hFS, hSB⟩ := hseed hlow
    rcases compatible hFS hSB with hFB | hBF
    · right
      refine ⟨hFB, ?_⟩
      by_cases hh : st.hmax - 1 ≤ h₀
      · have hSv : st.IsViable S := Or.inl (by omega)
        rcases hSB with hSB | hBS
        · obtain ⟨W, hW, hBW⟩ := htarget hFB
          exact ⟨W, hW, hBW, Or.inl (by
            have := height (hSB.trans hBW) (hdom hW)
            omega)⟩
        · exact ⟨S, hS, hBS, hSv⟩
      · exact cross hFB (by omega) (Or.inl (by omega))
    · exact Or.inl hBF
  · obtain ⟨hJh, C, l, hC, hJC⟩ := hjust (by omega)
    have hJB := compatible hJC (hGB C l hC)
    rcases compatible hFJ' hJB with hFB | hBF
    · right
      refine ⟨hFB, ?_⟩
      by_cases hgap : st.hj + 1 < st.hmax
      · exact cross hFB (by omega) (Or.inl hgap)
      rcases hJB with hJB | hBJ
      · exact cross hFB (by omega) (Or.inr hJB)
      obtain ⟨W, hW, hJW⟩ := hlift _ C l _ hC hJC hFJ' hJ .refl
      exact ⟨W, hW, hBJ.trans hJW, above (by omega) (Or.inr .refl) hW hJW⟩
    · exact Or.inl hBF

end Consensus.Goldilocks.Compose.Growing

end
