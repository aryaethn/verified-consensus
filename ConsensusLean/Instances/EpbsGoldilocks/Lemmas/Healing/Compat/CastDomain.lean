module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.AC
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.Store.Handlers
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockFrame
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Order
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Cache
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.LineViable
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Quorum

/-! # A frozen viable witness at a cast

The FG caches determine which left entry needs an earlier source. With a gap below the maximum,
the entry just below the maximum suffices; without a gap, use the justified entry. The source
is needed only if that entry is not already on the candidate's line. The selected witness stays
on the candidate's line and in the frozen domain; the caller can additionally require a strict
descendant to bind the candidate's status. -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks

variable {sp : Goldilocks.AC.ACParams}

/-- **Frozen cast-domain witness.** A high, frozen candidate has a frozen viable descendant
if every high left entry lies below the candidate or below a frozen descendant of it. The
descendant is either the candidate itself or one supplied by the left-entry premise. -/
theorem castWalkDomain {st : Store sp.toParams (Header sp.n)} {acp₀ : Header sp.n}
    (hr : st.Reachable acp₀) {S : Set (Beacon sp.n)} {P : Beacon sp.n}
    (hP : P ∈ st.tree) (hFP : st.Anc st.F P) (hPS : eraseBlock P ∈ S)
    {H : Nat} (hPh : H + 1 ≤ (st.σ P.root).h) {good : Beacon sp.n → Prop}
    (hGood : good P)
    (hLeft : ∀ E ∈ st.tree, ∀ C ∈ st.tree, (st.σ E.root).Th = E.root →
      H + 1 ≤ (st.σ E.root).h → st.Anc E C → (st.σ E.root).h < (st.σ C.root).h →
      st.Anc E P ∨ ∃ W ∈ st.tree, eraseBlock W ∈ S ∧ good W ∧ st.Anc P W ∧ st.Anc E W) :
    ∃ W ∈ st.tree, eraseBlock W ∈ S ∧ good W ∧ st.Anc P W ∧
      eraseBlock W ∈ (eraseFrame st.toFrame).viableHeads := by
  have hjm := ProtocolBlocks.hj_lt_hmax_of_reachable hr
  have hinj := (Store.accepted_tree _ _ _ _ hr).2.1.1
  have pack (W) (hW : W ∈ st.tree) (hWS : eraseBlock W ∈ S) (hgW : good W)
      (hPW : st.Anc P W) (hvW : st.IsViable W) :
      ∃ W ∈ st.tree, eraseBlock W ∈ S ∧ good W ∧ st.Anc P W ∧
        eraseBlock W ∈ (eraseFrame st.toFrame).viableHeads :=
    ⟨W, hW, hWS, hgW, hPW, W, ⟨hW, hFP.trans hPW, hvW⟩, rfl⟩
  by_cases hm : st.hmax ≤ (st.σ P.root).h
  · exact pack P hP hPS hGood .refl (Or.inl hm)
  obtain ⟨-, hJ, -, ⟨K, hK, hKJ, hKhj⟩, -, ⟨X, hX, hXh⟩, -⟩ :=
    Store.cache_invariants _ _ _ _ hr
  by_cases hgap : st.hj + 1 < st.hmax
  · have viable (W : Beacon sp.n) (hW : st.hmax - 1 ≤ (st.σ W.root).h) :
        st.IsViable W := by
      by_cases hw : st.hmax ≤ (st.σ W.root).h
      · exact Or.inl hw
      · exact Or.inr ⟨by omega, Or.inl hgap⟩
    by_cases hnear : st.hmax - 1 ≤ (st.σ P.root).h
    · exact pack P hP hPS hGood .refl (viable P hnear)
    obtain ⟨E, hE, hEX, hEh, hET⟩ :=
      Store.entry_at_height _ _ hr hX (h := st.hmax - 1) (by omega) (by omega)
    rcases hLeft E hE X hX hET (by omega) hEX (by omega) with hep | ⟨W, hw, hws, hg, hpw, hew⟩
    · have := Healing.h_le_of_store_anc hr hep
      omega
    · have := Healing.h_le_of_store_anc hr hew
      exact pack W hw hws hg hpw (viable W (by omega))
  · have hjH : H + 1 ≤ st.hj := by omega
    obtain ⟨J, hJ', hJr, hJK, hjcase⟩ := Store.J_entry_hj _ _ hr hK
    obtain rfl : J = st.J := hinj hJ' hJ (hJr.trans hKJ)
    rcases hjcase with ⟨-, hz⟩ | ⟨hJh, hJT⟩
    · omega
    have viable (W : Beacon sp.n) (hJW : st.Anc st.J W) : st.IsViable W := by
      have := Healing.h_le_of_store_anc hr hJW
      by_cases hw : st.hmax ≤ (st.σ W.root).h
      · exact Or.inl hw
      · exact Or.inr ⟨by omega, Or.inr hJW⟩
    have hKh := ProtocolBlocks.hj_lt_h hr hK
    rcases hLeft st.J hJ K hK hJT (by omega) hJK (by omega) with hjp | ⟨W, hw, hws, hg, hpw, hjw⟩
    · exact pack P hP hPS hGood .refl (viable P hjp)
    · exact pack W hw hws hg hpw (viable W hjw)

/-- A high self-entry of a chain that advanced past its height has a row on its exact root,
signed by a validator outside the faulty set. -/
theorem cast_left_entry_row {st : Store sp.toParams (Header sp.n)} {acp₀ : Header sp.n}
    (hr : st.Reachable acp₀) {Hs : Set (Fin sp.n)} (hq : Hsᶜ.ncard < sp.toParams.fg.q)
    {E C : Beacon sp.n} (hC : C ∈ st.tree) (hET : (st.σ E.root).Th = E.root)
    (hEh : 1 ≤ (st.σ E.root).h) (hEC : st.Anc E C)
    (hlt : (st.σ E.root).h < (st.σ C.root).h) :
    ∃ Y ∈ st.tree, ∃ a ∈ Y.fgPayload, a.val ∈ Hs ∧ a.h = (st.σ E.root).h ∧ a.T = E.root := by
  obtain ⟨Z, -, hZC, hZh, Y, hY, a, ha, haH, hah, haT⟩ :=
    ProtocolBlocks.entry_att_of_lt hr hq hC _ hEh hlt
  have hZT : (st.σ Z.root).Th = E.root := by
    rcases Anc.total (Store.accepted_tree _ _ _ _ hr).2.1 hZC hEC with h | h
    · exact (Healing.Th_eq_of_anc hr h hZh.symm).symm.trans hET
    · exact (Healing.Th_eq_of_anc hr h hZh).trans hET
  exact ⟨Y, hY, a, ha, haH, hah, haT.trans hZT⟩

/-- A frozen viable witness puts each frozen block below the candidate and above the finalized
tip in the erased viable tree. Unfrozen intermediate blocks need not be added to the domain. -/
theorem cast_frozen_line {st : Store sp.toParams (Header sp.n)} {acp₀ : Header sp.n}
    (hr : st.Reachable acp₀) {S : Set (Beacon sp.n)} {P W : Beacon sp.n}
    (hP : P ∈ st.tree) (hFP : st.Anc st.F P) (hPW : st.Anc P W) (hWS : eraseBlock W ∈ S)
    (hWv : eraseBlock W ∈ (eraseFrame st.toFrame).viableHeads)
    (hS : ∀ B ∈ st.tree, st.Anc st.F B → st.Anc B P → eraseBlock B ∈ S) :
    let Φ := eraseFrame st.toFrame
    ∀ B ∈ Φ.tree, Φ.Anc Φ.F B → Φ.Anc B (eraseBlock P) → B ∈ Φ.viableTree S := by
  intro Φ B _ hFB hBP
  have hinj := (Store.accepted_tree _ _ _ _ hr).2.1.1.mono
    (show st.toFrame.tree ⊆ st.tree from fun _ h => h.1)
  have hF : st.F ∈ st.toFrame.tree := ⟨(Store.cache_invariants _ _ _ _ hr).1, .refl⟩
  obtain ⟨B₀, hB₀, rfl, -⟩ := anc_of_anc_erase hinj hF hFB
  obtain ⟨P₀, hP₀, hPe, hBP₀⟩ := anc_of_anc_erase hinj hB₀ hBP
  have hEq : P₀ = P := hinj hP₀ ⟨hP, hFP⟩ (root_of_erase hPe)
  subst P₀
  have onLine (X : Beacon sp.n) (hPX : st.Anc P X) : st.toFrame.Anc B₀ X := by
    induction hPX with
    | refl => exact hBP₀
    | tail _ he ih =>
      exact ih.tail ⟨⟨he.1, hFP.trans ‹st.Anc P _›⟩,
        ⟨he.2.1, (hFP.trans ‹st.Anc P _›).tail he⟩, he.2.2⟩
  exact ⟨hS B₀ hB₀.1 hB₀.2 (hBP₀.mono (fun _ h => h.1)), hFB,
    eraseBlock W, hWS, hWv, anc_erase (onLine W hPW)⟩

end Consensus.EpbsGoldilocks

end
