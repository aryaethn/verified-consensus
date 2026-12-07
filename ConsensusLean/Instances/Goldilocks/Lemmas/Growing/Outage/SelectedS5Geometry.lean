module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.SelectedInvariant
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.SelectedSources
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.S5Geometry
import ConsensusLean.ProtocolBlocks.Lemmas.Frame.Viability
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Views

public section

/-! # Selected-certificate geometry above and below the justification cache

The retained crossing certificate supplies one honest source. All store reads
are bounded by the observation horizon; no stock count margin is used.
-/

namespace Consensus.Goldilocks.Compose.Growing

open AC (ACParams Payload)

variable {sp : ACParams} {ι : Type} {Kfg : QuorumFamily ι sp.n}
  {law : OnBlockLaw sp.toParams (Payload sp.n)}
  {labels : RunTrace.EventLabels (goldilocksNode sp)} {horizon : Time}
  {tr : GoldilocksTrace sp} {H : Time → Set (Fin sp.n)} {proposer : Nat → Fin sp.n}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {ini : Fin sp.n → (goldilocksNode sp).State}
  (D : OutageLockPremisesWith Kfg law labels horizon tr H proposer dg ini)

include D

/-- Under Lo, the bounded justification cache is below the protected prefix. -/
theorem J_anc_of_lo_at_with {i : Nat} (hinv : OutageLockInvWith D i)
    {y : Fin sp.n} {k : Nat} {t : Time} (hk : k ≤ i) (ht0 : 0 ≤ t)
    (hth : t ≤ horizon) (ht : ∀ q < k, tr.time q ≤ t) (hy : y ∈ H t)
    (hLo : ¬ HiAt tr H D.P y k) :
    Anc (tr.HonestBlocksAt H) (tr.state y k).fg.J D.P := by
  rcases (hinv.caches y k t hk ht0 hth ht hy).2 with h | h
  · exact h
  · by_cases hr : (tr.state y k).fg.J.root = D.P.root
    · have hJ := (D.geometry.cache y k t ht0 hth ht hy).2.1
      have hJU : (tr.state y k).fg.J ∈ tr.HonestBlocksAt H :=
        ⟨y, k, t, ht0, ht, hy, hJ⟩
      rw [D.coherent.1 hJU D.hP.1 hr]
      exact .refl
    · exact (hLo (hiAt_iff.mpr ⟨h, hr⟩)).elim

/-- Under Hi, every held block above the current justification height strictly
extends the protected prefix, using its own selected crossing certificate. -/
theorem above_of_hi_height_with {i : Nat} (hinv : OutageLockInvWith D i)
    {y : Fin sp.n} {k : Nat} {t : Time} (hk : k ≤ i) (ht0 : 0 ≤ t)
    (hth : t ≤ horizon) (ht : ∀ q < k, tr.time q ≤ t) (hy : y ∈ H t)
    (hHi : HiAt tr H D.P y k)
    {X : AC.Blk sp.n (List (FG.Att sp.n))} (hX : X ∈ (tr.state y k).fg.tree)
    (hh : (tr.state y k).fg.hj + 1 ≤ ((tr.state y k).fg.σ X.root).h) :
    Anc (tr.HonestBlocksAt H) D.P X ∧ X.root ≠ D.P.root := by
  have hsub : (tr.state y k).fg.tree ⊆ tr.HonestBlocksAt H :=
    fun Z hZ => ⟨y, k, t, ht0, ht, hy, hZ⟩
  obtain ⟨hPJ, hJP⟩ := hiAt_iff.mp hHi
  have hJ := (D.geometry.cache y k t ht0 hth ht hy).2.1
  have hJe := D.geometry.J_self_entry y k t ht0 hth ht hy
  have hj1 : 1 ≤ (tr.state y k).fg.hj := by
    by_contra hn
    rcases hJe with ⟨hJg, _⟩ | ⟨hJh, _⟩
    · have hne : D.P ≠ (tr.state y k).fg.J := fun he => hJP (by rw [he])
      have hs := (Anc.slot_le D.coherent hPJ).2 hne
      rw [hJg] at hs
      exact Nat.not_lt_zero _ hs
    · have := (D.geometry.chain y k t ht0 hth ht hy _ hJ).1
      omega
  obtain ⟨hJh, hJT⟩ : ((tr.state y k).fg.σ (tr.state y k).fg.J.root).h =
      (tr.state y k).fg.hj ∧
      ((tr.state y k).fg.σ (tr.state y k).fg.J.root).Th = (tr.state y k).fg.J.root := by
    rcases hJe with ⟨_, hzero⟩ | h
    · omega
    · exact h
  have hrows := rows_sourced_signed_with D y hth ht
    (fun x c hc hx => hinv.sources x c (hc.trans_le hk) hx)
  obtain ⟨E, hE, hEX, hEh, hET, s, hs0, hst, S, hSP, hsource⟩ :=
    crossing_source_with D ht0 hth ht hy hrows hX hj1 (by omega)
  obtain ⟨E', hE'U, hEr, hEP⟩ :=
    source_entry_compatible_with D hs0 (hst.trans hth) hsource hSP
  have hsame : E' = E := D.coherent.1 hE'U (hsub hE) hEr
  rw [hsame] at hEP
  have hnot : ¬ Anc (tr.HonestBlocksAt H) E D.P := by
    intro hEP
    have hEJ := D.geometry.lift_anc y k t ht0 hth ht hy E _ (hEP.trans hPJ) hJ
    have hplateau := (D.geometry.height y k t ht0 hth ht hy E _ hEJ).2
      (hJh.trans hEh.symm)
    have heq : E = (tr.state y k).fg.J := D.coherent.1 (hsub hE) (hsub hJ)
      (hET.symm.trans (hplateau.symm.trans hJT))
    exact hJP (congrArg (·.root) (Anc.antisymm D.coherent (heq ▸ hEP) hPJ))
  have hPE := hEP.resolve_left hnot
  have hEXU := hEX.mono hsub
  refine ⟨hPE.trans hEXU, fun hr => hnot ?_⟩
  have heq := D.coherent.1 (hsub hX) D.hP.1 hr
  exact heq ▸ hEXU

/-- Every viable held head is above the protected prefix under Hi. The
justification alternative uses ancestry; the height alternatives use the
retained selected crossing certificate. -/
theorem hi_viable_head_above_with {i : Nat} (hinv : OutageLockInvWith D i)
    {y : Fin sp.n} {k : Nat} {t : Time} (hk : k ≤ i) (ht0 : 0 ≤ t)
    (hth : t ≤ horizon) (ht : ∀ q < k, tr.time q ≤ t) (hy : y ∈ H t)
    (hHi : HiAt tr H D.P y k)
    {W : AC.Blk sp.n (List (FG.Att sp.n))} (hW : W ∈ (tr.state y k).fg.tree)
    (hv : (tr.state y k).fg.IsViable W) :
    Anc (tr.HonestBlocksAt H) D.P W ∧ W.root ≠ D.P.root := by
  have hjm := D.geometry.hj_lt_hmax y k t ht0 hth ht hy
  rcases hv with hh | ⟨hh, hheight | hJW⟩
  · exact above_of_hi_height_with D hinv hk ht0 hth ht hy hHi hW (by omega)
  · exact above_of_hi_height_with D hinv hk ht0 hth ht hy hHi hW (by omega)
  · obtain ⟨hPJ, hJP⟩ := hiAt_iff.mp hHi
    have hsub : (tr.state y k).fg.tree ⊆ tr.HonestBlocksAt H :=
      fun X hX => ⟨y, k, t, ht0, ht, hy, hX⟩
    have hJWU := hJW.mono hsub
    refine ⟨hPJ.trans hJWU, fun hr => hJP ?_⟩
    have heq : W = D.P := D.coherent.1 (hsub hW) D.hP.1 hr
    rw [heq] at hJWU
    exact congrArg (·.root) (Anc.antisymm D.coherent hJWU hPJ)

/-- The Hi head walk uses only bounded held geometry and source compatibility. -/
theorem anc_getHead_of_hi_with {i : Nat} (hinv : OutageLockInvWith D i) {w : Fin sp.n}
    (hw : w ∈ H (tr.time i)) (hth : tr.time i ≤ horizon)
    (hHi : HiAt tr H D.P w i) (A : AC.ACState sp.n) (t : Time) (V : AC.View sp.n)
    (σ : Int) {dom : Set (AC.Blk sp.n (List (FG.Att sp.n)))}
    (hdom : dom ⊆ (Node.frame (tr.state w i)).tree)
    (hdomA : ∀ B ∈ dom, ∀ X, (Node.frame (tr.state w i)).Anc X B → X ∈ dom)
    (hne : ((Node.frame (tr.state w i)).viableTree dom).Nonempty ∨
      (Node.frame (tr.state w i)).tree ⊆ dom)
    (hlocks : ∀ L ∈ AC.liveLockBlocks sp A.locks (Node.frame (tr.state w i)) t,
      Compatible (tr.HonestBlocksAt H) L D.P) :
    Anc (tr.HonestBlocksAt H) D.P
      (AC.getHead sp A (Node.frame (tr.state w i)) t
        ((Node.frame (tr.state w i)).viableTree dom) V σ) := by
  have hU := D.coherent
  have hd := D.hrun.time_nonneg i
  have ht : ∀ k < i, tr.time k ≤ tr.time i := fun _ hk => D.hrun.time_mono hk.le
  set st := (tr.state w i).fg
  set Φ := Node.frame (tr.state w i)
  have hΦ : FrameOK Φ := D.geometry.frameOK w i _ hd hth ht hw
  have hΦU : Φ.tree ⊆ tr.HonestBlocksAt H := fun Z hZ => ⟨w, i, _, hd, ht, hw, hZ.1⟩
  have above := fun {X} (hX : X ∈ st.tree) (hh : st.hj + 1 ≤ (st.σ X.root).h) =>
    above_of_hi_height_with D hinv le_rfl hd hth ht hw hHi hX hh
  have hFΦ : st.F ∈ Φ.tree := hΦ.rooted.1
  by_cases hPF : Anc (tr.HonestBlocksAt H) D.P st.F
  · have hmem := AC.getHead_mem_of_finalized_mem (T := Φ.viableTree dom) hFΦ
      (Frame.viableTree_subset.trans hdom) A t V σ
    exact hPF.trans (Anc.mono hΦU (hΦ.rooted.2 _ hmem))
  have hFP := ((hinv.caches w i _ le_rfl hd hth ht hw).1).resolve_right hPF
  have lift := D.geometry.lift_anc w i _ hd hth ht hw
  have hPΦ : ∀ W ∈ st.tree, Anc (tr.HonestBlocksAt H) D.P W → D.P ∈ Φ.tree := by
    intro W hWt hPW
    have h := lift D.P W hPW hWt
    have hPt : D.P ∈ st.tree := by
      by_cases he : D.P = W
      · exact he ▸ hWt
      · exact (Anc.mem h he).1
    exact ⟨hPt, lift st.F D.P hFP hPt⟩
  have hvh : ∀ W ∈ Φ.viableHeads, Anc (tr.HonestBlocksAt H) D.P W ∧ W.root ≠ D.P.root :=
    fun W hW => hi_viable_head_above_with D hinv le_rfl hd hth ht hw hHi hW.1 hW.2.2
  obtain ⟨W, hWd, hWv⟩ : ∃ W ∈ dom, W ∈ Φ.viableHeads := by
    rcases hne with ⟨X, hX⟩ | hsub
    · obtain ⟨W, hWd, hWv, _⟩ := Frame.viableTree_witness hX
      exact ⟨W, hWd, hWv⟩
    · obtain ⟨Bm, hBmt, hBmh⟩ := (D.geometry.cache w i _ hd hth ht hw).2.2.2.2.2.1
      have hjm := D.geometry.hj_lt_hmax w i _ hd hth ht hw
      change (st.σ Bm.root).h = st.hmax at hBmh
      change st.hj < st.hmax at hjm
      have hFBm := lift st.F Bm (hFP.trans (above hBmt (by omega)).1) hBmt
      exact ⟨Bm, hsub ⟨hBmt, hFBm⟩, hBmt, hFBm, Or.inl hBmh.ge⟩
  have hPW := (hvh W hWv).1
  have hWΦ : W ∈ Φ.tree := hdom hWd
  have hPt := hPΦ W hWΦ.1 hPW
  have hPWΦ := ProtocolBlocks.Frame.anc_tree_of_anc_U hU hΦ hΦU hPt hPW hWΦ
  have hPv : D.P ∈ Φ.viableTree dom := Frame.mem_viableTree_iff.mpr
    ⟨hdomA W hWd _ hPWΦ, ProtocolBlocks.Frame.anc_tree_of_anc_U hU hΦ hΦU hFΦ hFP hPt,
      W, hWd, hWv, hPWΦ⟩
  have sibling : ∀ {Y Y' : AC.Blk sp.n (List (FG.Att sp.n))}, Y' ∈ tr.HonestBlocksAt H →
      Y'.parent = Y.parent → Anc (tr.HonestBlocksAt H) Y' Y → Y' = Y := by
    intro Y Y' hY' hpar h
    obtain rfl | ⟨Z, hY'Z, hZY⟩ := (Relation.ReflTransGen.cases_tail_iff _ _ _).1 h
    · rfl
    have h₁ := (Anc.slot_le hU hY'Z).1
    have h₂ := hU.2 Z hZY.1 Y' hY' (hpar.trans hZY.2.2)
    omega
  refine Anc.mono hΦU (AC.anc_getHead hU hΦ hΦU A t V σ hdom hdomA (Or.inl hPv) hlocks ?_)
  intro X Cx hCx hpar hCxP
  have hCxPU := Anc.mono hΦU hCxP
  have hCxΦ : Cx ∈ Φ.tree := hdom (Frame.viableTree_subset hCx)
  refine ⟨⟨hCx, hpar, Or.inl ?_⟩, fun D' hD' hne => absurd ?_ hne⟩
  · rintro ⟨W', hW', hW'p⟩
    have hW'Cx : Anc (tr.HonestBlocksAt H) W' Cx :=
      Relation.ReflTransGen.single ⟨hΦU ⟨hW'.1, hW'.2.1⟩, hΦU hCxΦ, hW'p.trans rfl⟩
    obtain ⟨hPW', hW'P⟩ := hvh W' hW'
    exact hW'P (congrArg (·.root) (Anc.antisymm hU (hW'Cx.trans hCxPU) hPW'))
  · obtain ⟨hD'v, hD'p, _⟩ := hD'
    obtain ⟨W', _, hW'v, hD'W'⟩ := Frame.viableTree_witness hD'v
    have hD'Φ : D' ∈ Φ.tree := hdom (Frame.viableTree_subset hD'v)
    have hpar' : D'.parent = Cx.parent := hD'p.trans hpar.symm
    rcases Anc.total hU (Anc.mono hΦU hD'W') (hvh W' hW'v).1 with hD'P | hPD'
    · rcases Anc.total hU hD'P hCxPU with h | h
      · exact sibling (hΦU hD'Φ) hpar' h
      · exact (sibling (hΦU hCxΦ) hpar'.symm h).symm
    · exact (sibling (hΦU hCxΦ) hpar'.symm (hCxPU.trans hPD')).symm

end Consensus.Goldilocks.Compose.Growing

end
