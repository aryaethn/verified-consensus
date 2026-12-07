module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.SelectedSources
import ConsensusLean.ProtocolBlocks.Lemmas.Frame.Ancestry

public section

/-! # Bounded selected-source candidate geometry

The crossing's retained certificate supplies one honest row at the observation.
Store height and ancestry facts come only from the shared geometry record.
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

private theorem below_entry_with {y : Fin sp.n} {i : Nat} {t : Time}
    (ht0 : 0 ≤ t) (hth : t ≤ horizon) (ht : ∀ k < i, tr.time k ≤ t) (hy : y ∈ H t)
    {B S E : AC.Blk sp.n (List (FG.Att sp.n))}
    (hB : B ∈ (tr.state y i).fg.tree) (hE : E ∈ (tr.state y i).fg.tree)
    {s : Time} (hs0 : 0 ≤ s) (hsh : s ≤ horizon) (hS : IsHonestSourceAt tr H S E.root s)
    (hSB : Compatible (tr.HonestBlocksAt H) S B)
    (hlt : ((tr.state y i).fg.σ B.root).h < ((tr.state y i).fg.σ E.root).h) :
    (tr.state y i).fg.Anc B E := by
  obtain ⟨x, k, hx, hk, hSt, hST⟩ := isHonestSourceAt_iff.1 hS
  obtain ⟨⟨E', hE', hEr, hES, _, _⟩, _⟩ := D.geometry.entry x k s hs0 hsh hk hx S hSt
  have hsub : (tr.state y i).fg.tree ⊆ tr.HonestBlocksAt H :=
    fun X hX => ⟨y, i, t, ht0, ht, hy, hX⟩
  have hsub' : (tr.state x k).fg.tree ⊆ tr.HonestBlocksAt H :=
    fun X hX => ⟨x, k, s, hs0, hk, hx, hX⟩
  have heq : E' = E := D.coherent.1 (hsub' hE') (hsub hE) (hEr.trans hST)
  rw [heq] at hES
  have hESU := hES.mono hsub'
  have no : ¬ Anc (tr.HonestBlocksAt H) E B := fun h => by
    have := (D.geometry.height y i t ht0 hth ht hy E B
      (D.geometry.lift_anc y i t ht0 hth ht hy E B h hB)).1
    omega
  rcases hSB with h | h
  · exact absurd (hESU.trans h) no
  · rcases Anc.total D.coherent h hESU with h' | h'
    · exact D.geometry.lift_anc y i t ht0 hth ht hy B E h' hE
    · exact absurd h' no

/-- A block below the frame floor lies below a crossing entry and its viable
maximum-height carrier. Source compatibility is enough; sources need not agree. -/
theorem floor_or_crossing_with {y : Fin sp.n} {i : Nat} {t : Time}
    (ht0 : 0 ≤ t) (hth : t ≤ horizon) (ht : ∀ k < i, tr.time k ≤ t) (hy : y ∈ H t)
    {G : AC.Blk sp.n (List (FG.Att sp.n)) → Prop}
    (hsrc : HonestRowsSourcedSigned tr H G y i)
    {B : AC.Blk sp.n (List (FG.Att sp.n))}
    (hGB : ∀ S, G S → Compatible (tr.HonestBlocksAt H) S B)
    (hB : B ∈ (tr.state y i).fg.tree) :
    (tr.state y i).fg.hmax - 1 ≤ ((tr.state y i).fg.σ B.root).h ∨
      ∃ S E X, G S ∧ (∃ s, 0 ≤ s ∧ s ≤ t ∧ IsHonestSourceAt tr H S E.root s) ∧
        E ∈ (tr.state y i).fg.tree ∧
        (tr.state y i).fg.Anc B E ∧
        ((tr.state y i).fg.σ E.root).h = (tr.state y i).fg.hmax - 1 ∧
        X ∈ (tr.state y i).fg.tree ∧ (tr.state y i).fg.Anc E X ∧ (tr.state y i).fg.IsViable X := by
  by_cases hle : (tr.state y i).fg.hmax - 1 ≤ ((tr.state y i).fg.σ B.root).h
  · exact Or.inl hle
  right
  obtain ⟨_, _, _, _, _, ⟨X, hX, hXh⟩, _⟩ := D.geometry.cache y i t ht0 hth ht hy
  have hB1 := (D.geometry.chain y i t ht0 hth ht hy B hB).1
  obtain ⟨E, hE, hEX, hEh, _, s, hs0, hst, S, hS, hSs⟩ :=
    crossing_source_with D ht0 hth ht hy hsrc hX
      (j := (tr.state y i).fg.hmax - 1) (by omega) (by omega)
  exact ⟨S, E, X, hS, ⟨s, hs0, hst, hSs⟩, hE,
    below_entry_with D ht0 hth ht hy hB hE hs0 (hst.trans hth) hSs (hGB S hS) (by omega),
    hEh, hX, hEX, Or.inl hXh.ge⟩

/-- Source-compatible held blocks remain viable-ancestor candidates at bounded
honest observations, without any stock replay or fixed-population margin. -/
theorem held_candidate_of_rows_with {y : Fin sp.n} {i : Nat} {t : Time}
    (ht0 : 0 ≤ t) (hth : t ≤ horizon) (ht : ∀ k < i, tr.time k ≤ t) (hy : y ∈ H t)
    {G : AC.Blk sp.n (List (FG.Att sp.n)) → Prop}
    (hsrc : HonestRowsSourcedSigned tr H G y i)
    {B : AC.Blk sp.n (List (FG.Att sp.n))}
    (hGB : ∀ S, G S → Compatible (tr.HonestBlocksAt H) S B)
    (hBt : B ∈ (Node.frame (tr.state y i)).tree) :
    (Node.frame (tr.state y i)).Anc B (Node.frame (tr.state y i)).F ∨
      B ∈ (Node.frame (tr.state y i)).viableTree (Node.frame (tr.state y i)).tree := by
  have hΦ := D.geometry.frameOK y i t ht0 hth ht hy
  have hsU : (tr.state y i).fg.tree ⊆ tr.HonestBlocksAt H :=
    fun X hX => ⟨y, i, t, ht0, ht, hy, hX⟩
  have hΦU : (Node.frame (tr.state y i)).tree ⊆ tr.HonestBlocksAt H :=
    fun X hX => hsU hX.1
  obtain ⟨_, hJm, _, _, hmax, _, _⟩ := D.geometry.cache y i t ht0 hth ht hy
  have hjm := D.geometry.hj_lt_hmax y i t ht0 hth ht hy
  have hJv : (tr.state y i).fg.hmax = (tr.state y i).fg.hj + 1 →
      (tr.state y i).fg.IsViable (tr.state y i).fg.J := by
    intro htop
    rcases D.geometry.J_self_entry y i t ht0 hth ht hy with ⟨_, h0⟩ | ⟨hh, _⟩
    · have h1 := (D.geometry.chain y i t ht0 hth ht hy _ hJm).1
      exact Or.inl (by omega)
    · exact Or.inr ⟨by omega, Or.inr .refl⟩
  have hgen : ∀ X ∈ ({(tr.state y i).fg.J, (tr.state y i).fg.F} :
      Set (AC.Blk sp.n (List (FG.Att sp.n)))),
      X.root = sp.genesisRoot → Compatible (tr.HonestBlocksAt H) X B := by
    intro X hX hroot
    have hXm : X ∈ (tr.state y i).fg.tree := by
      rcases hX with rfl | rfl
      · exact hJm
      · exact (D.geometry.cache y i t ht0 hth ht hy).1
    obtain ⟨hg, _, _, _, hanc⟩ := D.geometry.genesis y i t ht0 hth ht hy
    have heq : X = sp.toParams.genesisBlock (goldilocksNode sp).genesisPayload :=
      D.coherent.1 (hsU hXm) (hsU hg) hroot
    exact Or.inl (heq ▸ (hanc B hBt.1).mono hsU)
  have hJC := (caches_compatible_with D ht0 hth ht hy hgen hsrc hGB).2
  have hW : ∃ W ∈ (tr.state y i).fg.tree, (tr.state y i).fg.Anc B W ∧
      (tr.state y i).fg.IsViable W := by
    rcases floor_or_crossing_with D ht0 hth ht hy hsrc hGB hBt.1 with hpred |
        ⟨_, E, X, _, _, _, hBE, _, hX, hEX, hXv⟩
    swap
    · exact ⟨X, hX, hBE.trans hEX, hXv⟩
    by_cases hv : (tr.state y i).fg.IsViable B
    · exact ⟨B, hBt.1, .refl, hv⟩
    have hBm := hmax B hBt.1
    have hlt : ¬ (tr.state y i).fg.hmax ≤ ((tr.state y i).fg.σ B.root).h :=
      fun hh => hv (Or.inl hh)
    have htop : (tr.state y i).fg.hmax = (tr.state y i).fg.hj + 1 := by
      by_contra hn
      exact hv (Or.inr ⟨by omega, Or.inl (by omega)⟩)
    rcases hJC with h | h
    · exact absurd (Or.inr ⟨by omega, Or.inr
        (D.geometry.lift_anc y i t ht0 hth ht hy _ _ h hBt.1)⟩) hv
    · exact ⟨_, hJm, D.geometry.lift_anc y i t ht0 hth ht hy _ _ h hJm, hJv htop⟩
  obtain ⟨W, hWs, hBW, hWv⟩ := hW
  have hΦfB : (Node.frame (tr.state y i)).Anc (Node.frame (tr.state y i)).F B :=
    ProtocolBlocks.Frame.anc_tree_of_anc_U D.coherent hΦ hΦU hΦ.rooted.1
      (hBt.2.mono hsU) hBt
  have hWΦ : W ∈ (Node.frame (tr.state y i)).tree := ⟨hWs, hBt.2.trans hBW⟩
  exact Or.inr ⟨hBt, hΦfB, W, hWΦ, ⟨hWs, hWΦ.2, hWv⟩,
    ProtocolBlocks.Frame.anc_tree_of_anc_U D.coherent hΦ hΦU hBt (hBW.mono hsU) hWΦ⟩

end Consensus.Goldilocks.Compose.Growing

end
