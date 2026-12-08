module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.Quorum
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.Rows
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.Crossing
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.Records
public import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Window
public import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Service
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.FGProjection
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.HeldSafety
import ConsensusLean.Instances.Goldilocks.Lemmas.FGStore.Cache
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Finality

public section

/-! # Goldilocks Healing: finalized ancestry and viable frame heads

G1.2 at strict height (for a low finalized height `d ≤ H`): the cut
step's conclusion for `Σ.F` when `Σ.J` is low. The finalized pair of a state names the entry of
its height (`fin_pair_self_entry`: a pending pair is a past justification, at the entry of
the justified height), so `Σ.F ⪯ Σ.J` is finalized at a height `≤ Σ.h_j`.
By `finalized_anc_of_height_lt_of_run`, it is below every honest block of greater state height. -/

namespace Consensus.Goldilocks.Healing

open AC (ACParams Payload gbar)

namespace Store

variable {P : Params} {ACP : Type} {acp₀ : ACP} {st : Store P ACP}

/-- The finalized pair is the initial pair or has a held self-entry witness. -/
theorem fin_pair_self_entry (hr : st.Reachable acp₀) {X : NodeBlock P ACP}
    (hX : X ∈ st.tree) :
    ((st.σ X.root).F = P.genesisRoot ∧ (st.σ X.root).hF = 0) ∨ ∃ W ∈ st.tree,
      W.root = (st.σ X.root).F ∧ (st.σ W.root).h = (st.σ X.root).hF ∧
      (st.σ W.root).Th = W.root := by
  exact Consensus.ProtocolBlocks.fin_pair_self_entry hr hX

end Store

/-- A retained justification at least as high as a replay-finalized target covers that
target. At equal height the retained carrier supplies the common descendant and self-entries. -/
theorem replay_finalized_below_justification {P : Params} {ACP : Type} {acp₀ : ACP}
    {H : Set (Fin P.n)} {U : Set (NodeBlock P ACP)} {tr : FGTrace P ACP}
    (hr : FGLocalRun acp₀ H U tr) (hH : Hᶜ.ncard < 2 * P.fg.q - P.n)
    {x y : Fin P.n} (hx : x ∈ H) (hy : y ∈ H) {i j : Nat} {B X Y J : NodeBlock P ACP}
    (hB : B ∈ (tr.store x i).tree) (hX : X ∈ (tr.store x i).tree)
    (hXr : X.root = ((tr.store x i).σ B.root).F)
    (hY : Y ∈ (tr.store y j).tree) (hJ : J ∈ (tr.store y j).tree)
    (hJr : J.root = ((tr.store y j).σ Y.root).J)
    (hh : ((tr.store x i).σ B.root).hF ≤ ((tr.store y j).σ Y.root).hj) :
    Anc U X J := by
  exact Consensus.ProtocolBlocks.replay_finalized_below_justification hr hH hx hy hB hX hXr hY hJ
    hJr hh

/-- Successful acceptance transfers replay finality into the actual cache when the old
cache is below the target. The inserted store is used only through its actual post-state. -/
theorem accepted_replay_finalized_cached {P : Params} {ACP : Type} {acp₀ : ACP}
    {H : Set (Fin P.n)} {U : Set (NodeBlock P ACP)} {tr : FGTrace P ACP}
    (hr : FGLocalRun acp₀ H U tr) (hH : Hᶜ.ncard < 2 * P.fg.q - P.n)
    {y : Fin P.n} (hy : y ∈ H) {k : Nat} {B X : NodeBlock P ACP}
    (ha : tr.AcceptAt y k B) (hX : X ∈ (tr.store y (k + 1)).tree)
    (hXr : X.root = ((tr.store y (k + 1)).σ B.root).F)
    (hFX : Anc U (tr.store y k).F X) : Anc U X (tr.store y (k + 1)).F := by
  exact Consensus.ProtocolBlocks.accepted_replay_finalized_cached hr hH hy ha hX hXr hFX

variable {sp : ACParams}
  {tr : GoldilocksTrace sp} {K : AC.CommitteeDict sp.n} {H : Set (Fin sp.n)}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {g ΔF a : Time}
  {proposer : Nat → Fin sp.n} {ini : Fin sp.n → (goldilocksNode sp).State}

/-- **G1.2 over the run** (claims G1.2, G1.3, G0.5). A block `F` finalized by
the state of a held `X` in an honest store is an ancestor of every honest block `W` whose state
height exceeds the finalized height: otherwise the finality quorum of `(h_F, F)` on `X`'s chain and
the crossing quorum of `h_F` on `W`'s chain (whose roots do not contain `F`) share `2q − n > f`
validators with an E1 pair (`FG.finalization_meets_crossing`), an honest one of which signed both
attestations (unforgeability) in one client run (`Store.signed_run`), against client safety (G0.5).
-/
theorem finalized_anc_of_height_lt_of_run (hrun : GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr) (hf : 3 * Hᶜ.ncard ≤ sp.n - 1) {y z : Fin sp.n}
    (hy : y ∈ H) (hz : z ∈ H) {k m : Nat} {X F W : AC.Blk sp.n (List (FG.Att sp.n))}
    (hX : X ∈ (tr.state y k).fg.tree) (hF : F ∈ (tr.state y k).fg.tree)
    (hFr : F.root = ((tr.state y k).fg.σ X.root).F) (hW : W ∈ (tr.state z m).fg.tree)
    (hlt : ((tr.state y k).fg.σ X.root).hF < ((tr.state z m).fg.σ W.root).h) :
    Anc (tr.HonestBlocks H) F W := by
  have hfg := Compose.fg_projection_from
    (fun y _ => Compose.requirements_from sp (hrun.vstart y))
    hrun.genesis_root_ok hrun.toLocalRun hnc
  have hst : ∀ {w : Fin sp.n}, w ∈ H → ∀ i, tr.projFG.store w i = (tr.state w i).fg :=
    fun hw i => by simp only [FGTrace.store, Compose.projFG_state hrun.toLocalRun hw i]
  have hH : Hᶜ.ncard < 2 * sp.toParams.fg.q - sp.toParams.n := by
    have h3 := hf
    change 3 * Hᶜ.ncard ≤ sp.toParams.n - 1 at h3
    have hn := sp.toParams.hn
    change Hᶜ.ncard < 2 * ((2 * sp.toParams.n + 2) / 3) - sp.toParams.n
    clear * - h3 hn; omega
  have h := finalized_anc_of_lt_fg hfg hH hy hz (k := k) (m := m) (X := X) (F := F) (W := W)
  rw [hst hy, hst hz] at h
  exact h hX hF hFr hW hlt

/-- A held block at or above `hmax - 1` is a viable frame head if it extends `J` when its
height is not above `hj`. In that case `F ⪯ J ⪯ X`; otherwise strict height gives `F ⪯ X`. -/
theorem viable_head_of_height (hrun : GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr) (hf : Hᶜ.ncard < 2 * sp.toParams.fg.q - sp.n)
    {y : Fin sp.n} (hy : y ∈ H) {i : Nat}
    {X : AC.Blk sp.n (List (FG.Att sp.n))} (hX : X ∈ (tr.state y i).fg.tree)
    (hh : (tr.state y i).fg.hmax - 1 ≤ ((tr.state y i).fg.σ X.root).h)
    (hJ : ((tr.state y i).fg.σ X.root).h ≤ (tr.state y i).fg.hj →
      (tr.state y i).fg.Anc (tr.state y i).fg.J X) :
    (tr.state y i).fg.Anc (tr.state y i).fg.F X ∧
      X ∈ (tr.state y i).fg.toFrame.tree ∧ X ∈ (tr.state y i).fg.toFrame.viableHeads := by
  have hr := Compose.fg_reachable hrun.toLocalRun hy i
  obtain ⟨-, -, -, ⟨Bj, hBj, -, hBjhj⟩, hge, -, -⟩ :=
    Goldilocks.Store.cache_invariants _ _ _ _ hr
  have hj := hBjhj ▸ (Store.hj_lt_h hr hBj).trans_le (hge Bj hBj)
  have hFX : (tr.state y i).fg.Anc (tr.state y i).fg.F X := by
    by_cases h : ((tr.state y i).fg.σ X.root).h ≤ (tr.state y i).fg.hj
    · exact (Goldilocks.Store.cache_invariants _ _ _ _ hr).2.2.1.trans (hJ h)
    have hfg := Compose.fg_projection_from
      (fun y _ => Compose.requirements_from sp (hrun.vstart y))
      hrun.genesis_root_ok hrun.toLocalRun hnc
    have hs : tr.projFG.store y i = (tr.state y i).fg := by
      simp only [FGTrace.store, Compose.projFG_state hrun.toLocalRun hy i]
    have hsafe := held_atts_safe hfg hy hy i i
    rw [hs] at hsafe
    have hsub : (tr.state y i).fg.tree ⊆ tr.HonestBlocks H := fun B hB => ⟨y, hy, i, hB⟩
    have hcoh := (Compose.honest_blocks_coherent hrun.toLocalRun hnc).mono hsub
    have hg := Store.genesis_mem hr
    obtain ⟨hFm, -, hFJ, -, -, -, ⟨Bf, hBf, hBfF⟩⟩ :=
      Goldilocks.Store.cache_invariants _ _ _ _ hr
    have hgF := (Goldilocks.Store.accepted_tree _ _ _ _ hr).2.2.2 _ hFm
    have hgen : (tr.state y i).fg.F.root = sp.toParams.genesisRoot →
        (tr.state y i).fg.Anc (tr.state y i).fg.F X := fun he => by
      rw [hcoh.1 hFm hg he]
      exact (Goldilocks.Store.accepted_tree _ _ _ _ hr).2.2.2 X hX
    rcases Store.fin_pair_self_entry hr hBf with ⟨he, -⟩ | ⟨W, hW, hWr, hWh, -⟩
    · exact hgen (hBfF.symm.trans he)
    obtain rfl : W = (tr.state y i).fg.F := hcoh.1 hW hFm (hWr.trans hBfF)
    rcases Goldilocks.Store.J_self_entry hr with ⟨hEg, -⟩ | ⟨hEh, -⟩
    · rw [hEg] at hFJ
      exact hgen (congrArg Block.root (Anc.antisymm hcoh hFJ hgF))
    have h₁ := Healing.h_le_of_store_anc hr hFJ
    exact Goldilocks.Store.finalized_anc_of_safe hr hr
      (Compose.honest_blocks_coherent hrun.toLocalRun hnc) hsub hsub hf hsafe
      hBf hFm hBfF.symm hX (by omega)
  have hv : (tr.state y i).fg.IsViable X := by
    change _ ∨ (_ ∧ _)
    by_cases hm : (tr.state y i).fg.hmax ≤ ((tr.state y i).fg.σ X.root).h
    · exact Or.inl hm
    refine Or.inr ⟨by omega, ?_⟩
    by_cases hg : (tr.state y i).fg.hj + 1 < (tr.state y i).fg.hmax
    · exact Or.inl hg
    exact Or.inr (hJ (by omega))
  exact ⟨hFX, ⟨hX, hFX⟩, ⟨hX, hFX, hv⟩⟩

end Consensus.Goldilocks.Healing

end
