module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.SelectedQuorum
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.LocalFacts
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.CacheQuorum

public section

/-! # Stock instance of selected quorum facts -/

namespace Consensus.Goldilocks.Generic

namespace SelectedQuorumFacts

open ProtocolBlocks

variable {P : Params} {A : NodeAC P} {tr : RunTrace A} {H : Time → Set (Fin P.n)}

/-- Stock certificates retain the actual replay prefix and counting height,
even though their configuration index is constant. -/
def StockCounted (y : Fin P.n) (i : Nat) (_cfg : Unit) (Q : Finset (Fin P.n))
    (root j : Nat) : Prop :=
  ∃ c : List (FG.FGBlock P.n),
    (∀ b ∈ c, ∃ B ∈ (tr.state y i).fg.tree, B.fgView = b) ∧
    ∃ pre b suf s t, c = pre ++ b :: suf ∧ P.fg.chainState pre = some s ∧
      P.fg.stateTransition s b = some t ∧ P.fg.q ≤ Q.card ∧ s.Th = root ∧ s.h = j ∧
      t.hj = s.h ∧ Q = (b.atts.foldl FG.ChainState.processAtt { s with s := b.slot }).target

/-- Stock arithmetic and actual cache replay instantiate the selected facts.
The two budgets are deliberately different in the sleepy regime. -/
noncomputable def stock {proposer : Nat → Fin P.n}
    {dg : Digest (List (FG.Att P.n)) A.Payload} {sg : A.Msg → Fin P.n}
    {ini : Fin P.n → A.State} (hr : Growing.LocalRun proposer dg H sg tr ini) :
    SelectedQuorumFacts (QuorumFamily.stock Unit P.fg) tr H := by
  classical
  have counted : ∀ y i cfg Q root j,
      StockCounted (tr := tr) y i cfg Q root j → P.fg.q ≤ Q.card := by
    rintro y i cfg Q root j ⟨c, hc, pre, b, suf, s, t, he, hs, ht, hQ, hroot, hj, hrest⟩
    exact hQ
  have faults_mono : ∀ t' t, t' ≤ t → (H t')ᶜ.ncard ≤ (H t)ᶜ.ncard := by
    intro t' t h
    exact Set.ncard_le_ncard (Set.compl_subset_compl.mpr (hr.antitone h)) (Set.toFinite _)
  refine {
    H_antitone := hr.antitone
    Counted := StockCounted
    CacheBudget := fun _ t => 2 * (H t)ᶜ.ncard < P.n
    LiveBudget := fun _ t => 3 * (H t)ᶜ.ncard ≤ P.n - 1
    cache_mono := fun _ t t' hb ht => lt_of_le_of_lt
      (Nat.mul_le_mul_left 2 (faults_mono t' t ht)) hb
    live_mono := fun _ t t' hb ht => le_trans
      (Nat.mul_le_mul_left 3 (faults_mono t' t ht)) hb
    counted_quorum := fun y i cfg Q root j hc => by
      rw [QuorumFamily.stock_model]
      exact (QuorumModel.stock_quorum P.fg Q).mpr (counted y i cfg Q root j hc)
    cache_quorum := ?_
    cache_honest := ?_
    honest_supply := ?_
    compat := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      (QuorumFamily.stock_compatible _ _ _ _).mpr trivial
    share := ?_ }
  · intro y i t ht hi hy X hX
    have reach := hr.reachable_at ht hi hy
    obtain ⟨hF, hJ, _, ⟨BJ, hBJ, hBJr, _⟩, _, _, BF, hBF, hBFr⟩ :=
      Goldilocks.Store.cache_invariants _ _ _ _ reach
    have key (B : A.Blk) (hB : B ∈ (tr.state y i).fg.tree)
        (hroot : ((tr.state y i).fg.σ B.root).J = X.root ∨
          ((tr.state y i).fg.σ B.root).F = X.root) :
        X.root = P.genesisRoot ∨ ∃ cfg Q j, StockCounted (tr := tr) y i cfg Q X.root j ∧
          ∀ v ∈ Q, ∃ Z ∈ (tr.state y i).fg.tree, ∃ a ∈ Z.fgPayload,
            a.val = v ∧ a.T = X.root := by
      let C := FGStoreExecution.stock reach
      have replay := replay_cache_quorum (FGExecution.stock P.fg) (C.replay B hB)
      rw [C.view_stateAt] at replay
      have named : X.root = P.genesisRoot ∨
          NamedQuorum (FGExecution.stock P.fg) ((C.chains B.root).map C.embed) X.root := by
        rcases hroot with he | he
        · exact he ▸ replay.1
        · exact he ▸ replay.2
      rw [namedQuorum_iff] at named
      rcases named with hg | ⟨pre, b, suf, s, t, Q, he, hs, hstep, hQ, hTh, hj, heQ, rows⟩
      · exact Or.inl hg
      rw [FGExecution.stock_replay] at hs
      rw [QuorumFamily.stock_model] at hQ
      have hcard := (QuorumModel.stock_quorum P.fg Q).mp hQ
      have held : ∀ z ∈ (C.chains B.root).map C.embed,
          ∃ Z ∈ (tr.state y i).fg.tree, Z.fgView = z := by
        intro z hz
        obtain ⟨Z, hZ, rfl⟩ := List.mem_map.mp hz
        exact ⟨Z, C.held B hB Z hZ, C.block_view Z |>.symm⟩
      refine Or.inr ⟨(), Q, s.h,
        ⟨_, held, pre, b, suf, s, t, he, hs, hstep, hcard, hTh, rfl, hj, heQ⟩,
        fun v hv => ?_⟩
      obtain ⟨a, ha, hav, haT⟩ := rows v hv
      change a ∈ (((C.chains B.root).map C.embed).map id).flatMap FG.FGBlock.atts at ha
      rw [List.map_id] at ha
      obtain ⟨z, hz, ha⟩ := List.mem_flatMap.mp ha
      obtain ⟨Z, hZ, hz⟩ := held z hz
      rw [← hz] at ha
      exact ⟨Z, hZ, a, ha, hav, haT⟩
    rcases hX with rfl | rfl
    · exact key BJ hBJ (Or.inl hBJr)
    · exact key BF hBF (Or.inr hBFr)
  · intro y i cfg Q root j t hc hb
    have hQ := counted y i cfg Q root j hc
    by_contra hn
    have sub : (Q : Set (Fin P.n)) ⊆ (H t)ᶜ := by
      intro v hv hh
      exact hn ⟨v, hv, hh⟩
    have card := Set.ncard_le_ncard sub (Set.toFinite _)
    rw [Set.ncard_coe_finset] at card
    have hq : P.fg.q = (2 * P.n + 2) / 3 := rfl
    omega
  · intro cfg t hb
    let F := Finset.univ.filter (fun v => v ∉ H t)
    have hcard : F.card = (H t)ᶜ.ncard := by
      rw [← Set.ncard_coe_finset]
      congr 1
      ext v
      simp [F]
    have hbudget : (QuorumModel.stock P.fg).Ok F := by
      apply (QuorumModel.stock_budget P.fg F).mpr
      change 3 * F.card ≤ P.n - 1
      rw [hcard]
      exact hb
    have hh := (QuorumModel.stock P.fg).honest F hbudget
    rw [QuorumFamily.stock_model]
    have he : Finset.univ.filter (fun v => v ∈ H t) = Finset.univ \ F := by
      ext v
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
        not_not]
    exact he ▸ hh
  · intro cfg cfg' t Q Q' hc hb hb' hQ hQ'
    let F := Finset.univ.filter (fun v => v ∉ H t)
    have hcard : F.card = (H t)ᶜ.ncard := by
      rw [← Set.ncard_coe_finset]
      congr 1
      ext v
      simp [F]
    have hbudget : (QuorumModel.stock P.fg).Ok F := by
      apply (QuorumModel.stock_budget P.fg F).mpr
      change 3 * F.card ≤ P.n - 1
      rw [hcard]
      exact hb
    rw [QuorumFamily.stock_model] at hQ hQ'
    obtain ⟨v, hv, hh⟩ := (QuorumModel.stock P.fg).share F Q Q' hbudget hQ hQ'
    have memF : ∀ x, x ∈ F ↔ x ∉ H t := by
      intro x
      exact Finset.mem_filter.trans (and_iff_right (Finset.mem_univ x))
    refine ⟨v, hv, ?_⟩
    by_contra hn
    exact hh ((memF v).mpr hn)

theorem stock_cacheBudget {proposer : Nat → Fin P.n}
    {dg : Digest (List (FG.Att P.n)) A.Payload} {sg : A.Msg → Fin P.n}
    {ini : Fin P.n → A.State} (hr : Growing.LocalRun proposer dg H sg tr ini)
    (cfg : Unit) (t : Time) :
    (stock hr).CacheBudget cfg t ↔ 2 * (H t)ᶜ.ncard < P.n := by rfl

theorem stock_liveBudget {proposer : Nat → Fin P.n}
    {dg : Digest (List (FG.Att P.n)) A.Payload} {sg : A.Msg → Fin P.n}
    {ini : Fin P.n → A.State} (hr : Growing.LocalRun proposer dg H sg tr ini)
    (cfg : Unit) (t : Time) :
    (stock hr).LiveBudget cfg t ↔ 3 * (H t)ᶜ.ncard ≤ P.n - 1 := by rfl

end SelectedQuorumFacts
end Consensus.Goldilocks.Generic
end
