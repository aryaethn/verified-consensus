module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.HeldStoreGeometry
public import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.HealingEdges

public section
namespace Consensus.Goldilocks.Generic

open Healing (FirstCutAfter)
open Healing.Growing (HZ)

variable {P : Params} {A : NodeAC P} {tr : RunTrace A}
  {H : Time → Set (Fin P.n)} {horizon : Time}

/-- Native service and snapshot catch-up give held-block relay once selected
finality puts the source above every earlier receiver cache. -/
theorem selected_held_of_relay
    {law : OnBlockLaw P A.Payload} {labels : RunTrace.EventLabels A}
    {proposer : Nat → Fin P.n} {dg : Digest (List (FG.Att P.n)) A.Payload}
    {sg : A.Msg → Fin P.n} {ini : Fin P.n → A.State}
    {ownOrigin : Fin P.n → Nat → A.Blk → Prop}
    (h : Growing.LocalRunWith law labels proposer dg H sg tr ini ownOrigin)
    (G : HeldStoreGeometry horizon tr H)
    {g ΔF b κ τ hold : Time}
    (hsvc : Service tr H g ΔF b hold) (hcatch : Healing.Growing.CatchRun tr H g κ)
    {x z : Fin P.n} {i m : Nat} {B : A.Blk}
    (hτ0 : 0 ≤ τ) (hx : x ∈ H τ) (hz : z ∈ H (tr.time m))
    (hmb : tr.time m ≤ horizon)
    (hB : B ∈ (tr.state x i).fg.tree) (hτ : ∀ k < i, tr.time k ≤ τ)
    (accept : ∀ k < m, tr.AcceptAt z k B → B ∈ (tr.state z m).fg.tree)
    (hF : ∀ j ≤ m, Anc (tr.HonestBlocksAt H) (tr.state z j).fg.F B)
    (hcall : ∃ j < m, tr.IsCall z j ∧ tr.deadline z j (max τ g) P.Δ ≤ tr.time j)
    (hcm : AC.gbar g + κ ≤ tr.time m) : B ∈ (tr.state z m).fg.tree := by
  exact held_of_relay_at_with h hsvc hcatch hτ0 hx hz hB hτ
    (G.genesis z m _ (h.time_nonneg m) hmb (fun _ hk => h.time_mono hk.le) hz).1
    accept hF hcall hcm

/-- The snapshot's maximal height transfers through native relay and shared
replay geometry; no stock FG execution is used. -/
theorem selected_HZ_le_hmax
    (G : HeldStoreGeometry horizon tr H) {g : Time}
    (hH : (H (Healing.cutZ P g)).Nonempty)
    (hz0 : 0 ≤ Healing.cutZ P g) (hzb : Healing.cutZ P g ≤ horizon)
    {j : Nat} (hj : FirstCutAfter tr j (Healing.cutZ P g))
    {z : Fin P.n} {m : Nat}
    (hm0 : 0 ≤ tr.time m) (hmb : tr.time m ≤ horizon)
    (hm : ∀ k < m, tr.time k ≤ tr.time m) (hz : z ∈ H (tr.time m))
    (relay : ∀ x ∈ H (Healing.cutZ P g), ∀ B ∈ (tr.state x j).fg.tree,
      (tr.state z m).fg.hmax ≤ ((tr.state x j).fg.σ B.root).h →
        B ∈ (tr.state z m).fg.tree) :
    HZ tr H g ≤ (tr.state z m).fg.hmax := by
  exact HZ_le_hmax_of_relay hH hj
    (fun x hx => (G.cache x j _ hz0 hzb hj.1 hx).2.2.2.2.2.1) relay
    (fun x hx B hB hBz =>
      G.shared_state x j _ z m _ hz0 hzb hj.1 hx hm0 hmb hm hz B hB hBz)
    (G.cache z m _ hm0 hmb hm hz).2.2.2.2.1

/-- The selected frame comparison is the same store-level argument as the
stock comparison. Native service supplies only held-block and finality transport. -/
theorem selected_frameKey_lag
    (G : HeldStoreGeometry horizon tr H)
    (hcoh : Coherent (tr.HonestBlocksAt H))
    {x z : Fin P.n} {i m : Nat}
    (hi0 : 0 ≤ tr.time i) (hib : tr.time i ≤ horizon)
    (hi : ∀ k < i, tr.time k ≤ tr.time i) (hx : x ∈ H (tr.time i))
    (hm0 : 0 ≤ tr.time m) (hmb : tr.time m ≤ horizon)
    (hm : ∀ k < m, tr.time k ≤ tr.time m) (hz : z ∈ H (tr.time m))
    (hheld : ∀ B ∈ (tr.state x i).fg.tree,
      (tr.state z m).fg.hmax ≤ ((tr.state x i).fg.σ B.root).h →
        B ∈ (tr.state z m).fg.tree)
    (hF : (tr.state z m).fg.hj < ((tr.state x i).fg.σ (tr.state x i).fg.J.root).h →
      (tr.state x i).fg.Anc (tr.state z m).fg.F (tr.state x i).fg.J) :
    frameKey A (tr.state x i).fg ≤ frameKey A (tr.state z m).fg := by
  have cx := G.cache x i _ hi0 hib hi hx
  have cz := G.cache z m _ hm0 hmb hm hz
  apply frameKey_lag_with cx.2.2.2.2.2.1 ?_ ?_ cz.2.2.2.2.1
    (G.hj_lt_hmax z m _ hm0 hmb hm hz) ?_ ?_ hheld hF
    (G.jmax z m _ hm0 hmb hm hz)
  · obtain ⟨B, hB, hBJ, hBh⟩ := cx.2.2.2.1
    refine ⟨cx.2.1, B, hB, hBJ, hBh, ?_, ?_⟩
    · rw [← hBh]
      exact (G.chain x i _ hi0 hib hi hx B hB).2.1
    · obtain ⟨X, hX, hXr, hXB⟩ := (G.entry x i _ hi0 hib hi hx B hB).2.2
      have he : X = (tr.state x i).fg.J := by
        exact hcoh.1
          ⟨x, i, tr.time i, hi0, hi, hx, hX⟩
          ⟨x, i, tr.time i, hi0, hi, hx, cx.2.1⟩ (hXr.trans hBJ)
      rwa [he] at hXB
  · rcases G.J_self_entry x i _ hi0 hib hi hx with ⟨he, hh⟩ | he
    · exact Or.inl ⟨congrArg (·.root) he, hh⟩
    · exact Or.inr he.1
  · intro B hBz hBx
    exact G.shared_state z m _ x i _ hm0 hmb hm hz hi0 hib hi hx B hBz hBx
  · intro B C hBC hC
    apply G.lift_anc z m _ hm0 hmb hm hz B C _ hC
    exact hBC.mono (fun W hW => ⟨x, i, tr.time i, hi0, hi, hx, hW⟩)

end Consensus.Goldilocks.Generic
end
