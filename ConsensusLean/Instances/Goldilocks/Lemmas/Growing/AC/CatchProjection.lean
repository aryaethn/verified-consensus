module
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Healing.Growing.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Settle
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Projection.Run

public section

/-! # Catch-up projection from trace facts

The projection uses only acceptance adjacency, finalized ancestry and frame agreement;
it does not require the stock node's transition law.
-/

namespace Consensus.Goldilocks

variable {P : Params} {A : NodeAC P} {tr : RunTrace A}
  {H : Time → Set (Fin P.n)} {g κ : Time}

/-- Project relay using only paired acceptance cuts and the actual reader frame. -/
theorem acRelayAt_of_trace (ha : Antitone H) (hm : Monotone tr.time)
    (hprev : ∀ {y i} {ℓ : ACLabel A} {B : A.Blk}, y ∈ H (tr.time i) →
      tr.CallAt y i (.ac ℓ) → ℓ.call = .block B →
      ∃ q, i = q + 1 ∧ tr.AcceptAt y q B ∧ tr.time q = tr.time i)
    (hnext : ∀ {y i B}, y ∈ H (tr.time i) → tr.AcceptAt y i B →
      ∃ ℓ : ACLabel A, tr.CallAt y (i + 1) (.ac ℓ) ∧ ℓ.call = .block B ∧
        tr.time (i + 1) = tr.time i)
    (hframe : ∀ {y i ℓ}, y ∈ H (tr.time i) → tr.projAC.CallAt y i ℓ →
      ℓ.frame.F = (tr.state y i).fg.F)
    {x y : Fin P.n} {i j : Nat} {B : A.Blk} {ℓ : ACLabel A} {σ : Time}
    (hx : x ∈ H (tr.time i)) (hacc : tr.projAC.AcceptAt x i B)
    (hy : y ∈ H (tr.time j)) (hc : tr.projAC.CallAt y j ℓ)
    (hanc : Anc (tr.HonestBlocksAt H) ℓ.frame.F B)
    (relay : ∀ k, tr.time k = tr.time i → x ∈ H (tr.time k) → tr.AcceptAt x k B →
      tr.IsCall y j → Anc (tr.HonestBlocksAt H) (tr.state y j).fg.F B →
      tr.BlockAcceptedBy y j σ B) :
    ∃ k ≤ j, tr.projAC.AcceptAt y k B ∧ tr.time k < tr.projAC.deadline y k σ := by
  obtain ⟨ℓ₀, hc₀, hb⟩ := hacc
  obtain ⟨q, _, hq, ht⟩ := hprev hx (Compose.projAC_callAt.mp hc₀) hb
  exact Compose.acRelay_of_acceptNext hc
    (relay q ht (ht ▸ hx) hq ⟨_, Compose.projAC_callAt.mp hc⟩ (hframe hy hc ▸ hanc))
    (fun _ hkj => hnext (ha (hm hkj) hy))

/-- Read a snapshot catch-up witness at any later observation. -/
theorem fgCatchAt_of_trace (ha : Antitone H)
    (hmono : ∀ {y i j}, y ∈ H (tr.time j) → i ≤ j →
      Anc (tr.HonestBlocksAt H) (tr.state y i).fg.F (tr.state y j).fg.F)
    (hc : Healing.Growing.CatchRun tr H g κ)
    {x y : Fin P.n} {i j : Nat} {B : A.Blk}
    (hx : x ∈ H (tr.time i)) (hi : tr.AcceptAt x i B) (hit : tr.time i < AC.gbar g)
    (hy : y ∈ H (tr.time j)) (hjt : AC.gbar g + κ ≤ tr.time j)
    (hF : Anc (tr.HonestBlocksAt H) (tr.state y j).fg.F B) :
    ∃ k < j, tr.AcceptAt y k B ∧ tr.time k < AC.gbar g + κ :=
  Healing.accept_before_snapshot hjt fun q hq hfirst =>
    hc x i B hx hi hit y q (ha hjt hy) hfirst ((hmono hy hq).trans hF)

/-- Project catch-up using the FG/AC acceptance pair and the reader's actual frame. -/
theorem acCatchAt_of_trace (ha : Antitone H) (hm : Monotone tr.time)
    (hmono : ∀ {y i j}, y ∈ H (tr.time j) → i ≤ j →
      Anc (tr.HonestBlocksAt H) (tr.state y i).fg.F (tr.state y j).fg.F)
    (hprev : ∀ {y i} {ℓ : ACLabel A} {B : A.Blk}, y ∈ H (tr.time i) →
      tr.CallAt y i (.ac ℓ) → ℓ.call = .block B →
      ∃ q, i = q + 1 ∧ tr.AcceptAt y q B ∧ tr.time q = tr.time i)
    (hnext : ∀ {y i B}, y ∈ H (tr.time i) → tr.AcceptAt y i B →
      ∃ ℓ : ACLabel A, tr.CallAt y (i + 1) (.ac ℓ) ∧ ℓ.call = .block B ∧
        tr.time (i + 1) = tr.time i)
    (hframe : ∀ {y i ℓ}, y ∈ H (tr.time i) → tr.projAC.CallAt y i ℓ →
      ℓ.frame.F = (tr.state y i).fg.F)
    (hc : Healing.Growing.CatchRun tr H g κ)
    {x y : Fin P.n} {i j : Nat} {B : A.Blk} {ℓ : ACLabel A}
    (hx : x ∈ H (tr.time i)) (hi : tr.projAC.AcceptAt x i B)
    (hit : tr.time i < AC.gbar g) (hy : y ∈ H (tr.time j))
    (hj : tr.projAC.CallAt y j ℓ) (hjt : AC.gbar g + κ ≤ tr.time j)
    (hF : Anc (tr.HonestBlocksAt H) ℓ.frame.F B) :
    ∃ k ≤ j, tr.projAC.AcceptAt y k B ∧ tr.time k < AC.gbar g + κ := by
  obtain ⟨ℓ₀, hc₀, hb⟩ := hi
  obtain ⟨q, _, hq, ht⟩ := hprev hx (Compose.projAC_callAt.mp hc₀) hb
  obtain ⟨k, hk, hak, hkt⟩ := fgCatchAt_of_trace ha hmono hc
    (ht ▸ hx) hq (ht ▸ hit) hy hjt (hframe hy hj ▸ hF)
  obtain ⟨ℓ', hc', hb', ht'⟩ := hnext (ha (hm hk.le) hy) hak
  exact ⟨k + 1, hk, ⟨ℓ', Compose.projAC_callAt.mpr hc', hb'⟩, ht'.symm ▸ hkt⟩

end Consensus.Goldilocks

end
