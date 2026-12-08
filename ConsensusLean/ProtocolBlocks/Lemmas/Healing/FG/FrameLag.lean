module
public import ConsensusLean.Instances.Goldilocks.Spec.Node.State
public import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Geo
public import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.StoreCache
public import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.CutStore
public import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Cache
public import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Quorum

/-! Mirrors reusable declarations from the Goldilocks `Lemmas` tree:
* `Healing/M1/FrameLagCore.lean`
* `Healing/Settle.lean` (the private ancestry helper below)
-/

public section

namespace Consensus.ProtocolBlocks

open Consensus.Goldilocks

section

variable {P : Goldilocks.Params} {A : NodeAC P}

private theorem mem_of_anc {st : Store P A.Payload} {X Y : NodeBlock P A.Payload}
    (h : st.Anc X Y) (hY : Y ∈ st.tree) : X ∈ st.tree := by
  induction h with
  | refl => exact hY
  | tail _ hp ih => exact ih hp.1

open Classical in
/-- **The key lag of a relay**, for the milestone key `2·h_max + [h_max = h_j + 1]`
(`Generic.frameKey`): only the maximum-height and `J` carriers are needed. -/
theorem key_le_of_relay {acp₀ : A.Payload} {stx stz : Store P A.Payload}
    (hRx : stx.Reachable acp₀) (hRz : stz.Reachable acp₀)
    {U : Set (NodeBlock P A.Payload)} (hU : Coherent U)
    (hsubx : stx.tree ⊆ U) (hsubz : stz.tree ⊆ U) {V : Set (Fin P.n)}
    (hV : Vᶜ.ncard < 2 * P.fg.q - P.n)
    (hsafe : ∀ a b, (∃ Y ∈ stz.tree, a ∈ Y.fgPayload) →
      (∃ Y ∈ stx.tree, b ∈ Y.fgPayload) → a.val ∈ V → ¬ FG.slashable a b)
    (hancz : ∀ A C, Anc U A C → C ∈ stz.tree → stz.Anc A C)
    (hheld : ∀ B ∈ stx.tree, stz.hmax ≤ (stx.σ B.root).h → B ∈ stz.tree) :
    2 * stx.hmax + (if stx.hmax = stx.hj + 1 then 1 else 0) ≤
      2 * stz.hmax + (if stz.hmax = stz.hj + 1 then 1 else 0) := by
  classical
  obtain ⟨-, hJx, -, ⟨Bj, hBj, hBjJ, hBjhj⟩, -, ⟨Bh, hBh, hBhh⟩, -⟩ :=
    Store.cache_invariants _ _ _ _ hRx
  obtain ⟨-, -, -, -, hgez, -, -⟩ := Store.cache_invariants _ _ _ _ hRz
  by_cases hlt : stx.hmax < stz.hmax
  · split_ifs <;> omega
  have hσ : ∀ {B : NodeBlock P A.Payload}, B ∈ stz.tree → B ∈ stx.tree →
      stz.σ B.root = stx.σ B.root :=
    fun hBz hBx => σ_eq_of_mem hRz hRx hU.1 hsubz hsubx hBz hBx
  have hBhz := hheld Bh hBh (by omega)
  have heq : stz.hmax = stx.hmax := by
    have := hgez Bh hBhz
    rw [hσ hBhz hBh] at this
    omega
  have hjz := hj_lt_hmax_of_reachable hRz
  have htop : stx.hmax = stx.hj + 1 → stz.hmax = stz.hj + 1 := by
    intro htx
    have hBjh := hj_lt_h hRx hBj
    have hBjz := hheld Bj hBj (by omega)
    obtain ⟨E, hE, hEr, hEB, hentry⟩ := Goldilocks.Store.J_entry_hj P A.Payload hRx hBj
    obtain rfl : E = stx.J := hU.1 (hsubx hE) (hsubx hJx) (hEr.trans hBjJ)
    have hJz : stx.J ∈ stz.tree := mem_of_anc (hancz _ _ (hEB.mono hsubx) hBjz) hBjz
    by_contra hn
    have hJh : stz.hj < (stx.σ stx.J.root).h := by
      rcases hentry with ⟨-, hzero⟩ | ⟨hh, -⟩ <;> omega
    have hFJ := hancz _ _ ((F_anc_of_hj_lt_of_safe hRz hRx hU hsubz hsubx
      hV hsafe hJx hJh).mono hsubx) hJz
    have hσj := hσ hBjz hBj
    have := (jMax_iff _).mp (jMax_of_reachable hRz) Bj hBjz _ hJz (by rw [hσj, hBjJ]) hFJ
    rw [hσj] at this
    omega
  split_ifs <;> omega

end

end Consensus.ProtocolBlocks

end
