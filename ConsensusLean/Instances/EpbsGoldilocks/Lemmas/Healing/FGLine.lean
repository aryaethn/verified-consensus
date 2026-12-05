module
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.NetService
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Protocol
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.LocalRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.TreeFrom
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Provenance.Provenance
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.LineViable
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.LineViableHead
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # The FG viability step of a line after the reset

If every honest FG attestation released before cut `k` above the reset height names a block
compatible with `P`, the FG store of every node at cut `k` keeps every block `W ⪯ P` above its
finalized tip at height at least the reset height plus one in its viable tree
(`fg_line_viable_step`). The store-level step is `ProtocolBlocks.mem_viableTree_of_line`; the
run supplies reachability, the fault bound of the healthy regime and, for each honest attestation
in a held block, its release by its signer before `k`. -/

namespace Consensus.EpbsGoldilocks

open Goldilocks Model Consensus.EpbsGoldilocks.Family FGProjection FGProjection.RunCuts
  FGProjection.Calls

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

/-- Every FG attestation above height `H` released before cut `k` by a node honest at the horizon
names, in every node's store at every cut, only blocks compatible with `P`. -/
def HonestTargetsOnLineBefore (r : (epbsSystem ep V).Run) (H : Nat)
    (P : Beacon (Fintype.card V)) (k : Nat) : Prop :=
  ∀ j < k, ∀ w t o, r.2.SendsAt w j t → o ∈ r.2.releasesAt j →
    r.2.point.HonestAt w r.2.horizon →
    ∀ a : Goldilocks.FG.Att (Fintype.card V), o.msg = .data (.fg a) → H < a.h →
      ∀ z i, i ≤ r.2.events.length → let st := (Reads.atCut r z i).node.fg
        ∀ X ∈ st.tree, X.root = a.T → ∀ Y ∈ st.tree, Y.root = P.root → st.Anc X Y ∨ st.Anc Y X

theorem honestTargetsOnLineBefore_iff {r : (epbsSystem ep V).Run} {H : Nat}
    {P : Beacon (Fintype.card V)} {k : Nat} : HonestTargetsOnLineBefore r H P k ↔
      ∀ j < k, ∀ w t o, r.2.SendsAt w j t → o ∈ r.2.releasesAt j →
        r.2.point.HonestAt w r.2.horizon →
        ∀ a : Goldilocks.FG.Att (Fintype.card V), o.msg = .data (.fg a) → H < a.h →
          ∀ z i, i ≤ r.2.events.length → let st := (Reads.atCut r z i).node.fg
            ∀ X ∈ st.tree, X.root = a.T → ∀ Y ∈ st.tree, Y.root = P.root →
              st.Anc X Y ∨ st.Anc Y X := Iff.rfl

variable {r : (epbsSystem ep V).Run}

/-- An honest attestation in a block of a node's store at cut `k` was released by its signer at
an event before `k`. -/
theorem held_att_released (hv : (epbsSystem ep V).Valid r) (hn : 0 < (pubOf r.1).n)
    {v : V} {k : Nat} {Y : Beacon (Fintype.card V)}
    (hY : Y ∈ (Reads.atCut r v k).node.fg.tree) {a : Goldilocks.FG.Att (Fintype.card V)}
    (ha : a ∈ Y.fgPayload) (hk : r.2.point.HonestAt (r.2.key a.val) r.2.horizon) :
    ∃ j < k, ∃ t x, r.2.SendsAt (r.2.key a.val) j t ∧ x ∈ r.2.releasesAt j ∧
      x.msg = .data (.fg a) := by
  obtain ⟨o, ho, x, hx, hxa, hxm⟩ :=
    ((treeFrom_stateBefore r.2 (hn' := hn) k v).prov hY).attestation ha
  have hsrc : Src r.2 v k x :=
    allParts_iff.mp ((held_iff.mp (held_stateBefore r.2 k v)).1 o ho) x hx
  have hon : ∀ e, r.2.key a.val ∉ r.2.faultyAt (evTime r.2 e) := fun e hf =>
    hk (r.2.faultyAt_mono (evTime_le_horizon r.2 hv e) hf)
  obtain ⟨j, hj, τ, O, hc, hxO, hτ⟩ : ∃ j < k, ∃ τ, ∃ O : Wire.Object (pubOf r.1).n,
      ((r.2.SendsAt v j τ ∧ O ∈ r.2.releasesAt j) ∨ r.2.events[j]? = some (.deliver v O τ)) ∧
        x ∈ O.parts ∧ evTime r.2 j = τ := by
    rcases (src_iff r.2).mp hsrc with ⟨j, hj, O, τ, he, hxO⟩ | ⟨j, hj, τ, hs, hxr⟩
    · exact ⟨j, hj, τ, O, Or.inr he, hxO, evTime_of he⟩
    · exact ⟨j, hj, τ, x, Or.inl ⟨hs, hxr⟩, Model.Obj.Contains.refl x, sendsAt_time r.2 hs⟩
  obtain ⟨j', hj', t', hs', hx'⟩ :=
    signed_part_released r.2 hv hc hxO hxa (hτ ▸ hon j)
  exact ⟨j', by omega, t', x, hs', hx', hxm⟩

/-- **The FG viability step.** If every honest FG attestation released before cut `k` above the
reset height names only blocks compatible with `P`, then at cut `k` the FG store of every node
honest then keeps every `W ⪯ P` above its finalized tip, at height at least the reset height plus
one, in its viable tree. -/
theorem fg_line_viable_step (hv : (epbsSystem ep V).Valid r) {g a : Time} {u : Nat} {z : Time}
    (hD : DrainedAt ep r g a u z) {P : Beacon (Fintype.card V)} (_hP : P ∈ HonestBlocks r)
    (k : Nat) (hk : k ≤ r.2.events.length)
    (hT : HonestTargetsOnLineBefore r (resetHeight r g) P k) :
    ∀ v, r.2.point.HonestAt v (r.2.cutTime k) →
      let st := (Reads.atCut r v k).node.fg
      ∀ W ∈ st.tree, st.Anc st.F W → st.Anc W P → resetHeight r g + 1 ≤ (st.σ W.root).h →
        W ∈ st.toFrame.viableTree st.tree := by
  intro v _ st W hW hF hWP hh
  have hn : 0 < (pubOf r.1).n := Fintype.card_pos_iff.mpr ⟨v⟩
  -- the store is reachable
  have hr : (Reads.atCut r v k).node.fg.Reachable (epbsAC (sp ep r.1 hn)).genesisPayload := by
    have h := fg_reachable r.2 hn (r.2.ownKey v) (offs r.2 hn k)
    change ((runTrace r.2 hn).projFG.state (r.2.ownKey v) (offs r.2 hn k)).1.Reachable _ at h
    rw [state_offs r.2 hn hk, show r.2.key (r.2.ownKey v) = v from
      r.2.key.apply_symm_apply v] at h
    exact h
  -- fewer than `q` validators are faulty at the horizon
  let Hs : Set (Fin (Fintype.card V)) := {x | r.2.point.HonestAt (r.2.key x) r.2.horizon}
  have hq : Hsᶜ.ncard < (Family.params (Reads.atCut r v k)).toParams.fg.q := by
    have he : Hsᶜ = r.2.key ⁻¹' (↑(r.2.point.faultyAt r.2.horizon) : Set V) := by
      ext x
      simp [Hs, EnvPoint.HonestAt]
    have hc : Hsᶜ.ncard = r.2.point.faultCount r.2.horizon := by
      rw [he, Set.ncard_preimage_of_injective_subset_range r.2.key.injective,
        Set.ncard_coe_finset]
      · rfl
      · rw [r.2.key.surjective.range_eq]
        exact Set.subset_univ _
    have hf : (r.2.point.faultCount r.2.horizon : ℚ) < 1 / 3 * Fintype.card V :=
      hD.2.2.1.2.1.1
    have hf' : 3 * r.2.point.faultCount r.2.horizon < Fintype.card V := by
      exact_mod_cast (show (3 : ℚ) * r.2.point.faultCount r.2.horizon < Fintype.card V by
        linarith only [hf])
    rw [hc]
    change r.2.point.faultCount r.2.horizon < (2 * Fintype.card V + 2) / 3
    omega
  have hPt : P ∈ (Reads.atCut r v k).node.fg.tree := by
    rcases Relation.ReflTransGen.cases_tail hWP with he | ⟨_, _, hp⟩
    · exact he ▸ hW
    · exact hp.2.1
  refine ProtocolBlocks.mem_viableTree_of_line hr hq (resetHeight r g) (Pb := P)
    (fun Y hY a ha haH hH E hE hEr => ?_) hW hF hWP hh
  obtain ⟨j, hj, t, x, hs, hx, hxm⟩ := held_att_released hv hn hY ha haH
  exact hT j hj _ t x hs hx haH a hxm hH v k hk E hE hEr P hPt rfl


/-- **The FG viable-head step** (`fg_line_viable_step` for `P` itself): under the same honest-target
premise, at cut `k` the FG store of every node honest then, holding `P` above its finalized tip at
height at least the reset height plus one and no block more than one slot above `P`, has `P` among
its viable heads (`ProtocolBlocks.mem_viableHeads_of_line_top`). -/
theorem fg_line_viableHead_step (hv : (epbsSystem ep V).Valid r) {g a : Time} {u : Nat} {z : Time}
    (hD : DrainedAt ep r g a u z) {P : Beacon (Fintype.card V)} (_hP : P ∈ HonestBlocks r)
    (k : Nat) (hk : k ≤ r.2.events.length)
    (hT : HonestTargetsOnLineBefore r (resetHeight r g) P k) :
    ∀ v, r.2.point.HonestAt v (r.2.cutTime k) →
      let st := (Reads.atCut r v k).node.fg
      P ∈ st.tree → st.Anc st.F P → resetHeight r g + 1 ≤ (st.σ P.root).h →
        (∀ Y ∈ st.tree, Y.slot ≤ P.slot + 1) → P ∈ st.toFrame.viableHeads := by
  intro v _ st hPt hF hh hslot
  have hn : 0 < (pubOf r.1).n := Fintype.card_pos_iff.mpr ⟨v⟩
  -- the store is reachable
  have hr : (Reads.atCut r v k).node.fg.Reachable (epbsAC (sp ep r.1 hn)).genesisPayload := by
    have h := fg_reachable r.2 hn (r.2.ownKey v) (offs r.2 hn k)
    change ((runTrace r.2 hn).projFG.state (r.2.ownKey v) (offs r.2 hn k)).1.Reachable _ at h
    rw [state_offs r.2 hn hk, show r.2.key (r.2.ownKey v) = v from
      r.2.key.apply_symm_apply v] at h
    exact h
  -- fewer than `q` validators are faulty at the horizon
  let Hs : Set (Fin (Fintype.card V)) := {x | r.2.point.HonestAt (r.2.key x) r.2.horizon}
  have hq : Hsᶜ.ncard < (Family.params (Reads.atCut r v k)).toParams.fg.q := by
    have he : Hsᶜ = r.2.key ⁻¹' (↑(r.2.point.faultyAt r.2.horizon) : Set V) := by
      ext x
      simp [Hs, EnvPoint.HonestAt]
    have hc : Hsᶜ.ncard = r.2.point.faultCount r.2.horizon := by
      rw [he, Set.ncard_preimage_of_injective_subset_range r.2.key.injective,
        Set.ncard_coe_finset]
      · rfl
      · rw [r.2.key.surjective.range_eq]
        exact Set.subset_univ _
    have hf : (r.2.point.faultCount r.2.horizon : ℚ) < 1 / 3 * Fintype.card V :=
      hD.2.2.1.2.1.1
    have hf' : 3 * r.2.point.faultCount r.2.horizon < Fintype.card V := by
      exact_mod_cast (show (3 : ℚ) * r.2.point.faultCount r.2.horizon < Fintype.card V by
        linarith only [hf])
    rw [hc]
    change r.2.point.faultCount r.2.horizon < (2 * Fintype.card V + 2) / 3
    omega
  refine ProtocolBlocks.mem_viableHeads_of_line_top hr hq (resetHeight r g) (B := P)
    (fun Y hY a ha haH hH E hE hEr => ?_) hPt hF hh hslot
  obtain ⟨j, hj, t, x, hs, hx, hxm⟩ := held_att_released hv hn hY ha haH
  exact hT j hj _ t x hs hx haH a hxm hH v k hk E hE hEr P hPt rfl

end Consensus.EpbsGoldilocks

end
