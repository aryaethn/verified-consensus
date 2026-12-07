module
public import ConsensusLean.Instances.Goldilocks.Dynasty.AsChainShape
public import ConsensusLean.Instances.Goldilocks.Dynasty.Statements

public section
namespace Consensus.Goldilocks.Dynasty.Binding
open Consensus

/-- Committed extraction retains every request, including repeated requests;
handoff entries do not invent transaction inputs. -/
theorem request_projection (D : Valset.Decoder) (roots : List Nat) :
    (roots.flatMap D.entries).filterMap Valset.requestTx =
      roots.flatMap (fun root => D.decode (D.input root)) := by
  induction roots with
  | nil => rfl
  | cons root rest ih =>
    simp only [List.flatMap_cons, List.filterMap_append, ih]
    congr 1
    simp only [Valset.Decoder.entries, List.filterMap_append, List.filterMap_map]
    simp [Valset.requestTx, Function.comp_def]

/-- Entry ownership is occurrence-indexed, even when roots or requests repeat. -/
theorem entryRoot_at (D : Valset.Decoder) (before after : List Nat) (root j genesis : Nat)
    (hj : j < (D.entries root).length) :
    AsChainShape.entryRoot D (before ++ root :: after)
      ((before.flatMap D.entries).length + j) genesis = root := by
  have hl : (before.flatMap fun r => List.replicate (D.entries r).length r).length =
      (before.flatMap D.entries).length := by
    simp only [List.length_flatMap, List.length_replicate]
  simp only [AsChainShape.entryRoot, List.flatMap_append, List.flatMap_cons,
    List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by omega), hl, Nat.add_sub_cancel_left,
    List.getElem?_append_left (by simpa using hj)]
  simp [hj]

/-- All three entry clocks select the owning block occurrence, not a
transaction-value lookup that could confuse repeated requests. -/
theorem entry_clocks {V : Type} [Fintype V] [DecidableEq V]
    (S : Goldilocks.AsChainShape.Setup) (P : ∀ n, PolicyConfig n)
    (r : (Shape.WSys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (before after : List Nat) (root j : Nat)
    (hj : j < ((AsChainShape.decoder S P r).entries root).length) :
    let I := AsChainShape.interface S P
    let E := AsChainShape.finalizedPrefix S (fun n => (P n).toFGPolicy) r root
    let k := (before.flatMap (AsChainShape.decoder S P r).entries).length + j
    I.entryTime r (before ++ root :: after) k = AsChainShape.blockTime S P r root ∧
    I.entryFinalizedEpoch r (before ++ root :: after) k =
      (AsChainShape.decoder S P r).epochOf
        ((AsChainShape.decoder S P r).slot (E.getLastD S.genesisRoot)) ∧
    I.entryFinalizedTime r (before ++ root :: after) k =
      AsChainShape.blockTime S P r (E.getLastD S.genesisRoot) := by
  dsimp only [AsChainShape.interface]
  rw [entryRoot_at _ _ _ _ _ _ hj]
  exact ⟨rfl, rfl, rfl⟩

/-- The public epoch formula supplies monotonicity of the configured clock;
an arbitrary slot-to-natural function need not have this property. -/
theorem epoch_mono {V : Type} [Fintype V] [DecidableEq V]
    (S : Goldilocks.AsChainShape.Setup) (A : Consensus.Goldilocks.ContractAssumptions S)
    (cfg : AsChainShape.AdapterConfig V) (C : Valset.Advertisement V)
    (K : DynamicContract S A) (H : DynamicPremises S A V cfg C K)
    (M : Valset.Policy (Valset.Slot V)) (hM : M ∈ C.supports) :
    Monotone (cfg.policies M (Fintype.card V)).epochOf := by
  intro a b hab
  rw [H.epoch M hM a, H.epoch M hM b]
  exact Nat.div_le_div_right (Nat.mul_le_mul_left 4 hab)

/-- Governing sources retain the adopted chain on every run. This identity
does not identify their replay logs with the global decoder's committed log. -/
theorem governing_chain {V : Type} [Fintype V] [DecidableEq V]
    (S : Goldilocks.AsChainShape.Setup) (P : ∀ n, PolicyConfig n)
    (r : (Shape.WSys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (v : V) (i : Nat) (s : Valset.Source V)
    (hs : s ∈ (AsChainShape.interface S P).governing r v i) :
    s.chain = (AsChainShape.interface S P).adoptedChain r v i := by
  classical
  change s ∈ AsChainShape.governing S _ r v i at hs
  unfold AsChainShape.governing at hs
  split at hs
  · obtain ⟨p, _, rfl⟩ := hs
    simp only [AsChainShape.reindexSource, AsChainShape.source]
    dsimp only [AsChainShape.interface, AsChainShape.engineReadouts]
    rw [dite_eq_left (by assumption)]
    exact List.map_map
  · exact False.elim hs

end Consensus.Goldilocks.Dynasty.Binding
end
