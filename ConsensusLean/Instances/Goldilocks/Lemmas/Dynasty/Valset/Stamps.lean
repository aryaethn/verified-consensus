module
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Dynasty.Valset
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.Reads
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Binding.Targets
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Binding.Reads
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.EngineReadPoint
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.MicroProposer
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedFGRun
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedClock
import ConsensusLean.Lemmas.Problem.Valset.Stamps
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # Faithful canonical stamps of the dynasty instance

A held block was admitted at an earlier cut of its holder, not from a future slot, so its slot
time is at most the holder's clock and hence at most the read's cut time. With the configured
epoch formula `epochOf s = 4 s / E`, the slot grid `slotTime s = 4 ΔAC s` and the genesis
anchoring of stored chains, the generic `Valset.faithful_stamps_of_binding` gives faithful
stamps on every valid run without a hash collision. -/

public section
namespace Consensus.Goldilocks.Dynasty

open Shape Goldilocks.AsChainShape Dynasty.Simulation
open Consensus.Model (pubOf)

section Store
variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (P : ∀ n, Valset.FGPolicy n)
  (rho : Model.Run (compiled (AsChainShape.goldilocks S P)) E)
  (hn : 1 ≤ Fintype.card V)

/-- **No future block in a store.** Every block held by a node is from a slot whose start
is at most the node's clock: it was admitted at an earlier cut of the node, at a clock at
most the current one, and admission refuses future slots. -/
theorem stored_slotTime_le_now (hv : rho.ExecutionValid) (v : V) {i : Nat}
    (hi : i ≤ rho.events.length) {B : Blk (S.params (pubOf E) hn)}
    (hB : B ∈ (stateAt S P rho hn v i).fg.toStore.tree) :
    (S.params (pubOf E) hn).toParams.slotTime B.slot ≤ (stateAt S P rho hn v i).envelope.now := by
  have hnow := (now_bounds_cut S P rho hn hv v hi).1
  by_cases hg : B.root = (S.params (pubOf E) hn).genesisRoot
  · obtain ⟨-, hU, hG⟩ := Store.tree_coherent (engine_reachable S P rho hn v i)
    obtain rfl := hU.1 hB hG hg
    change (S.params (pubOf E) hn).toParams.slotTime 0 ≤ _
    rw [(S.params (pubOf E) hn).toParams.slotTime_zero]
    exact hnow
  obtain ⟨q, -, hread, -, hstate, -⟩ := native_engine_read_point S P rho hn hv (v := v) hi
  have hBq : B ∈ ((nativeTrace S P rho hn).state (rho.ownKey v)
      (nativeCutMap S P rho hn q)).fg.toStore.tree := by
    have h := congrArg Goldilocks.NodeState.fg hstate
    rw [projectedTrace_state, project_eq, project_eq] at h
    dsimp only at h
    rw [h]
    exact hB
  obtain ⟨j, hj, hcall⟩ := nativeTrace_held_origin S P rho hn _ _ hBq hg
  have hslot := (nativeTrace_cutStepWith S P rho hn hcall.2).1
  have htj : (nativeTrace S P rho hn).time j ≤ (stateAt S P rho hn v i).envelope.now := by
    have := hread.1 j hj
    rwa [projectedTrace_time] at this
  have hj0 : 0 ≤ (nativeTrace S P rho hn).time j := nativeTrace_time_nonneg S P rho hn hv j
  have hspec : (S.params (pubOf E) hn).toParams.slotTime
      ((S.params (pubOf E) hn).toParams.slotOf ((nativeTrace S P rho hn).time j)) ≤
        (nativeTrace S P rho hn).time j :=
    Nat.findGreatest_spec (P := fun s => (S.params (pubOf E) hn).toParams.slotTime s ≤
      (nativeTrace S P rho hn).time j) (Nat.zero_le _)
      (by rw [(S.params (pubOf E) hn).toParams.slotTime_zero]; exact hj0)
  exact ((S.params (pubOf E) hn).toParams.slotTime_strictMono.monotone hslot).trans
    (hspec.trans htj)

end Store

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The first block of a read is a child of genesis. -/
private theorem read_head_parent (S : Setup) (P : ∀ n, PolicyConfig n)
    (r : (Sys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hv : r.2.ExecutionValid) (hcol : ¬ r.2.HashCollision)
    (g : Out) (v : V) (i : Nat) (hi : i ≤ r.2.events.length) :
    ∀ x ∈ ((AsChainShape.interface S P).readChain r g v i).head?,
      (AsChainShape.decoder S P r).parent x = S.genesisRoot := by
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  let Q := fun n => (P n).toFGPolicy
  obtain ⟨B, _, _, hroots⟩ := Binding.read_stored S Q r hn g v i
  have hs := engine_reachable S Q r.2 hn v i
  have hl := Store.parentLinked_of_linked AsChainShape.encodeAC (Store.chains_linked hs B.root)
  change ∀ x ∈ (AsChainShape.readChain S Q r g v i).head?, _
  rw [hroots]
  intro x hx
  cases hc : ((stateAt S Q r.2 hn v i).fg.chains B.root) with
  | nil => simp [hc] at hx
  | cons X rest =>
    rw [hc] at hx hl
    simp only [List.map_cons, List.head?_cons, Option.mem_def, Option.some.injEq] at hx
    subst hx
    have he := Binding.heldBlock_chain S Q r hn hv hcol v i hi B.root
      (B := X) (by
        change X ∈ (stateAt S Q r.2 hn v i).fg.chains B.root
        rw [hc]; exact List.mem_cons_self)
    have hX := hl.1
    dsimp only [Q] at he
    simp only [Store.blockView, Block.fgView] at hX
    simp only [AsChainShape.decoder, dite_eq_left hn, he, Option.bind_some]
    exact hX

/-- **Faithful stamps of the dynasty instance**, on every valid run without a hash
collision, for a supported policy under the dynamic premises. -/
theorem faithful_stamps (S : Setup) (A : ContractAssumptions S)
    (cfg : AsChainShape.AdapterConfig V) (C : Valset.Advertisement V)
    (K : DynamicContract S A) (H : DynamicPremises S A V cfg C K)
    (M : Valset.Policy (Valset.Slot V)) (hM : M ∈ C.supports)
    (r : (Sys (AsChainShape.goldilocks S (fun n => (cfg.policies M n).toFGPolicy)) V).Run)
    (hv : r.2.ExecutionValid) (hcol : ¬ r.2.HashCollision) :
    Valset.FaithfulStamps _ (AsChainShape.interface S (cfg.policies M)) K.service r := by
  obtain ⟨B, hB⟩ := Binding.execution_binding S A V cfg C K H M hM
  have hdec : B.decoder = AsChainShape.decoder S (cfg.policies M) :=
    congrArg Valset.ExecutionData.decoder hB
  have htime : B.blockTime = AsChainShape.blockTime S (cfg.policies M) :=
    congrArg Valset.ExecutionData.blockTime hB
  have hact : B.actualBlock = (AsChainShape.execution S cfg M).actualBlock :=
    congrArg Valset.ExecutionData.actualBlock hB
  let Q := fun n => (cfg.policies M n).toFGPolicy
  refine Valset.faithful_stamps_of_binding B K.service r ⟨hv, hcol⟩
    (fun _ _ _ _ => rfl) ?_ ?_ ?_ ?_
  · -- the epoch of a block's slot contains its slot time
    intro root hroot
    rw [hact] at hroot
    obtain ⟨hn, -⟩ := hroot
    rw [hdec, htime]
    simp only [AsChainShape.blockTime, dite_eq_left hn]
    rw [show (AsChainShape.decoder S (cfg.policies M) r).epochOf =
      (cfg.policies M (Fintype.card V)).epochOf from rfl, H.epoch M hM]
    change (_ : Time) * r.1.ΔAC ≤ _ ∧ _ < (_ : Time) * r.1.ΔAC
    have hΔ := r.1.ΔAC_pos
    have hE := K.service.epochDuration_pos
    set s := (AsChainShape.decoder S (cfg.policies M) r).slot root
    set E := K.service.epochDuration
    have h1 : 4 * s / E * E ≤ 4 * s := Nat.div_mul_le_self _ _
    have h2 : 4 * s < (4 * s / E + 1) * E := by
      rw [Nat.add_mul, one_mul]
      exact Nat.lt_div_mul_add hE
    have h1' : ((4 * s / E * E : Nat) : Time) ≤ 4 * (s : Time) := by exact_mod_cast h1
    have h2' : 4 * (s : Time) < (((4 * s / E + 1) * E : Nat) : Time) := by exact_mod_cast h2
    constructor <;> nlinarith
  · rw [hdec]
    exact Binding.epoch_mono S A cfg C K H M hM
  · intro g v i hi _
    rw [hdec]
    exact read_head_parent S (cfg.policies M) r hv hcol g v i hi
  · intro g v i hi _ root hroot
    have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
    obtain ⟨X, hX, -, hroots⟩ := Binding.read_stored S Q r hn g v i
    change root ∈ AsChainShape.readChain S Q r g v i at hroot
    rw [hroots] at hroot
    obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hroot
    have he := Binding.heldBlock_chain S Q r hn hv hcol v i hi X.root hY
    dsimp only [Q] at he
    have hs := engine_reachable S Q r.2 hn v i
    have hYt := Store.chains_mem hs X.root Y hY
    rw [htime]
    simp only [AsChainShape.blockTime, dite_eq_left hn]
    change (S.params (pubOf r.1) hn).toParams.slotTime
      ((AsChainShape.decoder S (cfg.policies M) r).slot Y.root) ≤ _
    simp only [AsChainShape.decoder, dite_eq_left hn, he, Option.map_some, Option.getD_some]
    exact (stored_slotTime_le_now S Q r.2 hn hv v hi hYt).trans
      (now_bounds_cut S Q r.2 hn hv v hi).2

end Consensus.Goldilocks.Dynasty
end
