module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.LeftReplay
public import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.HealingRounds
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.MicroAuthentication
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedTrace
import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.ClientStep
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.FG.Execution

public section

/-! # Native signed frontier rows

Actual cache replays supply held payload rows at each strictly lower positive
height. Only configurations feeding an actual replay step need a quorum budget.
Signing cuts are bounded by their real engine event, not by their cut index.
-/

namespace Consensus.Goldilocks.Dynasty
open Shape Goldilocks.AsChainShape ProtocolBlocks

set_option backward.isDefEq.respectTransparency false in
private theorem native_cache_boundary_row {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (P : ∀ n, PolicyConfig n)
    (run : (WSys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hn : 1 ≤ Fintype.card V) (hv : run.2.ExecutionValid)
    (hb : Valset.HorizonBudget _ (AsChainShape.interface S P) run)
    (y : Fin (Fintype.card V)) (k : Nat) (t : Time) (ht : 0 ≤ t)
    (hk : ∀ q < k, (Simulation.nativeTrace S (fun n => (P n).toFGPolicy) run.2 hn).time q ≤ t)
    (hy : run.2.key y ∉ run.2.faultyAt t) (root : Nat)
    {h : Nat} (h1 : 1 ≤ h)
    (hh : h < (((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y k).fg.σ root).h) :
    ∃ W ∈ ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y k).fg.tree,
      ∃ a ∈ W.fgPayload, run.2.key a.val ∉ run.2.faultyAt run.2.horizon ∧ a.h = h := by
  let st := ((Simulation.nativeTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y k).fg
  let gp : FGParams := { (S.params (Model.pubOf run.1) hn).toParams.fg with
      registry := policyRegistry (P (Fintype.card V)).toFGPolicy }
  let exe := FGExecution.dynasty gp
  have hr := Simulation.nativeTrace_store_reachable S (fun n => (P n).toFGPolicy) run.2 hn y k
  have replay : exe.replay ((st.chains root).map (Store.blockView AsChainShape.encodeAC)) =
      some (st.chainState root) :=
    (FGExecution.dynasty_replay _ _).trans (Store.chains_replay hr root)
  have held : ∀ b ∈ (st.chains root).map (Store.blockView AsChainShape.encodeAC),
      ∃ W ∈ ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y k).fg.tree,
        Store.blockView AsChainShape.encodeAC W = b := by
    intro b hb
    obtain ⟨W, hW, rfl⟩ := List.mem_map.mp hb
    refine ⟨W, ?_, rfl⟩
    rw [projectedTrace_state, Simulation.project_eq]
    exact Store.chains_mem hr root W hW
  have budget : ∀ d b s, d ++ [b] <+: (st.chains root).map (Store.blockView AsChainShape.encodeAC) →
      exe.replay d = some s →
      ∀ Q, ((QuorumFamily.installed _).model (exe.index s)).Q Q →
        ∃ v ∈ Q, run.2.key v ∉ run.2.faultyAt run.2.horizon := by
    intro d b s hp hs Q hQ
    apply native_step_prefix_honest S P run hn hv hb y k t ht hk hy
      (chain := (st.chains root).map (Store.blockView AsChainShape.encodeAC))
      (pre := d) (b := b) ?_ ?_ hp ?_ held Q hQ
    · rw (config := { transparency := .default }) [← FGExecution.dynasty_replay gp _, replay]
      rfl
    · exact (FGExecution.dynasty_replay gp d).symm.trans hs
    · exact Store.parentLinked_of_linked _ (Store.chains_linked hr root)
  obtain ⟨b, hb, a, ha, hav, hah⟩ := Generic.honest_row_below_replay_with exe
    {v | run.2.key v ∉ run.2.faultyAt run.2.horizon} replay budget h1 (by
      rw [projectedTrace_state, Simulation.project_eq] at hh
      exact hh)
  obtain ⟨W, hW, rfl⟩ := held b hb
  exact ⟨W, hW, a, ha, hav, hah⟩

set_option backward.isDefEq.respectTransparency false in
private theorem native_hmax_boundary_row {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (P : ∀ n, PolicyConfig n)
    (run : (WSys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hn : 1 ≤ Fintype.card V) (hv : run.2.ExecutionValid)
    (hb : Valset.HorizonBudget _ (AsChainShape.interface S P) run)
    (y : Fin (Fintype.card V)) (k : Nat) (t : Time) (ht : 0 ≤ t)
    (hk : ∀ q < k, (Simulation.nativeTrace S (fun n => (P n).toFGPolicy) run.2 hn).time q ≤ t)
    (hy : run.2.key y ∉ run.2.faultyAt t)
    {h : Nat} (h1 : 1 ≤ h)
    (hh : h < ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y k).fg.hmax) :
    ∃ W ∈ ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y k).fg.tree,
      ∃ a ∈ W.fgPayload, run.2.key a.val ∉ run.2.faultyAt run.2.horizon ∧ a.h = h := by
  have hr := Simulation.nativeTrace_store_reachable S (fun n => (P n).toFGPolicy) run.2 hn y k
  obtain ⟨_, _, _, _, _, ⟨C, hC, hc⟩, _⟩ := Store.cache_invariants hr
  apply native_cache_boundary_row S P run hn hv hb y k t ht hk hy C.root h1
  rw [projectedTrace_state, Simulation.project_eq, hc]
  rw [projectedTrace_state, Simulation.project_eq] at hh
  exact hh

set_option backward.isDefEq.respectTransparency false in
private theorem native_sign_height {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (P : ∀ n, PolicyConfig n)
    (run : (WSys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hn : 1 ≤ Fintype.card V)
    {y : Fin (Fintype.card V)} {k : Nat} {a : FG.Att (Fintype.card V)}
    (hs : (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).SignAt y k a) :
    ∃ root, a.h =
      (((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y k).fg.σ root).h := by
  obtain ⟨C, hc⟩ := hs
  have hcn := (projectedTrace_callAt S (fun n => (P n).toFGPolicy) run.2 hn _ _ _).mp hc
  have hfg := (Simulation.nativeFGTrace_callAt S (fun n => (P n).toFGPolicy) run.2 hn
    y k (.attest C (some a))).mpr hcn
  have hl := Simulation.nativeFGTrace_exec S (fun n => (P n).toFGPolicy) run.2 hn hfg.2
  rw [hfg.1, Simulation.nativeFGTrace_state] at hl
  change _ ∧ _ at hl
  cases he :
      (((Simulation.nativeTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y k).fg.toStore.attest
      ((Simulation.nativeTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y k).record y C) with
  | none => simp only [he] at hl; cases hl.2.1
  | some ar =>
    obtain ⟨b, rec⟩ := ar
    simp only [he, Option.some.injEq] at hl
    obtain ⟨rfl, _⟩ := hl.2
    have hh := (FG.Record.createAtt_some he).2.2.1
    refine ⟨(((Simulation.nativeTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y k).fg.σ
      C.root).Th, ?_⟩
    rw [projectedTrace_state, Simulation.project_eq]
    exact hh

set_option backward.isDefEq.respectTransparency false in
/-- A real signature above a positive boundary supplies an actual held row at
that boundary, honest both at the reference time and at this signing cut. -/
theorem native_signed_boundary_row {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (P : ∀ n, PolicyConfig n)
    (run : (WSys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hn : 1 ≤ Fintype.card V) (hv : run.2.ExecutionValid)
    (hb : Valset.HorizonBudget _ (AsChainShape.interface S P) run)
    (z : Time) (hz : z ≤ run.2.horizon) {h : Nat} (h1 : 1 ≤ h)
    {y : Fin (Fintype.card V)} {k : Nat} {att : FG.Att (Fintype.card V)}
    (hy : run.2.key y ∉ run.2.faultyAt
      (max z ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time k)))
    (hs : (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).SignAt y k att)
    (hh : h < att.h) :
    ∃ W ∈ ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y k).fg.tree,
      ∃ a ∈ W.fgPayload, run.2.key a.val ∉ run.2.faultyAt
        (max z ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time k)) ∧ a.h = h := by
  obtain ⟨root, he⟩ := native_sign_height S P run hn hs
  obtain ⟨C, hc⟩ := hs
  have hcn := (projectedTrace_callAt S (fun n => (P n).toFGPolicy) run.2 hn _ _ _).mp hc
  have haw := Simulation.nativeTrace_awake_of_call S (fun n => (P n).toFGPolicy) run.2 hn hv hcn
  rw [Simulation.nativeTrace_awake_iff] at haw
  have ht := Simulation.nativeTrace_time_nonneg S (fun n => (P n).toFGPolicy) run.2 hn hv k
  have hm := Simulation.nativeTrace_time_mono S (fun n => (P n).toFGPolicy) run.2 hn hv
  have hy' : run.2.key y ∉ run.2.faultyAt
      ((Simulation.nativeTrace S (fun n => (P n).toFGPolicy) run.2 hn).time k) := by
    rw [projectedTrace_time] at hy
    exact fun hf => hy (run.2.faultyAt_mono (le_max_right _ _) hf)
  obtain ⟨W, hW, a, ha, hav, hah⟩ := native_cache_boundary_row S P run hn hv hb y k _ ht
    (fun q hq => hm hq.le) hy' root h1 (by rwa [← he])
  refine ⟨W, hW, a, ha, ?_, hah⟩
  intro hf
  apply hav
  apply run.2.faultyAt_mono ?_ hf
  rw [projectedTrace_time]
  exact max_le hz haw.2.2

set_option backward.isDefEq.respectTransparency false in
/-- A high native frontier supplies an actual held row at the positive boundary.
The observation is bounded, but no constant registry or stock replay is used. -/
theorem native_frontier_boundary_row {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (P : ∀ n, PolicyConfig n)
    (run : (WSys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hn : 1 ≤ Fintype.card V) (hv : run.2.ExecutionValid)
    (hb : Valset.HorizonBudget _ (AsChainShape.interface S P) run)
    (z : Time) (hz : z ≤ run.2.horizon) {h : Nat} (h1 : 1 ≤ h)
    {y : Fin (Fintype.card V)} {k : Nat}
    (hy : run.2.key y ∉ run.2.faultyAt
      ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time k))
    (hk : ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time k) ≤ run.2.horizon)
    (hh : h < ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y k).fg.hmax) :
    ∃ W ∈ ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y k).fg.tree,
      ∃ a ∈ W.fgPayload, run.2.key a.val ∉ run.2.faultyAt
        (max z ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time k)) ∧ a.h = h := by
  have ht := Simulation.nativeTrace_time_nonneg S (fun n => (P n).toFGPolicy) run.2 hn hv k
  have hm := Simulation.nativeTrace_time_mono S (fun n => (P n).toFGPolicy) run.2 hn hv
  rw [projectedTrace_time] at hy
  obtain ⟨W, hW, a, ha, hav, hah⟩ := native_hmax_boundary_row S P run hn hv hb y k _ ht
    (fun q hq => hm hq.le) hy h1 hh
  exact ⟨W, hW, a, ha, fun hf => hav (run.2.faultyAt_mono (max_le hz hk) hf), hah⟩

end Consensus.Goldilocks.Dynasty
end
