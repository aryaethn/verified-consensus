module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalWindowFacts
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Valset.HandoffLag
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalLaterAnchor
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.ReadAncestor
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedFinalWindow
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Binding.MarkerClocks
import ConsensusLean.ProtocolBlocks.Lemmas.FGDynasty.CleanWindow
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # On-chain fresh finality of final reads from two anchor windows

For a query `t` after heal, the window of the final query at `t` has a justified window
`a₁ < a₂ < a₃ ≤ B 3` on the replay of `B 3`'s chain, so the replay's finalized block at `a₃`
is `a₁`, after `B 0`, after `t` (`clean_window_finalized_slot`). The window of the final
query two slots after `B 3` starts with an honest proposal above `B 3`
(`final_later_proposal_above`) captured on the reader's finalized chain, so `B 3`'s whole
chain starts the reader's final read (`read_ancestor_captured`, `honest_shared_chain`).
The width is `4(X + 3·finalSlots)` delays and the reader latency `2L + 8`. -/

namespace Consensus.Goldilocks.Dynasty.FinalProgress
open Shape Goldilocks.AsChainShape
variable {S : Setup} {A : ContractAssumptions S} {V : Type} [Fintype V] [DecidableEq V]
  {cfg : AsChainShape.AdapterConfig V}

set_option backward.isDefEq.respectTransparency false in
/-- **On-chain fresh finality from anchor windows.** Given the anchor-window facts of every
final query, final reads after the latency `2L + 8` start with a height-advancing block,
at most the window width after the query, whose replay finalized block is after the query. -/
theorem on_chain_fresh_final_of_windows (C : Valset.Advertisement V) (K : DynamicContract S A)
    (windows : DynamicPremises S A V cfg C K → ∀ M ∈ C.supports,
      ∀ Q : FinalQueryAt S A V cfg M, FinalWindowFacts Q) :
    OnChainFreshFinal S A V cfg C K
      (fun idx => 4 * ((idx.1 : Nat) + 3 * A.finalSlots))
      (fun idx => 2 * contract_latency S A .final idx.1 + 8) := by
  rw [onChainFreshFinal_iff]
  intro H M hM gst idx r hv h
  by_cases hc : r.2.HashCollision
  · exact Or.inr hc
  left
  intro hn v i t hm hi hb hr
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have hΔ : (1 : Time) ≤ r.1.ΔAC := r.1.ΔAC_pos
  have hL : contract_latency S A .final idx.1 = 4 * ((idx.1 : Nat) + 3 * A.finalSlots) + 1 :=
    rfl
  have hfs : 2 ≤ A.finalSlots := by
    have := A.two_le_fgSlots
    simp only [ContractAssumptions.finalSlots, ContractAssumptions.fgDelay]
    omega
  change t + ((2 * contract_latency S A .final idx.1 + 8 : Nat) : Time) * r.1.ΔAC ≤
    r.2.cutTime i at hb
  rw [hL] at hb
  push_cast at hb
  have hX : (0 : Time) ≤ ((idx.1 : Nat) : Time) := Nat.cast_nonneg _
  have hF0 : (0 : Time) ≤ (A.finalSlots : Time) := Nat.cast_nonneg _
  have hcut : t ≤ r.2.cutTime i := by nlinarith
  have hhor : r.2.cutTime i ≤ r.2.horizon :=
    ((Model.sysOf_laws _ _ V).trace r hv).cutTime_le_horizon i hi
  -- the query at `t`
  let Q₁ : FinalQueryAt S A V cfg M :=
    { run := r, hn := hn, index := idx, gst := gst,
      query := t, stop := r.2.horizon, reader := v, cut := i, valid := hv,
      noCollision := hc, observationBudget := h.2.1, healthy := h.1, progress := h.2.2,
      stop_bounded := le_rfl, mature := hm, query_stop := hcut.trans hhor, cut_bound := hi,
      query_deadline := hcut, ready := hr, stop_eq := rfl,
      reserve := by
        change t + ((4 * ((idx.1 : Nat) + 3 * A.finalSlots) + 1 + 1 : Nat) : Time) * r.1.ΔAC ≤ _
        push_cast
        nlinarith }
  obtain ⟨a, start, B, q, ha, hd, hR0, hg0, hhigh, -, hwidth, y, j, hj, hhy, hB3y,
    q₁, m₁, m₂, m₃, a₁, a₂, a₃, u₁, w₁, u₂, w₂, u₃, w₃, hdec, h₁, tr₁, adv₁, h₂, tr₂, e₂, adv₂,
    j₂, h₃, tr₃, e₃, adv₃, j₃, hsl₁, hsl₃⟩ := (finalWindowFacts_iff Q₁).mp (windows H M hM Q₁)
  have hts (x : Nat) : Q₁.params.toParams.slotTime x = Q₁.params.ts x := by
    rw [Q₁.params.slotTime_eq]; rfl
  have tsadd (m k : Nat) : Q₁.params.ts (m + k : Nat) =
      Q₁.params.ts m + 4 * (k : Time) * Q₁.params.Δ := by
    simp only [AC.ACParams.ts]; push_cast; ring
  have hΔQ : Q₁.params.Δ = r.1.ΔAC := rfl
  obtain ⟨ho3, hs3, -, hd3, ht3, hp3⟩ := hd 3
  obtain ⟨-, hs0, hq0, -, ht0, -⟩ := hd 0
  simp only [Fin.val_zero, zero_mul, Nat.add_zero] at hs0
  have hs3' : (B 3).slot = (B 0).slot + 3 * A.finalSlots := by
    rw [hs3, hs0]; rfl
  have htB3 : Q₁.params.ts (B 3).slot =
      Q₁.params.ts (B 0).slot + 4 * ((3 * A.finalSlots : Nat) : Time) * Q₁.params.Δ := by
    rw [hs3', tsadd]
  -- the query two slots after `B 3`
  let t₂ := Q₁.params.ts ((B 3).slot + 2 : Nat)
  have ht₂ : t₂ = Q₁.params.ts (B 3).slot + 8 * Q₁.params.Δ := by
    change Q₁.params.ts ((B 3).slot + 2 : Nat) = _
    rw [tsadd]; push_cast; ring
  have hq0' : t < Q₁.params.ts (B 0).slot := by rw [← hts, ← ht0]; exact hq0
  have ht₂lo : t ≤ t₂ := by
    rw [ht₂, htB3]; push_cast; rw [hΔQ]; nlinarith
  have ht₂hi : t₂ + ((4 * ((idx.1 : Nat) + 3 * A.finalSlots) + 1 + 1 : Nat) : Time) * r.1.ΔAC ≤
      r.2.cutTime i := by
    rw [ht₂, htB3]
    change Q₁.params.ts (B 0).slot ≤ t + 4 * ((idx.1 : Nat) : Time) * Q₁.params.Δ at hwidth
    rw [hΔQ] at hwidth ⊢
    push_cast
    nlinarith
  have ht₂c : t₂ ≤ r.2.cutTime i := by
    have : (0 : Time) ≤ ((4 * ((idx.1 : Nat) + 3 * A.finalSlots) + 1 + 1 : Nat) : Time) *
        r.1.ΔAC := mul_nonneg (Nat.cast_nonneg _) (by linarith)
    linarith
  let Q₂ : FinalQueryAt S A V cfg M :=
    { run := r, hn := hn, index := idx, gst := gst,
      query := t₂, stop := r.2.horizon, reader := v, cut := i, valid := hv,
      noCollision := hc, observationBudget := h.2.1, healthy := h.1, progress := h.2.2,
      stop_bounded := le_rfl, mature := hm.trans ht₂lo, query_stop := ht₂c.trans hhor,
      cut_bound := hi, query_deadline := ht₂c, ready := hr, stop_eq := rfl, reserve := ht₂hi }
  obtain ⟨a', start', B', q', -, hd', -, -, -, hcap', -, -⟩ :=
    (finalWindowFacts_iff Q₂).mp (windows H M hM Q₂)
  obtain ⟨hoX, -, hqX, hdX, htX, hpX⟩ := hd' 0
  -- `B 3` is below the later window's captured first anchor
  have hux : (B 3).slot + 2 ≤ (B' 0).slot := by
    have h := hqX
    change t₂ < Q₂.trace.time (q' 0 + 1) at h
    rw [htX, hts] at h
    by_contra hn'
    have := (AC.ts_le_iff Q₁.params).mpr
      (show ((B' 0).slot : Int) ≤ (((B 3).slot + 2 : Nat) : Int) by exact_mod_cast (by omega))
    exact absurd h (not_lt.mpr this)
  obtain ⟨w, c, hw, hcb, hBw, hBh⟩ := hhigh 3
  have hR3 : Healing.drainTime Q₁.params a ≤ Q₁.params.ts (B 3).slot := by
    rw [htB3]; push_cast; rw [hΔQ]; nlinarith
  have hg3 : AC.gbar Q₁.gst + 4 * Q₁.params.Δ ≤ Q₁.params.ts (B 3).slot := by
    rw [htB3]; push_cast; rw [hΔQ] at hg0 ⊢; nlinarith
  have hz3 : Q₁.run.2.key (B 3).proposer ∉
      Q₁.run.2.faultyAt (Q₁.params.ts (B 3).slot + Q₁.params.Δ) := by
    have h := hp3.honest; rwa [hts] at h
  have hanc := final_later_proposal_above Q₂ ha hR3 hg3 rfl ho3 (by rw [ht3, hts]) hp3.designated
    hz3 hw hcb hBw hBh hpX hoX (by rw [htX, hts]) (by
      have h := hdX; rw [htX, hts] at h; rw [hΔQ] at h; linarith) hux
  -- hence `B 3` is on the reader's finalized chain
  have reader := final_reader_prefix Q₁
  have hpos3 : 0 < (B 3).slot := by rw [hs3']; omega
  have hcapR : B' 0 ∈ ((r.2.stateBefore i v).st.1 hn).fg.chains
      ((r.2.stateBefore i v).st.1 hn).fg.F.root := hcap'
  have hkv : r.2.key (r.2.key.symm v) = v := Equiv.apply_symm_apply _ _
  have hcap3 : B 3 ∈ ((r.2.stateBefore i v).st.1 hn).fg.chains
      ((r.2.stateBefore i v).st.1 hn).fg.F.root := by
    have h := Simulation.read_ancestor_captured S policy r hn hv hc
      (y := r.2.key.symm v) (r := i) (t := r.2.cutTime i)
      (Simulation.cutTime_nonneg S policy r hv i) reader.1 reader.2 hpos3
      (by simp only [Simulation.stateAt, hkv]; exact hcapR) hanc
    simpa only [Simulation.stateAt, hkv] using h
  -- the reader's finalized read starts with `B 3`'s chain, as held at the window's cut
  have hrv := Simulation.engine_reachable S policy r.2 hn v i
  have hFv := (Store.cache_invariants hrv).1
  have hB3v : B 3 ∈ ((r.2.stateBefore i v).st.1 hn).fg.toStore.tree :=
    Store.chains_mem hrv _ _ hcap3
  have hhv : r.2.point.HonestAt v (r.2.cutTime i) := by
    have h := reader.2
    change r.2.key (r.2.key.symm v) ∉ r.2.faultyAt (r.2.cutTime i) at h
    rwa [hkv] at h
  have hshare := Simulation.honest_shared_chain S policy r hn hv hc hi hj hhv hhy hB3v hB3y
  obtain ⟨rest, hrest⟩ := Store.chains_prefix_of_mem hrv hFv hcap3
  have hc₃ : ((r.2.stateBefore i v).st.1 hn).fg.chains
      ((r.2.stateBefore i v).st.1 hn).fg.F.root =
      ((r.2.stateBefore j y).st.1 hn).fg.chains (B 3).root ++ rest := by
    rw [← hshare, hrest]
  have hview : (((r.2.stateBefore i v).st.1 hn).fg.chains
      ((r.2.stateBefore i v).st.1 hn).fg.F.root).map (Store.blockView AsChainShape.encodeAC) =
      q₁ ++ [a₁] ++ m₁ ++ [a₂] ++ m₂ ++ [a₃] ++
        (m₃ ++ rest.map (Store.blockView AsChainShape.encodeAC)) := by
    rw [hc₃, List.map_append, hdec]; simp
  refine ⟨q₁ ++ [a₁] ++ m₁ ++ [a₂] ++ m₂, m₃ ++ rest.map (Store.blockView AsChainShape.encodeAC),
    a₃, u₃, w₃, ?_, ?_, h₃, tr₃, adv₃, ?_, ?_⟩
  · change _ = AsChainShape.readChain S policy r .finalized v i
    simp only [AsChainShape.readChain, dite_eq_left hn]
    have := congrArg (List.map (·.root)) hview
    simp only [List.map_map] at this
    rw [← this]
    simp only [Function.comp_def]
    exact (List.map_congr_left fun _ _ => rfl).symm
  · intro x hx
    have hx' : x ∈ (((r.2.stateBefore i v).st.1 hn).fg.chains
        ((r.2.stateBefore i v).st.1 hn).fg.F.root).map (Store.blockView AsChainShape.encodeAC) := by
      rw [hview]; simpa using hx
    obtain ⟨X, hX, rfl⟩ := List.mem_map.mp hx'
    exact ⟨X, Store.chains_mem hrv _ X hX, rfl⟩
  · -- the replay finalized block at `a₃` is `a₁`, after the query
    have hry := Simulation.engine_reachable S policy r.2 hn y j
    have hlinked := (Store.chain_local hry hB3y).2.1
    rw [hdec] at hlinked
    have hng := Binding.held_chain_non_genesis hry (B 3).root
    rw [hdec] at hng
    have hmem : ∀ x ∈ q₁ ++ [a₁] ++ m₁ ++ [a₂] ++ m₂ ++ [a₃] ++ m₃,
        ∃ X ∈ ((r.2.stateBefore j y).st.1 hn).fg.toStore.tree,
          Store.blockView AsChainShape.encodeAC X = x := by
      intro x hx
      rw [← hdec] at hx
      obtain ⟨X, hX, rfl⟩ := List.mem_map.mp hx
      exact ⟨X, Store.chains_mem hry _ X hX, rfl⟩
    have hw₃ : replay { Q₁.params.toParams.fg with
        registry := policyRegistry (cfg.policies M _).toFGPolicy }
        (q₁ ++ [a₁] ++ m₁ ++ [a₂] ++ m₂ ++ [a₃]) = some w₃ := by
      rw [replay_append, h₃]; exact tr₃
    have hpre : ∀ x ∈ q₁ ++ [a₁] ++ m₁ ++ [a₂] ++ m₂ ++ [a₃],
        x ∈ q₁ ++ [a₁] ++ m₁ ++ [a₂] ++ m₂ ++ [a₃] ++ m₃ :=
      fun x hx => List.mem_append_left _ hx
    have hfr := Binding.held_freshRoots S policy r hn hv hc y j hj hhy hw₃
      ((parentLinked_append _ _ _).mp hlinked).1 (fun X hX => hng X (hpre X hX))
      (fun x hx => hmem x (hpre x hx))
    have hfin := clean_window_finalized_slot _ h₁ tr₁ adv₁ h₂ tr₂ e₂ adv₂ j₂ h₃ tr₃ e₃ adv₃ j₃
      (m₃ := []) (by simpa using hw₃) (by simpa using hfr)
    have mono := Q₁.params.toParams.slotTime_strictMono
    have h0a : Q₁.params.toParams.slotTime (B 0).slot < Q₁.params.toParams.slotTime a₁.slot :=
      mono hsl₁
    have ha1 : Q₁.params.toParams.slotTime a₁.slot ≤
        Q₁.params.toParams.slotTime (w₃.slots w₃.F) := mono.monotone hfin
    rw [hts] at h0a
    linarith
  · -- the width
    have mono := Q₁.params.toParams.slotTime_strictMono.monotone hsl₃
    rw [hts, hts, htB3] at mono
    change Q₁.params.ts (B 0).slot ≤ t + 4 * ((idx.1 : Nat) : Time) * Q₁.params.Δ at hwidth
    change _ ≤ t + ((4 * ((idx.1 : Nat) + 3 * A.finalSlots) : Nat) : Time) * r.1.ΔAC
    rw [hts]
    rw [hΔQ] at hwidth mono
    push_cast at mono ⊢
    linarith

end Consensus.Goldilocks.Dynasty.FinalProgress
end
