module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Valset.HandoffLag
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Binding.MarkerClocks
public import ConsensusLean.Lemmas.Problem.Valset.HandoffWindow
import ConsensusLean.ProtocolBlocks.Lemmas.FGDynasty.FinalEntry
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # Handoff markers from on-chain fresh finality

Let `Z₁`, `Z₂` be height-advancing blocks of a ready reader's final read whose replayed
finalized blocks are fresh after `τ` and after `Z₁` respectively. The replayed finalized block
at `Z₂` is an earlier block, so `Z₁` lies strictly before `Z₂`, and the replay half
(`read_handoff_window_entry`) places a handoff entry, with both clocks after `τ` and entry time at
most the slot time of `Z₂`, in the reader's final log (`read_handoff_of_fresh_final`). Two
queries of `OnChainFreshFinal`, at `t` and `D` delays later, give the time-indexed window
`HandoffWindow` with width `2D` (`handoff_window_of_fresh_final`); its instance at the window's
cut is `HandoffLive` (`handoff_live_of_fresh_final`). -/

public section

namespace Consensus.Goldilocks.Dynasty

open Shape Goldilocks.AsChainShape

/-- Two lists of blocks of a reader's store with the same roots are equal: stored blocks are
determined by their roots. -/
private theorem stored_eq_of_roots {sp : AC.ACParams} {R : Registry sp.n}
    {st : Store sp.toParams (AC.Payload sp.n) R} {c d : List (FGBlock sp.n)}
    (hroots : c.map (·.root) = d.map (·.root))
    (hc : ∀ x ∈ c, ∃ B ∈ st.toStore.tree, Store.blockView AsChainShape.encodeAC B = x)
    (hd : ∀ x ∈ d, ∃ B ∈ st.toStore.tree, Store.blockView AsChainShape.encodeAC B = x) :
    c = d := by
  have hlen : c.length = d.length := by
    simpa only [List.length_map] using congrArg List.length hroots
  refine List.ext_getElem hlen fun n h₁ h₂ => ?_
  obtain ⟨B, hB, hBx⟩ := hc _ (List.getElem_mem h₁)
  obtain ⟨B', hB', hBx'⟩ := hd _ (List.getElem_mem h₂)
  have hr : B.root = B'.root := by
    have := congrArg (·[n]?) hroots
    simp only [List.getElem?_map, List.getElem?_eq_getElem h₁, List.getElem?_eq_getElem h₂,
      Option.map_some, Option.some.injEq] at this
    rw [← hBx, ← hBx'] at this
    exact this
  have hb : st.blocks B.root = some B' := by rw [hr]; exact hB'
  rw [← hBx, ← hBx', Option.some.inj ((show _ = some B from hB).symm.trans hb)]

set_option backward.isDefEq.respectTransparency false in
/-- **A handoff entry from two on-chain fresh blocks of a final read.** Let `Z₁` and `Z₂` be
blocks of a ready reader's final read chain, `Z₂` height-advancing, whose replayed finalized
blocks have slot time at least `τ` and at least the slot time of `Z₁`. Then the reader's final
log has a handoff entry with entry time in `[τ, slotTime Z₂]`, finalized-entry time at least
`τ`, and its finalized epoch. -/
theorem read_handoff_of_fresh_final (S : Setup) {V : Type} [Fintype V] [DecidableEq V]
    (cfg : AsChainShape.AdapterConfig V) (M : Valset.Policy (Valset.Slot V))
    (r : (WSys (AsChainShape.goldilocks S (fun n => (cfg.policies M n).toFGPolicy)) V).Run)
    (hn : 1 ≤ Fintype.card V) (hv : r.2.ExecutionValid) (hcol : ¬ r.2.HashCollision)
    (v : V) (i : Nat) (hi : i ≤ r.2.events.length)
    (hh : r.2.point.HonestAt v (r.2.cutTime i)) {τ : Time}
    {pre₁ suf₁ pre₂ suf₂ : List (FGBlock (Fintype.card V))} {Z₁ Z₂ : FGBlock (Fintype.card V)}
    {u₁ w₁ u₂ w₂ : ChainState (Fintype.card V) (PolicyApp (cfg.policies M _).toFGPolicy)}
    (hr₁ : (pre₁ ++ [Z₁] ++ suf₁).map (·.root) =
      (AsChainShape.interface S (cfg.policies M)).readChain r .finalized v i)
    (hm₁ : ∀ x ∈ pre₁ ++ [Z₁] ++ suf₁, ∃ B ∈ ((r.2.stateBefore i v).st.1 hn).fg.toStore.tree,
      Store.blockView AsChainShape.encodeAC B = x)
    (hu₁ : replay { (S.params (Model.pubOf r.1) hn).toParams.fg with
        registry := policyRegistry (cfg.policies M _).toFGPolicy } pre₁ = some u₁)
    (ht₁ : stateTransition { (S.params (Model.pubOf r.1) hn).toParams.fg with
        registry := policyRegistry (cfg.policies M _).toFGPolicy } u₁ Z₁ = some w₁)
    (hτ : τ ≤ (S.params (Model.pubOf r.1) hn).toParams.slotTime (w₁.slots w₁.F))
    (hr₂ : (pre₂ ++ [Z₂] ++ suf₂).map (·.root) =
      (AsChainShape.interface S (cfg.policies M)).readChain r .finalized v i)
    (hm₂ : ∀ x ∈ pre₂ ++ [Z₂] ++ suf₂, ∃ B ∈ ((r.2.stateBefore i v).st.1 hn).fg.toStore.tree,
      Store.blockView AsChainShape.encodeAC B = x)
    (hu₂ : replay { (S.params (Model.pubOf r.1) hn).toParams.fg with
        registry := policyRegistry (cfg.policies M _).toFGPolicy } pre₂ = some u₂)
    (ht₂ : stateTransition { (S.params (Model.pubOf r.1) hn).toParams.fg with
        registry := policyRegistry (cfg.policies M _).toFGPolicy } u₂ Z₂ = some w₂)
    (hadv : u₂.h < w₂.h)
    (hZ : (S.params (Model.pubOf r.1) hn).toParams.slotTime Z₁.slot ≤
      (S.params (Model.pubOf r.1) hn).toParams.slotTime (w₂.slots w₂.F)) :
    ∃ lpre h f lpost, (AsChainShape.interface S (cfg.policies M)).finalLog r .finalized v i =
        lpre ++ Valset.Entry.handoff h f :: lpost ∧
      τ ≤ (AsChainShape.interface S (cfg.policies M)).entryTime r
        ((AsChainShape.interface S (cfg.policies M)).readChain r .finalized v i) lpre.length ∧
      (AsChainShape.interface S (cfg.policies M)).entryTime r
          ((AsChainShape.interface S (cfg.policies M)).readChain r .finalized v i) lpre.length ≤
        (S.params (Model.pubOf r.1) hn).toParams.slotTime Z₂.slot ∧
      f = (AsChainShape.interface S (cfg.policies M)).entryFinalizedEpoch r
        ((AsChainShape.interface S (cfg.policies M)).readChain r .finalized v i) lpre.length ∧
      τ ≤ (AsChainShape.interface S (cfg.policies M)).entryFinalizedTime r
        ((AsChainShape.interface S (cfg.policies M)).readChain r .finalized v i) lpre.length := by
  have hs := Simulation.engine_reachable S (fun n => (cfg.policies M n).toFGPolicy) r.2 hn v i
  obtain ⟨c, hc, -, hl, hg, hmc⟩ := Binding.readChain_held S _ r hn .finalized v i
  have hc₁ : pre₁ ++ [Z₁] ++ suf₁ = c :=
    stored_eq_of_roots (st := ((r.2.stateBefore i v).st.1 hn).fg)
    (hr₁.trans hc) hm₁ hmc
  have hc₂ : pre₂ ++ [Z₂] ++ suf₂ = c :=
    stored_eq_of_roots (st := ((r.2.stateBefore i v).st.1 hn).fg)
    (hr₂.trans hc) hm₂ hmc
  have hw₁ : replay { (S.params (Model.pubOf r.1) hn).toParams.fg with
        registry := policyRegistry (cfg.policies M _).toFGPolicy } (pre₁ ++ [Z₁]) = some w₁ := by
    rw [replay_append, hu₁]; exact ht₁
  have hw₂ : replay { (S.params (Model.pubOf r.1) hn).toParams.fg with
        registry := policyRegistry (cfg.policies M _).toFGPolicy } (pre₂ ++ [Z₂]) = some w₂ := by
    rw [replay_append, hu₂]; exact ht₂
  have hp₂ : pre₂ ++ [Z₂] <+: c := ⟨suf₂, hc₂⟩
  have hf₂ := Binding.held_freshRoots S _ r hn hv hcol v i hi hh hw₂
    ((parentLinked_append _ _ _).mp (hc₂ ▸ hl)).1 (fun B hB => hg B (hp₂.subset hB))
    (fun x hx => hmc x (hp₂.subset hx))
  have hfin : Z₁.slot ≤ w₂.slots w₂.F :=
    (S.params (Model.pubOf r.1) hn).toParams.slotTime_strictMono.le_iff_le.mp hZ
  -- the replayed finalized block at `Z₂` lies before `Z₂`
  have hne : w₂.F ≠ Z₂.root := replay_finalized_ne_last _ hw₂ hf₂
  have hus := ((stateTransition_eq_some _).mp ht₂).1.1
  have hlt : w₂.slots w₂.F < Z₂.slot := by
    rcases replay_finalized_block _ hw₂ hf₂ with ⟨-, h0⟩ | ⟨X, hX, hXF, hXs⟩
    · omega
    · rw [hXs]
      rcases List.mem_append.mp hX with hX | hX
      · exact lt_of_le_of_lt ((replay_slots _ hu₂).1 X hX) hus
      · exact absurd (hXF.symm.trans (congrArg (·.root) (List.mem_singleton.mp hX))) hne
  -- so `Z₁` lies strictly before `Z₂` on the read
  obtain ⟨mid, hmid⟩ : ∃ mid : List (FGBlock (Fintype.card V)), pre₁ ++ [Z₁] ++ mid = pre₂ := by
    by_cases hlen : (pre₁ ++ [Z₁]).length ≤ pre₂.length
    · exact List.prefix_of_prefix_length_le ⟨suf₁, hc₁⟩ ⟨[Z₂] ++ suf₂, by rw [← hc₂]; simp⟩ hlen
    · have hp : pre₂ ++ [Z₂] <+: pre₁ ++ [Z₁] :=
        List.prefix_of_prefix_length_le hp₂ ⟨suf₁, hc₁⟩ (by simp at hlen ⊢; omega)
      have hZ₂ := (replay_slots _ hw₁).1 Z₂ (hp.subset (by simp))
      rw [(stateTransition_latest _ ht₁).2] at hZ₂
      omega
  subst hmid
  exact Binding.read_handoff_window_entry S cfg M r hn hv hcol .finalized v i hi hh hw₁ hu₂ ht₂
    hadv hfin hr₂ hm₂ hτ

set_option backward.isDefEq.respectTransparency false in
/-- **The handoff window from on-chain fresh finality.** If final reads carry on-chain fresh
finality within `D` delays of a query, `R` delays before the reader's cut, then from every
time `t` after heal each reader ready `D + R` delays later has a handoff entry with entry time
in `[t, t + 2D·ΔAC]`: queries at `t` and `t + D·ΔAC` give the two fresh blocks of
`read_handoff_of_fresh_final`. -/
theorem handoff_window_of_fresh_final {S : Setup} {A : ContractAssumptions S} {V : Type}
    [Fintype V] [DecidableEq V] {cfg : AsChainShape.AdapterConfig V}
    {C : Valset.Advertisement V} {K : DynamicContract S A}
    (D R : {X : ℕ+ // DeepAdmits S A X} → Nat) (hF : OnChainFreshFinal S A V cfg C K D R)
    (H : DynamicPremises S A V cfg C K) (M : Valset.Policy (Valset.Slot V))
    (hM : M ∈ C.supports) :
    Valset.HandoffWindow (WSys ((AsChainShape.dynamicAdapter S cfg C).shape M) V)
      ((AsChainShape.dynamicAdapter S cfg C).interface M)
      (shapeProgress (Shape.unweighted ((AsChainShape.dynamicAdapter S cfg C).shape M)) V)
      K.toCapabilityContract.base (fun idx => 2 * D idx) (fun idx => D idx + R idx) := by
  rw [Valset.handoffWindow_iff]
  intro g hg idx gst r hvalid hA
  by_cases hex : (WSys ((AsChainShape.dynamicAdapter S cfg C).shape M) V).Excuse r
  · exact Or.inr hex
  left
  have hq := ((onChainFreshFinal_iff S A V cfg C K D R).mp hF H M hM gst idx r hvalid
    hA).resolve_right hex
  beta_reduce at hq ⊢
  change some Out.finalized = some g at hg
  obtain rfl := Option.some.inj hg
  intro t v i hi hheal hwin hready
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  have hΔ := ((WSys ((AsChainShape.dynamicAdapter S cfg C).shape M) V).pt r).env.ΔAC_pos
  generalize ((WSys ((AsChainShape.dynamicAdapter S cfg C).shape M) V).pt r).env.ΔAC = Δ
    at hq hwin hΔ ⊢
  push_cast at hwin
  have hD : (0 : Time) ≤ (D idx : Time) * Δ := by positivity
  have hR : (0 : Time) ≤ (R idx : Time) * Δ := by positivity
  obtain ⟨pre₁, suf₁, Z₁, u₁, w₁, hr₁, hm₁, hu₁, ht₁, -, hτ₁, hZ₁⟩ :=
    hq hn v i t hheal hi (by linarith) hready
  obtain ⟨pre₂, suf₂, Z₂, u₂, w₂, hr₂, hm₂, hu₂, ht₂, hadv, hτ₂, hZ₂⟩ :=
    hq hn v i (t + (D idx : Time) * Δ) (by linarith) hi (by linarith) hready
  obtain ⟨lpre, h, f, lpost, he, ht, hub, hf, hft⟩ :=
    read_handoff_of_fresh_final S cfg M r hn hvalid hex v i hi hready.1 hr₁ hm₁ hu₁ ht₁ hτ₁
      hr₂ hm₂ hu₂ ht₂ hadv (hZ₁.trans hτ₂)
  exact ⟨lpre, h, f, lpost, he, ht, hub.trans (by push_cast; linarith), hf, hft⟩

/-- **Handoff liveness from on-chain fresh finality.** With `D + R` at most the handoff bound,
`HandoffLive` is the window of `handoff_window_of_fresh_final` at the window's start cut. -/
theorem handoff_live_of_fresh_final {S : Setup} {A : ContractAssumptions S} {V : Type}
    [Fintype V] [DecidableEq V] {cfg : AsChainShape.AdapterConfig V}
    {C : Valset.Advertisement V} {K : DynamicContract S A}
    (D R : {X : ℕ+ // DeepAdmits S A X} → Nat) (hF : OnChainFreshFinal S A V cfg C K D R)
    (hb : ∀ idx, D idx + R idx ≤ handoffBound S A idx) (H : DynamicPremises S A V cfg C K)
    (M : Valset.Policy (Valset.Slot V)) (hM : M ∈ C.supports) :
    Valset.HandoffLive (WSys ((AsChainShape.dynamicAdapter S cfg C).shape M) V)
      ((AsChainShape.dynamicAdapter S cfg C).interface M)
      (shapeProgress (Shape.unweighted ((AsChainShape.dynamicAdapter S cfg C).shape M)) V)
      K.toCapabilityContract.base K.service := by
  intro g hg idx gst r hvalid hA
  refine ((Valset.handoffWindow_iff _ _ _ _ _ _).mp (handoff_window_of_fresh_final D R hF H M hM)
    g hg idx gst r hvalid hA).imp (fun hq => ?_) id
  intro k v i _ hi hheal hwin hready
  have hint : ((D idx + R idx : Nat) : Time) ≤ (K.service.handoffInterval idx : Time) := by
    exact_mod_cast (hb idx).trans (H.handoff idx)
  have hmul := mul_le_mul_of_nonneg_right hint
    ((WSys ((AsChainShape.dynamicAdapter S cfg C).shape M) V).pt r).env.ΔAC_pos.le
  obtain ⟨lpre, h, f, lpost, he, ht, -, hf, hft⟩ :=
    hq _ v i hi hheal (by linarith) hready
  exact ⟨lpre, h, f, lpost, he, ht, hf, hft⟩

end Consensus.Goldilocks.Dynasty

end
