module
public import ConsensusLeanTest.EpbsGoldilocks.MultiNode.Trace

@[expose] public section

/-! # The two-node run: validity

Every delivery of the run is the release of an earlier event, or the unsigned sample `oObs`
(`deliveries`); signatures are unforgeable and credentials sound by closure through the engine's
seen filter. The schedule is the ticks of both nodes at `0, …, 5` with four deliveries
(`run2_valid`). The hash is injective (`run2_noExcuse`). -/

namespace Consensus.EpbsGoldilocks.MultiNode

open Goldilocks Kit Model

theorem run2_events : run2.events = evC0 ++ restC := rfl

theorem events_lt {i : Nat} {e : Event V2 P2.Object} (h : run2.events[i]? = some e) : i < 16 :=
  evC_length ▸ (List.getElem?_eq_some_iff.1 h).1

theorem oBid_released : oBidE ∈ run2.releasesAt 5 := (chain1 restC).2.2.2.1

theorem oItem_released : oItemE ∈ run2.releasesAt 9 := (chain0 restC).2.2.2.2.2.2.1

theorem contains_leaf {o d : P2.Object} (h : o.carried = []) (hc : Obj.Contains o d) : d = o := by
  rcases hc.cases with rfl | ⟨x, hx, -⟩
  · rfl
  · rw [h] at hx; cases hx

/-- Every delivery is an earlier release, or the unsigned sample, which carries nothing. -/
theorem deliveries {i : Nat} {w : V2} {o : P2.Object} {t : Time}
    (hd : run2.events[i]? = some (.deliver w o t)) :
    (∀ d, Obj.Contains o d → d.auth = .none) ∨ ∃ j < i, o ∈ run2.releasesAt j := by
  have hi := events_lt hd
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨
      i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [e0 restC] at hd; cases hd
  · rw [e1 restC] at hd; cases hd
  · rw [e2 restC] at hd; cases hd
  · rw [e3 restC] at hd; cases hd
  · rw [e4 restC] at hd; cases hd
  · rw [e5 restC] at hd; cases hd
  · rw [e6 restC] at hd; cases hd; exact Or.inr ⟨5, by decide, oBid_released⟩
  · rw [e7 restC] at hd; cases hd
  · rw [e8 restC] at hd; cases hd
  · rw [e9 restC] at hd; cases hd
  · rw [e10 restC] at hd; cases hd
  · rw [e11 restC] at hd; cases hd; exact Or.inr ⟨9, by decide, oItem_released⟩
  · rw [e12] at hd; cases hd
    exact Or.inl fun d hc => by rw [contains_leaf rfl hc]; rfl
  · rw [e13] at hd; cases hd; exact Or.inr ⟨11, by decide, oEnvD_released⟩
  · rw [e14] at hd; cases hd
  · rw [e15] at hd; cases hd

theorem run2_unforgeable : run2.Unforgeable := by
  intro i w o t hi o' hc u hu _
  let P : Nat → P2.Object → Prop := fun k d => ∀ u, run2.signerOf d = some u →
    ∃ j t', j < k ∧ run2.SendsAt u j t' ∧ d ∈ run2.releasesAt j
  have hcl := run2.closed_of_sources P (fun _ => True)
    (fun hle h u hs => let ⟨j, t', hj, h1, h2⟩ := h u hs; ⟨j, t', by omega, h1, h2⟩)
    (fun _ _ _ _ _ => trivial)
    (by
      rintro k - o ho u hsg
      cases he : run2.events[k]? with
      | none => simp [Run.releasesAt, he] at ho
      | some e =>
        cases e with
        | tick v τ =>
          simp only [Run.releasesAt, he] at ho
          rcases run2.tick_signerOf _ v τ ho with hn | hv
          · rw [hn] at hsg; cases hsg
          · obtain rfl := Option.some.inj (hsg.symm.trans hv)
            exact ⟨k, τ, Nat.lt_succ_self k, Or.inl he, by simpa only [Run.releasesAt, he] using ho⟩
        | deliver v p τ =>
          simp only [Run.releasesAt, he] at ho
          rcases run2.deliver_signerOf _ v p τ ho with hn | hv
          · rw [hn] at hsg; cases hsg
          · obtain rfl := Option.some.inj (hsg.symm.trans hv)
            exact ⟨k, τ, Nat.lt_succ_self k, Or.inr ⟨p, he⟩,
              by simpa only [Run.releasesAt, he] using ho⟩
        | restart v τ => simp [Run.releasesAt, he] at ho)
    (by
      rintro k w' p τ - hk
      rcases deliveries hk with h | ⟨j, hj, hr⟩
      · left
        intro d hd u hsg
        simp [Run.signerOf, Obj.signer?, h d hd] at hsg
      · exact Or.inr ⟨j, hj, trivial, hr⟩)
  rcases deliveries hi with h | ⟨j, hj, hr⟩
  · simp [Run.signerOf, Obj.signer?, h o' hc] at hu
  · obtain ⟨k, t', hk, hks, hko⟩ := hcl j trivial o hr o' hc u hu
    exact ⟨k, t', by omega, hks, hko⟩

theorem run2_credentials : run2.Credentials := by
  refine ⟨⟨fun q => q.2.2.elim, fun _ _ d => d.elim⟩, fun i w o t hi o' hc k ρ ha _ => ?_⟩
  have hcl := run2.closed_of_sources (fun _ d => ∀ k ρ, d.auth = .signed k ρ → k ∈ run2.sel ρ)
    (fun _ => True) (fun _ h => h) (fun _ _ _ _ _ => trivial)
    (by
      rintro k - o ho k' ρ' ha'
      cases he : run2.events[k]? with
      | none => simp [Run.releasesAt, he] at ho
      | some e =>
        cases e with
        | tick v τ =>
          simp only [Run.releasesAt, he] at ho
          exact run2.tick_selected _ v τ ho ha'
        | deliver v p τ =>
          simp only [Run.releasesAt, he] at ho
          exact run2.deliver_selected _ v p τ ho ha'
        | restart v τ => simp [Run.releasesAt, he] at ho)
    (by
      rintro k w' p τ - hk
      rcases deliveries hk with h | ⟨j, hj, hr⟩
      · exact Or.inl fun d hd k' ρ' ha' => by rw [h d hd] at ha'; cases ha'
      · exact Or.inr ⟨j, hj, trivial, hr⟩)
  rcases deliveries hi with h | ⟨j, -, hr⟩
  · rw [h o' hc] at ha; cases ha
  · exact hcl j trivial o hr o' hc k ρ ha

theorem oObs_ne_env : oObsE ≠ oEnvDE := fun h => by
  have := congrArg Obj.auth h
  cases this

theorem run2_valid : run2.ExecutionValid where
  horizon_nonneg := by decide
  sorted := by
    rw [run2_events, evC_eq]
    simp [Event.keyLe, Event.time, Event.phase, tk]
  nodup := by
    rw [run2_events, evC_eq]
    simp [tk, oObs_ne_env]
  in_horizon e he := by
    rw [run2_events, evC_eq] at he
    simp only [tk, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl <;> decide
  honest_only _ _ := Finset.notMem_empty _
  tick_total v t h0 h5 _ _ := by
    have h5' : (t : Int) ≤ 5 := h5
    have h0' : (0 : Int) ≤ t := h0
    have ht : ((t.toNat : Nat) : Int) = t := Int.toNat_of_nonneg h0
    have hn : t.toNat ≤ 5 := Int.toNat_le_toNat h5'
    rw [← ht, run2_events, evC_eq]
    generalize t.toNat = n at hn
    rcases fin2_cases v with rfl | rfl <;>
    rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5) with
      rfl | rfl | rfl | rfl | rfl | rfl <;> simp [tk]
  tick_awake _ _ _ := rfl
  deliver_awake _ _ _ _ := rfl
  restart_at_wake v t h := by
    rw [run2_events, evC_eq] at h
    simp [tk] at h
  wake_restart _ _ _ _ _ h := by cases h.2
  unforgeable := run2_unforgeable
  selValid := sel_valid
  credentials := run2_credentials

theorem run2_noExcuse : ¬ (epbsSystem ep2 V2).Excuse R2 := by
  rintro ⟨x, y, hxy, -, -, h⟩
  exact hxy (hash2_injective h)

end Consensus.EpbsGoldilocks.MultiNode
