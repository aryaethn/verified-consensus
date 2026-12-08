module
public import ConsensusLeanTest.EpbsGoldilocks.MultiNode.LongRun.Engine

@[expose] public section

/-! # The long two-validator run: the invariant at every cut

`it1`: the item the node proposes at its tick of time `4`. Before every event cut `i` the node
satisfies `Inv it1 (phase i)` (`inv_cut`), with phase `false` through the cut before the tick of
time `4` and `true` after it; every object released at event `i` is good in the phase after it
(`released_good`). -/

namespace Consensus.EpbsGoldilocks.MultiNode.LongRun

open Goldilocks Kit Model

variable {it : Wire.Item pub1.n} {T : Time} {R : Req}

theorem Inv.clock {ph : Bool} {L : Loc} (h : Inv it ph T R L) {t : Time} (hT : T ≤ t)
    (ht : ph = true → 4 ≤ t ∧ t ≤ 14) {tx : List Tx} : Inv it ph t R (P1.clock L t tx) :=
  { h with
    now := rfl
    clean := h.clean.same rfl rfl rfl rfl rfl
    time := ht
    relay := fun _ ho => absurd ho List.not_mem_nil
    obsT := fun e he => (h.obsT e he).trans (h.now ▸ hT)
    envLe := fun e he => (h.envLe e he).trans (h.now ▸ hT)
    syncR := fun _ ho => absurd ho List.not_mem_nil }

theorem Inv.gossip {ph : Bool} {L : Loc} (h : Inv it ph T R L) {t : Time} :
    ∀ c ∈ gossipCandidates P1 L t, ObjGood it ph c := by
  intro c hc
  obtain ⟨⟨m, cs⟩, hm, rfl⟩ := List.mem_map.1 hc
  change (m, cs) ∈ (if L.relay.isEmpty then [] else [(.data .forwarded, L.relay)]) at hm
  split at hm
  · cases hm
  · cases hm with
    | head => exact objGood_mk trivial h.relay (fun _ h => by cases h)
    | tail _ hm => cases hm

/-- A tick whose duties all keep the invariant in one phase. -/
theorem Inv.tick {ph : Bool} {nd : Model.Node P1} (h : Inv it ph T (Rs R nd.seen) nd.st)
    {t : Nat} (hT : T ≤ t) (ht : ph = true → 4 ≤ (t : Time) ∧ (t : Time) ≤ 14)
    (hs0 : ph = false → sp1.slot t = 0 ∨ (t : Int) = 4)
    (hds : ∀ d ∈ P1.duties t, run1.ownKey 0 ∈ run1.sel (P1.role d) → ∀ (R : Req) (L : Loc),
      Inv it ph t R L → Inv it ph t R (P1.act L d).1 ∧ OutGood it ph R (P1.act L d).2) :
    Inv it ph t (Rs R (run1.tick nd 0 t).1.seen) (run1.tick nd 0 t).1.st ∧
      ∀ o ∈ (run1.tick nd 0 t).2, ObjGood it ph o := by
  have h1 : Inv it ph t (Rs R nd.seen) (P1.clock nd.st t (mempool run1.inbox 0 t)) :=
    h.clock hT ht
  obtain ⟨h2, h3⟩ := Inv.runDuties hs0 (P1.duties t) hds
    (⟨P1.clock nd.st t (mempool run1.inbox 0 t), nd.seen⟩, []) h1 (by simp)
  obtain ⟨h4, h5⟩ := Inv.releaseAll hs0 _ _ h2.gossip h2
  refine ⟨h4, fun o ho => ?_⟩
  rcases List.mem_append.1 ho with ho | ho
  · exact h3 o ho
  · exact h2.gossip o (h5 o ho)

/-- The duties that keep the invariant without a proposal. -/
theorem Inv.act_basic {ph : Bool} {L : Loc} (h : Inv it ph T R L)
    (hs0 : ph = false → sp1.slot T = 0 ∨ T = 4)
    {d : P1.Duty} (hd : d = .tick T ∨ d = .receive T ∨ d = .release ∨ d = .attest ∨ d = .retry ∨
      ∃ s, d = .offer s) :
    Inv it ph T R (P1.act L d).1 ∧ OutGood it ph R (P1.act L d).2 := by
  rcases hd with rfl | rfl | rfl | rfl | rfl | ⟨s, rfl⟩
  · exact h.act_tick hs0
  · exact h.act_receive
  · exact h.act_release
  · exact h.act_attest
  · exact h.act_retry
  · exact h.act_offer

/-! ## The run -/

theorem node_succ (i : Nat) (hi : i < 15) :
    run1.stateBefore (i + 1) 0 = (run1.tick (run1.stateBefore i 0) 0 i).1 := by
  rw [Run.stateBefore_succ run1 (evs_get i hi)]
  simp [Run.step, ev]

/-- The node before the tick of time `4`, after the clock and its tick duty. -/
noncomputable def nd4 : Model.Node P1 :=
  ⟨P1.clock (run1.stateBefore 4 0).st ((4 : Nat) : Int) (mempool run1.inbox 0 ((4 : Nat) : Int)),
    (run1.stateBefore 4 0).seen⟩

noncomputable def L4 : Loc := (run1.dutyStep 0 nd4 (.tick ((4 : Nat) : Int))).1.st

/-- The proposed item. -/
noncomputable def it1 : Wire.Item pub1.n := itemOf L4 1

/-- No requirement yet. -/
def R0 : Req := {}

theorem inv_init : Inv it1 false 0 (Rs R0 (run1.initWorld 0).seen) (run1.initWorld 0).st where
  key := rfl
  offk := ⟨rfl, fun _ h => by cases h⟩
  now := rfl
  item := by simp
  clean := ⟨fun _ he => absurd he List.not_mem_nil, fun _ he => absurd he List.not_mem_nil,
    fun _ he => absurd he List.not_mem_nil, fun _ _ hv => absurd hv (Finset.notMem_empty _),
    fun _ he => absurd he List.not_mem_nil⟩
  fg0 _ := rfl
  fg1 := by simp
  blocks e he := Or.inl (List.mem_singleton.1 he)
  locks _ := rfl
  votes0 _ _ he := absurd he List.not_mem_nil
  time := by simp
  pending := rfl
  inbox := rfl
  seen _ he := absurd he List.not_mem_nil
  relay _ he := absurd he List.not_mem_nil
  outbox _ he := absurd he List.not_mem_nil
  rt := rfl
  obsT _ he := absurd he List.not_mem_nil
  obs _ he := absurd he List.not_mem_nil
  env _ he := absurd he List.not_mem_nil
  envLe _ he := absurd he List.not_mem_nil
  stamped _ he := absurd he List.not_mem_nil
  released0 _ := rfl
  reqFix _ he := absurd he List.not_mem_nil
  reqB _ he := absurd he List.not_mem_nil
  reqO _ he := absurd he List.not_mem_nil
  reqE _ he := absurd he List.not_mem_nil
  syncS _ he := absurd he List.not_mem_nil
  syncR _ he := absurd he List.not_mem_nil
  syncO _ he := absurd he List.not_mem_nil
  wrappers := fun _ h => absurd h List.not_mem_nil
  forwards := fun _ h => absurd h List.not_mem_nil

theorem duties_basic (t : Nat) (ht : t < 4 ∨ t = 5) : ∀ d ∈ P1.duties t,
    d = .tick (t : Int) ∨ d = .receive (t : Int) ∨ d = .release ∨ d = .attest ∨ d = .retry ∨
      ∃ s, d = .offer s := by
  intro d hd
  have key : ∀ (l : List Duty), (∀ d ∈ l, d = .tick (t : Int) ∨ d = .receive (t : Int) ∨
      d = .release ∨ d = .attest ∨ d = .retry ∨ ∃ s, d = .offer s) → P1.duties t = l →
      d = .tick (t : Int) ∨ d = .receive (t : Int) ∨ d = .release ∨ d = .attest ∨
        d = .retry ∨ ∃ s, d = .offer s := fun l hl he => hl d (he ▸ hd)
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 5 by omega) with rfl | rfl | rfl | rfl | rfl
  · exact key [.tick 0, .receive 0, .release, .attest, .retry] (by simp) rfl
  · exact key [.tick 1, .receive 1, .release, .attest, .retry] (by simp) rfl
  · exact key [.tick 2, .offer 1, .receive 2, .release, .attest, .retry] (by simp) rfl
  · exact key [.tick 3, .receive 3, .release, .attest, .retry] (by simp) rfl
  · exact key [.tick 5, .receive 5, .release, .attest, .retry] (by simp) rfl

theorem slot_lt4 (t : Nat) (ht : t < 4) : sp1.slot (t : Int) = 0 := by
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 by omega) with rfl | rfl | rfl | rfl <;> decide

/-- Before the proposal (cuts `0` to `4`). -/
theorem inv_slot0 : ∀ i, i ≤ 4 →
    Inv it1 false (if i = 0 then 0 else ((i - 1 : Nat) : Int))
      (Rs R0 (run1.stateBefore i 0).seen) (run1.stateBefore i 0).st
  | 0, _ => inv_init
  | i + 1, hi => by
    rw [node_succ i (by omega)]
    have h := inv_slot0 i (by omega)
    have hT : (if i = 0 then (0 : Time) else ((i - 1 : Nat) : Int)) ≤ ((i : Nat) : Int) := by
      split
      · exact Int.natCast_nonneg i
      · exact Int.ofNat_le.2 (Nat.sub_le i 1)
    have := (h.tick (t := i) hT (by simp)
      (fun _ => Or.inl (slot_lt4 i (by omega)))
      (fun d hd _ R L hL => hL.act_basic (fun _ => Or.inl (slot_lt4 i (by omega)))
        (duties_basic i (by omega) d hd))).1
    simpa using this

theorem releasesAt_eq (i : Nat) (hi : i < 15) :
    run1.releasesAt i = (run1.tick (run1.stateBefore i 0) 0 i).2 := by
  simp [Run.releasesAt, evs_get i hi, ev]

end Consensus.EpbsGoldilocks.MultiNode.LongRun
