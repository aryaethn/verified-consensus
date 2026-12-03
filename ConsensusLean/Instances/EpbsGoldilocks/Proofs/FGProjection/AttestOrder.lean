module
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.FGProjection.LocalRun
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Model.Objects

public section

/-! # The tick order of the ePBS run trace before an `attest` call

Before every event, a node's output queue holds only AC messages, and its delivery queue is empty
when its `.receive` duty runs (every delivery processes the queue at once) (`runQueues`). So the
FG calls of a tick before its `attest` call are the admissions of the node's own proposal of the
tick's slot (`Calls.tickCalls_split`). Events at the same time come restarts first, then ticks,
then deliveries, and a node ticks once at a time, so every call of the node before its `attest`
call at the same time is such an admission (`fg_attest_order`). -/

namespace Consensus.EpbsGoldilocks.FGProjection.RunCuts

open Goldilocks Model Consensus.EpbsGoldilocks.Family Calls

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {E : Env V}
  (rho : Model.Run (epbsFamily ep) E) (hn : 0 < (pubOf E).n)

/-- **The tick order before `attest`.** Every call of a node before its `attest` call at the
same time accepts or rejects the node's own proposal of that time's slot. -/
theorem fg_attest_order (hv : rho.ExecutionValid) (y : Fin (Fintype.card V)) (j : Nat)
    (src : NodeBlock (sp ep E hn).toParams (epbsAC (sp ep E hn)).Payload)
    (signed : Option (FG.Att (sp ep E hn).toParams.n))
    (hj : (runTrace rho hn).projFG.CallAt y j (.attest src signed)) (i : Nat)
    (ℓ : FGLabel (sp ep E hn).toParams (epbsAC (sp ep E hn)).Payload) (hij : i < j)
    (hi : (runTrace rho hn).projFG.CallAt y i ℓ)
    (ht : (runTrace rho hn).projFG.time i = (runTrace rho hn).projFG.time j) :
    ∃ B acc, ℓ = .block B acc ∧ B.proposer = y ∧
      (sp ep E hn).toParams.slotTime B.slot = (runTrace rho hn).projFG.time j := by
  obtain ⟨hny, hl⟩ := hj
  obtain ⟨hny', hl'⟩ := hi
  rcases hc : (cuts rho hn)[j]? with _ | c
  · simp [RunTrace.projFG, label_none hc] at hl
  rcases hc' : (cuts rho hn)[i]? with _ | c'
  · simp [RunTrace.projFG, label_none hc'] at hl'
  obtain ⟨he, hk, hjc, hℓ⟩ := cuts_inv rho hn hc
  obtain ⟨he', hk', hic, hℓ'⟩ := cuts_inv rho hn hc'
  obtain ⟨e, k, ℓj⟩ := c
  obtain ⟨e', k', ℓi⟩ := c'
  dsimp only at he hk hjc hℓ he' hk' hic hℓ'
  have hlj : ℓj = .attest src signed := by
    simp only [RunTrace.projFG, label_of hc, Option.bind_some, RunTrace.fgLabel] at hl
    exact Option.some.inj hl
  have hli : ℓi = ℓ := by
    simp only [RunTrace.projFG, label_of hc', Option.bind_some, RunTrace.fgLabel] at hl'
    exact Option.some.inj hl'
  subst hlj hli
  obtain ⟨ev, hev⟩ : ∃ ev, rho.events[e]? = some ev :=
    ⟨rho.events[e], List.getElem?_eq_getElem he⟩
  obtain ⟨ev', hev'⟩ : ∃ ev, rho.events[e']? = some ev :=
    ⟨rho.events[e'], List.getElem?_eq_getElem he'⟩
  have hnode : rho.ownKey ev.node = y := by
    rw [← evNode_of rho hn hev, ← node_of hc]; exact hny
  have hnode' : rho.ownKey ev'.node = y := by
    rw [← evNode_of rho hn hev', ← node_of hc']; exact hny'
  have hsame : ev'.node = ev.node := rho.key.symm.injective (hnode'.trans hnode.symm)
  have htime : (runTrace rho hn).projFG.time j = ev.time :=
    (time_of hc).trans (evTime_of hev)
  have htime' : (runTrace rho hn).projFG.time i = ev'.time :=
    (time_of hc').trans (evTime_of hev')
  rw [htime]
  rw [htime', htime] at ht
  have hee : e' ≤ e := cut_event_mono rho hn hij.le hc' hc
  -- the `attest` call is a call of a tick
  have hq : (calls rho hn e)[k]? = some (.attest src signed) := by
    rw [List.getElem?_eq_getElem hk, ← hℓ]
  have hq' : (calls rho hn e')[k']? = some ℓi := by
    rw [List.getElem?_eq_getElem hk', ← hℓ']
  have hmem : FGLabel.attest src signed ∈ calls rho hn e := List.mem_of_getElem? hq
  rw [calls_of rho hn hev] at hmem hq
  cases ev with
  | deliver u o t =>
    exfalso
    rw [eventCalls_deliver] at hmem
    exact noAttest_iff.mp (deliverCalls_noAttest rho hn _ u o t) src signed hmem
  | restart u t =>
    exfalso
    rw [eventCalls_restart] at hmem
    cases hmem
  | tick u t =>
    simp only [Event.node, Event.time] at hnode hsame htime ht ⊢
    obtain ⟨hO, hI⟩ := (queues_iff rho).mp (runQueues rho e u)
    obtain ⟨X, Z, W, hXZW, hX, hZ, hW⟩ := tickCalls_split rho hn (rho.stateBefore e u) u t hO
      (fun t' hs => hI hs)
    rw [eventCalls_tick, hXZW, List.append_assoc] at hq
    -- the position of the `attest` call is at least `X.length`
    have hkX : X.length ≤ k := by
      by_contra hlt
      push Not at hlt
      rw [List.getElem?_append_left hlt] at hq
      obtain ⟨B, acc, hB, -⟩ := (ownBlocks_iff hn).mp hX _ (List.mem_of_getElem? hq)
      cases hB
    have hkZ : k < X.length + Z.length := by
      by_contra hge
      push Not at hge
      rw [← List.append_assoc, List.getElem?_append_right (by simp; omega)] at hq
      exact noAttest_iff.mp hW src signed (List.mem_of_getElem? hq)
    rcases Nat.lt_or_eq_of_le hee with hlt | rfl
    · -- an earlier event of the node at the same time: a restart (no calls) or the same tick
      exfalso
      have hk2 := List.pairwise_iff_getElem.mp hv.sorted e' e he' he hlt
      rw [(List.getElem?_eq_some_iff.mp hev').2, (List.getElem?_eq_some_iff.mp hev).2] at hk2
      cases ev' with
      | deliver w o t' =>
        rcases hk2 with h | ⟨-, h⟩
        · simp only [Event.time] at h ht; exact absurd ht (ne_of_lt h)
        · simp [Event.phase] at h
      | restart w t' =>
        rw [calls_of rho hn hev', eventCalls_restart] at hq'
        simp at hq'
      | tick w t' =>
        change w = u at hsame
        change t' = t at ht
        subst hsame ht
        have := (List.Nodup.getElem_inj_iff hv.nodup (i := e') (j := e) (hi := he') (hj := he)).mp
          ((List.getElem?_eq_some_iff.mp hev').2.trans (List.getElem?_eq_some_iff.mp hev).2.symm)
        omega
    · -- the same tick: a call before the `attest` call is one of `X`
      have hk'X : k' < X.length := by omega
      rw [calls_of rho hn hev, eventCalls_tick, hXZW, List.append_assoc,
        List.getElem?_append_left hk'X] at hq'
      obtain ⟨B, acc, hB, hp, hs⟩ := (ownBlocks_iff hn).mp hX _ (List.mem_of_getElem? hq')
      subst hB
      exact ⟨B, acc, rfl, hp.trans hnode, hs⟩

end Consensus.EpbsGoldilocks.FGProjection.RunCuts

end
