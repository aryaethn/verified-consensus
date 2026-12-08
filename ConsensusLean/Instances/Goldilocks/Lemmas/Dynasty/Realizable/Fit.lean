module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Realizable.LightBudgets
import ConsensusLean.Lemmas.Problem.Valset.Basic
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Sources of a witness fit

A policy is *quiet* on a transaction `x` when every `x`-only log replays to the seed vector.
Quiet replay with a positive seed gives a witness fit at five or more validators
(`witnessFit_of_quiet`): the seed has a light slot, outside any fixed participation committee of
at most two keys. Quiet replay follows from an inert witness transaction and capture stability at
empty pops (`quiet_replay`, `witnessFit_of_idle`); a quiet policy with a positive seed table has a
light witness transaction even without a positive seed vector (`lightWitnessTx_of_quiet`). -/

namespace Consensus.Goldilocks.Dynasty.Realizable
open Consensus Goldilocks.AsChainShape

variable {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] in
/-- One committed entry extends the replay by one policy step. -/
private theorem replay_append (M : Valset.Policy V) (L : Valset.CommittedLog)
    (e : Valset.Entry) : M.replay (L ++ [e]) = M.step (M.replay L) e := by
  unfold Valset.Policy.replay
  rw [List.foldl_append]
  rfl

omit [Fintype V] in
/-- **Quiet replay.** An inert (hence unauthorized) transaction never steps the policy, and a
handoff with an empty queue pops nothing; when such a handoff keeps the captured vector, every
log whose requests all carry the inert transaction replays to the seed vector with an empty
queue. -/
theorem quiet_replay (M : Valset.Policy V) {Q : M.Serves} {Idx : Type} {D : Valset.Service Idx}
    (B : Valset.ServiceBinding M Q D) (hI : M.Integrity)
    (hidle : ∀ pre h f, B.popped (M.replay pre).1 h f = ∅ →
      M.captured (M.handoff (M.replay pre).1 h f) = M.captured (M.replay pre).1)
    {x : Tx} (hx : M.inert x) (L : Valset.CommittedLog)
    (hL : ∀ y t, Valset.Entry.request y t ∈ L → y = x) :
    M.captured (M.replay L).1 = M.captured M.init ∧ B.queue (M.replay L).1 = [] := by
  induction L using List.reverseRecOn with
  | nil => exact ⟨rfl, B.queueInit⟩
  | append_singleton L e ih =>
    obtain ⟨hc, hq⟩ := ih fun y t hm => hL y t (List.mem_append_left _ hm)
    rw [replay_append]
    cases e with
    | request y t =>
      have hy : y = x := hL y t (List.mem_append_right _ (List.mem_singleton_self _))
      subst hy
      rw [hI.invalidNoop _ _ _ (hI.inertUnauthorized _ hx)]
      exact ⟨hc, hq⟩
    | handoff h f =>
      have hpop : B.popped (M.replay L).1 h f = ∅ := by
        rw [← Finset.card_eq_zero, B.workConserving, hq]; rfl
      change M.captured (M.activate (M.rotate (M.handoff (M.replay L).1 h f) h f) h f) = _ ∧
        B.queue (M.activate (M.rotate (M.handoff (M.replay L).1 h f) h f) h f) = []
      rw [B.activationCaptured, B.rotationCaptured, hidle L h f hpop, hc, B.activationQueue,
        B.rotationQueue, B.queueAfterPop, hq, List.drop_nil]
      exact ⟨rfl, rfl⟩

omit [DecidableEq V] in
/-- **A quiet policy with a positive seed vector fits the witnesses** at five or more
validators: a light slot of the seed, outside the fixed participation committee when that
committee has at most two keys. -/
theorem witnessFit_of_quiet {S : Setup} {A : ContractAssumptions S} (K : DynamicContract S A)
    (M : Valset.Policy (Valset.Slot V)) {x : Tx}
    (hquiet : ∀ L : Valset.CommittedLog, (∀ y t, Valset.Entry.request y t ∈ L → y = x) →
      M.captured (M.replay L).1 = M.captured M.init)
    (hseed : ∀ v, 0 < M.captured M.init v) (hn : 5 ≤ Fintype.card V) : WitnessFit K M := by
  rw [witnessFit_iff K M]
  rintro ⟨n, ΔAC, hΔ, ΔF, hΔF⟩ (h : n = Fintype.card V)
  subst h
  have hlight : ∀ z, 3 * M.captured M.init z < total (M.captured M.init) →
      LightWitnessTx M x z := fun z hz => (lightWitnessTx_iff M x z).mpr fun L hL => by
    change 3 * M.captured (M.replay L).1 z < total (M.captured (M.replay L).1)
    rw [hquiet L hL]; exact hz
  by_cases hsmall : ∃ k T, S.vote.participationKind = some k ∧
      S.vote.kindSel ⟨Fintype.card V, ΔAC, hΔ, ΔF, hΔF⟩ k = .fixed T ∧ T.card ≤ 2
  · obtain ⟨k, T, hk, hT, hc⟩ := hsmall
    obtain ⟨z, hzT, hz⟩ := Valset.exists_light_outside _ hn hseed T hc
    refine ⟨x, z, hlight z hz, fun k' T' hk' hT' => Or.inl ?_⟩
    obtain rfl : k' = k := Option.some.inj (hk'.symm.trans hk)
    obtain rfl : T' = T := Model.SelSpec.fixed.inj (hT'.symm.trans hT)
    rwa [Fin.cast_eq_self]
  · push Not at hsmall
    have htot : 0 < total (M.captured M.init) :=
      Finset.sum_pos (fun v _ => hseed v) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    obtain ⟨z, hz⟩ := Valset.exists_light _ (by omega) htot
    refine ⟨x, z, hlight z hz, fun k T hk hT => Or.inr ?_⟩
    have h3 : (3 : ℚ) ≤ T.card := by exact_mod_cast hsmall k T hk hT
    change (1 : ℚ) < 1 / 2 * T.card
    linarith only [h3]

omit [DecidableEq V] in
/-- **An idle-stable policy with an inert transaction and a positive seed vector fits the
witnesses** at five or more validators. -/
theorem witnessFit_of_idle {S : Setup} {A : ContractAssumptions S} (K : DynamicContract S A)
    (M : Valset.Policy (Valset.Slot V)) {Q : M.Serves}
    {Idx : Type} {D : Valset.Service Idx} (B : Valset.ServiceBinding M Q D) (hI : M.Integrity)
    (hidle : ∀ pre h f, B.popped (M.replay pre).1 h f = ∅ →
      M.captured (M.handoff (M.replay pre).1 h f) = M.captured (M.replay pre).1)
    (hord : ∃ x, M.inert x) (hseed : ∀ v, 0 < M.captured M.init v)
    (hn : 5 ≤ Fintype.card V) : WitnessFit K M := by
  obtain ⟨x, hx⟩ := hord
  exact witnessFit_of_quiet K M (fun L hL => (quiet_replay M B hI hidle hx L hL).1) hseed hn

omit [DecidableEq V] in
/-- **A quiet policy has a light witness transaction** at four or more validators, from the
positive seed table alone. -/
theorem lightWitnessTx_of_quiet (M : Valset.Policy (Valset.Slot V)) (hM : M.Admissible)
    {x : Tx} (hquiet : ∀ L : Valset.CommittedLog,
      (∀ y t, Valset.Entry.request y t ∈ L → y = x) →
        M.captured (M.replay L).1 = M.captured M.init)
    (hn : 4 ≤ Fintype.card V) : ∃ z, LightWitnessTx M x z := by
  obtain ⟨z, hz⟩ := Valset.exists_light (M.captured M.init) hn
    (hM.positive [] (by simp only [Fintype.card_fin]; omega))
  exact ⟨z, (lightWitnessTx_iff M x z).mpr fun L hL => by
    change 3 * M.captured (M.replay L).1 z < total (M.captured (M.replay L).1)
    rw [hquiet L hL]; exact hz⟩

end Consensus.Goldilocks.Dynasty.Realizable

end
