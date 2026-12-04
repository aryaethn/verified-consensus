module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.LocalRun
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Model.Objects

public section

/-! # Unforgeability of the ePBS run trace

Before event `e`, every node keeps the processed-attestation invariant `AttInv` for the
attestations signed by a call of an earlier event (`SignedBefore e`) and the keys honest at the
event's time, and every FG attestation released by an earlier event `j` was signed by a call of
an event up to `j` (`attInv_run`). A delivery keeps the invariant by `Unforgeable`: a part of the
delivered object signed by an honest key was released earlier, hence signed earlier. An event's
calls then process, with an honest signer, only attestations signed by an earlier event or by an
earlier call of the event (`good_calls`), which is the trace's `unforgeable` field cut by cut
(`fg_unforgeable`). -/

namespace Consensus.EpbsGoldilocks.FGProjection.RunCuts

open Goldilocks Model Consensus.EpbsGoldilocks.Family Calls

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {E : Env V}
  (rho : Model.Run (epbsFamily ep) E) (hn : 0 < (pubOf E).n)

/-- `a` is signed by an FG call of an event before `e`. -/
def SignedBefore (e : Nat) (a : FG.Att (pubOf E).n) : Prop :=
  ∃ e' < e, signedIn (calls rho hn e') a

/-- The keys honest at the time of event `e`. -/
def HonAt (e : Nat) (k : Fin (pubOf E).n) : Prop := k ∈ honestAt rho (evTime rho e)

theorem signedBefore_iff {e : Nat} {a : FG.Att (pubOf E).n} :
    SignedBefore rho hn e a ↔ ∃ e' < e, signedIn (calls rho hn e') a := Iff.rfl

omit [DecidableEq V] in
theorem honAt_iff {e : Nat} {k : Fin (pubOf E).n} :
    HonAt rho e k ↔ k ∈ honestAt rho (evTime rho e) := Iff.rfl

theorem SignedBefore.mono {e e' : Nat} (h : e ≤ e') {a : FG.Att (pubOf E).n}
    (ha : SignedBefore rho hn e a) : SignedBefore rho hn e' a := by
  obtain ⟨e₀, h₀, ha⟩ := ha
  exact ⟨e₀, by omega, ha⟩

theorem signedBefore_succ {e : Nat} {a : FG.Att (pubOf E).n}
    (ha : SignedBefore rho hn e a ∨ signedIn (calls rho hn e) a) :
    SignedBefore rho hn (e + 1) a := by
  rcases ha with ha | ha
  · exact ha.mono rho hn (Nat.le_succ e)
  · exact ⟨e, Nat.lt_succ_self e, ha⟩

theorem HonAt.anti (hv : rho.ExecutionValid) {e e' : Nat} (h : e ≤ e') {k : Fin (pubOf E).n}
    (hk : HonAt rho e' k) : HonAt rho e k :=
  honestAt_antitone rho (evTime_mono rho hv h) hk

/-- The invariant before event `e`. -/
def RunInv (e : Nat) : Prop :=
  (∀ v, AttInv (SignedBefore rho hn e) (HonAt rho e) (rho.stateBefore e v).st) ∧
    ∀ j < e, ∀ o ∈ rho.releasesAt j, ∀ a, o.msg = .data (.fg a) → SignedBefore rho hn (j + 1) a

/-- Event `e` keeps the invariant: its calls, the node it leaves, and what it releases. -/
theorem stepOk_event (hv : rho.ExecutionValid) {e : Nat} {ev : Event V (Pr ep E).Object}
    (he : rho.events[e]? = some ev) (hI : RunInv rho hn e) :
    StepOk hn (SignedBefore rho hn e) (HonAt rho e) (calls rho hn e)
      (rho.stateBefore (e + 1) ev.node) (rho.releasesAt e) := by
  rw [calls_of rho hn he, Run.stateBefore_succ rho he]
  cases ev with
  | tick u t =>
    simp only [Event.node, Run.step, Function.update_self]
    have hr : rho.releasesAt e = (rho.tick (rho.stateBefore e u) u t).2 := by
      simp only [Run.releasesAt, he]
    rw [hr, eventCalls_tick]
    exact stepOk_tick rho hn _ u t (hI.1 u)
  | deliver u o t =>
    simp only [Event.node, Run.step, Function.update_self]
    have hr : rho.releasesAt e = (rho.deliver (rho.stateBefore e u) u o t).2 := by
      simp only [Run.releasesAt, he]
    rw [hr, eventCalls_deliver]
    refine stepOk_deliver rho hn _ u o t (hI.1 u) (partsOk_iff.mpr fun w hw => ?_)
    refine fgOk_iff.mpr fun a hm hs hh => ?_
    have ht : evTime rho e = t := evTime_of he
    have hh' : rho.key a.val ∉ rho.faultyAt t := by
      have := (mem_honestAt rho).mp ((honAt_iff rho).mp hh)
      rw [ht] at this
      exact this
    have hsig : rho.signerOf w = some (rho.key a.val) := by
      obtain ⟨au, m, cs⟩ := w
      simp only [Obj.auth] at hs
      subst hs
      rfl
    obtain ⟨j, t', hj, -, hw'⟩ := hv.unforgeable e u o t he w hw _ hsig hh'
    exact (hI.2 j hj w hw' a hm).mono rho hn (by omega)
  | restart u t =>
    simp only [Event.node, Run.step, Function.update_self]
    have hr : rho.releasesAt e = [] := by simp only [Run.releasesAt, he]
    rw [hr, eventCalls_restart]
    exact StepOk.of_callsOk hn CallsOk.nil (attInv_restore _ _ _ (hI.1 u)) (fun o ho => by cases ho)

/-- **The run invariant.** -/
theorem runInv (hv : rho.ExecutionValid) (e : Nat) : RunInv rho hn e := by
  induction e with
  | zero =>
    refine ⟨fun v => attInv_iff.mpr ⟨fun z hz => ?_, fun z hz => ?_, fun x hx => ?_,
      fun c hc => ?_, fun w hw => ?_, fun f hf => ?_⟩, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    · change z ∈ ([] : List (Wire.Object (pubOf E).n)) at hz; cases hz
    · change z ∈ ([] : List (Wire.Object (pubOf E).n)) at hz; cases hz
    · change x ∈ ([] : List (Wire.Object (pubOf E).n × List (Wire.Item (pubOf E).n × Nat))) ++ []
        at hx
      simp at hx
    · change c ∈ ([] : List (Candidate (pubOf E).n)) at hc; cases hc
    · change w ∈ ([] : List (Nat × Wire.Object (pubOf E).n)) at hw; cases hw
    · change f ∈ ([] : List (Forward (pubOf E).n)) at hf; cases hf
  | succ e ih =>
    have hA : ∀ a, SignedBefore rho hn e a ∨ signedIn (calls rho hn e) a →
        SignedBefore rho hn (e + 1) a := fun a ha => signedBefore_succ rho hn ha
    have hH : ∀ k, HonAt rho (e + 1) k → HonAt rho e k := fun k hk =>
      HonAt.anti rho hv (Nat.le_succ e) hk
    cases he : rho.events[e]? with
    | none =>
      have hl : rho.events.length ≤ e := List.getElem?_eq_none_iff.mp he
      have hs : rho.stateBefore (e + 1) = rho.stateBefore e := by
        simp only [Run.stateBefore, List.take_of_length_le hl,
          List.take_of_length_le (by omega : rho.events.length ≤ e + 1)]
      have hr : rho.releasesAt e = [] := by simp only [Run.releasesAt, he]
      refine ⟨fun v => ?_, fun j hj => ?_⟩
      · rw [hs]
        exact ((ih.1 v).mono fun a h => SignedBefore.mono rho hn (Nat.le_succ e) h).mono_hon hH
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
        · exact ih.2 j hj
        · rw [hr]; intro o ho; cases ho
    | some ev =>
      have hS := stepOk_event rho hn hv he ih
      refine ⟨fun v => ?_, fun j hj => ?_⟩
      · by_cases hv' : v = ev.node
        · subst hv'
          exact ((stepOk_iff hn).mp hS).2.1.mono hA |>.mono_hon hH
        · rw [Run.stateBefore_succ rho he, step_other rho (rho.stateBefore e) ev hv']
          exact ((ih.1 v).mono fun a h => SignedBefore.mono rho hn (Nat.le_succ e) h).mono_hon hH
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
        · exact ih.2 j hj
        · intro o ho a ha
          exact hA a (((stepOk_iff hn).mp hS).2.2 o ho a ha)

/-- An event's calls process, with a signer honest at its time, only attestations signed by an
earlier event or an earlier call of the event. -/
theorem good_calls (hv : rho.ExecutionValid) (e : Nat) :
    Good (SignedBefore rho hn e) (HonAt rho e) (calls rho hn e) := by
  cases he : rho.events[e]? with
  | none =>
    rw [calls_none rho hn he]
    exact CallsOk.nil.good
  | some ev => exact ((stepOk_iff hn).mp (stepOk_event rho hn hv he (runInv rho hn hv e))).1

/-- The `k`-th call of event `e`, an `attest` call that signs `a`, is a signing of `a` by its
signer at cut `offs e + k`. -/
theorem signAt_of_call {e k : Nat} (hk : k < (calls rho hn e).length)
    {src : NodeBlock (sp ep E hn).toParams (epbsAC (sp ep E hn)).Payload}
    {a : FG.Att (sp ep E hn).toParams.n} (h : (calls rho hn e)[k] = .attest src (some a)) :
    (runTrace rho hn).projFG.SignAt a.val (offs rho hn e + k) a := by
  have he : e < rho.events.length := by
    by_contra hle
    have hc := calls_none rho hn (List.getElem?_eq_none_iff.mpr (Nat.le_of_not_lt hle))
    simp [hc] at hk
  have hc := cuts_at rho hn he hk
  have hl : (runTrace rho hn).projFG.label (offs rho hn e + k) = some (.attest src (some a)) := by
    simp only [RunTrace.projFG, label_of hc, Option.bind_some, RunTrace.fgLabel]
    rw [h]
    rfl
  refine ⟨src, ?_, hl⟩
  have hs := fg_exec rho hn _ _ hl
  simp only [FGLabel.Step] at hs
  obtain ⟨-, hs⟩ := hs
  split at hs
  · rename_i a' Λ' hat
    obtain ⟨rfl, -⟩ := Option.some.inj hs.1 |> fun h => (⟨h, hs.2⟩ : _ ∧ _)
    exact (Store.attest_val hat).symm
  · exact absurd hs.1 (Option.some_ne_none _)

/-- A released FG attestation occurs in the projection's signing trace. -/
theorem signAt_of_release (hv : rho.ExecutionValid) {j : Nat}
    {o : Wire.Object (pubOf E).n} (ho : o ∈ rho.releasesAt j)
    {a : FG.Att (pubOf E).n} (hm : o.msg = .data (.fg a)) :
    ∃ i, (runTrace rho hn).projFG.SignAt a.val i a := by
  obtain ⟨e, _, he⟩ := (runInv rho hn hv (j+1)).2 j (Nat.lt_succ_self j) o ho a hm
  obtain ⟨src, hsrc⟩ := signedIn_iff.mp he
  obtain ⟨k, hk, hcall⟩ := List.mem_iff_getElem.mp hsrc
  exact ⟨offs rho hn e + k, signAt_of_call rho hn hk hcall⟩

/-- **Unforgeability.** An attestation processed at a cut with a signer honest then was signed
by that signer at an earlier cut. -/
theorem fg_unforgeable (hv : rho.ExecutionValid) (y : Fin (Fintype.card V)) (i : Nat)
    (a : FG.Att (sp ep E hn).toParams.n) (hp : (runTrace rho hn).projFG.ProcessAt y i a)
    (ha : a.val ∈ honestAt rho ((runTrace rho hn).projFG.time i)) :
    ∃ j < i, (runTrace rho hn).projFG.SignAt a.val j a := by
  obtain ⟨ℓ, ⟨-, hl⟩, haℓ⟩ := hp
  rcases hc : (cuts rho hn)[i]? with _ | c
  · simp [RunTrace.projFG, label_none hc] at hl
  obtain ⟨he, hj, hi, hℓ⟩ := cuts_inv rho hn hc
  have hl' : ℓ = c.2.2 := by
    simp only [RunTrace.projFG, label_of hc, Option.bind_some, RunTrace.fgLabel] at hl
    exact (Option.some.inj hl).symm
  have ht : (runTrace rho hn).projFG.time i = evTime rho c.1 := time_of hc
  rw [hl', hℓ] at haℓ
  rw [ht] at ha
  have hsig : ∀ ℓs : List (Label ep (pubOf E) hn), signedIn ℓs a →
      ∃ k, ∃ hk : k < ℓs.length, ∃ src, ℓs[k] = .attest src (some a) := by
    intro ℓs h
    obtain ⟨src, hm⟩ := signedIn_iff.mp h
    obtain ⟨k, hk, hkm⟩ := List.mem_iff_getElem.mp hm
    exact ⟨k, hk, src, hkm⟩
  rcases (good_iff.mp (good_calls rho hn hv c.1)) c.2.1 hj a haℓ ha with h | h
  · obtain ⟨e', he', h⟩ := (signedBefore_iff rho hn).mp h
    obtain ⟨k, hk, src, hkm⟩ := hsig _ h
    refine ⟨offs rho hn e' + k, ?_, signAt_of_call rho hn hk hkm⟩
    have h1 := offs_mono rho hn (show e' + 1 ≤ c.1 by omega)
    rw [offs_succ] at h1
    omega
  · obtain ⟨k, hk, src, hkm⟩ := hsig _ h
    have hk' : k < c.2.1 := by simp at hk; omega
    refine ⟨offs rho hn c.1 + k, by omega,
      signAt_of_call rho hn (by omega) ((List.getElem_take ..).symm.trans hkm)⟩

end Consensus.EpbsGoldilocks.FGProjection.RunCuts

end
