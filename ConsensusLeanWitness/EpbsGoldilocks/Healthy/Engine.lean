module
public import ConsensusLeanWitness.EpbsGoldilocks.Healthy.Duty

@[expose] public section

/-! # Healthy kit: engine steps on symbolic states

`dutyStep_eq`: a selected duty whose action is known. `releaseAll_cons`: the release of a node's
own candidate whose carried objects it has seen. `S0`: the initial symbolic state of a node. -/

namespace Consensus.EpbsGoldilocks.Healthy

variable {hz : Nat}

open Goldilocks Model

variable {es : List (Event VH PH.Object)}

theorem dutyStep_eq {v : VH} {S S' : Sym} {rc rc' : List (Family.ReleaseCheck N)}
    {E : List PH.Object} {d : PH.Duty} {cands : List (Family.Candidate N)}
    (hsel : baseH.ownKey v ∈ baseH.sel (PH.role d))
    (hact : PH.act (S.loc rc) d = (S'.loc rc', cands)) :
    (runH es hz).dutyStep v (S.nd rc E) d =
      releaseAll PH hashH (baseH.ownKey v) (S'.nd rc' E)
        ((runH es hz).signedCandidate v d cands) := by
  unfold Run.dutyStep
  rw [ite_eq_left (show (runH es hz).ownKey v ∈ (runH es hz).sel (PH.role d) from hsel)]
  change releaseAll PH hashH (baseH.ownKey v) ⟨(PH.act (S.loc rc) d).1, E⟩
    ((runH es hz).signedCandidate v d (PH.act (S.loc rc) d).2) = _
  rw [hact]
  rfl

theorem dutyStep_skip {v : VH} {S : Sym} {rc : List (Family.ReleaseCheck N)}
    {E : List PH.Object} {d : PH.Duty} (hsel : baseH.ownKey v ∉ baseH.sel (PH.role d)) :
    (runH es hz).dutyStep v (S.nd rc E) d = (S.nd rc E, []) := by
  unfold Run.dutyStep
  exact ite_eq_right (show (runH es hz).ownKey v ∉ (runH es hz).sel (PH.role d) from hsel)

theorem releaseAll_nil (k : Key pubH) (nd : Model.Node PH) : 
    releaseAll PH hashH k nd [] = (nd, []) :=
  rfl

theorem releaseAll_cons {k : Key pubH} {S S' : Sym} {rc rc' : List (Family.ReleaseCheck N)}
    {E : List PH.Object} {c : PH.Object} {cs : List PH.Object}
    (hc : ∀ x ∈ c.carried, x ∈ closure E)
    (hr : PH.recordOwn (S.loc rc) c (digests hashH c) = S'.loc rc') :
    releaseAll PH hashH k (S.nd rc E) (c :: cs) =
      let r := releaseAll PH hashH k (S'.nd rc' (E ++ [c])) cs
      (r.1, c :: r.2) := by
  have hrel : (releasable E c && PH.dependencies.ready (closure E) c) = true := by
    simp only [releasable, List.all_eq_true, decide_eq_true_eq, Bool.and_eq_true]
    exact ⟨hc, rfl⟩
  simp only [Model.releaseAll]
  split
  swap
  · rename_i h; exact absurd hrel h
  change (let r := releaseAll PH hashH k ⟨PH.recordOwn (S.loc rc) c (digests hashH c), E ++ [c]⟩ cs
    (r.1, c :: r.2)) = _
  rw [hr]
  rfl

/-- A signed candidate list. -/
theorem signedCandidate_eq {v : VH} {d : PH.Duty} (hsel : baseH.ownKey v ∈ baseH.sel (PH.role d))
    (cands : List (Model.Msg PH.Item PH.Body × List PH.Object))
    (hc : ∀ c ∈ cands, baseH.ownKey v ∈ baseH.sel (PH.candidateRole d c.1)) :
    (runH es hz).signedCandidate v d cands =
      cands.map fun c => .mk (.signed (baseH.ownKey v) (PH.candidateRole d c.1)) c.1 c.2 := by
  unfold Run.signedCandidate
  rw [ite_eq_left (show (runH es hz).ownKey v ∈ (runH es hz).sel (PH.role d) from hsel)]
  induction cands with
  | nil => rfl
  | cons c cs ih =>
    rw [List.filterMap_cons_some (b := (Obj.mk (.signed (baseH.ownKey v) (PH.candidateRole d c.1))
      c.1 c.2 : PH.Object)) (by exact ite_eq_left (hc c List.mem_cons_self)),
      ih (fun c' h => hc c' (List.mem_cons_of_mem _ h))]
    rfl

/-! ## The initial state -/

/-- The initial symbolic state of node `v`. -/
noncomputable def S0 (v : VH) : Sym where
  key := v
  ac := {
    latestConfirmed := ⟨0, .pending⟩
    proposerKey := v
    blocks := [(G, 0)]
    mayHead := fun s => decide (baseH.ownKey v ∈ baseH.sel (.c1 s))
    mayPtc := fun s => decide (baseH.ownKey v ∈ baseH.sel (.ptc s)) }
  fg := st0
  record := FG.Record.empty
  time := 0
  seen := []
  outbox := []
  released := []
  offered := []
  relay := []
  certificates := []
  c := [G]
  hr := [0]
  F := G
  cc := [G]
  fi := 0

theorem S0_ok (v : VH) : (S0 v).Ok where
  chain := rooted_G.1
  store r X := by
    change (Store.init acH.genesisPayload : StoreH).blocks r = some X ↔ X ∈ [G] ∧ X.root = r
    simp only [Store.init, List.mem_singleton]
    split <;> rename_i hr
    · constructor
      · intro h; cases h; exact ⟨rfl, hr.symm⟩
      · rintro ⟨rfl, -⟩; rfl
    · simp only [reduceCtorEq, false_iff, not_and]
      rintro rfl rfl; exact hr rfl
  fidx := rfl
  hJ := List.mem_singleton.2 rfl
  cmap := rfl
  Fmap := rfl
  viable B hB := by
    change B ∈ [G] at hB
    rw [List.mem_singleton] at hB; subst hB
    exact iff_of_true (Or.inl le_rfl) List.mem_cons_self

theorem initWorld_eq (v : VH) : (runH es hz).initWorld v = (S0 v).nd [] [] := rfl

end Consensus.EpbsGoldilocks.Healthy

end
