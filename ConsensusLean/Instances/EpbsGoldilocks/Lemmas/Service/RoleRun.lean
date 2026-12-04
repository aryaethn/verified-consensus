module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Roles
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.CallLog
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.Reads
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Model.Objects

public section

/-! # The role flags of a node's AC state are those of its initialisation

No node handler changes `mayHead` or `mayPtc` (`*_roles`). -/

namespace Consensus.EpbsGoldilocks

open Family Wire

namespace Family

variable {ep : EpbsParams} {p : Model.Public}

/-- The AC role flags of a node. -/
def roles (L : Local ep p) : (Nat → Bool) × (Nat → Bool) :=
  (L.node.ac.mayHead, L.node.ac.mayPtc)

theorem roles_eq (L : Local ep p) : roles L = (L.node.ac.mayHead, L.node.ac.mayPtc) := by rfl

theorem acCall_roles' {sp : Goldilocks.AC.ACParams} (self : Fin sp.n)
    (st : Goldilocks.NodeState (epbsAC sp)) (t : Time) (c) :
    ((Goldilocks.Node.acCall self st t c).1.ac.mayHead,
      (Goldilocks.Node.acCall self st t c).1.ac.mayPtc) = (st.ac.mayHead, st.ac.mayPtc) := by
  obtain ⟨h₁, h₂⟩ := (AC.sameRoles_iff _ _).mp
    (AC.step_roles sp self st.ac (Goldilocks.Node.frame st) t c)
  exact Prod.ext h₁ h₂

theorem acCall_roles (L : Local ep p) (st : Goldilocks.NodeState (epbsAC (params L)))
    (t : Time) (c) : ((Goldilocks.Node.acCall L.key st t c).1.ac.mayHead,
      (Goldilocks.Node.acCall L.key st t c).1.ac.mayPtc) = (st.ac.mayHead, st.ac.mayPtc) := by
  exact acCall_roles' (sp := params L) L.key st t c

theorem transition_onMessage_roles (L : Local ep p) (m : Message p.n) :
    roles (transition L (Goldilocks.Node.onMessage L.key L.node L.time m)) = roles L :=
  acCall_roles L L.node L.time _

theorem transition_onAttestation_roles (L : Local ep p) (a) :
    roles (transition L (Goldilocks.Node.onAttestation L.node a)) = roles L := by rfl

theorem transition_onBlock_roles (L : Local ep p) (B) :
    roles (transition L (Goldilocks.Node.onBlock L.key L.node L.time B)) = roles L := by
  unfold transition Goldilocks.Node.onBlock roles
  dsimp only
  split
  · rfl
  · split
    · rfl
    · exact acCall_roles L _ L.time _

theorem roles_publish (L : Local ep p) (o) (r) :
    roles (publish L o r) = roles (transition L r) := by rfl

private theorem ite_roles {c : Prop} [Decidable c] {a b : Local ep p} {X}
    (ha : roles a = X) (hb : roles b = X) : roles (if c then a else b) = X := by
  split <;> assumption

theorem ingest_roles (L : Local ep p) (o : Object p.n) (ds : List (Item p.n × Nat)) :
    roles (ingest L o ds) = roles L := by
  classical
  unfold ingest
  split
  · rfl
  split
  · rfl
  split
  · rfl
  split
  · rfl
  dsimp only
  split
  · split
    · exact (roles_publish _ _ _).trans (transition_onMessage_roles _ _)
    · rfl
  · split
    · exact transition_onAttestation_roles _ _
    · rfl
  · rfl
  · split
    · split
      · have hite : ∀ {c : Prop} [Decidable c] (z : List (Object p.n))
            (x : List (Nat × PaymentEvidence p.n)) (y : List (Bid p.n × Nat)) (W : Local ep p),
            roles (if c then {W with relay := z, certificates := x, reservations := y} else W) =
              roles W := by
          intro c _ z x y W; split <;> rfl
        refine (hite _ _ _ _).trans ?_
        exact (roles_publish _ (some o) _).trans (transition_onBlock_roles _ _)
      · rfl
    · rfl

theorem release_roles (L : Local ep p) : roles (release L) = roles L := by
  unfold release
  dsimp only
  split <;> rfl

theorem retry_roles (k : Nat) (L : Local ep p) : roles (retry k L) = roles L := by
  classical
  induction k generalizing L with
  | zero => rfl
  | succ k ih =>
    rw [retry]
    split
    · rfl
    · rw [ih, release_roles, ingest_roles]
      rfl

theorem process_roles (L : Local ep p) (o : Object p.n) (ds : List (Item p.n × Nat)) :
    roles (process L o ds) = roles L := by
  unfold process
  refine List.foldlRecOn (motive := fun (U : Local ep p) => roles U = roles L) _ _ rfl ?_
  intro U hU x _
  rw [retry_roles, release_roles, ingest_roles, hU]

theorem recordOwn_roles (L : Local ep p) (o : Object p.n) (ds : List (Item p.n × Nat)) :
    roles (recordOwn L o ds) = roles L := by
  classical
  have h₀ : roles (release (ingest (noteProposals L [o] ds) o ds)) = roles L := by
    rw [release_roles, ingest_roles]; rfl
  unfold recordOwn
  dsimp only
  generalize release (ingest (noteProposals L [o] ds) o ds) = A at h₀ ⊢
  generalize (if L.atTick = true then 0 else A.pending.length) = k
  have h₁ : roles (retry k A) = roles L := by rw [retry_roles, h₀]
  generalize retry k A = R at h₁ ⊢
  split
  · split
    · rw [retry_roles]
      exact (acCall_roles R R.node R.time _).trans h₁
    · exact h₁
  · exact h₁

theorem act_roles (L : Local ep p) (d : Duty) : roles (act L d).1 = roles L := by
  classical
  cases d with
  | retry => exact retry_roles _ _
  | receive t =>
    change roles (L.inbox.foldl (fun u x => process u x.1 x.2) {L with time := t, inbox := []})
      = roles L
    refine List.foldlRecOn (motive := fun (U : Local ep p) => roles U = roles L) _ _ rfl ?_
    intro U hU x _
    rw [process_roles, hU]
  | tick t => exact acCall_roles L L.node t _
  | propose s =>
    have h : roles {L with node := (Goldilocks.Node.acProposal L.node L.time).1} = roles L := by
      obtain ⟨h₁, h₂⟩ := (AC.sameRoles_iff _ _).mp (AC.proposal_roles (params L)
        (eraseState L.node.ac) (eraseFrame (Goldilocks.Node.frame L.node)) L.time)
      exact Prod.ext h₁ h₂
    simp only [act]
    split <;> exact h
  | offer s =>
    simp only [act]
    split <;> rfl
  | release =>
    change roles {release L with outbox := []} = roles L
    exact release_roles L
  | attest =>
    simp only [act]
    split
    · rfl
    · split
      · rfl
      · split <;> rfl

section Engine

variable {V : Type} [Fintype V] {E : Env V} (ρ : Model.Run (epbsFamily ep) E)

theorem releaseAll_roles (k) (nd : CallLog.EngineNode ep E) (cs) :
    roles (Model.releaseAll _ ρ.hash k nd cs).1.st = roles nd.st := by
  induction cs generalizing nd with
  | nil => rfl
  | cons c cs ih =>
    unfold Model.releaseAll
    dsimp only
    split
    · exact (ih _).trans (recordOwn_roles nd.st c _)
    · exact ih nd

theorem dutyStep_roles (y : V) (nd : CallLog.EngineNode ep E) (d : Duty) :
    roles (ρ.dutyStep y nd d).1.st = roles nd.st := by
  unfold Model.Run.dutyStep
  dsimp only
  split
  · exact (releaseAll_roles ρ _ ⟨(act nd.st d).1, nd.seen⟩ _).trans (act_roles nd.st d)
  · rfl

theorem runDuties_roles (y : V) (nd : CallLog.EngineNode ep E)
    (ds : List (Model.protoOf (epbsFamily ep) E).Duty) :
    roles (ρ.runDuties y nd ds).1.st = roles nd.st := by
  induction ds generalizing nd with
  | nil => rfl
  | cons d ds ih =>
    rw [Model.Run.runDuties_cons]
    exact (ih _).trans (dutyStep_roles ρ y nd d)

theorem tick_roles (nd : CallLog.EngineNode ep E) (y : V) (t : Time) :
    roles (ρ.tick nd y t).1.st = roles nd.st := by
  cases hw : E.awake y t
  · rw [ρ.tick_of_asleep nd y t hw]
    rfl
  · rw [ρ.tick_of_awake nd y t hw]
    exact (releaseAll_roles ρ _ _ _).trans ((runDuties_roles ρ y ⟨_, nd.seen⟩ _).trans (by rfl))

theorem deliver_roles (nd : CallLog.EngineNode ep E) (y : V) (o) (t : Time) :
    roles (ρ.deliver nd y o t).1.st = roles nd.st := by
  rw [ρ.deliver_eq nd y o t]
  exact (releaseAll_roles ρ _ _ _).trans
    ((runDuties_roles ρ y ⟨_, nd.seen ++ [o]⟩ _).trans (by rfl))

theorem restore_roles (k) (L : Local ep (Model.pubOf E)) (t : Time) :
    roles ((Model.protoOf (epbsFamily ep) E).restore k ((Model.protoOf (epbsFamily ep) E).durable L)
      t) = roles L := by
  change ((Goldilocks.Node.acCall k L.node t .restart).1.ac.mayHead,
    (Goldilocks.Node.acCall k L.node t .restart).1.ac.mayPtc) = _
  exact acCall_roles' k L.node t _

end Engine

end Family

section Run

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

/-- **The role flags at every cut are those the selection gave at initialisation.** -/
theorem roles_atCut (r : (epbsSystem ep V).Run) (y : V) (k : Nat) :
    (Reads.atCut r y k).node.ac.mayHead = (fun s => decide (r.2.ownKey y ∈ r.2.sel (.c1 s))) ∧
      (Reads.atCut r y k).node.ac.mayPtc = (fun s => decide (r.2.ownKey y ∈ r.2.sel (.ptc s))) := by
  suffices h : Family.roles (Reads.atCut r y k) =
      ((fun s => decide (r.2.ownKey y ∈ r.2.sel (.c1 s))),
      (fun s => decide (r.2.ownKey y ∈ r.2.sel (.ptc s)))) from
    ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  induction k generalizing y with
  | zero => rfl
  | succ k ih =>
    unfold Reads.atCut at ih ⊢
    cases he : r.2.events[k]? with
    | none =>
      have hw : r.2.stateBefore (k + 1) = r.2.stateBefore k := by
        simp [Model.Run.stateBefore, List.take_add_one, he]
      rw [hw]
      exact ih y
    | some e =>
      rw [r.2.stateBefore_succ he]
      cases e with
      | tick v t =>
        by_cases hy : y = v
        · subst hy
          simp only [Model.Run.step, Function.update_self]
          exact (Family.tick_roles r.2 _ y t).trans (ih y)
        · simpa only [Model.Run.step, Function.update_of_ne hy] using ih y
      | deliver v o t =>
        by_cases hy : y = v
        · subst hy
          simp only [Model.Run.step, Function.update_self]
          exact (Family.deliver_roles r.2 _ y o t).trans (ih y)
        · simpa only [Model.Run.step, Function.update_of_ne hy] using ih y
      | restart v t =>
        by_cases hy : y = v
        · subst hy
          simp only [Model.Run.step, Function.update_self]
          exact (Family.restore_roles _ _ t).trans (ih y)
        · simpa only [Model.Run.step, Function.update_of_ne hy] using ih y

end Run

end Consensus.EpbsGoldilocks

end
