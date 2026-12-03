module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FullParentSample
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Schedule
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Service

public section

namespace Consensus.EpbsGoldilocks

private theorem present_full {x : Node} {k : Bool} (h : (AC.present x k).status = .full) :
    AC.present x k = x := by
  obtain ⟨r,s⟩ := x
  unfold AC.present at h ⊢
  cases s <;> cases k <;> first | rfl | cases h

/-- A HEAD naming a FULL tip requires a verified envelope and a sample,
including when the walk retreats to an eligible ancestor. For a reflexive FULL vote
the wire presentation must also have preserved the chosen status. -/
theorem tryHead_full_ready (sp : Goldilocks.AC.ACParams) (A : State sp.n) (Φ : Frame sp.n)
    (t : Time) (k : Fin sp.n) (e : AC.Em sp) (he : e ∈ (AC.tryHead sp A Φ t k).2)
    {a : HeadVote sp.n} (ha : e.msg = .head a) {B : Beacon sp.n} (hB : B ∈ Φ.tree)
    (ht : a.target = ⟨B.root,.full⟩) :
    ReadyPayload B A.holds (fun P => ∃ u < sp.ts (sp.slot t) + sp.Δ,
      (⟨P.slot, P.root, P.payload⟩, u) ∈ A.observations) id := by
  classical
  unfold AC.tryHead at he
  dsimp only at he
  split at he
  · cases he
  split at he
  · cases he
  split at he
  · cases he
  let observed := fun (P : Envelope sp.n) => ∃ u < sp.ts (sp.slot t) + sp.Δ,
    (⟨P.slot, P.root, P.payload⟩, u) ∈ A.observations
  let ready := fun x => ∀ C ∈ Φ.tree, Extends Φ ⟨C.root,.full⟩ x →
    ReadyPayload C A.holds observed id
  let H := (AC.walk sp A Φ t false).2.1
  let pick := Confirmation.deepest Φ fun x => Extends Φ ⟨Φ.F.root,.pending⟩ x ∧
    Extends Φ x H ∧ ready x
  let x := if ready H then H else pick.getD ⟨Φ.F.root,.pending⟩
  have hm := congrArg (fun z : AC.Em sp => z.msg) (List.mem_singleton.mp he)
  have htarget : AC.present x ((AC.beacon sp Φ x).slot == sp.slot t) = ⟨B.root,.full⟩ :=
    (congrArg Ballot.target (Message.head.inj (hm.symm.trans ha))).trans ht
  have hx : x = ⟨B.root,.full⟩ :=
    (present_full (congrArg Node.status htarget)).symm.trans htarget
  have hr : ready x := by
    by_cases h : ready H
    · simpa only [x, ite_eq_left h] using h
    · have hnot : pick ≠ none := by
        intro hnone
        simp only [x, ite_eq_right h, hnone, Option.getD_none] at hx
        cases congrArg Node.status hx
      unfold x
      rw [ite_eq_right h]
      unfold pick Confirmation.deepest at hnot ⊢
      split
      · rename_i hchoice
        exact hchoice.choose_spec.1.2.2
      · rename_i hchoice
        exact (hnot (dite_eq_right hchoice)).elim
  exact hr B hB (hx.symm ▸ Relation.ReflTransGen.refl)

/-- A HEAD naming a FULL tip carries evidence of a verified binding envelope. -/
theorem tryHead_full_envelope (sp : Goldilocks.AC.ACParams) (A : State sp.n) (Φ : Frame sp.n)
    (t : Time) (k : Fin sp.n) (e : AC.Em sp) (he : e ∈ (AC.tryHead sp A Φ t k).2)
    {a : HeadVote sp.n} (ha : e.msg = .head a) {B : Beacon sp.n} (hB : B ∈ Φ.tree)
    (ht : a.target = ⟨B.root,.full⟩) : ∃ P, A.holds P ∧ P.Binds B id := by
  obtain ⟨P, hh, hb, _⟩ := tryHead_full_ready sp A Φ t k e he ha hB ht
  exact ⟨P, hh, hb⟩

/-- Separate actual extending signatures into a vote for this exact FULL node or a
path whose first edge witnesses a FULL-binding child. This does not assume support. -/
theorem head_full_actual_or_child {n : Nat} {Φ : Frame n} {V : Declaration n Node}
    {B : Beacon n} (unique : ∀ D ∈ Φ.tree, D.root = B.root → D = B)
    (h : V.participants.card < 2 * (Confirmation.actual Φ V ⟨B.root,.full⟩).card) :
    (∃ a ∈ V.held, a.target = ⟨B.root,.full⟩) ∨ ∃ C ∈ Φ.tree, ChildBinds B C .full := by
  classical
  have hcard : 0 < (Confirmation.actual Φ V ⟨B.root,.full⟩).card := by omega
  obtain ⟨k, hk⟩ := Finset.card_pos.mp hcard
  obtain ⟨a, ha, _⟩ := Finset.mem_image.mp hk
  obtain ⟨ha', hpath, _⟩ := Finset.mem_filter.mp ha
  rcases hpath.cases_head with hEq | ⟨_, ⟨D, hD, hroot, hstep⟩, _⟩
  · exact Or.inl ⟨a, ha', hEq.symm⟩
  · rcases hstep with hstep | ⟨_, C, hC, _, hbc⟩
    · cases hstep.1
    · exact Or.inr ⟨C, hC, unique D hD hroot ▸ hbc⟩

/-- A FULL-binding edge among the tallying node's retained blocks has a local sample.
Erasing payment evidence preserves both the binding and the sampled payload ID. -/
theorem head_child_sample {ep : EpbsParams} {p : Model.Public} {L : Family.Local ep p}
    (hs : FullParentsSampled L) {B C : Beacon p.n}
    (hB : B ∈ eraseBlock '' L.node.fg.tree)
    (hC : C ∈ eraseBlock '' L.node.fg.tree)
    (hbind : ChildBinds B C .full) : ∃ t, (payloadId B, t) ∈ L.node.ac.observations := by
  obtain ⟨B', hB', rfl⟩ := hB
  obtain ⟨C', hC', rfl⟩ := hC
  exact hs.sampled_of_binding (B := B') (C := C') hB' hC' hbind

open Model

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {E : Env V}

/-- Separate the HEAD obligation at an event cut. Non-reflexive evidence is
certified by the receiver's sample of the first FULL-binding parent; only a
reflexive held signature still needs its sender's evidence. -/
theorem injected_head_of_reflexive (base : Run (epbsFamily ep) E) (g : Time)
    (hv : (base.injectGST g envelopeObservations).ExecutionValid)
    (tallyFrame : let r := base.injectGST g envelopeObservations
      ∀ v i, i < r.events.length → ∀ q ∈ Reads.talliesAt ⟨E, r⟩ v i,
        q.time = r.cutTime (i+1) ∧
        q.frame.tree ⊆ eraseBlock '' (Reads.atCut ⟨E, r⟩ v (i+1)).node.fg.tree)
    (reflexive : let r := base.injectGST g envelopeObservations
      ∀ v i, i < r.events.length → ∀ q ∈ Reads.talliesAt ⟨E, r⟩ v i,
        r.point.HonestAt v q.time → ∀ B ∈ q.frame.tree,
        ∀ a ∈ q.heads.held, a.target = ⟨B.root,.full⟩ →
          ReleasedPayload ⟨E, r⟩ (payloadId B) q.time) :
    let r : (epbsSystem ep V).Run := ⟨E, base.injectGST g envelopeObservations⟩
    HeadOracle r (ReleasedPayload r) := by
  intro r v i hi q hq hon B hB a hm
  let L := Reads.atCut r v (i+1)
  obtain ⟨ht, htree⟩ := tallyFrame v i hi q hq
  have unique (D : Beacon (Fintype.card V)) (hD : D ∈ q.frame.tree)
      (hr : D.root = B.root) : D = B := by
    obtain ⟨D', hD', rfl⟩ := htree hD
    obtain ⟨B', hB', rfl⟩ := htree hB
    change D'.root = B'.root at hr
    change L.node.fg.blocks D'.root = some D' at hD'
    change L.node.fg.blocks B'.root = some B' at hB'
    rw [hr] at hD'
    exact congrArg eraseBlock (Option.some.inj (hD'.symm.trans hB'))
  rcases head_full_actual_or_child unique hm with ⟨a, ha, htarget⟩ | ⟨C, hC, hbind⟩
  · exact reflexive v i hi q hq hon B hB a ha htarget
  · have hs : FullParentsSampled L := run_fullParentsSampled r.2 (i+1) v
    obtain ⟨u, hu⟩ := head_child_sample hs (htree hB) (htree hC) hbind
    have hlen : i + 1 ≤ r.2.events.length := hi
    have ha := injected_sampleSound base g hv v (i+1) hlen (ht ▸ hon) (payloadId B) u hu
    exact ha.mono ((sample_time_le_cut r.2 hv v hlen hu).trans_eq ht.symm)

end Consensus.EpbsGoldilocks

end
