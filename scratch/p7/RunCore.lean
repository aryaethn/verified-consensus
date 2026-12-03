import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Run.Growing.Model

/-! # P7 spike: `RunCore`, a weakened `Growing.LocalRun` (scratch, not for landing)

`Growing.LocalRun` minus the fields that are false on ePBS runs built from AS4's call log
(`grouped`, `cutLaw`, `wire`, `phase_order`, `tick_public`, `msg_unforgeable`), plus `cutLawFG`,
the part of the cut law that ePBS satisfies: FG cuts are exact on `(Σ, Λ)`, AC cuts run on the
frame `fg_to_ac(Σ)`, emit what `A.step` emits and leave `(Σ, Λ)` alone, and the AC state after a
cut is unconstrained. The last point is forced: ePBS writes `ac.input` (`clock`),
`ac.proposalReceipts` (`noteProposals`) and `ac.declarations` (`ingest`) outside every AC step, and
`Trace.state` changes only at labelled cuts, so a faithful trace must put these side writes into the
`post` of the node's previous cut.

`block_unforgeable` is kept: on the call log it needs the adapter to give the own block a nonzero
position (the propose duty's acProposal cut precedes it in the same event) and has an open edge case
(an own block deferred locally but already broadcast). `tick_of_awake` and `tick_unique` are kept but
are doubtful on ePBS: `TickAt` is a `Node.exec (.tick x fgDue)` group, and at an honest proposer's
slot start that group must contain the proposal's `onBlock` cuts computed without the side writes
that ePBS makes in between.

`LocalRun.toRunCore` shows that every Goldilocks run is a `RunCore`, so a re-base would keep the
Goldilocks instance for free. The entry lemmas whose conclusions hold on ePBS but do not follow from
these fields (listed in `scratch/p7/README.md`, "RunCore obligations") would become further fields
that the ePBS adapter proves and that Goldilocks fills with today's entry lemmas. -/

namespace Consensus.Goldilocks

variable {P : Params}

namespace Node

/-- The cut law without the AC post-state. -/
def CutStepFG {A : NodeAC P} (self : Fin P.n) (t : Time) (st : NodeState A) :
    Cut A → NodeState A → Prop
  | .ac ℓ, st' =>
      ℓ.frame = frame st ∧ (A.step self st.ac ℓ.frame t ℓ.call).2 = ℓ.emits ∧
        st'.fg = st.fg ∧ st'.record = st.record
  | .fg (.block B true), st' =>
      B.slot ≤ P.slotOf t ∧ st.fg.onBlock B = some st'.fg ∧ st'.record = st.record
  | .fg (.block B false), st' => st.fg.onBlock B = none ∧ st'.fg = st.fg ∧ st'.record = st.record
  | .fg (.attestation a), st' => st'.fg = st.fg.onAttestation a ∧ st'.record = st.record
  | .fg (.attest C none), st' =>
      st.fg.attest st.record self C = none ∧ st'.fg = st.fg ∧ st'.record = st.record
  | .fg (.attest C (some a)), st' =>
      st.fg.attest st.record self C = some (a, st'.record) ∧ st'.fg = st.fg

theorem CutStepFG.of_cutStep {A : NodeAC P} {self : Fin P.n} {t : Time} {st st' : NodeState A}
    {c : Cut A} (h : CutStep self t st c st') : CutStepFG self t st c st' := by
  match c, h with
  | .ac ℓ, ⟨h1, h2, h3, h4⟩ => exact ⟨h1, by rw [h2], h3, h4⟩
  | .fg (.block B true), ⟨h1, h2, _, h4⟩ => exact ⟨h1, h2, h4⟩
  | .fg (.block B false), ⟨h1, h2⟩ => exact ⟨h1, by rw [h2], by rw [h2]⟩
  | .fg (.attestation a), ⟨h1, _, h3⟩ => exact ⟨h1, h3⟩
  | .fg (.attest C none), ⟨h1, h2⟩ => exact ⟨h1, by rw [h2], by rw [h2]⟩
  | .fg (.attest C (some a)), ⟨h1, h2, _⟩ => exact ⟨h1, h2⟩

end Node

namespace Growing

/-- **The run core**: the laws of `Growing.LocalRun` that ePBS call-log runs can satisfy. It keeps
the parameter list of `Growing.LocalRun` (the signer map `sg` is now unused) so that a re-base can
rename it in place. -/
structure RunCore {A : NodeAC P} (proposer : Nat → Fin P.n)
    (dg : Digest (List (FG.Att P.n)) A.Payload)
    (H : Time → Set (Fin P.n)) (sg : A.Msg → Fin P.n) (tr : RunTrace A)
    (ini : Fin P.n → A.State := fun _ => A.initial) : Prop where
  antitone : Antitone H
  init : ∀ y ∈ H 0, tr.init y = Node.initWith A (ini y)
  cutLawFG : ∀ y i c, tr.CallAt y i c → y ∈ H (tr.time i) →
    Node.CutStepFG y (tr.time i) (tr.state y i) c (tr.post i)
  proposerCredential : ∀ y j t B, y ∈ H t → tr.GroupAt proposer dg y j t (.block B) →
    B.proposer = proposer B.slot
  time_nonneg : ∀ i, 0 ≤ tr.time i
  time_mono : Monotone tr.time
  finite : ∀ T : Time, {i | tr.label i ≠ none ∧ tr.time i ≤ T}.Finite
  tick_unique : ∀ y j j' t, y ∈ H t →
    tr.TickAt proposer dg y j t → tr.TickAt proposer dg y j' t → j = j'
  tick_of_awake : ∀ y t, y ∈ H t → 0 ≤ t → P.IsPublic t → tr.awake y t →
    ∃ j, tr.TickAt proposer dg y j t
  awake_in_horizon : ∀ y t, y ∈ H t → tr.awake y t → tr.InHorizon t
  awake_of_call : ∀ y i, y ∈ H (tr.time i) → tr.IsCall y i → tr.awake y (tr.time i)
  restart_of_sleep : ∀ y i (u : Time), y ∈ H (tr.time i) → tr.IsCall y i → 0 ≤ u →
    u < tr.time i → ¬ tr.awake y u → (∀ j < i, tr.IsCall y j → tr.time j < u) →
    tr.RestartAt y i
  restart_at_wake : ∀ y (u v : Time), y ∈ H v → 0 ≤ u → u < v → ¬ tr.awake y u →
    tr.awake y v → ∃ k, tr.RestartAt y k ∧ u < tr.time k ∧ tr.time k ≤ v
  sleep_of_restart : ∀ y i, y ∈ H (tr.time i) → tr.RestartAt y i →
    ∃ u : Time, 0 ≤ u ∧ u < tr.time i ∧ ¬ tr.awake y u ∧
      ∀ j < i, tr.IsCall y j → tr.time j < u
  block_unforgeable : ∀ y i B, y ∈ H (tr.time i) → tr.BlockCallAt y i B →
    B.proposer ∈ H (tr.time i) → ∃ j ≤ i, tr.OwnBlockAt B.proposer j B
  att_unforgeable : ∀ y i a, y ∈ H (tr.time i) →
    (tr.AttCallAt y i a ∨ ∃ B, tr.BlockCallAt y i B ∧ a ∈ B.fgPayload) →
    a.val ∈ H (tr.time i) → ∃ j < i, tr.SignAt a.val j a

/-- Every Goldilocks run is a run core: the re-base keeps the Goldilocks instance. -/
theorem LocalRun.toRunCore {A : NodeAC P} {proposer : Nat → Fin P.n}
    {dg : Digest (List (FG.Att P.n)) A.Payload} {H : Time → Set (Fin P.n)}
    {sg : A.Msg → Fin P.n} {tr : RunTrace A} {ini : Fin P.n → A.State}
    (h : LocalRun proposer dg H sg tr ini) : RunCore proposer dg H sg tr ini where
  antitone := h.antitone
  init := h.init
  cutLawFG y i c hc hy := .of_cutStep (h.cutLaw y i c hc hy)
  proposerCredential := h.proposerCredential
  time_nonneg := h.time_nonneg
  time_mono := h.time_mono
  finite := h.finite
  tick_unique := h.tick_unique
  tick_of_awake := h.tick_of_awake
  awake_in_horizon := h.awake_in_horizon
  awake_of_call := h.awake_of_call
  restart_of_sleep := h.restart_of_sleep
  restart_at_wake := h.restart_at_wake
  sleep_of_restart := h.sleep_of_restart
  block_unforgeable := h.block_unforgeable
  att_unforgeable := h.att_unforgeable

end Growing

end Consensus.Goldilocks
