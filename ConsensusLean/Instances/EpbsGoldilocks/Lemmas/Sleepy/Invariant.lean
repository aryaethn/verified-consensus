module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.HonestHead
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Sleepy
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Service
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AvailablePrefix
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FullParentSample
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OptimisticSupporter
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordWriter
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.SampleTiming
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant

/-! # The ePBS Sleepy invariant at engine cuts

Confirmation witnesses keep the tally's slot and refined node. The same engine event can
make more than one AC call, and a regular result can be vetoed without ceasing to be an event. -/

set_option linter.style.longFile 2900

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]
  {r : (epbsSystem ep V).Run}

/-- Like `ConfirmedEvent`, but retaining the slot of the HEAD batch read by the selection. -/
def SlottedConfirmation (r : (epbsSystem ep V).Run) (y : V) (i p s : Nat) (x : Node) : Prop :=
  ∃ e, (eventLog r y i)[p]? = some e ∧ ∃ ℓ, e.cut = .ac ℓ ∧
    ((∃ q ∈ e.acPost.tallies.take (e.acPost.tallies.length - e.acPre.tallies.length),
      q.kind = .regular ∧ q.slot = s ∧
        Confirmation.getConfirmation q.frame q.slot q.heads = some x) ∨
    let sp := Family.params (Reads.atCut r y i)
    let t := evtTime r i
    let Φ := eraseFrame ℓ.frame
    s = sp.slot t ∧ ∃ U, OptimisticInput e ℓ t U ∧ Confirmation.optimisticSelect sp Φ t
      (AC.joined sp U t) (AC.veto sp U Φ t) (U.headView Φ (sp.slot t) ⊤) = some x)

/-- Introduce a slotted confirmation from an exact logged regular read, even if vetoed. -/
theorem SlottedConfirmation.of_regular {y : V} {i p s : Nat} {x : Node}
    {e : LogEntry (Family.params (Reads.atCut r y i))} (he : (eventLog r y i)[p]? = some e)
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y i)))} (hℓ : e.cut = .ac ℓ)
    {q : Tally (Fintype.card V)}
    (hq : q ∈ e.acPost.tallies.take (e.acPost.tallies.length - e.acPre.tallies.length))
    (hk : q.kind = .regular) (hs : q.slot = s)
    (hx : Confirmation.getConfirmation q.frame q.slot q.heads = some x) :
    SlottedConfirmation r y i p s x := ⟨e, he, ℓ, hℓ, Or.inl ⟨q, hq, hk, hs, hx⟩⟩

theorem confirmedEvent_iff_exists_slot {y : V} {i p : Nat} {x : Node} :
    ConfirmedEvent r y i p x ↔ ∃ s, SlottedConfirmation r y i p s x := by
  constructor
  · rintro ⟨e, he, ℓ, hℓ, h | h⟩
    · obtain ⟨q, hq, hk, hs⟩ := h
      exact ⟨q.slot, e, he, ℓ, hℓ, Or.inl ⟨q, hq, hk, rfl, hs⟩⟩
    · exact ⟨_, e, he, ℓ, hℓ, Or.inr ⟨rfl, h⟩⟩
  · rintro ⟨_, e, he, ℓ, hℓ, h | h⟩
    · obtain ⟨q, hq, hk, _, hs⟩ := h
      exact ⟨e, he, ℓ, hℓ, Or.inl ⟨q, hq, hk, hs⟩⟩
    · exact ⟨e, he, ℓ, hℓ, Or.inr h.2⟩

theorem SlottedConfirmation.event_lt_length {y : V} {i p s : Nat} {x : Node}
    (h : SlottedConfirmation r y i p s x) : i < r.2.events.length := by
  obtain ⟨_, he, _, _, _⟩ := h
  by_contra! hi
  simp [eventLog, List.getElem?_eq_none hi] at he

open Classical in
/-- The slot committee is observed at the HEAD deadline and charged through the
regular tally time, clamped to the run horizon. -/
theorem sleepy_committee_budget (sleepy : SleepyRun r) (s : Nat)
    (ht : 4 * r.1.ΔAC * s + r.1.ΔAC ≤ r.2.horizon)
    (hne : (r.2.sel (.c1 s)).Nonempty) :
    let t := 4 * r.1.ΔAC * s + r.1.ΔAC
    let d := min (4 * r.1.ΔAC * s + 6 * r.1.ΔAC) r.2.horizon
    let K := (r.2.sel (.c1 s)).map r.2.key.toEmbedding
    let J := (r.2.point.retain d).readyAt (19 * r.1.ΔAC) t ∩ K
    let F := r.2.point.faultyAt d ∩ K
    F.card < J.card ∧ 2 * F.card < K.card := by
  classical
  let t := 4 * r.1.ΔAC * s + r.1.ΔAC
  let d := min (4 * r.1.ΔAC * s + 6 * r.1.ΔAC) r.2.horizon
  let K := (r.2.sel (.c1 s)).map r.2.key.toEmbedding
  have hΔ := r.1.ΔAC_pos
  have ht0 : 0 ≤ t := add_nonneg (mul_nonneg (by linarith) (Int.natCast_nonneg s)) hΔ.le
  have hm : t % (4 * r.1.ΔAC) = r.1.ΔAC := by
    dsimp only [t]
    rw [add_comm, Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt hΔ.le (by linarith)
  have hd : (t / (4 * r.1.ΔAC)).toNat = s := by
    dsimp only [t]
    rw [add_comm, Int.add_mul_ediv_left _ _ (by linarith),
      Int.ediv_eq_zero_of_lt hΔ.le (by linarith)]
    simp
  have hsel : (epbsProgress ep V).selected ((epbsSystem ep V).pt r).env
      ((epbsProgress ep V).ext r) t = K := by
    change (Model.sysExternal epbsSchema (epbsFamily ep) V).selected r.1 (r.2.key, r.2.sel) t = K
    simp only [Model.sysExternal]
    have hp : (Model.protoOf (epbsFamily ep) r.1).participationRole t = some (Role.c1 s) := by
      change (if t % (4 * r.1.ΔAC) = r.1.ΔAC then
        some (Role.c1 (t / (4 * r.1.ΔAC)).toNat) else none) = _
      rw [ite_eq_left hm, hd]
    rw [hp]
  have hb := sleepy.2.2.2.2 t ht0 ht
  rw [hsel] at hb
  specialize hb hne.map
  have hlook : r.2.point.lookAhead (5 * r.1.ΔAC) t = d := by
    unfold EnvPoint.lookAhead
    dsimp only [t, d]
    congr 1
    ring
  rw [ite_eq_left (le_refl (0 : Time))] at hb
  let J := (r.2.point.retain d).readyAt (19 * r.1.ΔAC) t ∩ K
  let F := r.2.point.faultyAt d ∩ K
  let retained := r.2.point.retain (r.2.point.lookAhead (5 * r.1.ΔAC) t)
  let J₀ := retained.readyAt (19 * r.1.ΔAC) t ∩ K
  let F₀ := retained.faultyAt t ∩ K
  change (1 / 2 : ℚ) * ((J₀.card + F₀.card : Nat) : ℚ) < (J₀.card : ℚ) at hb
  have hr : retained = r.2.point.retain d := congrArg r.2.point.retain hlook
  have hJ : J₀ = J := by dsimp only [J₀, J]; rw [hr]
  have hF : F₀ = F := by dsimp only [F₀]; rw [hr]; rfl
  rw [hJ, hF] at hb
  have hJF : (F.card : ℚ) < J.card := by push_cast at hb; linarith
  have hdis : Disjoint J F := by
    rw [Finset.disjoint_left]
    intro v hv hF
    have hready : (r.2.point.retain d).Ready (19 * r.1.ΔAC) v t := by
      simpa [EnvPoint.readyAt] using (Finset.mem_inter.mp hv).1
    exact hready.1 (Finset.mem_inter.mp hF).1
  have hsum : (J ∪ F).card = J.card + F.card := Finset.card_union_of_disjoint hdis
  have hin : J ∪ F ⊆ K := Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
  have hle := Finset.card_le_card hin
  have hlt : F.card < J.card := by exact_mod_cast hJF
  change F.card < J.card ∧ 2 * F.card < K.card
  exact ⟨hlt, by omega⟩

open Classical in
/-- The same slot-local fault bound in the signers' key space. -/
theorem sleepy_committee_faults (sleepy : SleepyRun r) (s : Nat)
    (ht : 4 * r.1.ΔAC * s + r.1.ΔAC ≤ r.2.horizon)
    (hne : (r.2.sel (.c1 s)).Nonempty) :
    let d := min (4 * r.1.ΔAC * s + 6 * r.1.ΔAC) r.2.horizon
    2 * ((r.2.sel (.c1 s)).filter (fun k => ¬ r.2.point.HonestAt (r.2.key k) d)).card <
      min (Fintype.card V) ep.headSeats := by
  classical
  let d := min (4 * r.1.ΔAC * s + 6 * r.1.ΔAC) r.2.horizon
  let K := (r.2.sel (.c1 s)).map r.2.key.toEmbedding
  have hcard : (r.2.point.faultyAt d ∩ K).card =
      ((r.2.sel (.c1 s)).filter (fun k => ¬ r.2.point.HonestAt (r.2.key k) d)).card := by
    dsimp only [K]
    rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.filter_map, Finset.card_map]
    congr 1
    apply Finset.filter_congr
    intro k _
    simp [EnvPoint.HonestAt]
  have hsel := (show r.2.ExecutionValid from sleepy.1.1).selValid (.c1 s)
  change (r.2.sel (.c1 s)).card = min ep.headSeats (Fintype.card V) at hsel
  have h := (sleepy_committee_budget sleepy s ht hne).2
  change 2 * (r.2.point.faultyAt d ∩ K).card < K.card at h
  simpa only [hcard, K, Finset.card_map, hsel, min_comm ep.headSeats] using h

open Classical in
/-- The two-Δ committee bound, including slots cut off before their HEAD deadline. -/
def OptimisticCommitteeBudget (r : (epbsSystem ep V).Run) : Prop :=
  ∀ (s : Nat) (d : Time), 4 * r.1.ΔAC * s ≤ d → d ≤ r.2.horizon →
    d ≤ 4 * r.1.ΔAC * s + 2 * r.1.ΔAC → (r.2.sel (.c1 s)).Nonempty →
    2 * ((r.2.sel (.c1 s)).filter (fun k =>
      ¬ r.2.point.HonestAt (r.2.key k) d)).card < min (Fintype.card V) ep.headSeats

/-- Both kinds of event select an actual refined candidate in their own call frame.
The regular case supplies strict resolved support; the optimistic case supplies actual votes. -/
theorem SlottedConfirmation.support {y : V} {i p s : Nat} {x : Node}
    (h : SlottedConfirmation r y i p s x) :
    ∃ (Φ : Frame (Fintype.card V)) (D : Declaration (Fintype.card V) Node),
      Confirmation.Candidate Φ s x ∧
      (D.participants.card < 2 * D.score (Extends Φ x) ∨
        3 * (Family.params (Reads.atCut r y i)).committeeSize ≤
          4 * (Confirmation.actual Φ D x).card) := by
  classical
  obtain ⟨_, _, ℓ, _, h | h⟩ := h
  · obtain ⟨q, _, _, rfl, hs⟩ := h
    have hc := (Confirmation.deepest_spec hs).1
    exact ⟨q.frame, q.heads, hc.1, Or.inl hc.2⟩
  · obtain ⟨rfl, U, _, hs⟩ := h
    simp only [Confirmation.optimisticSelect] at hs
    split at hs
    · have hc := (Confirmation.deepest_spec hs).1
      exact ⟨_, _, hc.1, Or.inr hc.2.2⟩
    · contradiction

/-- A strict scored majority supplies an actual extending ballot from an honest seat
when more honest seats participate than there are faulty seats in the committee. -/
private theorem regular_honest_supporter {n : Nat} {Φ : Frame n} {D : Declaration n Node}
    {s : Nat} {x : Node} {seats faults : Finset (Fin n)}
    (h : Confirmation.getConfirmation Φ s D = some x) (hSeats : D.participants ⊆ seats)
    (hResolved : ∀ a ∈ D.support, ∃ B ∈ Φ.tree, B.root = a.target.root)
    (hFaults : (seats ∩ faults).card < (D.participants \ faults).card) :
    ∃ a ∈ D.held, a.signer ∉ faults ∧ Extends Φ x a.target ∧
      ∃ B ∈ Φ.tree, B.root = a.target.root := by
  classical
  have hMaj := Confirmation.actual_majority_of_getConfirmation h hResolved (.refl : Extends Φ x x)
  have hCard := Finset.card_sdiff_add_card_inter D.participants faults
  have hSub : D.participants ∩ faults ⊆ seats ∩ faults := by
    intro k hk
    exact Finset.mem_inter.mpr ⟨hSeats (Finset.mem_inter.mp hk).1, (Finset.mem_inter.mp hk).2⟩
  have hLe := Finset.card_le_card hSub
  obtain ⟨k, hk, hkF⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := D.participants ∩ faults) (t := Confirmation.actual Φ D x) (by omega)
  unfold Confirmation.actual at hk
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hk
  obtain ⟨hh, hx, hRoot⟩ := Finset.mem_filter.mp ha
  exact ⟨a, hh, fun hf => hkF (Finset.mem_inter.mpr
    ⟨Finset.mem_image.mpr ⟨a, hh, rfl⟩, hf⟩), hx, hRoot⟩

/-- A bound on the labels of the honest confirmation events before the cut. The bound is
exclusive, so label zero supplies the empty seed of slot induction. -/
def EventsBelow (r : (epbsSystem ep V).Run) (i s : Nat) (x : Node) : Prop :=
  ∃ y j p k, j < i ∧ k < s ∧ r.2.point.HonestAt y (evtTime r j) ∧
    SlottedConfirmation r y j p k x

theorem eventWithin_iff_exists_eventsBelow {i : Nat} {x : Node} :
    EventWithin r i x ↔ ∃ s, EventsBelow r i s x := by
  constructor
  · rintro ⟨y, j, p, hj, hy, hx⟩
    obtain ⟨k, hk⟩ := confirmedEvent_iff_exists_slot.mp hx
    exact ⟨k + 1, y, j, p, k, hj, Nat.lt_succ_self k, hy, hk⟩
  · rintro ⟨_, y, j, p, k, hj, _, hy, hx⟩
    exact ⟨y, j, p, hj, hy, confirmedEvent_iff_exists_slot.mpr ⟨k, hx⟩⟩

theorem EventsBelow.mono {i j s t : Nat} {x : Node} (h : EventsBelow r i s x)
    (hij : i ≤ j) (hst : s ≤ t) : EventsBelow r j t x := by
  obtain ⟨y, k, p, l, hk, hl, hy, hx⟩ := h
  exact ⟨y, k, p, l, hk.trans_le hij, hl.trans_le hst, hy, hx⟩

theorem eventsBelow_zero {i : Nat} {x : Node} : ¬ EventsBelow r i 0 x := by
  rintro ⟨_, _, _, k, _, hk, _, _⟩
  exact Nat.not_lt_zero k hk

theorem compatible_of_eventsBelow {i : Nat}
    (h : ∀ s x y, EventsBelow r i s x → EventsBelow r i s y → CompatibleNodes r x y)
    {x y : Node} (hx : EventWithin r i x) (hy : EventWithin r i y) : CompatibleNodes r x y := by
  obtain ⟨s, hs⟩ := eventWithin_iff_exists_eventsBelow.mp hx
  obtain ⟨t, ht⟩ := eventWithin_iff_exists_eventsBelow.mp hy
  exact h (max s t) x y (hs.mono le_rfl (le_max_left _ _)) (ht.mono le_rfl (le_max_right _ _))

theorem RunExtends.trans {a b c : Node} (hab : RunExtends r a b) (hbc : RunExtends r b c) :
    RunExtends r a c := by
  obtain ⟨B, hB, hab⟩ := hab
  obtain ⟨_, _, hbc⟩ := hbc
  -- Refined edges depend on the honest tree, not the frame's final or viable heads.
  exact ⟨B, hB, hab.trans hbc⟩

/-- A slotted confirmation on the original run, through time `b` inclusive. -/
def OriginBy (r : (epbsSystem ep V).Run) (b : Time) (s : Nat) (x : Node) : Prop :=
  ∃ y i p, i < r.2.events.length ∧ evtTime r i ≤ b ∧
    r.2.point.HonestAt y (evtTime r i) ∧ SlottedConfirmation r y i p s x

theorem OriginBy.mono {T b : Time} {s : Nat} {P : Node}
    (h : OriginBy r T s P) (hTb : T ≤ b) : OriginBy r b s P := by
  obtain ⟨y, i, p, hi, ht, hy, hx⟩ := h
  exact ⟨y, i, p, hi, ht.trans hTb, hy, hx⟩

private def OriginsThrough (b : Time) (s : Nat) : Prop :=
  ∀ k l x z, k ≤ s → l ≤ s → OriginBy r b k x → OriginBy r b l z → CompatibleNodes r x z

private def VotesThrough (b : Time) (s : Nat) : Prop :=
  ∀ k x, OriginBy r b k x → ∀ y i p v, HonestHeadAt r y i p v →
    evtTime r i ≤ b → k < v.slot → v.slot ≤ s → RunExtends r x v.target

/-- Alternate agreement through label `s` and vote transfer through label `s+1`.
Within a label the three tally comparisons supply `same`. Across labels an actual
honest supporter supplies the common descendant; compatibility is not inferred
merely from agreement of the previous batch. -/
private theorem slotInduction {b : Time} (clean : CleanRun r)
    (same : ∀ s x z, OriginBy r b s x → OriginBy r b s z → CompatibleNodes r x z)
    (supporter : ∀ s z, OriginBy r b s z → ∃ y i p v, HonestHeadAt r y i p v ∧
      evtTime r i ≤ b ∧ v.slot = s ∧ RunExtends r z v.target)
    (carry : ∀ s, OriginsThrough (r := r) b s → VotesThrough (r := r) b s →
      VotesThrough (r := r) b (s + 1)) :
    ∀ s, OriginsThrough (r := r) b s ∧ VotesThrough (r := r) b s := by
  have compare {s k l : Nat} {x z : Node} (votes : VotesThrough (r := r) b s)
      (hl : l ≤ s) (hkl : k < l) (hx : OriginBy r b k x) (hz : OriginBy r b l z) :
      CompatibleNodes r x z := by
    obtain ⟨y, i, p, v, hv, ht, hs, hline⟩ := supporter l z hz
    exact run_extends_total clean (votes k x hx y i p v hv ht (hs ▸ hkl) (hs ▸ hl)) hline
  have agree {s : Nat} (votes : VotesThrough (r := r) b s) : OriginsThrough (r := r) b s := by
    intro k l x z hk hl hx hz
    rcases lt_trichotomy k l with h | rfl | h
    · exact compare votes hl h hx hz
    · exact same k x z hx hz
    · exact (compare votes hk h hz hx).symm
  intro s
  induction s with
  | zero =>
      have votes : VotesThrough (r := r) b 0 := by
        intro k x _ y i p v _ _ hk hs
        omega
      exact ⟨agree votes, votes⟩
  | succ s ih =>
      have votes := carry s ih.1 ih.2
      exact ⟨agree votes, votes⟩

/-- Sleepy safety inputs for clients reasoning through `b` on the original run.
`voteLine` preserves the direction and the refined status of the origin. -/
structure PrefixKernel (r : (epbsSystem ep V).Run) (b : Time) : Prop where
  origins : ∀ s t x z, OriginBy r b s x → OriginBy r b t z → CompatibleNodes r x z
  voteLine : ∀ s x, OriginBy r b s x → ∀ y i p v, HonestHeadAt r y i p v →
    evtTime r i ≤ b → s < v.slot → RunExtends r x v.target
  readOrigin : ∀ y T, T ≤ b → ReadyRead ep r y T →
    let L := Reads.atCut r y (((epbsSystem ep V).trace r).endCut T)
    let a := confirmedRead r y T
    let f : Node := ⟨L.node.fg.F.root, .pending⟩
    a = ⟨ep.genesisRoot, .pending⟩ ∨
      (∃ s x, OriginBy r T s x ∧ 4 * r.1.ΔAC * s ≤ T ∧ RunExtends r a x) ∨
      (RunExtends r a f ∧ (f = ⟨ep.genesisRoot, .pending⟩ ∨
        ∃ s x, OriginBy r T s x ∧ 4 * r.1.ΔAC * s ≤ T ∧ RunExtends r f x))

/-- Assemble the shared prefix kernel from same-slot agreement, honest supporters,
directed carry, and read provenance. The two regimes supply these on the original run. -/
theorem prefixKernel_of_steps {b : Time} (clean : CleanRun r)
    (same : ∀ s x z, OriginBy r b s x → OriginBy r b s z → CompatibleNodes r x z)
    (supporter : ∀ s z, OriginBy r b s z → ∃ y i p v, HonestHeadAt r y i p v ∧
      evtTime r i ≤ b ∧ v.slot = s ∧ RunExtends r z v.target)
    (carry : ∀ s,
      (∀ k l x z, k ≤ s → l ≤ s → OriginBy r b k x → OriginBy r b l z → CompatibleNodes r x z) →
      (∀ k x, OriginBy r b k x → ∀ y i p v, HonestHeadAt r y i p v →
        evtTime r i ≤ b → k < v.slot → v.slot ≤ s → RunExtends r x v.target) →
      ∀ k x, OriginBy r b k x → ∀ y i p v, HonestHeadAt r y i p v →
        evtTime r i ≤ b → k < v.slot → v.slot ≤ s + 1 → RunExtends r x v.target)
    (readOrigin : ∀ y T, T ≤ b → ReadyRead ep r y T →
      let L := Reads.atCut r y (((epbsSystem ep V).trace r).endCut T)
      let a := confirmedRead r y T
      let f : Node := ⟨L.node.fg.F.root, .pending⟩
      a = ⟨ep.genesisRoot, .pending⟩ ∨
        (∃ s x, OriginBy r T s x ∧ 4 * r.1.ΔAC * s ≤ T ∧ RunExtends r a x) ∨
        (RunExtends r a f ∧ (f = ⟨ep.genesisRoot, .pending⟩ ∨
          ∃ s x, OriginBy r T s x ∧ 4 * r.1.ΔAC * s ≤ T ∧ RunExtends r f x))) :
    PrefixKernel r b := by
  have h := slotInduction clean same supporter carry
  exact ⟨fun s t x z => (h (max s t)).1 s t x z (le_max_left ..) (le_max_right ..),
    fun s x hx y i p v hv ht hs => (h v.slot).2 s x hx y i p v hv ht hs le_rfl, readOrigin⟩

/-- Follow carried locks back to their writing event. An honest cut certifies honesty at
each earlier cut of the same validator, so the resulting writer is an `EventWithin`. -/
private theorem lock_origin_of_event_writers (hv : (epbsSystem ep V).Valid r) {y : V}
    (step : ∀ j, HonestCut r y (j + 1) → ∀ l ∈ (Reads.atCut r y (j + 1)).node.ac.locks,
      (∃ k ∈ (Reads.atCut r y j).node.ac.locks, RunExtends r l.target k.target) ∨
        ∃ p x, ConfirmedEvent r y j p x ∧ RunExtends r l.target x) :
    ∀ i, HonestCut r y i → ∀ l ∈ (Reads.atCut r y i).node.ac.locks,
      ∃ x, EventWithin r i x ∧ RunExtends r l.target x := by
  have laws := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  intro i
  induction i with
  | zero =>
    intro _ l hl
    change l ∈ ([] : List Lock) at hl
    cases hl
  | succ j ih =>
    intro hh l hl
    rcases step j hh l hl with ⟨k, hk, hdown⟩ | ⟨p, x, hx, hdown⟩
    · have hlen : j ≤ r.2.events.length := (Nat.le_succ j).trans hh.1
      have ht := laws.cutTime_mono j (j + 1) (Nat.le_succ j) hh.1
      obtain ⟨x, ⟨w, a, q, ha, hw, hx⟩, hpath⟩ :=
        ih ⟨hlen, fun hf => hh.2 (r.2.point.faultyAt_mono ht hf)⟩ k hk
      exact ⟨x, ⟨w, a, q, ha.trans (Nat.lt_succ_self j), hw, hx⟩, hdown.trans hpath⟩
    · exact ⟨x, ⟨y, j, p, Nat.lt_succ_self j, hh.2, hx⟩, hdown⟩

/-- Restricting the observation time does not change event indices or ancestry. -/
theorem PrefixKernel.eventSafety {b : Time} (h : PrefixKernel r b) {i : Nat} {x z : Node}
    (hv : (epbsSystem ep V).Valid r) (hi : i ≤ r.2.events.length) (ht : r.2.cutTime i ≤ b)
    (hx : EventWithin r i x) (hz : EventWithin r i z) : CompatibleNodes r x z := by
  have origin {a : Node} (ha : EventWithin r i a) : ∃ s, OriginBy r b s a := by
    obtain ⟨y, j, p, hj, hy, ha⟩ := ha
    obtain ⟨s, hs⟩ := confirmedEvent_iff_exists_slot.mp ha
    have laws := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
    exact ⟨s, y, j, p, hj.trans_le hi,
      (laws.cutTime_mono (j + 1) i hj hi).trans ht, hy, hs⟩
  obtain ⟨s, hs⟩ := origin hx
  obtain ⟨t, h'⟩ := origin hz
  exact h.origins s t x z hs h'

theorem PrefixKernel.eventSafety_at_horizon (h : PrefixKernel r r.2.horizon)
    (hv : (epbsSystem ep V).Valid r) {i : Nat} {x z : Node} (hi : i ≤ r.2.events.length)
    (hx : EventWithin r i x) (hz : EventWithin r i z) : CompatibleNodes r x z :=
  h.eventSafety hv hi ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
    |>.cutTime_le_horizon i hi) hx hz

private theorem runExtends_of_frame {Φ : Frame (Fintype.card V)}
    (hsub : Φ.tree ⊆ HonestBlocks r) (hF : Φ.F ∈ Φ.tree) {a b : Node}
    (h : Extends Φ a b) : RunExtends r a b := by
  refine ⟨Φ.F, hsub hF, Relation.ReflTransGen.mono ?_ a b h⟩
  rintro u v ⟨B, hB, hBu, he | ⟨hp, C, hC, hCv, hb⟩⟩
  · exact ⟨B, hsub hB, hBu, Or.inl he⟩
  · exact ⟨B, hsub hB, hBu, Or.inr ⟨hp, C, hsub hC, hCv, hb⟩⟩

/-- The read is either the finalized fallback, or a refined ancestor of the record.
This reduction does not require the read to equal the effective record. -/
private theorem confirmedReadAtCut_record_or_F {y : V} {i : Nat} :
    let L := Reads.atCut r y i
    confirmedReadAtCut r y i = ⟨L.node.fg.F.root, .pending⟩ ∨
      Extends (Goldilocks.Node.frame L.node) (confirmedReadAtCut r y i)
        L.node.ac.latestConfirmed := by
  let L := Reads.atCut r y i
  let Φ := Goldilocks.Node.frame L.node
  let f : Node := ⟨Φ.F.root, .pending⟩
  let good := fun z => Extends Φ f z ∧ Extends Φ z L.node.ac.latestConfirmed ∧
    Extends Φ z (headReadAtCut r y i)
  change (Confirmation.deepest Φ good).getD f = f ∨
    Extends Φ ((Confirmation.deepest Φ good).getD f) L.node.ac.latestConfirmed
  cases h : Confirmation.deepest Φ good with
  | none => exact Or.inl rfl
  | some a => exact Or.inr (Confirmation.deepest_spec h).1.2.1

/-- A durable record at an honest cut came from an earlier honest confirmation, unless it
still names genesis. Both kinds of write are interpreted in their actual AC call. -/
private theorem record_event_atCut (hv : (epbsSystem ep V).Valid r) {y : V} {i : Nat}
    (hy : HonestCut r y i) :
    let c := (Reads.atCut r y i).node.ac.latestConfirmed
    c = ⟨ep.genesisRoot, .pending⟩ ∨ EventWithin r i c := by
  rcases Compat.latestConfirmed_writer r hv y i with h | ⟨j, hj, p, e, he, ℓ, hℓ, hw⟩
  · exact Or.inl h
  · have laws := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
    have ht : evtTime r j ≤ r.2.cutTime i := laws.cutTime_mono (j + 1) i hj hy.1
    refine Or.inr ⟨y, j, p, hj, fun hf => hy.2 (r.2.point.faultyAt_mono ht hf), e, he, ℓ, hℓ, ?_⟩
    rcases (Compat.recordWrite_iff.mp hw).2 with ⟨U, hU, hs, -⟩ | ⟨q, hq, hk, -, hs, -, -⟩
    · exact Or.inr ⟨U, hU, hs⟩
    · exact Or.inl ⟨q, hq, hk, hs⟩

/-- Read provenance at a cut, before bounding the originating slot by a query time. -/
private theorem confirmedReadAtCut_anchored (hv : (epbsSystem ep V).Valid r)
    (frames : AnchoredFrames r) {y : V} {i : Nat} (hy : HonestCut r y i) :
    Anchored r i (confirmedReadAtCut r y i) := by
  let L := Reads.atCut r y i
  let Φ := Goldilocks.Node.frame L.node
  have hr := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y i)).1
  rcases confirmedReadAtCut_record_or_F (r := r) (y := y) (i := i) with h | h
  · rw [h]; exact (frames y i hy).1
  · rcases record_event_atCut hv hy with hg | he
    · rw [hg] at h
      rcases h.cases_tail with h | ⟨z, _, B, _, _, he | ⟨_, C, hC, hCr, hc⟩⟩
      · exact Or.inl h.symm
      · exact (he.2.2 rfl).elim
      · have ht := (Goldilocks.Store.accepted_tree _ _ _ _ hr).2
        have heq := ht.1.1 hC.1 ht.2.1 hCr
        rw [heq] at hc
        have hnone : none = some B.root := hc.1
        cases hnone
    · have hF : Φ.F ∈ Φ.tree := ⟨(Goldilocks.Store.cache_invariants _ _ _ _ hr).1, .refl⟩
      have hsub : Φ.tree ⊆ HonestBlocks r := fun _ hB => honestBlocks_of_cut hv hy hB.1
      exact Or.inr ⟨_, he, runExtends_of_frame hsub hF h⟩

/-- A tally newly appended in a specific logged AC entry is classified in that call's
actual pre-state and at the enclosing event's time, not the pre-event cut's time. -/
private theorem regular_tally_at_call (hv : (epbsSystem ep V).Valid r) {y : V} {i p : Nat}
    {e : LogEntry (Family.params (Reads.atCut r y i))} (he : (eventLog r y i)[p]? = some e)
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y i)))} (hℓ : e.cut = .ac ℓ)
    {q : Tally (Fintype.card V)}
    (hq : q ∈ e.acPost.tallies.take (e.acPost.tallies.length - e.acPre.tallies.length))
    (hk : q.kind = .regular) :
    ℓ.call = .tick ∧ q.time = evtTime r i ∧
      AC.RegTally (sp := Family.params (Reads.atCut r y i)) e.acPre q := by
  obtain ⟨self, hstep⟩ := eventLog_ac_step (r := r) hv (List.mem_of_getElem? he) hℓ
  by_cases hr : ℓ.call = .restart
  · have h : e.acPost.tallies = e.acPre.tallies := by
      rw [hr] at hstep
      exact (congrArg (fun z => z.1.tallies) hstep).symm
    rw [h, Nat.sub_self, List.take_zero] at hq
    cases hq
  · obtain ⟨qs, hqs, hs⟩ := AC.regular_step e.acPre ℓ.frame (evtTime r i) self ℓ.call hr
    rw [congrArg Prod.fst hstep] at hqs
    rw [hqs, List.length_append, Nat.add_sub_cancel, List.take_left] at hq
    exact hs q hq hk

/-- Call-indexed service gives the exact HEAD or a conflicting pair in the
consuming regular view. The result need not have written a lock. -/
private theorem regular_relay_at_call {x y : V} {i j p : Nat}
    {a : HeadVote (Fintype.card V)} {e : LogEntry (Family.params (Reads.atCut r y j))}
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y j)))}
    {q : Tally (Fintype.card V)} {b : Time}
    (hv : (epbsSystem ep V).Valid r) (svc : ACServiceBefore r b)
    (hx : r.2.point.HonestAt x (evtTime r i)) (ha : SendOrAdmitAt r x i (.head a))
    (hi : 0 ≤ evtTime r i) (hy : r.2.point.HonestAt y (evtTime r j))
    (he : (eventLog r y j)[p]? = some e) (hl : e.cut = .ac ℓ)
    (hb : deadline r y j (evtTime r i) r.1.ΔAC ≤ b)
    (ht : deadline r y j (evtTime r i) r.1.ΔAC ≤ evtTime r j)
    (hq : q ∈ e.acPost.tallies.take (e.acPost.tallies.length - e.acPre.tallies.length))
    (hk : q.kind = .regular) (hs : a.slot = q.slot) :
    a ∈ q.heads.held ∨ ∃ u ∈ q.heads.held, ∃ v ∈ q.heads.held, u ≠ v ∧ u ≠ a ∧ v ≠ a ∧
      u.signer = a.signer ∧ v.signer = a.signer ∧ u.slot = a.slot ∧ v.slot = a.slot := by
  classical
  obtain ⟨_, hqt, hreg⟩ := regular_tally_at_call hv he hl hq hk
  obtain ⟨_, hj, hh, _⟩ := AC.regTally_iff.mp hreg
  obtain ⟨use, huse, k, _, _, _, _, _, _, hKeep⟩ :=
    svc.message x i (.head a) hx ha hi y j p e ℓ hy he hl hb ht
  have hue : use = e := Option.some.inj (huse.symm.trans he)
  subst use
  have hc := hKeep ⟨ℓ, hl, hqt ▸ hj, Or.inl ⟨q, hq, hs.symm⟩⟩
  change Pool.counts (e.acPre.heads.filter fun a => decide
    (a.2 < deadline r y k (evtTime r i) r.1.ΔAC)) a at hc
  have held {v : HeadVote (Fintype.card V)} {d : Time}
      (hm : v ∈ ((e.acPre.heads.filter fun a => a.2 < d).map Prod.fst)) (hv : v.slot = q.slot) :
      v ∈ q.heads.held := by
    obtain ⟨⟨w, t⟩, hw, rfl⟩ := List.mem_map.mp hm
    exact hh w t (List.mem_filter.mp hw).1 hv
  rcases hc with h | ⟨u, hu, v, hv, hne, hus, hvs, huk, hvk⟩
  · exact Or.inl (held h hs)
  · by_cases hua : u = a
    · exact Or.inl (hua ▸ held hu (hus.trans hs))
    by_cases hva : v = a
    · exact Or.inl (hva ▸ held hv (hvs.trans hs))
    exact Or.inr
      ⟨u, held hu (hus.trans hs), v, held hv (hvs.trans hs), hne, hua, hva, huk, hvk, hus, hvs⟩

/-- A regular read occurs after the relay deadline for an early ballot if the
reader's last restart was no later than the start of the ballot's slot. -/
private theorem regular_relay_deadline {y : V} {j s : Nat} {sent : Time}
    (hread : evtTime r j = 4 * r.1.ΔAC * (s + 1 : Nat) + 2 * r.1.ΔAC)
    (hsent : sent < 4 * r.1.ΔAC * s + 2 * r.1.ΔAC)
    (hrst : ∀ i ≤ j, RestartAt r y i → evtTime r i ≤ 4 * r.1.ΔAC * s) :
    deadline r y j sent r.1.ΔAC ≤ evtTime r j := by
  have hΔ := r.1.ΔAC_pos
  have hd := Family.deadline_le (τ := sent) (δ := r.1.ΔAC) hrst
  have hm : max sent (4 * r.1.ΔAC * s) < 4 * r.1.ΔAC * s + 2 * r.1.ΔAC :=
    max_lt hsent (by linarith)
  rw [hread]
  push_cast
  linarith

section RestartTrace

open Family CallLog

variable {pub : Model.Public}

private def RestartTrace (L U : Local ep pub) (es : List (LogEntry (params L))) : Prop :=
  U.node.ac.restartTime = L.node.ac.restartTime ∧
    ∀ e ∈ es, e.acPre.restartTime = L.node.ac.restartTime

private theorem RestartTrace.empty {L U : Local ep pub}
    (h : U.node.ac.restartTime = L.node.ac.restartTime) : RestartTrace L U [] :=
  ⟨h, fun _ h => by cases h⟩

private theorem RestartTrace.trans {L U W : Local ep pub} {es fs : List (LogEntry (params L))}
    (h : RestartTrace L U es) (k : RestartTrace U W fs) : RestartTrace L W (es ++ fs) :=
  ⟨k.1.trans h.1, fun e he => (List.mem_append.mp he).elim (h.2 e) (fun he => (k.2 e he).trans h.1)⟩

private theorem RestartTrace.step (L : Local ep pub) (o : Origin pub.n)
    (nd : Goldilocks.NodeState (epbsAC (params L))) (hnd : nd.ac = L.node.ac) (t : Time)
    (c : (epbsAC (params L)).Call) (hc : c ≠ .restart)
    (pre : List (Goldilocks.Cut (epbsAC (params L)))) (U : Local ep pub)
    (hU : U.node = (Goldilocks.Node.acCall L.key nd t c).1) :
    RestartTrace L U (entries L o ((Goldilocks.Node.acCall L.key nd t c).1,
      pre ++ [(Goldilocks.Node.acCall L.key nd t c).2])) := by
  refine ⟨?_, fun e he => ?_⟩
  · rw [hU]
    change ((epbsAC (params L)).step L.key nd.ac (Goldilocks.Node.frame nd) t c).1.restartTime = _
    exact (AC.tallies_step nd.ac _ t L.key c hc).1.trans (congrArg State.restartTime hnd)
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp he
    rfl

private theorem RestartTrace.ingest (L : Local ep pub) (o : Wire.Object pub.n)
    (ds : List (Wire.Item pub.n × Nat)) (origin : Origin pub.n) :
    RestartTrace L (ingestLog L o ds origin).1 (ingestLog L o ds origin).2 := by
  classical
  unfold ingestLog
  dsimp only
  split
  · exact .empty rfl
  split
  · exact .empty rfl
  split
  · exact .empty rfl
  split
  · exact .empty rfl
  split
  · split
    · exact .step _ origin _ rfl _ (.message _) nofun [] _ rfl
    · exact .empty rfl
  · split
    · exact ⟨rfl, fun e he => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp he; rfl⟩
    · exact .empty rfl
  · exact .empty rfl
  · rename_i i _
    split
    · rename_i k s dg _ _
      split
      · simp only [apply_ite Prod.snd, ite_self]
        let held := i.header.heads.held.filter fun v => v.slot + 1 = s
        let B := i.beacon ep.genesisRoot dg k
        let view := (⟨held, i.header.heads.support ∩ held⟩ : Declaration pub.n Node)
        let decl := Function.update L.node.ac.declarations B.root view
        let A := {L.node.ac with declarations := decl}
        let L' : Local ep pub := {L with
          seen := o :: L.seen
          node := {L.node with ac := A}}
        have h : RestartTrace L (publish L' (some o)
            (Goldilocks.Node.onBlock L'.key L'.node L'.time B))
            (entries L' origin (Goldilocks.Node.onBlock L'.key L'.node L'.time B)) := by
          unfold Goldilocks.Node.onBlock
          split
          · exact .empty rfl
          split
          · exact ⟨rfl, fun e he => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp he; rfl⟩
          · rename_i fg' _
            exact .step L' origin {L'.node with fg := fg'} rfl _ (.block B) nofun [_] _ rfl
        split <;> exact h
      · exact .empty rfl
    · exact .empty rfl

private theorem RestartTrace.release (L : Local ep pub) : RestartTrace L (release L) [] := by
  apply RestartTrace.empty
  unfold Family.release
  dsimp only
  split <;> rfl

private theorem RestartTrace.retry (n : Nat) (L : Local ep pub) :
    RestartTrace L (retryLog n L).1 (retryLog n L).2 := by
  classical
  induction n generalizing L with
  | zero => exact .empty rfl
  | succ n ih =>
    rw [retryLog]
    split
    · exact .empty rfl
    · rename_i x _
      let S := {L with pending := L.pending.erase x}
      let A := ingestLog S x.1 x.2 (.retry x.1)
      exact (RestartTrace.ingest S x.1 x.2 _).trans
        ((RestartTrace.release A.1).trans (ih (Family.release A.1)))

private theorem RestartTrace.fold {α β : Type} (state : β → Local ep pub) (start : β)
    (f : β → α → β × List (LogEntry (params (state start)))) (xs : List α)
    (hf : ∀ b a, RestartTrace (state b) (state (f b a).1) (f b a).2) :
    RestartTrace (state start) (state (foldLog f start xs).1) (foldLog f start xs).2 := by
  unfold foldLog
  suffices ∀ (u : β × List (LogEntry (params (state start)))),
      RestartTrace (state start) (state u.1) u.2 →
      let out := xs.foldl (fun u a => let v := f u.1 a; (v.1, u.2 ++ v.2)) u
      RestartTrace (state start) (state out.1) out.2 from this _ (.empty rfl)
  induction xs with
  | nil => exact fun _ h => h
  | cons a xs ih =>
    intro u hu
    rw [List.foldl_cons]
    exact ih _ (hu.trans (hf u.1 a))

private theorem RestartTrace.process (L : Local ep pub) (o : Wire.Object pub.n)
    (ds : List (Wire.Item pub.n × Nat)) (origin : Origin pub.n) :
    RestartTrace L (processLog L o ds origin).1 (processLog L o ds origin).2 := by
  unfold processLog
  have h := RestartTrace.fold (fun U : Local ep pub => U) (noteProposals L o.parts ds)
    (fun U x => let a := ingestLog U x ds origin; let v := Family.release a.1
      let b := retryLog v.pending.length v; (b.1, a.2 ++ b.2)) o.parts.reverse ?_
  · exact h
  intro U x
  let A := ingestLog U x ds origin
  let R := Family.release A.1
  exact (RestartTrace.ingest U x ds origin).trans
    ((RestartTrace.release A.1).trans (RestartTrace.retry R.pending.length R))

private theorem RestartTrace.own (L : Local ep pub) (o : Wire.Object pub.n)
    (ds : List (Wire.Item pub.n × Nat)) (d : Option Duty) :
    RestartTrace L (recordOwnLog L o ds d).1 (recordOwnLog L o ds d).2 := by
  classical
  let A := ingestLog (noteProposals L [o] ds) o ds (.own d o true)
  let R := Family.release A.1
  let B := retryLog (if L.atTick then 0 else R.pending.length) R
  have h : RestartTrace L B.1 (A.2 ++ B.2) :=
    (RestartTrace.ingest (noteProposals L [o] ds) o ds _).trans
      ((RestartTrace.release A.1).trans (RestartTrace.retry _ R))
  unfold recordOwnLog
  dsimp only
  split
  · rename_i P _
    by_cases hcond : P.signer = L.key ∧ Wire.authentic o (.envelope P) ∧
      (∃ Y u, (Y, u) ∈ B.1.node.ac.blocks ∧ P.Binds Y id)
    · let c : (epbsAC (params L)).Call :=
        .message (.observation ⟨P.slot, P.root, P.payload⟩)
      let a := Goldilocks.Node.acCall B.1.key B.1.node B.1.time c
      let U := publish B.1 none (a.1, [a.2])
      dsimp only [B, R, A] at hcond
      simp only [hcond]
      exact (h.trans (RestartTrace.step B.1 (.own d o false) _ rfl _ c nofun [] U rfl)).trans
        (RestartTrace.retry _ U)
    · dsimp only [B, R, A] at hcond
      simp only [hcond, ite_false]
      exact h
  · exact h

private theorem RestartTrace.act (L : Local ep pub) (d : Duty) :
    RestartTrace L (actLog L d).1.1 (actLog L d).2 := by
  classical
  have hr : (actLog L d).1.1.node.ac.restartTime = L.node.ac.restartTime :=
    (congrArg (fun z => z.1.node.ac.restartTime) (actLog_state L d)).trans (act_restartTime L d)
  refine ⟨hr, ?_⟩
  cases d with
  | retry => exact (RestartTrace.retry _ L).2
  | receive t =>
    exact (RestartTrace.fold id {L with time := t, inbox := []} _ L.inbox
      (fun U x => RestartTrace.process U x.1 x.2 (.duty (.receive t)))).2
  | tick t =>
    intro e he
    obtain rfl := List.mem_singleton.mp he
    rfl
  | release | offer => exact fun _ h => by cases h
  | propose s =>
    simp only [actLog]
    split <;> (intro e he; obtain rfl := List.mem_singleton.mp he; rfl)
  | attest =>
    simp only [actLog]
    split
    · exact fun _ h => by cases h
    · split
      · intro e he
        obtain rfl := List.mem_singleton.mp he
        rfl
      · split <;> intro e he <;> rcases List.mem_cons.mp he with rfl | he <;>
          first | rfl | (obtain rfl := List.mem_singleton.mp he; rfl)

set_option linter.unusedSectionVars false in
private theorem RestartTrace.releaseAll (y : V) (d : Option Duty)
    (nd : EngineNode ep r.1) (cs : List (Wire.Object (Fintype.card V))) :
    RestartTrace nd.st (releaseAllLog r.2 y d nd cs).1.1.st
      (releaseAllLog r.2 y d nd cs).2 := by
  induction cs generalizing nd with
  | nil => exact .empty rfl
  | cons c cs ih =>
    simp only [releaseAllLog]
    by_cases h : Model.releasable (P := Model.protoOf (epbsFamily ep) r.1) nd.seen c &&
      (Model.protoOf (epbsFamily ep) r.1).dependencies.ready (Model.closure nd.seen) c
    · simp only [h, ite_true]
      exact (RestartTrace.own nd.st c _ d).trans (ih _)
    · simp only [h]
      exact ih nd

private theorem RestartTrace.duty (y : V) (nd : EngineNode ep r.1) (d : Duty) :
    RestartTrace nd.st (dutyStepLog r.2 y nd d).1.1.st (dutyStepLog r.2 y nd d).2 := by
  unfold dutyStepLog
  dsimp only
  split
  · exact (RestartTrace.act nd.st d).trans (RestartTrace.releaseAll y (some d) _ _)
  · exact .empty rfl

private theorem RestartTrace.duties (y : V) (nd : EngineNode ep r.1) (ds : List Duty) :
    RestartTrace nd.st (runDutiesLog r.2 y nd ds).1.1.st (runDutiesLog r.2 y nd ds).2 :=
  RestartTrace.fold (fun b : EngineNode ep r.1 × List _ => b.1.st) (nd, []) _ ds
    (fun b d => RestartTrace.duty y b.1 d)

/-- A tick or delivery cannot change the restart stamp before any of its entries. -/
private theorem call_restartTime {y : V} {j : Nat}
    {e : LogEntry (params (Reads.atCut r y j))} (he : e ∈ eventLog r y j)
    {ℓ : Goldilocks.ACLabel (epbsAC (params (Reads.atCut r y j)))}
    (hℓ : e.cut = .ac ℓ) (hc : ℓ.call = .tick) :
    e.acPre.restartTime = (Reads.atCut r y j).node.ac.restartTime := by
  unfold eventLog at he
  split at he
  · rename_i v t _
    split at he
    · unfold tickLog at he
      dsimp only at he
      let P := Model.protoOf (epbsFamily ep) r.1
      let nd := r.2.stateBefore j y
      let start : EngineNode ep r.1 :=
        ⟨P.clock nd.st t (Model.mempool r.2.inbox y t), nd.seen⟩
      have h := RestartTrace.duties (r := r) y start (P.duties t)
      split at he
      · rcases List.mem_append.mp he with he | he
        · exact h.2 e he
        · let U := (runDutiesLog r.2 y start (P.duties t)).1.1
          have g := RestartTrace.releaseAll (r := r) y none U (Model.gossipCandidates P U.st t)
          exact (g.2 e he).trans h.1
      · cases he
    · cases he
  · rename_i v o t _
    split at he
    · unfold deliverLog at he
      dsimp only at he
      let P := Model.protoOf (epbsFamily ep) r.1
      let nd := r.2.stateBefore j y
      let start : EngineNode ep r.1 :=
        ⟨P.process nd.st o (Model.digests r.2.hash o), nd.seen ++ [o]⟩
      have h := RestartTrace.duties (r := r) y start (P.deliverDuties t)
      rcases List.mem_append.mp he with he | he
      · exact h.2 e he
      · let U := (runDutiesLog r.2 y start (P.deliverDuties t)).1.1
        have g := RestartTrace.releaseAll (r := r) y none U (Model.gossipCandidates P U.st t)
        exact (g.2 e he).trans h.1
    · cases he
  · split at he
    · unfold restartLog entries at he
      obtain ⟨c, h, rfl⟩ := List.mem_map.mp he
      obtain rfl := List.mem_singleton.mp h
      cases hℓ
      cases hc
    · cases he
  · cases he

end RestartTrace

/-- Joinedness at this entry bounds all prior recipient restarts. -/
private theorem regular_restart_bound_at_call (hv : (epbsSystem ep V).Valid r)
    {y : V} {j p : Nat} {e : LogEntry (Family.params (Reads.atCut r y j))}
    (he : (eventLog r y j)[p]? = some e)
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y j)))} (hℓ : e.cut = .ac ℓ)
    {q : Tally (Fintype.card V)}
    (hq : q ∈ e.acPost.tallies.take (e.acPost.tallies.length - e.acPre.tallies.length))
    (hk : q.kind = .regular) :
    ∀ i ≤ j, RestartAt r y i → evtTime r i ≤ 4 * r.1.ΔAC * q.slot := by
  obtain ⟨hc, _, hreg⟩ := regular_tally_at_call hv he hℓ hq hk
  obtain ⟨ht, hjn, _, _⟩ := AC.regTally_iff.mp hreg
  let sp := Family.params (Reads.atCut r y j)
  have hslot : sp.slot q.time = q.slot + 1 := by
    refine ProtocolBlocks.slot_of_mem sp (q.slot + 1) ?_ ?_
    · change 4 * r.1.ΔAC * ((q.slot + 1 : Nat) : Int) ≤ q.time
      rw [ht]
      change _ ≤ 4 * r.1.ΔAC * ((q.slot + 1 : Nat) : Int) + 2 * r.1.ΔAC
      linarith [r.1.ΔAC_pos]
    · change q.time < 4 * r.1.ΔAC * ((q.slot + 1 + 1 : Nat) : Int)
      rw [ht]
      change 4 * r.1.ΔAC * ((q.slot + 1 : Nat) : Int) + 2 * r.1.ΔAC < _
      push_cast
      linarith [r.1.ΔAC_pos]
  have hmax : e.acPre.restartTime ≤ ((4 * r.1.ΔAC * q.slot : Time) : WithBot Time) := by
    change e.acPre.restartTime ≤ ((sp.ts ((sp.slot q.time : Int) - 1) : Time) : WithBot Time) at hjn
    rw [hslot, Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at hjn
    exact hjn
  intro i hi hR
  obtain ⟨u, hu⟩ := Family.restart_event hv hR
  have hne : i ≠ j := by
    intro hij
    subst i
    have hmem := List.mem_of_getElem? he
    simp only [eventLog, hu, ite_true] at hmem
    unfold CallLog.restartLog CallLog.entries at hmem
    obtain ⟨c, hc', rfl⟩ := List.mem_map.mp hmem
    obtain rfl := List.mem_singleton.mp hc'
    cases hℓ
    cases hc
  have hu' := restart_le_atCut r hv y (lt_of_le_of_ne hi hne) hu
  rw [← call_restartTime (List.mem_of_getElem? he) hℓ hc] at hu'
  rw [Family.evtTime_of hu]
  exact WithBot.coe_le_coe.mp (hu'.trans hmax)

/-- Consume an early HEAD in the actual regular view, with the service deadline
computed from that call's restart bound. -/
private theorem regular_early_relay_at_call {x y : V} {i j p : Nat}
    {a : HeadVote (Fintype.card V)} {e : LogEntry (Family.params (Reads.atCut r y j))}
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y j)))}
    {q : Tally (Fintype.card V)} {b : Time}
    (hv : (epbsSystem ep V).Valid r) (svc : ACServiceBefore r b)
    (hx : r.2.point.HonestAt x (evtTime r i)) (ha : SendOrAdmitAt r x i (.head a))
    (hi : 0 ≤ evtTime r i) (hy : r.2.point.HonestAt y (evtTime r j))
    (he : (eventLog r y j)[p]? = some e) (hl : e.cut = .ac ℓ)
    (hq : q ∈ e.acPost.tallies.take (e.acPost.tallies.length - e.acPre.tallies.length))
    (hk : q.kind = .regular) (hs : a.slot = q.slot) (hb : evtTime r j ≤ b)
    (hEarly : evtTime r i < 4 * r.1.ΔAC * q.slot + 2 * r.1.ΔAC) :
    a ∈ q.heads.held ∨ ∃ u ∈ q.heads.held, ∃ v ∈ q.heads.held, u ≠ v ∧ u ≠ a ∧ v ≠ a ∧
      u.signer = a.signer ∧ v.signer = a.signer ∧ u.slot = a.slot ∧ v.slot = a.slot := by
  obtain ⟨_, ht, hreg⟩ := regular_tally_at_call hv he hl hq hk
  have hr := regular_restart_bound_at_call hv he hl hq hk
  have hd := regular_relay_deadline (sent := evtTime r i)
    (ht.symm.trans (AC.regTally_iff.mp hreg).1) hEarly hr
  exact regular_relay_at_call hv svc hx ha hi hy he hl (hd.trans hb) hd hq hk hs

private theorem optimisticSlotStart (hv : (epbsSystem ep V).Valid r) {y : V} {i s : Nat}
    (hi : i < r.2.events.length) (hs : s = (Family.params (Reads.atCut r y i)).slot (evtTime r i)) :
    4 * r.1.ΔAC * s ≤ evtTime r i := by
  have ht : 0 ≤ evtTime r i := by
    have laws := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
    exact laws.cutTime_zero ▸ laws.cutTime_mono 0 (i + 1) (Nat.zero_le _) hi
  subst s
  exact (ProtocolBlocks.ts_le_iff_le_slot (Family.params (Reads.atCut r y i)) ht _).mpr le_rfl

/-- Move a cut origin to a ready query, retaining the exact originating slot. -/
private theorem confirmedRead_origin (hv : (epbsSystem ep V).Valid r) (frames : AnchoredFrames r)
    {y : V} {T : Time} (ready : ReadyRead ep r y T) :
    confirmedRead r y T = ⟨ep.genesisRoot, .pending⟩ ∨
      ∃ s x, OriginBy r T s x ∧ 4 * r.1.ΔAC * s ≤ T ∧ RunExtends r (confirmedRead r y T) x := by
  let i := ((epbsSystem ep V).trace r).endCut T
  let laws := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  have hi : i ≤ r.2.events.length := Nat.findGreatest_le _
  have ht : r.2.cutTime i ≤ T :=
    Nat.findGreatest_spec (P := fun k => r.2.cutTime k ≤ T) (Nat.zero_le _)
      (by simpa [Model.Run.cutTime] using ready.1)
  have hy : HonestCut r y i := ⟨hi, fun hf => ready.2.2.1 (r.2.point.faultyAt_mono ht hf)⟩
  rcases confirmedReadAtCut_anchored hv frames hy with hg | ⟨x, ⟨v, j, p, hj, hvj, he⟩, hax⟩
  · exact Or.inl hg
  · obtain ⟨s, hs⟩ := confirmedEvent_iff_exists_slot.mp he
    have htime := (laws.cutTime_mono (j + 1) i hj hi).trans ht
    have hstart : 4 * r.1.ΔAC * s ≤ evtTime r j := by
      obtain ⟨e, he, ℓ, hℓ, h | h⟩ := hs
      · obtain ⟨q, hq, hk, rfl, _⟩ := h
        obtain ⟨_, hcallTime, hreg⟩ := regular_tally_at_call hv he hℓ hq hk
        have hqtime := hcallTime.symm.trans (AC.regTally_iff.mp hreg).1
        change evtTime r j = 4 * r.1.ΔAC * (q.slot + 1 : Nat) + 2 * r.1.ΔAC at hqtime
        rw [hqtime]
        push_cast
        nlinarith [r.1.ΔAC_pos]
      · exact optimisticSlotStart hv (hj.trans_le hi) h.1
    exact Or.inr ⟨s, x, ⟨v, j, p, hj.trans_le hi, htime, hvj, hs⟩, hstart.trans htime, hax⟩

open Classical in
/-- An optimistic tally records its exact view, even when selection returns none.
Thus a writer proof must retain the actual selection equation, not just tally membership. -/
private theorem optimistic_tallies_eq {sp : Goldilocks.AC.ACParams} (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) :
    (AC.optimistic sp A Φ t).tallies =
      (if AC.joined sp A t ∧ 0 < sp.slot t ∧ t < sp.ts (sp.slot t) + 2 * sp.Δ then
        [⟨.optimistic, Φ, t, sp.slot t, A.headView Φ (sp.slot t) ⊤, none, none, none⟩]
      else []) ++ A.tallies := by
  classical
  unfold AC.optimistic AC.record
  dsimp only
  split_ifs <;> split <;> (try split_ifs) <;> rfl

private theorem optimistic_tally_of_selection {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} {x : Node}
    (h : Confirmation.optimisticSelect sp Φ t (AC.joined sp A t) (AC.veto sp A Φ t)
      (A.headView Φ (sp.slot t) ⊤) = some x) :
    (AC.optimistic sp A Φ t).tallies =
      ⟨.optimistic, Φ, t, sp.slot t, A.headView Φ (sp.slot t) ⊤, none, none, none⟩ ::
        A.tallies := by
  classical
  simp only [Confirmation.optimisticSelect] at h
  split at h
  · rename_i hgate
    rw [optimistic_tallies_eq, ite_eq_left hgate]
    rfl
  · contradiction

private theorem tryHead_tally_of_selection {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} {self : Fin sp.n} {em : AC.Em sp} {a : HeadVote sp.n} {x : Node}
    (hem : em ∈ (AC.tryHead sp A Φ t self).2) (ha : em.msg = .head a)
    (h : let U := AC.receive sp em.readPoint t em.msg
      Confirmation.optimisticSelect sp Φ t (AC.joined sp U t) (AC.veto sp U Φ t)
        (U.headView Φ (sp.slot t) ⊤) = some x) :
    let U := AC.receive sp em.readPoint t em.msg
    ∃ qs, (AC.tryHead sp A Φ t self).1.tallies =
      ⟨.optimistic, Φ, t, sp.slot t, U.headView Φ (sp.slot t) ⊤, none, none, none⟩ ::
        (qs ++ A.tallies) := by
  classical
  revert hem
  unfold AC.tryHead
  dsimp only
  split
  · simp
  generalize hw : AC.walk sp A Φ t false = w
  obtain ⟨U, H, d⟩ := w
  have hU : ∃ q, U.tallies = q :: A.tallies := by
    rw [← congrArg (fun z : State sp.n × Node × _ => z.1.tallies) hw]
    exact ⟨_, rfl⟩
  obtain ⟨q, hq⟩ := hU
  dsimp only
  split
  · simp
  split
  · simp
  · intro hem
    obtain rfl := List.mem_singleton.mp hem
    rw [optimistic_tally_of_selection h]
    rw [hq]
    exact ⟨[_], rfl⟩

private theorem tick_eq_tryHead_of_emit {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} {self : Fin sp.n} {em : AC.Em sp} {a : HeadVote sp.n}
    (hem : em ∈ (AC.tick sp A Φ t self).2) (ha : em.msg = .head a) :
    AC.tick sp A Φ t self = AC.tryHead sp A Φ t self := by
  revert hem
  unfold AC.tick
  dsimp only
  split
  · simp
  split
  · simp
  split
  · generalize (if sp.slot t = 0 then A else AC.regular sp A Φ t (sp.slot t - 1)) = W
    split
    · intro hem
      obtain rfl := List.mem_singleton.mp hem
      cases ha
    · simp
  · simp

private theorem eq_of_mem_guarded_singleton {α : Type} {q x : α} {c : Prop} [Decidable c]
    (h : q ∈ if c then [x] else []) : q = x := by
  by_cases hc : c
  · rw [ite_eq_left hc] at h
    exact List.mem_singleton.mp h
  · simp [hc] at h

/-- A new optimistic tally from `tryHead` uses the receive of the exact emitted HEAD. -/
private theorem tryHead_optimistic_tally {sp : Goldilocks.AC.ACParams} (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) (self : Fin sp.n) :
    let R := AC.tryHead sp A Φ t self
    ∀ q ∈ R.1.tallies.take (R.1.tallies.length - A.tallies.length), q.kind = .optimistic →
      ∃ em ∈ R.2, ∃ a, em.msg = .head a ∧
        q = ⟨.optimistic, Φ, t, sp.slot t,
          (AC.receive sp em.readPoint t em.msg).headView Φ (sp.slot t) ⊤, none, none, none⟩ := by
  classical
  unfold AC.tryHead
  dsimp only
  split
  · simp
  generalize hw : AC.walk sp A Φ t false = w
  obtain ⟨U, H, d⟩ := w
  have hT := congrArg (fun w : State sp.n × Node × _ => w.1.tallies) hw
  have hshape : ∃ q, U.tallies = q :: A.tallies ∧ q.kind = .voter := by
    rw [← hT]; exact ⟨_, rfl, rfl⟩
  obtain ⟨q₀, hUt, hk⟩ := hshape
  dsimp only
  split
  · simp
  split
  · rw [hUt]
    simp [hk]
  · intro q hq hkind
    rw [optimistic_tallies_eq] at hq
    have ht (B : State sp.n) (a : HeadVote sp.n) :
        (AC.receive sp B t (.head a)).tallies = B.tallies := rfl
    rw [ht] at hq
    dsimp only at hq
    have hm (f : Tally sp.n → Tally sp.n) :
        U.tallies.modifyHead f = [f q₀] ++ A.tallies := by rw [hUt]; rfl
    rw [hm, ← List.append_assoc, List.length_append, Nat.add_sub_cancel, List.take_left] at hq
    rcases List.mem_append.mp hq with hq | hq
    · refine ⟨_, List.mem_singleton_self _, _, rfl, ?_⟩
      exact eq_of_mem_guarded_singleton hq
    · obtain rfl := List.mem_singleton.mp hq
      exact (TallyKind.noConfusion (hk.symm.trans hkind))

/-- A tally newly added by the inbound path came from its outer optimistic step or
the exact locally received HEAD of its inner step. -/
private theorem inbound_optimistic_tally {sp : Goldilocks.AC.ACParams} (A U : State sp.n)
    (Φ : Frame sp.n) (t : Time) (self : Fin sp.n) (hU : U.tallies = A.tallies) :
    let R := AC.tryHead sp (AC.optimistic sp U Φ t) Φ t self
    ∀ q ∈ R.1.tallies.take (R.1.tallies.length - A.tallies.length), q.kind = .optimistic →
      ∃ B, (B = U ∨ ∃ em ∈ R.2, ∃ a, em.msg = .head a ∧ B = AC.receive sp em.readPoint t em.msg) ∧
        q = ⟨.optimistic, Φ, t, sp.slot t, B.headView Φ (sp.slot t) ⊤, none, none, none⟩ := by
  classical
  dsimp only
  intro q hq hk
  let W := AC.optimistic sp U Φ t
  let qs : List (Tally sp.n) :=
    if AC.joined sp U t ∧ 0 < sp.slot t ∧ t < sp.ts (sp.slot t) + 2 * sp.Δ then
      [⟨.optimistic, Φ, t, sp.slot t, U.headView Φ (sp.slot t) ⊤, none, none, none⟩] else []
  have hw : W.tallies = qs ++ A.tallies := (optimistic_tallies_eq U Φ t).trans (by rw [hU])
  obtain ⟨ws, hws, -⟩ := tryHead_cast sp W Φ t self
  change q ∈ (AC.tryHead sp W Φ t self).1.tallies.take
    ((AC.tryHead sp W Φ t self).1.tallies.length - A.tallies.length) at hq
  rw [hws, hw, ← List.append_assoc, List.length_append, Nat.add_sub_cancel, List.take_left] at hq
  rcases List.mem_append.mp hq with hq | hq
  · have hq' : q ∈ (AC.tryHead sp W Φ t self).1.tallies.take
        ((AC.tryHead sp W Φ t self).1.tallies.length - W.tallies.length) := by
      rw [hws, List.length_append, Nat.add_sub_cancel, List.take_left]
      exact hq
    obtain ⟨em, hem, a, ha, heq⟩ := tryHead_optimistic_tally W Φ t self q hq' hk
    exact ⟨_, Or.inr ⟨em, hem, a, ha, rfl⟩, heq⟩
  · exact ⟨U, Or.inl rfl, eq_of_mem_guarded_singleton hq⟩

private theorem tick_optimistic_tally {sp : Goldilocks.AC.ACParams} (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) (self : Fin sp.n) :
    let R := AC.tick sp A Φ t self
    ∀ q ∈ R.1.tallies.take (R.1.tallies.length - A.tallies.length), q.kind = .optimistic →
      ∃ em ∈ R.2, ∃ a, em.msg = .head a ∧
        q = ⟨.optimistic, Φ, t, sp.slot t,
          (AC.receive sp em.readPoint t em.msg).headView Φ (sp.slot t) ⊤, none, none, none⟩ := by
  classical
  unfold AC.tick
  dsimp only
  split
  · simp
  split
  · exact tryHead_optimistic_tally A Φ t self
  split
  · have hU : ∃ xs : List (Tally sp.n),
        (if sp.slot t = 0 then A else AC.regular sp A Φ t (sp.slot t - 1)).tallies =
          xs ++ A.tallies ∧ ∀ q ∈ xs, q.kind ≠ .optimistic := by
      split
      · exact ⟨[], rfl, by simp⟩
      · unfold AC.regular AC.record
        dsimp only
        split <;> (try split_ifs) <;> exact ⟨[_], rfl, by simp⟩
    generalize (if sp.slot t = 0 then A else AC.regular sp A Φ t (sp.slot t - 1)) = U at hU ⊢
    obtain ⟨xs, hx, hxs⟩ := hU
    split
    · intro q hq hk
      change q ∈ (AC.walk sp U Φ t false true).1.tallies.take
        ((AC.walk sp U Φ t false true).1.tallies.length - A.tallies.length) at hq
      obtain ⟨p, hp, hpk⟩ : ∃ p, (AC.walk sp U Φ t false true).1.tallies = p :: U.tallies ∧
          p.kind = .voter := ⟨_, rfl, rfl⟩
      rw [hp, hx, ← List.singleton_append, ← List.append_assoc, List.length_append,
        Nat.add_sub_cancel, List.take_left] at hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact (TallyKind.noConfusion (hpk.symm.trans hk))
      · exact (hxs q hq hk).elim
    · intro q hq hk
      dsimp only at hq
      rw [hx, List.length_append, Nat.add_sub_cancel, List.take_left] at hq
      exact (hxs q hq hk).elim
  · simp

/-- Replay an optimistic tally from the exact input of the logged AC call.
Tally membership alone does not certify that selection succeeded. -/
private theorem optimistic_tally_at_call (hv : (epbsSystem ep V).Valid r) {y : V} {j p : Nat}
    {e : LogEntry (Family.params (Reads.atCut r y j))} (he : (eventLog r y j)[p]? = some e)
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y j)))} (hℓ : e.cut = .ac ℓ)
    {q : Tally (Fintype.card V)}
    (hq : q ∈ e.acPost.tallies.take (e.acPost.tallies.length - e.acPre.tallies.length))
    (hk : q.kind = .optimistic) :
    let sp := Family.params (Reads.atCut r y j)
    let t := evtTime r j
    let Φ := eraseFrame ℓ.frame
    ∃ U, OptimisticInput e ℓ t U ∧
      q = ⟨.optimistic, Φ, t, sp.slot t, U.headView Φ (sp.slot t) ⊤, none, none, none⟩ := by
  classical
  obtain ⟨self, hr⟩ := eventLog_ac_step r hv (List.mem_of_getElem? he) hℓ
  dsimp only
  let sp := Family.params (Reads.atCut r y j)
  let t := evtTime r j
  let Φ := eraseFrame ℓ.frame
  let A := eraseState e.acPre
  have inner {em : AC.Em sp} {a : HeadVote sp.n} (hem : em ∈ ℓ.emits) (ha : em.msg = .head a) :
      OptimisticInput e ℓ t (AC.receive sp em.readPoint t em.msg) :=
    Or.inl ⟨em, hem, a, ha, rfl⟩
  have emit {R : State sp.n × List (AC.Em sp)} (h : R = (e.acPost, ℓ.emits))
      {em : AC.Em sp} (hem : em ∈ R.2) : em ∈ ℓ.emits := by
    rw [h] at hem
    exact hem
  cases hc : ℓ.call with
  | message m =>
    let U := AC.receive sp A t m
    have hU : U.tallies = A.tallies := by
      cases m <;> simp only [U, AC.receive] <;> (try split) <;> rfl
    rw [hc] at hr
    have h : AC.tryHead sp (AC.optimistic sp U Φ t) Φ t self = (e.acPost, ℓ.emits) := hr
    rw [← congrArg (fun z => z.1.tallies) h] at hq
    obtain ⟨B, rfl | ⟨em, hem, a, ha, rfl⟩, hB⟩ := inbound_optimistic_tally A U Φ t self hU q hq hk
    · exact ⟨U, Or.inr (Or.inl ⟨m, hc, rfl⟩), hB⟩
    · exact ⟨_, inner (emit h hem) ha, hB⟩
  | block B =>
    let U := if ∃ D u, (D, u) ∈ A.blocks ∧ D.root = (eraseBlock B).root then A else
      {A with blocks := (eraseBlock B, t) :: A.blocks}
    have hU : U.tallies = A.tallies := by dsimp only [U]; split <;> rfl
    rw [hc] at hr
    have h : AC.tryHead sp (AC.optimistic sp U Φ t) Φ t self = (e.acPost, ℓ.emits) := hr
    rw [← congrArg (fun z => z.1.tallies) h] at hq
    obtain ⟨W, rfl | ⟨em, hem, a, ha, rfl⟩, hW⟩ := inbound_optimistic_tally A U Φ t self hU q hq hk
    · exact ⟨U, Or.inr (Or.inr ⟨B, hc, rfl⟩), hW⟩
    · exact ⟨_, inner (emit h hem) ha, hW⟩
  | tick =>
    rw [hc] at hr
    have h : AC.tick sp A Φ t self = (e.acPost, ℓ.emits) := hr
    rw [← congrArg (fun z => z.1.tallies) h] at hq
    obtain ⟨em, hem, a, ha, hq⟩ := tick_optimistic_tally A Φ t self q hq hk
    exact ⟨_, inner (emit h hem) ha, hq⟩
  | restart | toFG =>
    rw [hc] at hr
    have h : e.acPost.tallies = e.acPre.tallies := (congrArg (fun z => z.1.tallies) hr).symm
    rw [h, Nat.sub_self, List.take_zero] at hq
    cases hq
  | proposal =>
    rw [hc] at hr
    rw [← congrArg (fun z => z.1.tallies) hr] at hq
    change q ∈ (AC.proposal sp A Φ t).1.tallies.take
      ((AC.proposal sp A Φ t).1.tallies.length - A.tallies.length) at hq
    unfold AC.proposal at hq
    dsimp only at hq
    split at hq
    · change q ∈ A.tallies.take (A.tallies.length - A.tallies.length) at hq
      rw [Nat.sub_self, List.take_zero] at hq
      cases hq
    · change q ∈ (AC.walk sp A Φ t true).1.tallies.take
        ((AC.walk sp A Φ t true).1.tallies.length - A.tallies.length) at hq
      obtain ⟨p, hp, hpk⟩ : ∃ p, (AC.walk sp A Φ t true).1.tallies = p :: A.tallies ∧
          p.kind = .proposer := ⟨_, rfl, rfl⟩
      rw [hp, ← List.singleton_append, List.length_append, Nat.add_sub_cancel, List.take_left] at hq
      obtain rfl := List.mem_singleton.mp hq
      exact (TallyKind.noConfusion (hpk.symm.trans hk))

/-- A successful optimistic input has its exact view in the tally delta of the same call,
including when the same selection was already recorded. -/
private theorem selection_tally_at_call (hv : (epbsSystem ep V).Valid r) {y : V} {j p : Nat}
    {e : LogEntry (Family.params (Reads.atCut r y j))} (he : (eventLog r y j)[p]? = some e)
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y j)))} (hℓ : e.cut = .ac ℓ)
    {U : State (Fintype.card V)} {x : Node} (hu : OptimisticInput e ℓ (evtTime r j) U)
    (hs : let sp := Family.params (Reads.atCut r y j)
      let t := evtTime r j
      let Φ := eraseFrame ℓ.frame
      Confirmation.optimisticSelect sp Φ t (AC.joined sp U t) (AC.veto sp U Φ t)
        (U.headView Φ (sp.slot t) ⊤) = some x) :
    let sp := Family.params (Reads.atCut r y j)
    let t := evtTime r j
    let Φ := eraseFrame ℓ.frame
    (⟨.optimistic, Φ, t, sp.slot t, U.headView Φ (sp.slot t) ⊤, none, none, none⟩ : Tally sp.n) ∈
      e.acPost.tallies.take (e.acPost.tallies.length - e.acPre.tallies.length) := by
  classical
  obtain ⟨self, hr⟩ := eventLog_ac_step r hv (List.mem_of_getElem? he) hℓ
  dsimp only
  let sp := Family.params (Reads.atCut r y j)
  let t := evtTime r j
  let Φ := eraseFrame ℓ.frame
  let A := eraseState e.acPre
  have suffix {q : Tally sp.n} {xs : List (Tally sp.n)}
      (ht : e.acPost.tallies = xs ++ A.tallies) (hq : q ∈ xs) :
      q ∈ e.acPost.tallies.take (e.acPost.tallies.length - e.acPre.tallies.length) := by
    change q ∈ e.acPost.tallies.take (e.acPost.tallies.length - A.tallies.length)
    rwa [ht, List.length_append, Nat.add_sub_cancel, List.take_left]
  have inner {P : State sp.n} {xs : List (Tally sp.n)} (hp : P.tallies = xs ++ A.tallies)
      (hr : AC.tryHead sp P Φ t self = (e.acPost, ℓ.emits))
      {em : AC.Em sp} {a : HeadVote sp.n} (hem : em ∈ ℓ.emits) (ha : em.msg = .head a)
      (hu : U = AC.receive sp em.readPoint t em.msg) :
      (⟨.optimistic, Φ, t, sp.slot t, U.headView Φ (sp.slot t) ⊤, none, none, none⟩ : Tally sp.n) ∈
        e.acPost.tallies.take (e.acPost.tallies.length - e.acPre.tallies.length) := by
    have hem' : em ∈ (AC.tryHead sp P Φ t self).2 := by rw [hr]; exact hem
    obtain ⟨qs, hqs⟩ := tryHead_tally_of_selection hem' ha (hu ▸ hs)
    rw [hr, hp, ← List.append_assoc, ← List.cons_append] at hqs
    rw [hu]
    exact suffix hqs (List.mem_cons_self ..)
  have outer (hU : U.tallies = A.tallies)
      (hr : AC.tryHead sp (AC.optimistic sp U Φ t) Φ t self = (e.acPost, ℓ.emits)) :
      (⟨.optimistic, Φ, t, sp.slot t, U.headView Φ (sp.slot t) ⊤, none, none, none⟩ : Tally sp.n) ∈
        e.acPost.tallies.take (e.acPost.tallies.length - e.acPre.tallies.length) := by
    obtain ⟨qs, hqs, _⟩ := tryHead_cast sp (AC.optimistic sp U Φ t) Φ t self
    rw [hr, optimistic_tally_of_selection hs, hU, ← List.singleton_append,
      ← List.append_assoc] at hqs
    exact suffix hqs (List.mem_append_right _ (List.mem_singleton_self _))
  rcases hu with ⟨em, hem, a, ha, hu⟩ | ⟨m, hm, rfl⟩ | ⟨B, hB, rfl⟩
  · have inbound (P : State sp.n) (hp : P.tallies = A.tallies)
        (h : AC.tryHead sp (AC.optimistic sp P Φ t) Φ t self = (e.acPost, ℓ.emits)) :=
      inner ((optimistic_tallies_eq P Φ t).trans (by rw [hp])) h hem ha hu
    cases hc : ℓ.call with
    | tick =>
      rw [hc] at hr
      have h : AC.tick sp A Φ t self = (e.acPost, ℓ.emits) := hr
      have hemit : em ∈ (AC.tick sp A Φ t self).2 := by rw [h]; exact hem
      exact inner (xs := []) rfl ((tick_eq_tryHead_of_emit hemit ha).symm.trans h) hem ha hu
    | message m =>
      rw [hc] at hr
      apply inbound (AC.receive sp A t m) _ hr
      cases m <;> simp only [AC.receive] <;> (try split) <;> rfl
    | block B =>
      rw [hc] at hr
      apply inbound _ _ hr
      split <;> rfl
    | restart | proposal | toFG =>
      rw [hc] at hr
      have h : ([] : List (AC.Em sp)) = ℓ.emits := congrArg Prod.snd hr
      rw [← h] at hem
      cases hem
  · rw [hm] at hr
    exact outer (by cases m <;> simp only [AC.receive] <;> (try split) <;> rfl) hr
  · rw [hB] at hr
    exact outer (by split <;> rfl) hr

/-- Unlike the tally-based writer witness, this dichotomy keeps the actual successful
selection after the emitted HEAD, or the pre-attempt ancestor of the lock. -/
private theorem tryHead_lock_writer {sp : Goldilocks.AC.ACParams} (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) (self : Fin sp.n)
    (hF : ∀ x : Node, (∃ B ∈ Φ.tree, B.root = x.root) → Extends Φ ⟨Φ.F.root, .pending⟩ x)
    {l : Lock} (hl : l ∈ (AC.tryHead sp A Φ t self).1.locks) :
    (∃ k ∈ A.locks, Extends Φ l.target k.target) ∨
      ∃ em ∈ (AC.tryHead sp A Φ t self).2, ∃ a, em.msg = .head a ∧
        let U := AC.receive sp em.readPoint t em.msg
        Confirmation.optimisticSelect sp Φ t (AC.joined sp U t) (AC.veto sp U Φ t)
          (U.headView Φ (sp.slot t) ⊤) = some l.target := by
  have hw (k : Lock) (hk : k ∈ (AC.walk sp A Φ t false).1.locks) :
      ∃ k₀ ∈ A.locks, Extends Φ k.target k₀.target := by
    rw [AC.walk_locks] at hk
    obtain ⟨live, hlive, _, _, _, heq, hmove⟩ := AC.unlock_locks hk
    obtain ⟨old, hold, _, _, _, _, _, _, hdown⟩ := AC.mem_live hlive
    refine ⟨old, hold, Relation.ReflTransGen.trans ?_ hdown⟩
    by_cases h : sp.slot t - 1 ≤ live.slot
    · rw [heq h]
    · rcases hmove (Nat.lt_of_not_ge h) with he | ⟨x, he, _, hx, _⟩
      · rw [he]
        exact hF _ (AC.live_root hlive)
      · exact he.symm ▸ hx
  revert hl
  unfold AC.tryHead
  dsimp only
  split
  · exact fun hl => Or.inl ⟨l, hl, .refl⟩
  generalize AC.walk sp A Φ t false = w at hw ⊢
  obtain ⟨U, H, d⟩ := w
  dsimp only at hw ⊢
  split
  · exact fun hl => Or.inl ⟨l, hl, .refl⟩
  split
  · exact fun hl => Or.inl (hw l hl)
  intro hl
  have recv (R : State sp.n) (a : HeadVote sp.n) :
      (AC.receive sp R t (.head a)).locks = R.locks := rfl
  rcases AC.optimistic_locks hl with hl | hl | ⟨_, hsel⟩
  · rw [recv] at hl
    exact Or.inl (hw l hl)
  · obtain ⟨k, hk, _, _, _, _, _, _, hkDown⟩ := AC.mem_live hl
    rw [recv] at hk
    obtain ⟨old, hold, hdown⟩ := hw k hk
    exact Or.inl ⟨old, hold, hkDown.trans hdown⟩
  · exact Or.inr ⟨_, List.mem_singleton_self _, _, rfl, hsel⟩

/-- The regular call's sole new tally is the one read by both lock writes. -/
private theorem regular_lock_writer {sp : Goldilocks.AC.ACParams} (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) (s : Nat) :
    ∃ q, (AC.regular sp A Φ t s).tallies = q :: A.tallies ∧ q.kind = .regular ∧
      ∀ l ∈ (AC.regular sp A Φ t s).locks,
        (∃ k ∈ A.locks, Extends Φ l.target k.target) ∨
          ∃ x, Confirmation.getConfirmation q.frame q.slot q.heads = some x ∧
            Extends Φ l.target x := by
  classical
  unfold AC.regular
  dsimp only
  split
  · exact ⟨_, rfl, rfl, fun l h => Or.inl ⟨l, h, .refl⟩⟩
  · rename_i x hx
    refine ⟨⟨.regular, Φ, t, s, {A.headView Φ s ⊤ with
      support := (A.headView Φ s (.of (sp.ts s + 2 * sp.Δ))).support}, none, none, none⟩,
      ?_, rfl, ?_⟩
    · simp only [AC.record]; split_ifs <;> rfl
    · intro l hl
      rcases List.mem_append.mp hl with hl | hl
      · rcases List.mem_append.mp hl with hl | hl <;>
          simp only [Option.mem_toList, Option.map_eq_some_iff] at hl <;>
          obtain ⟨z, hz, rfl⟩ := hl <;>
          exact Or.inr ⟨x, hx, (Confirmation.deepest_spec hz).1.1.2.2.1⟩
      · obtain ⟨k, hk, _, _, _, _, _, _, h⟩ := AC.mem_live hl
        exact Or.inl ⟨k, hk, h⟩

private theorem tick_lock_writer {sp : Goldilocks.AC.ACParams} (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) (self : Fin sp.n)
    (hF : ∀ x : Node, (∃ B ∈ Φ.tree, B.root = x.root) → Extends Φ ⟨Φ.F.root, .pending⟩ x) :
    let R := AC.tick sp A Φ t self
    ∀ l ∈ R.1.locks, (∃ k ∈ A.locks, Extends Φ l.target k.target) ∨
      (∃ em ∈ R.2, ∃ a, em.msg = .head a ∧
        let U := AC.receive sp em.readPoint t em.msg
        Confirmation.optimisticSelect sp Φ t (AC.joined sp U t) (AC.veto sp U Φ t)
          (U.headView Φ (sp.slot t) ⊤) = some l.target) ∨
      ∃ q ∈ R.1.tallies.take (R.1.tallies.length - A.tallies.length), q.kind = .regular ∧
        ∃ x, Confirmation.getConfirmation q.frame q.slot q.heads = some x ∧
          Extends Φ l.target x := by
  classical
  unfold AC.tick
  dsimp only
  split
  · exact fun l hl => Or.inl ⟨l, hl, .refl⟩
  split
  · intro l hl
    exact (tryHead_lock_writer A Φ t self hF hl).imp_right Or.inl
  split
  · have hU : ∀ l ∈ (if sp.slot t = 0 then A else AC.regular sp A Φ t (sp.slot t - 1)).locks,
        (∃ k ∈ A.locks, Extends Φ l.target k.target) ∨
          ∃ q, (if sp.slot t = 0 then A else AC.regular sp A Φ t (sp.slot t - 1)).tallies =
            q :: A.tallies ∧ q.kind = .regular ∧
            ∃ x, Confirmation.getConfirmation q.frame q.slot q.heads = some x ∧
              Extends Φ l.target x := by
      split
      · exact fun l hl => Or.inl ⟨l, hl, .refl⟩
      · obtain ⟨q, hq, hk, hw⟩ := regular_lock_writer A Φ t (sp.slot t - 1)
        intro l hl
        exact (hw l hl).imp_right fun h => ⟨q, hq, hk, h⟩
    generalize (if sp.slot t = 0 then A else AC.regular sp A Φ t (sp.slot t - 1)) = U at hU ⊢
    split
    · intro l hl
      change l ∈ U.locks at hl
      rcases hU l hl with h | ⟨q, hq, hk, hw⟩
      · exact Or.inl h
      · refine Or.inr (Or.inr ⟨q, ?_, hk, hw⟩)
        change q ∈ (AC.walk sp U Φ t false true).1.tallies.take
          ((AC.walk sp U Φ t false true).1.tallies.length - A.tallies.length)
        have ht : ∃ w, (AC.walk sp U Φ t false true).1.tallies = w :: U.tallies := ⟨_, rfl⟩
        obtain ⟨w, hw⟩ := ht
        rw [hw, hq]
        change q ∈ ([w, q] ++ A.tallies).take (([w, q] ++ A.tallies).length - A.tallies.length)
        rw [List.length_append, Nat.add_sub_cancel, List.take_left]
        exact List.mem_cons_of_mem _ (List.mem_singleton_self _)
    · intro l hl
      rcases hU l hl with h | ⟨q, hq, hk, hw⟩
      · exact Or.inl h
      · refine Or.inr (Or.inr ⟨q, ?_, hk, hw⟩)
        change q ∈ U.tallies.take (U.tallies.length - A.tallies.length)
        rw [hq, ← List.singleton_append, List.length_append, Nat.add_sub_cancel, List.take_left]
        exact List.mem_singleton_self _
  · exact fun l hl => Or.inl ⟨l, hl, .refl⟩

/-- A logged lock either moves down from its entry pre-state or has an actual
confirmation at the same entry, below which its target lies. -/
theorem lock_writer_at_call (hv : (epbsSystem ep V).Valid r) {y : V} {j p : Nat}
    {e : LogEntry (Family.params (Reads.atCut r y j))} (he : (eventLog r y j)[p]? = some e)
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y j)))} (hℓ : e.cut = .ac ℓ)
    {l : Lock} (hl : l ∈ e.acPost.locks) :
    let Φ := eraseFrame ℓ.frame
    (∀ x : Node, (∃ B ∈ Φ.tree, B.root = x.root) → Extends Φ ⟨Φ.F.root, .pending⟩ x) →
    (∃ k ∈ e.acPre.locks, Extends Φ l.target k.target) ∨
      ∃ x, ConfirmedEvent r y j p x ∧ Extends Φ l.target x := by
  classical
  obtain ⟨self, hr⟩ := eventLog_ac_step r hv (List.mem_of_getElem? he) hℓ
  dsimp only
  intro hF
  let sp := Family.params (Reads.atCut r y j)
  let t := evtTime r j
  let Φ := eraseFrame ℓ.frame
  let A := eraseState e.acPre
  have opt {U : State sp.n} {x : Node} (hu : OptimisticInput e ℓ t U)
      (hs : Confirmation.optimisticSelect sp Φ t (AC.joined sp U t) (AC.veto sp U Φ t)
        (U.headView Φ (sp.slot t) ⊤) = some x) : ConfirmedEvent r y j p x :=
    ⟨e, he, ℓ, hℓ, Or.inr ⟨U, hu, hs⟩⟩
  have inner {R : State sp.n × List (AC.Em sp)} (h : R = (e.acPost, ℓ.emits))
      (hw : ∃ em ∈ R.2, ∃ a, em.msg = .head a ∧
        let U := AC.receive sp em.readPoint t em.msg
        Confirmation.optimisticSelect sp Φ t (AC.joined sp U t) (AC.veto sp U Φ t)
          (U.headView Φ (sp.slot t) ⊤) = some l.target) : ConfirmedEvent r y j p l.target := by
    rw [h] at hw
    obtain ⟨em, hem, a, ha, hs⟩ := hw
    exact opt (Or.inl ⟨em, hem, a, ha, rfl⟩) hs
  have inbound (U : State sp.n) (hu : OptimisticInput e ℓ t U) (huL : U.locks = A.locks)
      (h : AC.tryHead sp (AC.optimistic sp U Φ t) Φ t self = (e.acPost, ℓ.emits)) :
      (∃ k ∈ e.acPre.locks, Extends Φ l.target k.target) ∨
        ∃ x, ConfirmedEvent r y j p x ∧ Extends Φ l.target x := by
    rw [← congrArg (fun z => z.1.locks) h] at hl
    rcases tryHead_lock_writer _ Φ t self hF hl with ⟨k, hk, hdown⟩ | hw
    · rcases AC.optimistic_locks hk with hk | hk | ⟨_, hs⟩
      · exact Or.inl ⟨k, huL ▸ hk, hdown⟩
      · obtain ⟨old, ho, _, _, _, _, _, _, hko⟩ := AC.mem_live hk
        exact Or.inl ⟨old, huL ▸ ho, hdown.trans hko⟩
      · exact Or.inr ⟨k.target, opt hu hs, hdown⟩
    · exact Or.inr ⟨l.target, inner h hw, .refl⟩
  cases hc : ℓ.call with
  | message m =>
    rw [hc] at hr
    exact inbound (AC.receive sp A t m) (Or.inr (Or.inl ⟨m, hc, rfl⟩))
      (by cases m <;> simp only [AC.receive] <;> (try split) <;> rfl) hr
  | block B =>
    rw [hc] at hr
    apply inbound _ (Or.inr (Or.inr ⟨B, hc, rfl⟩)) _ hr
    split <;> rfl
  | tick =>
    rw [hc] at hr
    have h : AC.tick sp A Φ t self = (e.acPost, ℓ.emits) := hr
    rw [← congrArg (fun z => z.1.locks) h] at hl
    rcases tick_lock_writer A Φ t self hF l hl with hw | hw | ⟨q, hq, hk, x, hx, hdown⟩
    · exact Or.inl hw
    · exact Or.inr ⟨l.target, inner h hw, .refl⟩
    · rw [h] at hq
      exact Or.inr ⟨x, ⟨e, he, ℓ, hℓ, Or.inl ⟨q, hq, hk, hx⟩⟩, hdown⟩
  | restart | toFG =>
    rw [hc] at hr
    have h : e.acPost.locks = e.acPre.locks := (congrArg (fun z => z.1.locks) hr).symm
    exact Or.inl ⟨l, h ▸ hl, .refl⟩
  | proposal =>
    rw [hc] at hr
    have hp : (AC.proposal sp A Φ t).1.locks = e.acPost.locks := congrArg (fun z => z.1.locks) hr
    have h : (AC.proposal sp A Φ t).1.locks = e.acPre.locks := by
      unfold AC.proposal
      dsimp only
      split <;> rfl
    rw [hp] at h
    exact Or.inl ⟨l, h ▸ hl, .refl⟩

private def logLists {n : Nat} (a : State n) := (a.locks, a.tallies)

/-- A chronological log fragment tracks the lock and tally lists: unlogged changes to other
AC fields, such as installing a block's declaration, do not break a link. -/
private inductive LockTrace (sp : Goldilocks.AC.ACParams) :
    (List Lock × List (Tally sp.n)) → List (LogEntry sp) → (List Lock × List (Tally sp.n)) → Prop
  | nil (ls) : LockTrace sp ls [] ls
  | cons {a e es ls} : a = logLists e.acPre →
      (∀ f, e.cut = .fg f → logLists e.acPost = logLists e.acPre) →
      LockTrace sp (logLists e.acPost) es ls →
      LockTrace sp a (e :: es) ls

private theorem LockTrace.append {sp : Goldilocks.AC.ACParams}
    {a b c} {es fs : List (LogEntry sp)}
    (left : LockTrace sp a es b) (right : LockTrace sp b fs c) :
    LockTrace sp a (es ++ fs) c := by
  induction left with
  | nil => exact right
  | cons he hfg _ ih => exact .cons he hfg (ih right)

section LockTrace

open Family CallLog

variable {pub : Model.Public}

private theorem LockTrace.call (L : Local ep pub) (o : Origin pub.n)
    (nd : Goldilocks.NodeState (epbsAC (params L)))
    (t : Time) (c : (epbsAC (params L)).Call) :
    let a := Goldilocks.Node.acCall L.key nd t c
    LockTrace (params L) (logLists L.node.ac) (entries L o (a.1, [a.2])) (logLists a.1.ac) := by
  dsimp only [Goldilocks.Node.acCall, entries, List.map]
  exact .cons rfl (fun _ h => nomatch h) (.nil _)

private theorem LockTrace.release (L : Local ep pub) :
    LockTrace (params L) (logLists L.node.ac) [] (logLists (Family.release L).node.ac) := by
  unfold Family.release
  dsimp only
  split <;> exact .nil _

private theorem LockTrace.fold {α β : Type} (state : β → Local ep pub) (start : β)
    (f : β → α → β × List (LogEntry (params (state start)))) (xs : List α)
    (hf : ∀ b a, LockTrace (params (state start)) (logLists (state b).node.ac) (f b a).2
      (logLists (state (f b a).1).node.ac)) :
    LockTrace (params (state start)) (logLists (state start).node.ac) (foldLog f start xs).2
      (logLists (state (foldLog f start xs).1).node.ac) := by
  unfold foldLog
  suffices ∀ (u : β × List (LogEntry (params (state start)))),
      LockTrace (params (state start)) (logLists (state start).node.ac) u.2
        (logLists (state u.1).node.ac) →
      let out := xs.foldl (fun u a => let v := f u.1 a; (v.1, u.2 ++ v.2)) u
      LockTrace (params (state start)) (logLists (state start).node.ac) out.2
        (logLists (state out.1).node.ac)
    from this _ (.nil _)
  induction xs with
  | nil => exact fun _ h => h
  | cons a xs ih =>
    intro u hu
    rw [List.foldl_cons]
    exact ih _ (hu.append (hf u.1 a))

private theorem LockTrace.ingest (L : Local ep pub) (o : Wire.Object pub.n)
    (ds : List (Wire.Item pub.n × Nat)) (origin : Origin pub.n) :
    LockTrace (params L) (logLists L.node.ac) (ingestLog L o ds origin).2
      (logLists (ingestLog L o ds origin).1.node.ac) := by
  classical
  let trace (u : Local ep pub × List (LogEntry (params L))) :=
    LockTrace (params L) (logLists L.node.ac) u.2 (logLists u.1.node.ac)
  change trace (ingestLog L o ds origin)
  unfold ingestLog
  dsimp only
  split
  · exact .nil _
  split
  · exact .nil _
  split
  · exact .nil _
  split
  · exact .nil _
  split
  · split
    · dsimp [trace, Goldilocks.Node.onMessage, entries]
      exact .cons rfl (fun _ h => nomatch h) (.nil _)
    · exact .nil _
  · split
    · dsimp [trace, Goldilocks.Node.onAttestation, entries]
      exact .cons rfl (fun _ _ => rfl) (.nil _)
    · exact .nil _
  · exact .nil _
  · rename_i i _
    split
    · rename_i k s dg _ _
      split
      · let B := i.beacon ep.genesisRoot dg k
        let held := i.header.heads.held.filter fun v => v.slot + 1 = s
        let decl : Declaration pub.n Node := ⟨held, i.header.heads.support ∩ held⟩
        let A := {L.node.ac with declarations := Function.update L.node.ac.declarations B.root decl}
        let S : Local ep pub := {L with seen := o :: L.seen, node := {L.node with ac := A}}
        let a := Goldilocks.Node.onBlock S.key S.node S.time B
        have h : LockTrace (params S) (logLists S.node.ac) (entries S origin a)
            (logLists a.1.ac) := by
          dsimp only [a]
          unfold Goldilocks.Node.onBlock
          split
          · exact .nil _
          · split
            · exact .cons rfl (fun _ _ => rfl) (.nil _)
            · dsimp only [entries, Goldilocks.Node.acCall, List.map]
              apply LockTrace.cons
              · rfl
              · intro; exact fun _ => rfl
              · exact .cons rfl (fun _ h => nomatch h) (.nil _)
        split <;> exact h
      · exact .nil _
    · exact .nil _

private theorem LockTrace.retry (n : Nat) (L : Local ep pub) :
    LockTrace (params L) (logLists L.node.ac) (retryLog n L).2
      (logLists (retryLog n L).1.node.ac) := by
  classical
  induction n generalizing L with
  | zero => exact .nil _
  | succ n ih =>
    rw [retryLog]
    split
    · exact .nil _
    · rename_i x _
      let S := {L with pending := L.pending.erase x}
      let A := ingestLog S x.1 x.2 (.retry x.1)
      exact (LockTrace.ingest S x.1 x.2 _).append
        ((LockTrace.release A.1).append (ih (Family.release A.1)))

private theorem LockTrace.process (L : Local ep pub) (o : Wire.Object pub.n)
    (ds : List (Wire.Item pub.n × Nat)) (origin : Origin pub.n) :
    LockTrace (params L) (logLists L.node.ac) (processLog L o ds origin).2
      (logLists (processLog L o ds origin).1.node.ac) := by
  unfold processLog
  exact LockTrace.fold id (noteProposals L o.parts ds) _ o.parts.reverse fun U x =>
    let A := ingestLog U x ds origin
    let R := Family.release A.1
    (LockTrace.ingest U x ds origin).append
      ((LockTrace.release A.1).append (LockTrace.retry R.pending.length R))

private theorem LockTrace.own (L : Local ep pub) (o : Wire.Object pub.n)
    (ds : List (Wire.Item pub.n × Nat)) (d : Option Duty) :
    LockTrace (params L) (logLists L.node.ac) (recordOwnLog L o ds d).2
      (logLists (recordOwnLog L o ds d).1.node.ac) := by
  classical
  let A := ingestLog (noteProposals L [o] ds) o ds (.own d o true)
  let R := Family.release A.1
  let B := retryLog (if L.atTick then 0 else R.pending.length) R
  have h : LockTrace (params L) (logLists L.node.ac) (A.2 ++ B.2) (logLists B.1.node.ac) :=
    (LockTrace.ingest (noteProposals L [o] ds) o ds _).append
      ((LockTrace.release A.1).append (LockTrace.retry _ R))
  let trace (u : Local ep pub × List (LogEntry (params L))) :=
    LockTrace (params L) (logLists L.node.ac) u.2 (logLists u.1.node.ac)
  change trace (recordOwnLog L o ds d)
  unfold recordOwnLog
  dsimp only
  split
  · rename_i P _
    by_cases hcond : P.signer = L.key ∧ Wire.authentic o (.envelope P) ∧
      (∃ Y u, (Y, u) ∈ B.1.node.ac.blocks ∧ P.Binds Y id)
    · let c : (epbsAC (params L)).Call :=
        .message (.observation ⟨P.slot, P.root, P.payload⟩)
      let a := Goldilocks.Node.acCall B.1.key B.1.node B.1.time c
      let U := publish B.1 none (a.1, [a.2])
      dsimp only [B, R, A] at hcond
      simp only [hcond]
      exact (h.append (LockTrace.call B.1 (.own d o false) _ _ c)).append
        (LockTrace.retry (if L.atTick then 0 else U.pending.length) U)
    · dsimp only [B, R, A] at hcond
      simp only [hcond, ite_false]
      exact h
  · exact h

private theorem LockTrace.act (L : Local ep pub) (d : Duty) :
    LockTrace (params L) (logLists L.node.ac) (actLog L d).2
      (logLists (actLog L d).1.1.node.ac) := by
  classical
  cases d with
  | retry => exact LockTrace.retry _ L
  | receive t =>
    exact LockTrace.fold id {L with time := t, inbox := []} _ L.inbox
      (fun U x => LockTrace.process U x.1 x.2 (.duty (.receive t)))
  | tick t => exact LockTrace.call L (.duty (.tick t)) _ t .tick
  | release => exact LockTrace.release L
  | offer s =>
    let trace (u : Local ep pub × List (Family.Candidate pub.n)) :=
      LockTrace (params L) (logLists L.node.ac) [] (logLists u.1.node.ac)
    change trace (Family.act L (.offer s))
    unfold Family.act
    dsimp only
    split <;> exact .nil _
  | propose s =>
    simp only [actLog]
    split <;> dsimp [entries, Goldilocks.Node.acProposal, List.map] <;>
      exact .cons rfl (fun _ h => nomatch h) (.nil _)
  | attest =>
    let trace (u : (Local ep pub × List (Family.Candidate pub.n)) × List (LogEntry (params L))) :=
      LockTrace (params L) (logLists L.node.ac) u.2 (logLists u.1.1.node.ac)
    change trace (actLog L .attest)
    unfold actLog
    dsimp only
    split
    · exact .nil _
    · split
      · dsimp [trace, entries, Goldilocks.Node.acToFG, List.map]
        exact .cons rfl (fun _ h => nomatch h) (.nil _)
      · split <;> dsimp [trace, entries, Goldilocks.Node.acToFG, List.map] <;>
          exact .cons rfl (fun _ h => nomatch h) (.cons rfl (fun _ _ => rfl) (.nil _))

set_option linter.unusedSectionVars false in
private theorem LockTrace.releaseAll (y : V) (d : Option Duty)
    (nd : EngineNode ep r.1) (cs : List (Model.protoOf (epbsFamily ep) r.1).Object) :
    LockTrace (params nd.st) (logLists nd.st.node.ac) (releaseAllLog r.2 y d nd cs).2
      (logLists (releaseAllLog r.2 y d nd cs).1.1.st.node.ac) := by
  induction cs generalizing nd with
  | nil => exact .nil _
  | cons c cs ih =>
    let trace (u : (EngineNode ep r.1 × List (Model.protoOf (epbsFamily ep) r.1).Object) ×
        List (LogEntry (params nd.st))) :=
      LockTrace (params nd.st) (logLists nd.st.node.ac) u.2 (logLists u.1.1.st.node.ac)
    change trace (releaseAllLog r.2 y d nd (c :: cs))
    rw [releaseAllLog]
    by_cases h : Model.releasable (P := Model.protoOf (epbsFamily ep) r.1) nd.seen c &&
      (Model.protoOf (epbsFamily ep) r.1).dependencies.ready (Model.closure nd.seen) c
    · simp only [h, ite_true]
      exact (LockTrace.own nd.st c _ d).append
        (ih ⟨(recordOwnLog nd.st c (Model.digests r.2.hash c) d).1, nd.seen ++ [c]⟩)
    · simp only [h, Bool.false_eq_true, ite_false]
      exact ih nd

private theorem LockTrace.duty (y : V) (nd : EngineNode ep r.1) (d : Duty) :
    LockTrace (params nd.st) (logLists nd.st.node.ac) (dutyStepLog r.2 y nd d).2
      (logLists (dutyStepLog r.2 y nd d).1.1.st.node.ac) := by
  let trace (u : (EngineNode ep r.1 × List (Model.protoOf (epbsFamily ep) r.1).Object) ×
      List (LogEntry (params nd.st))) :=
    LockTrace (params nd.st) (logLists nd.st.node.ac) u.2 (logLists u.1.1.st.node.ac)
  change trace (dutyStepLog r.2 y nd d)
  unfold dutyStepLog
  dsimp only
  split
  · exact (LockTrace.act nd.st d).append (LockTrace.releaseAll (r := r) y (some d)
      ⟨(actLog nd.st d).1.1, nd.seen⟩ _)
  · exact .nil _

private theorem LockTrace.duties (y : V) (nd : EngineNode ep r.1) (ds : List Duty) :
    LockTrace (params nd.st) (logLists nd.st.node.ac) (runDutiesLog r.2 y nd ds).2
      (logLists (runDutiesLog r.2 y nd ds).1.1.st.node.ac) :=
  LockTrace.fold (fun b : EngineNode ep r.1 × List _ => b.1.st) (nd, []) _ ds
    (fun b d => LockTrace.duty y b.1 d)

private theorem LockTrace.tick (y : V) (nd : EngineNode ep r.1) (t : Time) :
    LockTrace (params nd.st) (logLists nd.st.node.ac) (tickLog r.2 nd y t).2
      (logLists (tickLog r.2 nd y t).1.1.st.node.ac) := by
  let trace (u : (EngineNode ep r.1 × List (Model.protoOf (epbsFamily ep) r.1).Object) ×
      List (LogEntry (params nd.st))) :=
    LockTrace (params nd.st) (logLists nd.st.node.ac) u.2 (logLists u.1.1.st.node.ac)
  change trace (tickLog r.2 nd y t)
  unfold tickLog
  dsimp only
  split
  · let P := Model.protoOf (epbsFamily ep) r.1
    let start : EngineNode ep r.1 := ⟨P.clock nd.st t (Model.mempool r.2.inbox y t), nd.seen⟩
    let out := (runDutiesLog r.2 y start (P.duties t)).1.1
    exact (LockTrace.duties (r := r) y start (P.duties t)).append
      (LockTrace.releaseAll (r := r) y none out (Model.gossipCandidates P out.st t))
  · exact .nil _

private theorem LockTrace.deliver (y : V) (nd : EngineNode ep r.1)
    (o : (Model.protoOf (epbsFamily ep) r.1).Object) (t : Time) :
    LockTrace (params nd.st) (logLists nd.st.node.ac) (deliverLog r.2 nd y o t).2
      (logLists (deliverLog r.2 nd y o t).1.1.st.node.ac) := by
  let P := Model.protoOf (epbsFamily ep) r.1
  let start : EngineNode ep r.1 := ⟨P.process nd.st o (Model.digests r.2.hash o), nd.seen ++ [o]⟩
  let out := (runDutiesLog r.2 y start (P.deliverDuties t)).1.1
  exact (LockTrace.duties (r := r) y start (P.deliverDuties t)).append
    (LockTrace.releaseAll (r := r) y none out (Model.gossipCandidates P out.st t))

private theorem lockTrace_atCut (y : V) (j : Nat) :
    LockTrace (params (Reads.atCut r y j)) (logLists (Reads.atCut r y j).node.ac)
      (eventLog r y j) (logLists (Reads.atCut r y (j + 1)).node.ac) := by
  unfold Reads.atCut eventLog
  cases hev : r.2.events[j]? with
  | none =>
    have hlen := List.getElem?_eq_none_iff.mp hev
    have hst : r.2.stateBefore (j + 1) = r.2.stateBefore j := by
      unfold Model.Run.stateBefore
      rw [List.take_of_length_le hlen, List.take_of_length_le (hlen.trans (Nat.le_succ j))]
    rw [hst]
    exact .nil _
  | some ev =>
    rw [r.2.stateBefore_succ hev]
    cases ev with
    | tick v t =>
      by_cases hw : y = v
      · subst v
        simp only [Model.Run.step, ↓reduceIte]
        rw [Function.update_self, ← tickLog_state]
        exact LockTrace.tick (r := r) y _ t
      · simp only [Model.Run.step, hw, ↓reduceIte]
        rw [Function.update_of_ne hw]
        exact .nil _
    | deliver v o t =>
      by_cases hw : y = v
      · subst v
        simp only [Model.Run.step, ↓reduceIte]
        rw [Function.update_self, ← deliverLog_state]
        exact LockTrace.deliver (r := r) y _ o t
      · simp only [Model.Run.step, hw, ↓reduceIte]
        rw [Function.update_of_ne hw]
        exact .nil _
    | restart v t =>
      by_cases hw : y = v
      · subst v
        simp only [Model.Run.step, ↓reduceIte]
        rw [Function.update_self, ← restartLog_state]
        dsimp [restartLog, entries, Goldilocks.Node.restart, List.map]
        exact .cons rfl (fun _ h => nomatch h) (.nil _)
      · simp only [Model.Run.step, hw, ↓reduceIte]
        rw [Function.update_of_ne hw]
        exact .nil _

end LockTrace

private theorem LockTrace.fg_lists {sp : Goldilocks.AC.ACParams}
    {a b} {es : List (LogEntry sp)} (h : LockTrace sp a es b)
    {e : LogEntry sp} (he : e ∈ es) {f} (hf : e.cut = .fg f) :
    logLists e.acPost = logLists e.acPre := by
  induction h with
  | nil => cases he
  | cons _ hfg _ ih =>
    rcases List.mem_cons.mp he with rfl | he
    · exact hfg _ hf
    · exact ih he

/-- Tallies prepended by a log entry, in the AC state's reverse chronological order. -/
def tallyDelta {sp : Goldilocks.AC.ACParams} (e : LogEntry sp) : List (Tally sp.n) :=
  e.acPost.tallies.take (e.acPost.tallies.length - e.acPre.tallies.length)

theorem tallyDelta_eq {sp : Goldilocks.AC.ACParams} (e : LogEntry sp) :
    tallyDelta e = e.acPost.tallies.take (e.acPost.tallies.length - e.acPre.tallies.length) := by
  rfl

private theorem LockTrace.tallies {sp : Goldilocks.AC.ACParams}
    {a b} {es : List (LogEntry sp)} (h : LockTrace sp a es b)
    (step : ∀ e ∈ es, e.acPost.tallies = tallyDelta e ++ e.acPre.tallies) :
    b.2 = (es.reverse.flatMap tallyDelta) ++ a.2 := by
  induction h with
  | nil => rfl
  | @cons a e es ls he _ _ ih =>
    rw [ih (fun f hf => step f (List.mem_cons_of_mem _ hf)), List.reverse_cons,
      List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.append_assoc]
    change es.reverse.flatMap tallyDelta ++ e.acPost.tallies = _
    rw [step e (List.mem_cons_self ..), congrArg Prod.snd he]
    rfl

/-- Read every entry's newly prepended tallies in chronological order, both within and
across calls. The equality retains multiplicity, including repeated identical tallies. -/
theorem talliesAt_eq_eventLog (hv : (epbsSystem ep V).Valid r) (y : V) (j : Nat) :
    Reads.talliesAt r y j = (eventLog r y j).flatMap (fun e => (tallyDelta e).reverse) := by
  have tr := lockTrace_atCut (r := r) y j
  have step (e) (he : e ∈ eventLog r y j) :
      e.acPost.tallies = tallyDelta e ++ e.acPre.tallies := by
    suffices ∃ qs, e.acPost.tallies = qs ++ e.acPre.tallies by
      obtain ⟨qs, h⟩ := this
      unfold tallyDelta
      rw [h, List.length_append, Nat.add_sub_cancel, List.take_left]
    cases hc : e.cut with
    | fg f => exact ⟨[], congrArg Prod.snd (tr.fg_lists he hc)⟩
    | ac ℓ =>
      obtain ⟨self, hr⟩ := eventLog_ac_step r hv he hc
      by_cases hn : ℓ.call = .restart
      · rw [hn] at hr
        exact ⟨[], (congrArg (fun z => z.1.tallies) hr).symm⟩
      · obtain ⟨_, qs, hq, -⟩ := AC.tallies_step e.acPre ℓ.frame (evtTime r j) self ℓ.call hn
        exact ⟨qs, (congrArg (fun z => z.1.tallies) hr).symm.trans hq⟩
  have h := tr.tallies step
  change (Reads.atCut r y (j + 1)).node.ac.tallies =
    (eventLog r y j).reverse.flatMap tallyDelta ++ (Reads.atCut r y j).node.ac.tallies at h
  unfold Reads.talliesAt
  dsimp only
  rw [h, List.length_append, Nat.add_sub_cancel, List.take_left]
  generalize eventLog r y j = es
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.reverse_cons, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.reverse_append, ih]

/-- A tally at an event cut has an exact indexed writer, and every entry-new tally
appears at that cut. -/
theorem mem_talliesAt_iff (hv : (epbsSystem ep V).Valid r) {y : V} {j : Nat}
    {q : Tally (Fintype.card V)} : q ∈ Reads.talliesAt r y j ↔
    ∃ (p : Nat) (e : LogEntry (Family.params (Reads.atCut r y j))),
      (eventLog r y j)[p]? = some e ∧ q ∈ tallyDelta e := by
  rw [talliesAt_eq_eventLog hv]
  constructor
  · intro h
    obtain ⟨e, he, hq⟩ := List.mem_flatMap.mp h
    obtain ⟨p, hp⟩ := List.mem_iff_getElem?.mp he
    exact ⟨p, e, hp, List.mem_reverse.mp hq⟩
  · rintro ⟨p, e, he, hq⟩
    exact List.mem_flatMap.mpr ⟨e, List.mem_of_getElem? he, List.mem_reverse.mpr hq⟩

private theorem tallyDelta_ac {y : V} {j p : Nat}
    {e : LogEntry (Family.params (Reads.atCut r y j))} (he : (eventLog r y j)[p]? = some e)
    {q : Tally (Fintype.card V)} (hq : q ∈ tallyDelta e) : ∃ ℓ, e.cut = .ac ℓ := by
  cases hc : e.cut with
  | ac ℓ => exact ⟨ℓ, rfl⟩
  | fg f =>
    have h : e.acPost.tallies = e.acPre.tallies :=
      congrArg Prod.snd ((lockTrace_atCut y j).fg_lists (List.mem_of_getElem? he) hc)
    rw [tallyDelta_eq, h, Nat.sub_self, List.take_zero] at hq
    cases hq

/-- Reuse an honest read's supporter admission time at a regular read of the same slot.
The destination need not have written a lock. -/
private theorem supporter_relay_at_regular_call (hv : (epbsSystem ep V).Valid r)
    {x y : V} {i j p : Nat} {q₁ q₂ : Tally (Fintype.card V)} {b : Time}
    (svc : ACServiceBefore r b) (hx : r.2.point.HonestAt x (evtTime r i))
    (hy : r.2.point.HonestAt y (evtTime r j)) (hq₁ : q₁ ∈ Reads.talliesAt r x i)
    (hi : i < r.2.events.length) (hk₁ : q₁.kind = .regular ∨ q₁.kind = .optimistic)
    (hk₂ : q₂.kind = .regular) (hs : q₁.slot = q₂.slot)
    {e : LogEntry (Family.params (Reads.atCut r y j))} (he : (eventLog r y j)[p]? = some e)
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y j)))} (hℓ : e.cut = .ac ℓ)
    (hq₂ : q₂ ∈ tallyDelta e) (hb : evtTime r j ≤ b)
    {a : HeadVote (Fintype.card V)} (ha : a ∈ q₁.heads.support) :
    HoldsOrEquivocates q₂.heads a := by
  have laws := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  obtain ⟨u, hau, has, hEarly⟩ : ∃ u, (a, u) ∈ (Reads.atCut r x (i + 1)).node.ac.heads ∧
      a.slot = q₁.slot ∧ u < 4 * r.1.ΔAC * q₁.slot + 2 * r.1.ΔAC := by
    rcases hk₁ with hr | ho
    · obtain ⟨_, _, _, _, _, hreg, _, hpool, _⟩ := Family.regular_event hv x hq₁ hr
      obtain ⟨u, hu, hau, has⟩ := (AC.regTally_iff.mp hreg).2.2.2 a ha
      exact ⟨u, hpool _ hau, has, hu⟩
    · obtain ⟨_, hlt, hpool⟩ := AC.optTally_iff.mp (Family.optimistic_event hv x hq₁ ho)
      obtain ⟨u, hau, has⟩ := hpool a ha
      obtain ⟨k, hk, _, hku⟩ := pool_head_admitted hv hau
      have hkt : evtTime r k ≤ evtTime r i :=
        laws.cutTime_mono (k + 1) (i + 1) (Nat.succ_le_succ (Nat.lt_succ_iff.mp hk)) hi
      have hqt := (tally_frame_retained r.2 hv x i hi q₁ hq₁).1
      change q₁.time = evtTime r i at hqt
      exact ⟨u, hau, has, (hku ▸ hkt).trans_lt (hqt ▸ hlt)⟩
  obtain ⟨k, hki, hak, hku⟩ := pool_head_admitted hv hau
  have hle := Nat.lt_succ_iff.mp hki
  have hkt := laws.cutTime_mono (k + 1) (i + 1) (Nat.succ_le_succ hle) hi
  have hk0 : 0 ≤ evtTime r k :=
    laws.cutTime_zero ▸ laws.cutTime_mono 0 (k + 1) (Nat.zero_le _) (hle.trans_lt hi)
  have hh : r.2.point.HonestAt x (evtTime r k) := fun hf => hx (r.2.faultyAt_mono hkt hf)
  rw [← hku, hs] at hEarly
  exact holdsOrEquivocates_iff.mpr (regular_early_relay_at_call hv svc hh hak hk0 hy he hℓ
    (tallyDelta_eq e ▸ hq₂) hk₂ (has.trans hs) hb hEarly)

/-- Neither of two regular confirmations of the same slot needs to write a lock to agree. -/
private theorem sleepy_regular_reads_comparable (clean : CleanRun r) {b : Time}
    (svc : ACServiceBefore r b) {v₁ v₂ : V} {i₁ i₂ s : Nat}
    {q₁ q₂ : Tally (Fintype.card V)} {x₁ x₂ : Node}
    (h₁ : RegularRead r v₁ i₁ q₁ s x₁) (h₂ : RegularRead r v₂ i₂ q₂ s x₂)
    (ht₁ : evtTime r i₁ ≤ b) (ht₂ : evtTime r i₂ ≤ b) : NodesComparable r x₁ x₂ := by
  have relay {v w : V} {i j : Nat} {q p : Tally (Fintype.card V)} {x z : Node}
      (hr : RegularRead r v i q s x) (hd : RegularRead r w j p s z) (ht : evtTime r j ≤ b) :
      ∀ a ∈ q.heads.support, HoldsOrEquivocates p.heads a := by
    obtain ⟨hi, hv, hq, hk, hs, _⟩ := regularRead_iff.mp hr
    obtain ⟨_, hw, hp, hk', hs', _⟩ := regularRead_iff.mp hd
    obtain ⟨k, e, he, htally⟩ := (mem_talliesAt_iff clean.1).mp hp
    obtain ⟨ℓ, hcut⟩ := tallyDelta_ac he htally
    intro a ha
    exact supporter_relay_at_regular_call clean.1 svc hv hw hq hi (Or.inl hk) hk'
      (hs.trans hs'.symm) he hcut htally ht ha
  exact regularReads_comparable clean.1 clean.2 h₁ h₂ (relay h₁ h₂ ht₂) (relay h₂ h₁ ht₁)

/-- Same-slot regular successes agree at their actual calls, even if vetoed. -/
private theorem sleepy_regular_calls_compatible (clean : CleanRun r) {b : Time}
    (svc : ACServiceBefore r b) {v₁ v₂ : V} {i₁ i₂ p₁ p₂ s : Nat}
    {e₁ : LogEntry (Family.params (Reads.atCut r v₁ i₁))}
    {e₂ : LogEntry (Family.params (Reads.atCut r v₂ i₂))}
    (he₁ : (eventLog r v₁ i₁)[p₁]? = some e₁) (he₂ : (eventLog r v₂ i₂)[p₂]? = some e₂)
    {q₁ q₂ : Tally (Fintype.card V)} {x₁ x₂ : Node}
    (hq₁ : q₁ ∈ tallyDelta e₁) (hq₂ : q₂ ∈ tallyDelta e₂)
    (hk₁ : q₁.kind = .regular) (hk₂ : q₂.kind = .regular)
    (hs₁ : q₁.slot = s) (hs₂ : q₂.slot = s)
    (hx₁ : Confirmation.getConfirmation q₁.frame s q₁.heads = some x₁)
    (hx₂ : Confirmation.getConfirmation q₂.frame s q₂.heads = some x₂)
    (hh₁ : r.2.point.HonestAt v₁ (evtTime r i₁)) (hh₂ : r.2.point.HonestAt v₂ (evtTime r i₂))
    (ht₁ : evtTime r i₁ ≤ b) (ht₂ : evtTime r i₂ ≤ b) : CompatibleNodes r x₁ x₂ := by
  have read {v : V} {i p : Nat} {e : LogEntry (Family.params (Reads.atCut r v i))}
      (he : (eventLog r v i)[p]? = some e) {q : Tally (Fintype.card V)} {x : Node}
      (hq : q ∈ tallyDelta e) (hk : q.kind = .regular) (hs : q.slot = s)
      (hh : r.2.point.HonestAt v (evtTime r i))
      (hx : Confirmation.getConfirmation q.frame s q.heads = some x) : RegularRead r v i q s x := by
    have hi : i < r.2.events.length := by
      by_contra! h
      simp [eventLog, List.getElem?_eq_none h] at he
    exact regularRead_iff.mpr ⟨hi, hh, (mem_talliesAt_iff clean.1).mpr ⟨p, e, he, hq⟩, hk, hs, hx⟩
  exact nodesComparable_iff.mp (sleepy_regular_reads_comparable clean svc
    (read he₁ hq₁ hk₁ hs₁ hh₁ hx₁) (read he₂ hq₂ hk₂ hs₂ hh₂ hx₂) ht₁ ht₂)

/-- Recover the emitting call, not just the event, from a recorded HEAD tally. -/
theorem honestHeadAt_of_recorded (hv : (epbsSystem ep V).Valid r) {y : V} {j : Nat}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r y j)
    {a : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a)
    (hy : r.2.point.HonestAt y q.time) : ∃ p, HonestHeadAt r y j p a := by
  obtain ⟨ev, hev, ht⟩ := cast_event r hv hq ha
  have hj := (List.getElem?_eq_some_iff.mp hev).1
  have htime : evtTime r j = q.time := by
    simpa only [evtTime, Model.Run.cutTime, hev] using ht
  obtain ⟨p, e, he, hdelta⟩ := (mem_talliesAt_iff hv).mp hq
  obtain ⟨ℓ, hcut⟩ := tallyDelta_ac he hdelta
  obtain ⟨self, hr⟩ := eventLog_ac_step r hv (List.mem_of_getElem? he) hcut
  have hnr : ℓ.call ≠ .restart := by
    intro h
    rw [h] at hr
    have ht' : e.acPost.tallies = e.acPre.tallies := (congrArg (fun z => z.1.tallies) hr).symm
    rw [tallyDelta_eq, ht', Nat.sub_self, List.take_zero] at hdelta
    cases hdelta
  obtain ⟨_, qs, hqs, hcast⟩ := AC.tallies_step e.acPre ℓ.frame (evtTime r j) self ℓ.call hnr
  rw [congrArg Prod.fst hr] at hqs
  rw [tallyDelta_eq, hqs, List.length_append, Nat.add_sub_cancel, List.take_left] at hdelta
  have hem := (hcast q hdelta a ha).1
  rw [hr] at hem
  exact ⟨p, honestHeadAt_iff.mpr ⟨hj, htime ▸ hy, e, he, ℓ, hcut, hem⟩⟩

/-- The exact optimistic view is available for run-level counting. The quorum comes
from successful selection, not from recording that the call attempted optimism. -/
theorem optimistic_quorum_at_call (hv : (epbsSystem ep V).Valid r) {y : V} {j p : Nat}
    {e : LogEntry (Family.params (Reads.atCut r y j))} (he : (eventLog r y j)[p]? = some e)
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y j)))} (hℓ : e.cut = .ac ℓ)
    {U : State (Fintype.card V)} {x : Node} (hu : OptimisticInput e ℓ (evtTime r j) U)
    (hs : let sp := Family.params (Reads.atCut r y j)
      let t := evtTime r j
      let Φ := eraseFrame ℓ.frame
      Confirmation.optimisticSelect sp Φ t (AC.joined sp U t) (AC.veto sp U Φ t)
        (U.headView Φ (sp.slot t) ⊤) = some x) :
    let sp := Family.params (Reads.atCut r y j)
    ∃ q ∈ Reads.talliesAt r y j, q ∈ tallyDelta e ∧ q.kind = .optimistic ∧
      q.frame = eraseFrame ℓ.frame ∧ q.time = evtTime r j ∧ q.slot = sp.slot (evtTime r j) ∧
      q.heads = U.headView q.frame q.slot ⊤ ∧
      Confirmation.Candidate q.frame q.slot x ∧
      3 * sp.committeeSize ≤ 4 * (Confirmation.actual q.frame {q.heads with held := q.heads.support}
        x).card := by
  classical
  let sp := Family.params (Reads.atCut r y j)
  let t := evtTime r j
  let Φ := eraseFrame ℓ.frame
  let q : Tally sp.n :=
    ⟨.optimistic, Φ, t, sp.slot t, U.headView Φ (sp.slot t) ⊤, none, none, none⟩
  have hq : q ∈ tallyDelta e := by
    rw [tallyDelta_eq]
    exact selection_tally_at_call hv he hℓ hu hs
  refine ⟨q, (mem_talliesAt_iff hv).mpr ⟨p, e, he, hq⟩, hq, rfl, rfl, rfl, rfl, rfl, ?_⟩
  change Confirmation.optimisticSelect sp Φ t (AC.joined sp U t) (AC.veto sp U Φ t) q.heads =
    some x at hs
  simp only [Confirmation.optimisticSelect] at hs
  split at hs
  · have h := (Confirmation.deepest_spec hs).1
    exact ⟨h.1, h.2.2⟩
  · contradiction

open Classical in
/-- A successful optimistic call supplies the indexed tally and the actual supporting
ballots at the call's own time, covered by the two-Δ fault budget. -/
private theorem sleepy_optimistic_support_input (hv : (epbsSystem ep V).Valid r)
    (budget : OptimisticCommitteeBudget r) {y : V} {j p s : Nat} {x : Node}
    {e : LogEntry (Family.params (Reads.atCut r y j))} (he : (eventLog r y j)[p]? = some e)
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y j)))} (hℓ : e.cut = .ac ℓ)
    {U : State (Fintype.card V)} (hu : OptimisticInput e ℓ (evtTime r j) U)
    (hs : s = (Family.params (Reads.atCut r y j)).slot (evtTime r j))
    (hx : let sp := Family.params (Reads.atCut r y j)
      let t := evtTime r j
      let Φ := eraseFrame ℓ.frame
      Confirmation.optimisticSelect sp Φ t (AC.joined sp U t) (AC.veto sp U Φ t)
        (U.headView Φ (sp.slot t) ⊤) = some x) :
    ∃ (q : Tally (Fintype.card V)) (S : Finset (HeadVote (Fintype.card V))),
      j < r.2.events.length ∧ q ∈ Reads.talliesAt r y j ∧ q.kind = .optimistic ∧ q.slot = s ∧
      2 * ((r.2.sel (.c1 q.slot)).filter (fun k =>
        ¬ r.2.point.HonestAt (r.2.key k) (evtTime r j))).card < min (Fintype.card V) ep.headSeats ∧
      3 * min (Fintype.card V) ep.headSeats ≤ 4 * (S.image Ballot.signer).card ∧
      (∀ a ∈ S, a ∈ q.heads.support ∧ Extends q.frame x a.target) := by
  classical
  have hj : j < r.2.events.length := by
    by_contra! h
    simp [eventLog, List.getElem?_eq_none h] at he
  obtain ⟨q, hq, _, hk, _, _, hqs, _, _, hquorum⟩ := optimistic_quorum_at_call hv he hℓ hu hx
  have hslot := hqs.trans hs.symm
  have hsel := (show r.2.ExecutionValid from hv).selValid (.c1 s)
  change (r.2.sel (.c1 s)).card = min ep.headSeats (Fintype.card V) at hsel
  let S := q.heads.support.filter fun a => Extends q.frame x a.target ∧
    ∃ B ∈ q.frame.tree, B.root = a.target.root
  change 3 * min (Fintype.card V) ep.headSeats ≤ 4 * (S.image Ballot.signer).card at hquorum
  have hne : (r.2.sel (.c1 s)).Nonempty := Finset.card_pos.mp (by
    rw [hsel]
    exact lt_min ep.headSeats_pos (Fintype.card_pos_iff.mpr ⟨y⟩))
  have htime : evtTime r j < 4 * r.1.ΔAC * s + 2 * r.1.ΔAC := by
    simp only [Confirmation.optimisticSelect] at hx
    split at hx
    · rename_i hgate
      rw [hs]
      exact hgate.2.2
    · contradiction
  have hh := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_le_horizon
    (j + 1) hj
  have hF := budget s (evtTime r j) (optimisticSlotStart hv hj hs) hh htime.le hne
  exact ⟨q, S, hj, hq, hk, hslot, hslot ▸ hF, hquorum,
    fun a ha => ⟨(Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2.1⟩⟩

open Classical in
/-- The optimistic supporter is an actual honest emitting call no later than its reader. -/
theorem sleepy_optimistic_supporter (hv : (epbsSystem ep V).Valid r)
    (budget : OptimisticCommitteeBudget r)
    {y : V} {j p s : Nat} {x : Node} (hy : r.2.point.HonestAt y (evtTime r j))
    {e : LogEntry (Family.params (Reads.atCut r y j))} (he : (eventLog r y j)[p]? = some e)
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y j)))} (hℓ : e.cut = .ac ℓ)
    {U : State (Fintype.card V)} (hu : OptimisticInput e ℓ (evtTime r j) U)
    (hs : s = (Family.params (Reads.atCut r y j)).slot (evtTime r j))
    (hx : let sp := Family.params (Reads.atCut r y j)
      let t := evtTime r j
      let Φ := eraseFrame ℓ.frame
      Confirmation.optimisticSelect sp Φ t (AC.joined sp U t) (AC.veto sp U Φ t)
        (U.headView Φ (sp.slot t) ⊤) = some x) :
    ∃ w i k a, HonestHeadAt r w i k a ∧ evtTime r i ≤ evtTime r j ∧
      a.slot = s ∧ RunExtends r x a.target := by
  obtain ⟨q, S, hj, hq, hk, hslot, hF, hS, hm⟩ :=
    sleepy_optimistic_support_input hv budget he hℓ hu hs hx
  obtain ⟨a, i, hij, hem, has, hax, _, _⟩ :=
    optimistic_supporter_emitted hv hj hy hq hk (d := evtTime r j) le_rfl hF (S := S) hS hm
  obtain ⟨q', hq', ha', hw⟩ := emittedAt_iff.mp hem
  obtain ⟨k, hk⟩ := honestHeadAt_of_recorded hv hq' ha' hw
  have laws := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  exact ⟨_, i, k, a, hk, laws.cutTime_mono (i + 1) (j + 1) (Nat.succ_le_succ hij) hj,
    has.trans hslot, hax⟩

section FrameTrace

open Family CallLog

variable {pub : Model.Public}

/-- The retained store grows; each logged AC frame is rooted and draws from that store.
In contrast to the store, the active frame can lose blocks when finality advances. -/
private def FrameTrace (L U : Local ep pub) (es : List (LogEntry (params L))) : Prop :=
  L.node.fg.tree ⊆ U.node.fg.tree ∧
    ∀ e ∈ es, ∀ ℓ, e.cut = .ac ℓ → ℓ.frame.tree ⊆ U.node.fg.tree ∧
      ∀ C ∈ ℓ.frame.tree, ℓ.frame.Anc ℓ.frame.F C

private theorem FrameTrace.empty {L U : Local ep pub} (h : L.node.fg.tree ⊆ U.node.fg.tree) :
    FrameTrace L U [] := ⟨h, fun _ he => nomatch he⟩

private theorem FrameTrace.append {L U W : Local ep pub} {es fs : List (LogEntry (params L))}
    (h : FrameTrace L U es) (h' : FrameTrace U W fs) : FrameTrace L W (es ++ fs) := by
  refine ⟨h.1.trans h'.1, fun e he ℓ hℓ => ?_⟩
  rcases List.mem_append.mp he with he | he
  · exact ⟨(h.2 e he ℓ hℓ).1.trans h'.1, (h.2 e he ℓ hℓ).2⟩
  · exact h'.2 e he ℓ hℓ

private theorem FrameTrace.skip {L U W : Local ep pub} {es : List (LogEntry (params L))}
    (h : FrameTrace L U []) (h' : FrameTrace U W es) : FrameTrace L W es :=
  ⟨h.1.trans h'.1, h'.2⟩

private theorem FrameTrace.prepend_fg {L U : Local ep pub} {es : List (LogEntry (params L))}
    {e : LogEntry (params L)} {f} (h : FrameTrace L U es) (hf : e.cut = .fg f) :
    FrameTrace L U (e :: es) := by
  refine ⟨h.1, fun q hq ℓ hℓ => ?_⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · rw [hf] at hℓ; cases hℓ
  · exact h.2 q hq ℓ hℓ

private theorem FrameTrace.singleton {L U : Local ep pub} {e : LogEntry (params L)} {ℓ}
    (hg : L.node.fg.tree ⊆ U.node.fg.tree) (he : e.cut = .ac ℓ)
    (hf : ℓ.frame = U.node.fg.toFrame) : FrameTrace L U [e] := by
  refine ⟨hg, fun q hq k hk => ?_⟩
  obtain rfl := List.mem_singleton.mp hq
  rw [he] at hk
  obtain rfl := Goldilocks.Cut.ac.inj hk
  rw [hf]
  exact ⟨fun _ h => h.1, fun _ h => Goldilocks.Anc.restrict .refl h.2⟩

private theorem FrameTrace.fold {α β : Type} (state : β → Local ep pub) (start : β)
    (f : β → α → β × List (LogEntry (params (state start)))) (xs : List α)
    (hf : ∀ b a, FrameTrace (state b) (state (f b a).1) (f b a).2) :
    FrameTrace (state start) (state (foldLog f start xs).1) (foldLog f start xs).2 := by
  unfold foldLog
  suffices ∀ (u : β × List (LogEntry (params (state start)))),
      FrameTrace (state start) (state u.1) u.2 →
      let out := xs.foldl (fun u a => let v := f u.1 a; (v.1, u.2 ++ v.2)) u
      FrameTrace (state start) (state out.1) out.2
    from this _ (.empty (fun _ h => h))
  induction xs with
  | nil => exact fun _ h => h
  | cons a xs ih =>
    intro u hu
    rw [List.foldl_cons]
    exact ih _ (hu.append (hf u.1 a))

private theorem FrameTrace.release (L : Local ep pub) : FrameTrace L (Family.release L) [] := by
  unfold Family.release
  dsimp only
  split <;> exact .empty (fun _ h => h)

private theorem FrameTrace.ingest (L : Local ep pub) (o : Wire.Object pub.n)
    (ds : List (Wire.Item pub.n × Nat)) (origin : Origin pub.n) :
    FrameTrace L (ingestLog L o ds origin).1 (ingestLog L o ds origin).2 := by
  classical
  let trace (u : Local ep pub × List (LogEntry (params L))) := FrameTrace L u.1 u.2
  change trace (ingestLog L o ds origin)
  unfold ingestLog
  dsimp only
  split
  · exact .empty (fun _ h => h)
  split
  · exact .empty (fun _ h => h)
  split
  · exact .empty (fun _ h => h)
  split
  · exact .empty (fun _ h => h)
  split
  · split
    · exact .singleton (fun _ h => h) rfl rfl
    · exact .empty (fun _ h => h)
  · split
    · rename_i a _ _
      apply FrameTrace.prepend_fg _ rfl
      apply FrameTrace.empty
      change L.node.fg.tree ⊆ (L.node.fg.onAttestation a).tree
      obtain ⟨atts, he⟩ := L.node.fg.onAttestation_eq a
      rw [he]
      exact fun _ h => h
    · exact .empty (fun _ h => h)
  · exact .empty (fun _ h => h)
  · rename_i i _
    split
    · rename_i k s dg _ _
      split
      · let B := i.beacon ep.genesisRoot dg k
        let held := i.header.heads.held.filter fun v => v.slot + 1 = s
        let decl : Declaration pub.n Node := ⟨held, i.header.heads.support ∩ held⟩
        let A := {L.node.ac with declarations := Function.update L.node.ac.declarations B.root decl}
        let S : Local ep pub := {L with seen := o :: L.seen, node := {L.node with ac := A}}
        let a := Goldilocks.Node.onBlock S.key S.node S.time B
        have h : FrameTrace L {S with node := a.1} (entries S origin a) := by
          dsimp only [a]
          unfold Goldilocks.Node.onBlock
          split
          · exact .empty (fun _ h => h)
          · split
            · exact (FrameTrace.empty (fun _ h => h)).prepend_fg rfl
            · rename_i st hs
              apply FrameTrace.prepend_fg _ rfl
              apply FrameTrace.singleton _ rfl rfl
              obtain ⟨hn, hu⟩ := store_onBlock_blocks hs
              intro C hC
              change L.node.fg.blocks C.root = some C at hC
              change st.blocks C.root = some C
              rw [hu, Function.update_of_ne]
              · exact hC
              · intro he
                rw [he] at hC
                rw [show L.node.fg.blocks B.root = none from hn] at hC
                cases hC
        split <;> exact h
      · exact .empty (fun _ h => h)
    · exact .empty (fun _ h => h)

private theorem FrameTrace.retry (n : Nat) (L : Local ep pub) :
    FrameTrace L (retryLog n L).1 (retryLog n L).2 := by
  classical
  induction n generalizing L with
  | zero => exact .empty (fun _ h => h)
  | succ n ih =>
    rw [retryLog]
    split
    · exact .empty (fun _ h => h)
    · rename_i x _
      let S := {L with pending := L.pending.erase x}
      let A := ingestLog S x.1 x.2 (.retry x.1)
      exact (FrameTrace.ingest S x.1 x.2 _).append
        ((FrameTrace.release A.1).skip (ih (Family.release A.1)))

private theorem FrameTrace.process (L : Local ep pub) (o : Wire.Object pub.n)
    (ds : List (Wire.Item pub.n × Nat)) (origin : Origin pub.n) :
    FrameTrace L (processLog L o ds origin).1 (processLog L o ds origin).2 := by
  unfold processLog
  exact FrameTrace.fold id (noteProposals L o.parts ds) _ o.parts.reverse fun U x => by
    let A := ingestLog U x ds origin
    let R := Family.release A.1
    exact (FrameTrace.ingest U x ds origin).append
      ((FrameTrace.release A.1).skip (FrameTrace.retry R.pending.length R))

private theorem FrameTrace.own (L : Local ep pub) (o : Wire.Object pub.n)
    (ds : List (Wire.Item pub.n × Nat)) (d : Option Duty) :
    FrameTrace L (recordOwnLog L o ds d).1 (recordOwnLog L o ds d).2 := by
  classical
  let A := ingestLog (noteProposals L [o] ds) o ds (.own d o true)
  let R := Family.release A.1
  let B := retryLog (if L.atTick then 0 else R.pending.length) R
  have h : FrameTrace L B.1 (A.2 ++ B.2) := by
    exact (FrameTrace.ingest (noteProposals L [o] ds) o ds (.own d o true)).append
      ((FrameTrace.release A.1).skip
        (FrameTrace.retry (if L.atTick then 0 else R.pending.length) R))
  let trace (u : Local ep pub × List (LogEntry (params L))) := FrameTrace L u.1 u.2
  change trace (recordOwnLog L o ds d)
  unfold recordOwnLog
  dsimp only
  split
  · rename_i P _
    by_cases hcond : P.signer = L.key ∧ Wire.authentic o (.envelope P) ∧
      (∃ Y u, (Y, u) ∈ B.1.node.ac.blocks ∧ P.Binds Y id)
    · let c : (epbsAC (params L)).Call :=
        .message (.observation ⟨P.slot, P.root, P.payload⟩)
      let a := Goldilocks.Node.acCall B.1.key B.1.node B.1.time c
      let U := publish B.1 none (a.1, [a.2])
      dsimp only [B, R, A] at hcond
      simp only [hcond]
      have hU : FrameTrace B.1 U (entries B.1 (.own d o false) (a.1, [a.2])) :=
        .singleton (fun _ h => h) rfl rfl
      exact (h.append hU).append (FrameTrace.retry (if L.atTick then 0 else U.pending.length) U)
    · dsimp only [B, R, A] at hcond
      simp only [hcond, ite_false]
      exact h
  · exact h

private theorem FrameTrace.act (L : Local ep pub) (d : Duty) :
    FrameTrace L (actLog L d).1.1 (actLog L d).2 := by
  classical
  cases d with
  | retry => exact FrameTrace.retry _ L
  | receive t =>
    exact FrameTrace.fold id {L with time := t, inbox := []} _ L.inbox
      (fun U x => FrameTrace.process U x.1 x.2 (.duty (.receive t)))
  | tick => exact .singleton (fun _ h => h) rfl rfl
  | release => exact FrameTrace.release L
  | offer s =>
    let trace (u : Local ep pub × List (Family.Candidate pub.n)) := FrameTrace L u.1 []
    change trace (Family.act L (.offer s))
    unfold Family.act
    dsimp only
    split <;> exact .empty (fun _ h => h)
  | propose s =>
    simp only [actLog]
    split <;> exact .singleton (fun _ h => h) rfl rfl
  | attest =>
    let trace (u : (Local ep pub × List (Family.Candidate pub.n)) × List (LogEntry (params L))) :=
      FrameTrace L u.1.1 u.2
    change trace (actLog L .attest)
    unfold actLog
    dsimp only
    split
    · exact .empty (fun _ h => h)
    · split
      · exact .singleton (fun _ h => h) rfl rfl
      · split <;>
          exact (FrameTrace.singleton (fun _ h => h) rfl rfl).append
            ((FrameTrace.empty (fun _ h => h)).prepend_fg rfl)

set_option linter.unusedSectionVars false in
private theorem FrameTrace.releaseAll (y : V) (d : Option Duty)
    (nd : EngineNode ep r.1) (cs : List (Model.protoOf (epbsFamily ep) r.1).Object) :
    FrameTrace nd.st (releaseAllLog r.2 y d nd cs).1.1.st (releaseAllLog r.2 y d nd cs).2 := by
  induction cs generalizing nd with
  | nil => exact .empty (fun _ h => h)
  | cons c cs ih =>
    let trace (u : (EngineNode ep r.1 × List (Model.protoOf (epbsFamily ep) r.1).Object) ×
        List (LogEntry (params nd.st))) := FrameTrace nd.st u.1.1.st u.2
    change trace (releaseAllLog r.2 y d nd (c :: cs))
    rw [releaseAllLog]
    by_cases h : Model.releasable (P := Model.protoOf (epbsFamily ep) r.1) nd.seen c &&
      (Model.protoOf (epbsFamily ep) r.1).dependencies.ready (Model.closure nd.seen) c
    · simp only [h, ite_true]
      exact (FrameTrace.own nd.st c _ d).append
        (ih ⟨(recordOwnLog nd.st c (Model.digests r.2.hash c) d).1, nd.seen ++ [c]⟩)
    · simp only [h, Bool.false_eq_true, ite_false]
      exact ih nd

private theorem FrameTrace.duty (y : V) (nd : EngineNode ep r.1) (d : Duty) :
    FrameTrace nd.st (dutyStepLog r.2 y nd d).1.1.st (dutyStepLog r.2 y nd d).2 := by
  let trace (u : (EngineNode ep r.1 × List (Model.protoOf (epbsFamily ep) r.1).Object) ×
      List (LogEntry (params nd.st))) := FrameTrace nd.st u.1.1.st u.2
  change trace (dutyStepLog r.2 y nd d)
  unfold dutyStepLog
  dsimp only
  split
  · exact (FrameTrace.act nd.st d).append (FrameTrace.releaseAll (r := r) y (some d)
      ⟨(actLog nd.st d).1.1, nd.seen⟩ _)
  · exact .empty (fun _ h => h)

private theorem FrameTrace.duties (y : V) (nd : EngineNode ep r.1) (ds : List Duty) :
    FrameTrace nd.st (runDutiesLog r.2 y nd ds).1.1.st (runDutiesLog r.2 y nd ds).2 :=
  FrameTrace.fold (fun b : EngineNode ep r.1 × List _ => b.1.st) (nd, []) _ ds
    (fun b d => FrameTrace.duty y b.1 d)

private theorem FrameTrace.tick (y : V) (nd : EngineNode ep r.1) (t : Time) :
    FrameTrace nd.st (tickLog r.2 nd y t).1.1.st (tickLog r.2 nd y t).2 := by
  let trace (u : (EngineNode ep r.1 × List (Model.protoOf (epbsFamily ep) r.1).Object) ×
      List (LogEntry (params nd.st))) := FrameTrace nd.st u.1.1.st u.2
  change trace (tickLog r.2 nd y t)
  unfold tickLog
  dsimp only
  split
  · let P := Model.protoOf (epbsFamily ep) r.1
    let start : EngineNode ep r.1 := ⟨P.clock nd.st t (Model.mempool r.2.inbox y t), nd.seen⟩
    let out := (runDutiesLog r.2 y start (P.duties t)).1.1
    exact (FrameTrace.duties (r := r) y start (P.duties t)).append
      (FrameTrace.releaseAll (r := r) y none out (Model.gossipCandidates P out.st t))
  · exact .empty (fun _ h => h)

private theorem FrameTrace.deliver (y : V) (nd : EngineNode ep r.1)
    (o : (Model.protoOf (epbsFamily ep) r.1).Object) (t : Time) :
    FrameTrace nd.st (deliverLog r.2 nd y o t).1.1.st (deliverLog r.2 nd y o t).2 := by
  let P := Model.protoOf (epbsFamily ep) r.1
  let start : EngineNode ep r.1 := ⟨P.process nd.st o (Model.digests r.2.hash o), nd.seen ++ [o]⟩
  let out := (runDutiesLog r.2 y start (P.deliverDuties t)).1.1
  exact (FrameTrace.duties (r := r) y start (P.deliverDuties t)).append
    (FrameTrace.releaseAll (r := r) y none out (Model.gossipCandidates P out.st t))

private theorem frameTrace_atCut (y : V) (j : Nat) :
    FrameTrace (Reads.atCut r y j) (Reads.atCut r y (j + 1)) (eventLog r y j) := by
  unfold Reads.atCut eventLog
  cases hev : r.2.events[j]? with
  | none =>
    have hlen := List.getElem?_eq_none_iff.mp hev
    have hst : r.2.stateBefore (j + 1) = r.2.stateBefore j := by
      unfold Model.Run.stateBefore
      rw [List.take_of_length_le hlen, List.take_of_length_le (hlen.trans (Nat.le_succ j))]
    rw [hst]
    exact .empty (fun _ h => h)
  | some ev =>
    rw [r.2.stateBefore_succ hev]
    cases ev with
    | tick v t =>
      by_cases hw : y = v
      · subst v
        simp only [Model.Run.step, ↓reduceIte]
        rw [Function.update_self, ← tickLog_state]
        exact FrameTrace.tick (r := r) y _ t
      · simp only [Model.Run.step, hw, ↓reduceIte]
        rw [Function.update_of_ne hw]
        exact .empty (fun _ h => h)
    | deliver v o t =>
      by_cases hw : y = v
      · subst v
        simp only [Model.Run.step, ↓reduceIte]
        rw [Function.update_self, ← deliverLog_state]
        exact FrameTrace.deliver (r := r) y _ o t
      · simp only [Model.Run.step, hw, ↓reduceIte]
        rw [Function.update_of_ne hw]
        exact .empty (fun _ h => h)
    | restart v t =>
      by_cases hw : y = v
      · subst v
        simp only [Model.Run.step, ↓reduceIte]
        rw [Function.update_self, ← restartLog_state]
        exact .singleton (fun _ h => h) rfl rfl
      · simp only [Model.Run.step, hw, ↓reduceIte]
        rw [Function.update_of_ne hw]
        exact .empty (fun _ h => h)

end FrameTrace

/-- Walk backwards to the first actual writing call, composing refined paths in the run tree. -/
private theorem LockTrace.writer {sp : Goldilocks.AC.ACParams}
    {a b} {es : List (LogEntry sp)} (h : LockTrace sp a es b)
    {wrote : LogEntry sp → Node → Prop}
    (step : ∀ e ∈ es, ∀ l ∈ e.acPost.locks,
      (∃ k ∈ e.acPre.locks, RunExtends r l.target k.target) ∨
        ∃ x, wrote e x ∧ RunExtends r l.target x)
    (refl : ∀ x, RunExtends r x x) {l : Lock} (hl : l ∈ b.1) :
    (∃ k ∈ a.1, RunExtends r l.target k.target) ∨
      ∃ e ∈ es, ∃ x, wrote e x ∧ RunExtends r l.target x := by
  induction h with
  | nil => exact Or.inl ⟨l, hl, refl _⟩
  | @cons a e es ls hae _ _ ih =>
    rcases ih (fun f hf => step f (List.mem_cons_of_mem _ hf)) hl with hw | hw
    · obtain ⟨k, hk, hpath⟩ := hw
      rcases step e (List.mem_cons_self ..) k hk with ⟨old, ho, hp⟩ | ⟨x, hx, hp⟩
      · exact Or.inl ⟨old, (congrArg Prod.fst hae).symm ▸ ho, hpath.trans hp⟩
      · exact Or.inr ⟨e, List.mem_cons_self .., x, hx, hpath.trans hp⟩
    · obtain ⟨f, hf, x, hx, hp⟩ := hw
      exact Or.inr ⟨f, List.mem_cons_of_mem _ hf, x, hx, hp⟩

/-- A logged call's frame can be lifted from raw blocks in any honest store. The
finalized block used to witness reflexivity need not be the frame's own tip. -/
private theorem runExtends_of_erased_frame {Φ : Frame (Fintype.card V)}
    (hsub : Φ.tree ⊆ HonestBlocks r) (hne : (HonestBlocks r).Nonempty) {a b : Node}
    (h : Extends (eraseFrame Φ) a b) : RunExtends r a b := by
  obtain ⟨F, hF⟩ := hne
  refine ⟨F, hF, Relation.ReflTransGen.mono ?_ a b h⟩
  rintro u v ⟨_, ⟨B, hB, rfl⟩, hBu, he | ⟨hp, _, ⟨C, hC, rfl⟩, hCv, hb⟩⟩
  · exact ⟨B, hsub hB, hBu, Or.inl he⟩
  · exact ⟨B, hsub hB, hBu, Or.inr ⟨hp, C, hsub hC, hCv, hb.1, hb.2.1, hb.2.2⟩⟩

private theorem lock_origin_in_event (hv : (epbsSystem ep V).Valid r) {y : V} {j : Nat}
    (hh : HonestCut r y (j + 1))
    {l : Lock} (hl : l ∈ (Reads.atCut r y (j + 1)).node.ac.locks) :
    (∃ k ∈ (Reads.atCut r y j).node.ac.locks, RunExtends r l.target k.target) ∨
      ∃ p x, ConfirmedEvent r y j p x ∧ RunExtends r l.target x := by
  let fg := (Reads.atCut r y (j + 1)).node.fg
  obtain ⟨hr, hb, -⟩ := AC.nodeChain_iff.mp (Family.nodeChain_atCut r y (j + 1))
  have hsub : fg.tree ⊆ HonestBlocks r := fun _ h => honestBlocks_of_cut hv hh h
  have hF : fg.F ∈ HonestBlocks r := hsub (Goldilocks.Store.cache_invariants _ _ _ _ hr).1
  have refl (x : Node) : RunExtends r x x := ⟨fg.F, hF, .refl⟩
  have htrace := lockTrace_atCut (r := r) y j
  let wrote (e : LogEntry (Family.params (Reads.atCut r y j))) (x : Node) :=
    ∃ p, (eventLog r y j)[p]? = some e ∧ ConfirmedEvent r y j p x
  have hstep (e) (he : e ∈ eventLog r y j) (l : Lock) (hl : l ∈ e.acPost.locks) :
      (∃ k ∈ e.acPre.locks, RunExtends r l.target k.target) ∨
        ∃ x, wrote e x ∧ RunExtends r l.target x := by
    cases hc : e.cut with
    | fg f =>
      have h : e.acPost.locks = e.acPre.locks := congrArg Prod.fst (htrace.fg_lists he hc)
      exact Or.inl ⟨l, h ▸ hl, refl _⟩
    | ac ℓ =>
      obtain ⟨hs, hroot⟩ := (frameTrace_atCut (r := r) y j).2 e he ℓ hc
      obtain ⟨p, hp⟩ := List.mem_iff_getElem?.mp he
      have hanch (x : Node) (hx : ∃ B ∈ (eraseFrame ℓ.frame).tree, B.root = x.root) :
          Extends (eraseFrame ℓ.frame) ⟨(eraseFrame ℓ.frame).F.root, .pending⟩ x :=
        anchored_of_bound (by rintro _ ⟨C, hC, rfl⟩; exact anc_erase (hroot C hC))
          (boundTree_erase (boundTree_iff.mpr fun C hC P hP =>
            boundTree_iff.mp hb C (hs hC) P (hs hP))) hx
      have lift {a b : Node} (h : Extends (eraseFrame ℓ.frame) a b) : RunExtends r a b :=
        runExtends_of_erased_frame (hs.trans hsub) ⟨_, hF⟩ h
      rcases lock_writer_at_call hv hp hc hl hanch with ⟨k, hk, h⟩ | ⟨x, hx, h⟩
      · exact Or.inl ⟨k, hk, lift h⟩
      · exact Or.inr ⟨x, ⟨p, hp, hx⟩, lift h⟩
  rcases htrace.writer hstep refl hl with h | ⟨_, _, x, ⟨p, _, hx⟩, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨p, x, hx, h⟩

/-- Every stored lock at an honest cut lies below an earlier confirmation, or is genesis.
The target retains its refined status. -/
theorem locksAnchored : ∀ (r : (epbsSystem ep V).Run), SleepyRun r →
    ACServiceBefore r r.2.horizon → AnchoredFrames r → ∀ y i, HonestCut r y i →
    ∀ l ∈ (Reads.atCut r y i).node.ac.locks, Anchored r i l.target := by
  intro r sleepy _ _ y i hi l hl
  exact Or.inr (lock_origin_of_event_writers sleepy.1.1
    (fun _ hh _ h => lock_origin_in_event sleepy.1.1 hh h) i hi l hl)

private def frozenTree (sp : Goldilocks.AC.ACParams) (A : State sp.n) (Φ : Frame sp.n)
    (s : Nat) : Set (Beacon sp.n) :=
  {B ∈ Φ.tree | A.targetStamp ⟨B.root, .pending⟩ <
    Goldilocks.AC.ETime.of (Goldilocks.AC.freeze sp s) ∨ ∃ C ∈ Φ.tree, C.slot = s ∧ Φ.Anc B C}

/-- Full-tree viability does not identify a viable descendant retained by the freeze filter. -/
private def FrozenViableWitnessObligation {sp : Goldilocks.AC.ACParams} (A : State sp.n)
    (Φ : Frame sp.n) (s : Nat) (B : Beacon sp.n) : Prop :=
  B ∈ Φ.viableTree Φ.tree →
    B ∈ frozenTree sp A Φ s ∧ ∃ W ∈ frozenTree sp A Φ s, W ∈ Φ.viableHeads ∧ Φ.Anc B W

private theorem FrozenViableWitnessObligation.viable {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {s : Nat} {B : Beacon sp.n} (h : FrozenViableWitnessObligation A Φ s B)
    (hB : B ∈ Φ.viableTree Φ.tree) : B ∈ Φ.viableTree (frozenTree sp A Φ s) :=
  ⟨(h hB).1, hB.2.1, (h hB).2⟩

/-- A held current-slot descendant of an actual viable witness bypasses the stamp test
for both the witness and every required ancestor below it. -/
private theorem FrozenViableWitnessObligation.of_current_descendant
    {sp : Goldilocks.AC.ACParams} {A : State sp.n} {Φ : Frame sp.n} {s : Nat}
    {B W C : Beacon sp.n} (hW : W ∈ Φ.tree) (hV : W ∈ Φ.viableHeads) (hBW : Φ.Anc B W)
    (hC : C ∈ Φ.tree) (hCs : C.slot = s) (hWC : Φ.Anc W C) :
    FrozenViableWitnessObligation A Φ s B := by
  intro hB
  exact ⟨⟨hB.1, Or.inr ⟨C, hC, hCs, hBW.trans hWC⟩⟩,
    W, ⟨hW, Or.inr ⟨C, hC, hCs, hWC⟩⟩, hV, hBW⟩

/-- Receipt premise for a fresh FULL edge without a current binding waiver.
All three stamps are checked in the walk input, not at a later end cut. -/
private def FreshFullReceiptObligation {sp : Goldilocks.AC.ACParams} (A : State sp.n)
    (B : Beacon sp.n) : Prop :=
  let d := Goldilocks.AC.freeze sp (B.slot + 1)
  (∃ u < d, (B, u) ∈ A.blocks) ∧
    (∃ P e, (P, e) ∈ A.envelopes ∧ P.Binds B id ∧ e < d) ∧
    (∃ o < d, (payloadId B, o) ∈ A.observations)

private theorem FreshFullReceiptObligation.ready {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {B : Beacon sp.n} (hB : B ∈ Φ.tree)
    (hRoot : Set.InjOn Goldilocks.Block.root Φ.tree) (h : FreshFullReceiptObligation A B) :
    AC.freshFullReady sp A Φ (B.slot + 1) ⟨B.root, .full⟩ := by
  intro C hC _ he
  have hcb : C = B := hRoot hC hB (congrArg Node.root he.symm)
  subst C
  obtain ⟨⟨u, hu, hb⟩, ⟨P, e, hp, hbind, hearly⟩, o, ho, hob⟩ := h
  exact Or.inr ⟨⟨(B, u), hb, rfl, hu⟩, (P, e), hp, hbind, hearly, (payloadId B, o), hob, rfl, ho⟩

/-- At the support switch, the ready reader must resolve honest ballots that qualified
for the current batch, not merely hold their signatures. The witness is at its actual
stored-clock cut, not a cut picked by the global clock alone. -/
def CurrentHeadResolution (r : (epbsSystem ep V).Run) : Prop :=
  ∀ y j, ReadyCut r y j →
    let L := Reads.atCut r y j
    let sp := Family.params L
    let s := sp.slot L.time
    sp.ts s + 2 * sp.Δ ≤ L.time →
    ∀ x i p v, HonestHeadAt r x i p v → v.slot = s →
      v ∈ (L.node.ac.headView (Goldilocks.Node.frame L.node) s ⊤).held →
      L.node.ac.headStamp (Goldilocks.Node.frame L.node) v < ⊤

section TopEvent

open Goldilocks (Store NodeBlock)

variable {P : Goldilocks.Params} {ACP : Type} {acp₀ : ACP} {st : Store P ACP}

private theorem hmax_le_of_floor (hr : st.Reachable acp₀) {T E : NodeBlock P ACP}
    (hE : (st.σ E.root).h + 1 = st.hmax) (hET : st.Anc E T) :
    st.hmax ≤ (st.σ T.root).h + 1 :=
  hE ▸ Nat.succ_le_succ (Goldilocks.Healing.h_le_of_store_anc hr hET)

private theorem viable_above_top (hr : st.Reachable acp₀) {T Z : NodeBlock P ACP}
    (hcap : st.hmax ≤ (st.σ T.root).h + 1) (hJ : st.Anc st.J T) (hTZ : st.Anc T Z) :
    st.IsViable Z := by
  have hz := Goldilocks.Healing.h_le_of_store_anc hr hTZ
  by_cases h : st.hmax ≤ (st.σ Z.root).h
  · exact Or.inl h
  · exact Or.inr ⟨by omega, Or.inr (hJ.trans hTZ)⟩

private theorem viable_descendant (hr : st.Reachable acp₀) {Y Z : NodeBlock P ACP}
    (hY : st.IsViable Y) (hYZ : st.Anc Y Z) : st.IsViable Z := by
  have hz := Goldilocks.Healing.h_le_of_store_anc hr hYZ
  by_cases h : st.hmax ≤ (st.σ Z.root).h
  · exact Or.inl h
  · obtain ⟨hheight, hgap | hJ⟩ := hY.resolve_left (fun hy => h (hy.trans hz))
    · exact Or.inr ⟨by omega, Or.inl hgap⟩
    · exact Or.inr ⟨by omega, Or.inr (hJ.trans hYZ)⟩

/-- Above the top event an accepted block in the call frame cannot be a nonviable
walk parent. The floor and justification ancestry still come from the run's rows. -/
private theorem viableHead_above_top (hr : st.Reachable acp₀) {T E Z : NodeBlock P ACP}
    (hE : (st.σ E.root).h + 1 = st.hmax) (hET : st.Anc E T) (hJ : st.Anc st.J T)
    (hTZ : st.Anc T Z) (hZ : Z ∈ st.toFrame.tree) : Z ∈ st.toFrame.viableHeads :=
  ⟨hZ.1, hZ.2, viable_above_top hr (hmax_le_of_floor hr hE hET) hJ hTZ⟩

end TopEvent

/-- A top confirmation at the cast includes all strictly earlier calls, including
optimistic results of the same slot. Maximality is under refined ancestry, not time. -/
private def CallTopEvent (r : (epbsSystem ep V).Run) (i p : Nat) (T : Node) : Prop :=
  (∃ x k q, Earlier k q i p ∧ r.2.point.HonestAt x (evtTime r k) ∧ ConfirmedEvent r x k q T) ∧
  ∀ x k q U, Earlier k q i p → r.2.point.HonestAt x (evtTime r k) →
    ConfirmedEvent r x k q U → RunExtends r U T

/-- Retain the sample supplied by the common max-deadline lemma to the destination cut. -/
private theorem sample_at_cut_of_service {avail : PayloadId → Time → Prop} (hR : ServiceR r avail)
    (hv : (epbsSystem ep V).Valid r) {y : V} {j : Nat} (hj : j ≤ r.2.events.length)
    {B : Beacon (Fintype.card V)} {P : Envelope (Fintype.card V)} {e₀ t w : Time}
    (hbind : P.Binds B id) (ha : avail (payloadId B) t) (hw : 0 ≤ w)
    (he : (P, e₀) ∈ (Reads.atCut r y r.2.events.length).node.ac.envelopes)
    (hmin : ∀ τ, (P, τ) ∈ (Reads.atCut r y r.2.events.length).node.ac.envelopes → e₀ ≤ τ)
    (hd : max (max t w) e₀ + r.1.ΔAC ≤ r.2.cutTime j)
    (hh : ∀ d, w ≤ d → d ≤ r.2.cutTime j → r.2.point.HonestAt y d)
    (haw : ∀ d, w ≤ d → d ≤ r.2.cutTime j → r.2.point.AwakeOnClosed y w d) :
    ∃ receipt < max (max t w) e₀ + r.1.ΔAC,
      (payloadId B, receipt) ∈ Reads.samples (Reads.atCut r y j).node.ac := by
  let a := max (max t w) e₀
  have hwa : w ≤ a := (le_max_right t w).trans (le_max_left ..)
  have hwd : w ≤ a + r.1.ΔAC := hwa.trans (le_add_of_nonneg_right r.1.ΔAC_pos.le)
  have laws := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  have hH := hd.trans (laws.cutTime_le_horizon j hj)
  obtain ⟨i, hi, _, hit, _, receipt, hri, hr⟩ :=
    sample_before_max hR hbind ha hw he hmin hH (hh _ hwd hd) (haw _ hwd hd)
  have hij : i ≤ j := by
    by_contra! hji
    exact (not_lt_of_ge (laws.cutTime_mono j i hji.le hi)) (hit.trans_le hd)
  exact ⟨receipt, hri.trans_lt hit, samples_mono r.2 y hij hr⟩

/-- Fresh-PTC and older-viable-parent receipt budgets, measured from the preceding
slot start. In either case the reader has the sample before the next slot starts.
The source and exact envelope admission bounds are inputs, not consequences of ServiceR. -/
private theorem sample_before_switch_of_service {avail : PayloadId → Time → Prop}
    (hR : ServiceR r avail) (hv : (epbsSystem ep V).Valid r) {y : V} {j : Nat}
    (hj : j ≤ r.2.events.length) {B : Beacon (Fintype.card V)}
    {P : Envelope (Fintype.card V)} {e₀ t w τ : Time}
    (hbind : P.Binds B id) (ha : avail (payloadId B) t) (hw : 0 ≤ w)
    (he : (P, e₀) ∈ (Reads.atCut r y r.2.events.length).node.ac.envelopes)
    (hmin : ∀ u, (P, u) ∈ (Reads.atCut r y r.2.events.length).node.ac.envelopes → e₀ ≤ u)
    (hbudget : max (max t w) e₀ ≤ τ + 3 * r.1.ΔAC)
    (hd : τ + 4 * r.1.ΔAC ≤ r.2.cutTime j)
    (hh : ∀ d, w ≤ d → d ≤ r.2.cutTime j → r.2.point.HonestAt y d)
    (haw : ∀ d, w ≤ d → d ≤ r.2.cutTime j → r.2.point.AwakeOnClosed y w d) :
    ∃ receipt < τ + 4 * r.1.ΔAC,
      (payloadId B, receipt) ∈ Reads.samples (Reads.atCut r y j).node.ac ∧
      (max (max t w) e₀ ≤ τ + 2 * r.1.ΔAC - 1 → receipt ≤ τ + 3 * r.1.ΔAC - 2) := by
  have hb := add_le_add_right hbudget r.1.ΔAC
  have hb' : max (max t w) e₀ + r.1.ΔAC ≤ τ + 4 * r.1.ΔAC := by
    change (_ : Int) ≤ _ at hb ⊢
    omega
  obtain ⟨receipt, ht, hm⟩ := sample_at_cut_of_service hR hv hj hbind ha hw he hmin
    (hb'.trans hd) hh haw
  refine ⟨receipt, ht.trans_le hb', hm, fun h => ?_⟩
  have hh' := add_le_add_right h r.1.ΔAC
  change (_ : Int) ≤ _ at hh' ⊢
  change (_ : Int) < _ at ht
  omega

/-- A read covers a prefix if FG has already finalized past it, or if both local
inputs to the confirmed read cover it above the frame root. -/
def ReadCoversAt (r : (epbsSystem ep V).Run) (y : V) (i : Nat) (x : Node) : Prop :=
  let L := Reads.atCut r y i
  let Φ := Goldilocks.Node.frame L.node
  RunExtends r x ⟨Φ.F.root, .pending⟩ ∨
    (Extends Φ ⟨Φ.F.root, .pending⟩ x ∧ Extends Φ x L.node.ac.latestConfirmed ∧
      Extends Φ x (headReadAtCut r y i))

/-- This is the local half of directional extension: a covered prefix lies below the
actual refined read. Establishing cover at the later ready cut is a separate obligation. -/
theorem read_extends_of_cover (hv : (epbsSystem ep V).Valid r) {y : V} {i : Nat} {x : Node}
    (hy : HonestCut r y i) (hx : ReadCoversAt r y i x) :
    RunExtends r x (confirmedReadAtCut r y i) := by
  let L := Reads.atCut r y i
  let Φ := Goldilocks.Node.frame L.node
  let f : Node := ⟨Φ.F.root, .pending⟩
  let good := fun z => Extends Φ f z ∧ Extends Φ z L.node.ac.latestConfirmed ∧
    Extends Φ z (headReadAtCut r y i)
  have hr := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y i)).1
  have ht := Goldilocks.Store.accepted_tree _ _ _ _ hr
  have hTree : Φ.tree.Finite := ht.1.subset fun _ hb => hb.1
  have hRoot : Set.InjOn Goldilocks.Block.root Φ.tree :=
    fun _ hB _ hC hEq => ht.2.1.1 hB.1 hC.1 hEq
  have hF : Φ.F ∈ Φ.tree := ⟨(Goldilocks.Store.cache_invariants _ _ _ _ hr).1, .refl⟩
  have hsub : Φ.tree ⊆ HonestBlocks r :=
    fun _ hB => honestBlocks_of_cut hv hy hB.1
  change RunExtends r x ((Confirmation.deepest Φ good).getD f)
  rcases hx with hx | hx
  · apply hx.trans
    apply runExtends_of_frame hsub hF
    cases h : Confirmation.deepest Φ good with
    | none => exact .refl
    | some m => exact (Confirmation.deepest_spec h).1.1
  · have hx : good x := hx
    obtain ⟨m, hm⟩ := Confirmation.deepest_exists hTree hx
      (fun _ hz => root_of_extends ⟨Φ.F, hF, rfl⟩ hz.1)
    rw [hm]
    apply runExtends_of_frame hsub hF
    exact Confirmation.extends_deepest hTree hRoot hm hx
      (extends_total hRoot hx.2.1 (Confirmation.deepest_spec hm).1.2.1)

/-- A record write preserves the old record when its candidate is below it; otherwise
the incoming candidate must already cover the old record in the honest run. -/
private theorem record_write_preserves_cover {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {x candidate : Node}
    (hx : RunExtends r x A.latestConfirmed)
    (hforward : ¬ Extends Φ candidate A.latestConfirmed →
      RunExtends r A.latestConfirmed candidate) :
    RunExtends r x (AC.record sp A Φ candidate).latestConfirmed := by
  classical
  unfold AC.record
  split
  · exact hx
  · rename_i h
    exact hx.trans (hforward h)

/-- The record/read disjunction follows from local head cover above the finalized
root, or run-level cover by the finalized root after pruning. -/
private theorem record_read_of_head_cover (hv : (epbsSystem ep V).Valid r)
    {y : V} {i : Nat} (hi : HonestCut r y i)
    (hcover : ReadCoversAt r y i (Reads.atCut r y i).node.ac.latestConfirmed) :
    RunExtends r (Reads.atCut r y i).node.ac.latestConfirmed (confirmedReadAtCut r y i) ∨
      RunExtends r (Reads.atCut r y i).node.ac.latestConfirmed
        ⟨(Reads.atCut r y i).node.fg.F.root, .pending⟩ := by
  rcases hcover with hF | hloc
  · exact Or.inr hF
  · exact Or.inl (read_extends_of_cover hv hi (Or.inr hloc))

private def RecordOrF (r : (epbsSystem ep V).Run) (y : V) (x : Node) (i : Nat) : Prop :=
  RunExtends r x (Reads.atCut r y i).node.ac.latestConfirmed ∨
    RunExtends r x ⟨(Reads.atCut r y i).node.fg.F.root, .pending⟩

/-- Suffices to prove cover across one engine event; honesty at the destination
ensures each preceding cut in the interval is honest. -/
private theorem recordOrF_mono_of_step (hv : (epbsSystem ep V).Valid r)
    (step : ∀ y i x, HonestCut r y (i + 1) → RecordOrF r y x i → RecordOrF r y x (i + 1))
    {y : V} {i j : Nat} {x : Node} (hij : i ≤ j) (hj : HonestCut r y j)
    (hx : RecordOrF r y x i) : RecordOrF r y x j := by
  induction j with
  | zero => exact (Nat.eq_zero_of_le_zero hij) ▸ hx
  | succ j ih =>
    by_cases h : i ≤ j
    · have hlen : j ≤ r.2.events.length := (Nat.le_succ j).trans hj.1
      have laws := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
      have htime := laws.cutTime_mono j (j + 1) (Nat.le_succ j) hj.1
      have hh : HonestCut r y j := ⟨hlen, fun hf => hj.2 (r.2.faultyAt_mono htime hf)⟩
      exact step y j x hj (ih h hh)
    · have heq : i = j + 1 := by omega
      exact heq ▸ hx

private theorem sleepyPrefixAtHorizon (sleepy : SleepyRun r) (_ : ACServiceBefore r r.2.horizon)
    (frames : AnchoredFrames r) : PrefixKernel r r.2.horizon := by
  refine prefixKernel_of_steps sleepy.1 ?same ?supporter ?carry ?readOrigin
  case readOrigin =>
    intro y T _ ready
    rcases confirmedRead_origin sleepy.1.1 frames ready with hg | h
    · exact Or.inl hg
    · exact Or.inr (Or.inl h)
  all_goals sorry

/-- Every later-slot honest HEAD extends the exact refined node selected by the earlier slot. -/
theorem headExtends : ∀ (r : (epbsSystem ep V).Run), SleepyRun r →
    ACServiceBefore r r.2.horizon → AnchoredFrames r →
    ∀ y i p s x, r.2.point.HonestAt y (evtTime r i) → SlottedConfirmation r y i p s x →
    ∀ w (j q : Nat) (e : LogEntry (Family.params (Reads.atCut r w j)))
      (ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r w j))))
      (a : HeadVote (Fintype.card V)), r.2.point.HonestAt w (evtTime r j) →
      (eventLog r w j)[q]? = some e → e.cut = .ac ℓ → (∃ em ∈ ℓ.emits, em.msg = .head a) →
      s < a.slot → RunExtends r x a.target := by
  intro r sleepy service anchored y i p s x hy hconf w j q e ℓ a hw he hcut hem hslot
  have hi := hconf.event_lt_length
  have hj : j < r.2.events.length := by
    by_contra! h
    simp [eventLog, List.getElem?_eq_none h] at he
  have laws := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r sleepy.1.1
  exact (sleepyPrefixAtHorizon sleepy service anchored).voteLine s x
    ⟨y, i, p, hi, laws.cutTime_le_horizon (i + 1) hi, hy, hconf⟩ w j q a
    (honestHeadAt_iff.mpr ⟨hj, hw, e, he, ℓ, hcut, hem⟩)
    (laws.cutTime_le_horizon (j + 1) hj) hslot

/-- The two consequences of the Sleepy invariant used by the row reductions. -/
structure SleepyInvariant (r : (epbsSystem ep V).Run) : Prop where
  eventSafety : ∀ i x y, i ≤ r.2.events.length →
    EventWithin r i x → EventWithin r i y → CompatibleNodes r x y
  extension : ∀ y i j, i ≤ j → ReadyCut r y i → ReadyCut r y j →
    RunExtends r (confirmedReadAtCut r y i) (confirmedReadAtCut r y j)

end Consensus.EpbsGoldilocks

end
