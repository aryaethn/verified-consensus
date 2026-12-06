module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.RecordedDomainTransport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Seed
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.HeadEntries
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # Fresh FULL readiness from a native prior walk

A native prior walk of the reader `y` is an indexed AC entry `e` of an event `i < j`, replayed as
`tryHead sp A Φ (evtTime i) self = (e.acPost, ℓ.emits)` on the call frame
`Φ = eraseFrame (fgBeforeCall r y i p).toFrame`. It need not emit a HEAD. Its replay state `A`
is carried to the cut `i + 1` after its event:

* the HEAD attempt keeps both payload pools, so `A`'s envelopes and observations are
  `e.acPost`'s, and every later entry of the event and the event's end keep them
  (`priorWalk_pools_atCut`);
* every block of the call frame is an erasure of a block of the call's store, which is held at
  every later cut (`fgBeforeCall_sub_atCut`); erasure keeps root, slot and bid
  (`priorWalk_frame_atCut`).

With the prior walk by the preceding slot's deadline the cut `i + 1` is before the cast's freeze,
so a whole-frame FULL domain of the prior walk gives the cast's fresh FULL readiness
(`freshFullReady_of_priorWalk`, via `freshFullReady_of_prior_domain`). -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

private theorem optimistic_observations {sp : Goldilocks.AC.ACParams} (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) : (AC.optimistic sp A Φ t).observations = A.observations := by
  classical
  unfold AC.optimistic AC.record
  dsimp only
  split <;> split_ifs <;> rfl

/-- The HEAD attempt keeps both payload pools. -/
private theorem tryHead_pools {sp : Goldilocks.AC.ACParams} (A : State sp.n) (Φ : Frame sp.n)
    (t : Time) (self : Fin sp.n) :
    (AC.tryHead sp A Φ t self).1.envelopes = A.envelopes ∧
      (AC.tryHead sp A Φ t self).1.observations = A.observations := by
  refine ⟨tryHead_envelopes sp A Φ t self, ?_⟩
  unfold AC.tryHead
  dsimp only
  generalize hw : AC.walk sp A Φ t false = w
  obtain ⟨U, H, d⟩ := w
  have hU : U.observations = A.observations := by
    rw [← show (AC.walk sp A Φ t false).1.observations = A.observations from rfl, hw]
  split
  · rfl
  split
  · rfl
  split
  · exact hU
  exact (optimistic_observations ..).trans hU

/-- **A logged entry's post-state pools survive to the end of its event.** -/
theorem entry_pools_atCut (hv : (epbsSystem ep V).Valid r) {y : V} {i p : Nat}
    {e : LogEntry (Family.params (Reads.atCut r y i))} (he : (eventLog r y i)[p]? = some e) :
    e.acPost.envelopes ⊆ (Reads.atCut r y (i + 1)).node.ac.envelopes ∧
      e.acPost.observations ⊆ (Reads.atCut r y (i + 1)).node.ac.observations := by
  have h := (eventLog_payload_forward (r := r) y i
    (P := fun k es os => p < k → (∀ x ∈ e.acPost.envelopes, x ∈ es) ∧
      ∀ x ∈ e.acPost.observations, x ∈ os)
    (fun h => absurd h (Nat.not_lt_zero _)) fun k e' he' hp hk => by
      have hs := entry_payload_step hv y (List.mem_of_getElem? he')
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | rfl
      · exact ⟨fun x hx => hs.1 x ((hp hlt).1 x hx), fun x hx => hs.2 x ((hp hlt).2 x hx)⟩
      · rw [he] at he'
        cases he'
        exact ⟨fun _ h => h, fun _ h => h⟩).1
  have hp : p < (eventLog r y i).length := (List.getElem?_eq_some_iff.mp he).1
  exact ⟨fun x hx => (h hp).1 x hx, fun x hx => (h hp).2 x hx⟩

/-- **The prior walk's replay state has its pools at the next cut.** -/
theorem priorWalk_pools_atCut (hv : (epbsSystem ep V).Valid r) {y : V} {i p : Nat}
    {e : LogEntry (Family.params (Reads.atCut r y i))}
    {ℓ : ACLabel (epbsAC (Family.params (Reads.atCut r y i)))}
    (he : (eventLog r y i)[p]? = some e)
    {A : State (Family.params (Reads.atCut r y i)).n}
    {self : Fin (Family.params (Reads.atCut r y i)).n}
    (hW : AC.tryHead (Family.params (Reads.atCut r y i)) A
      (eraseFrame (fgBeforeCall r y i p).toFrame) (evtTime r i) self = (e.acPost, ℓ.emits)) :
    A.envelopes ⊆ (Reads.atCut r y (i + 1)).node.ac.envelopes ∧
      A.observations ⊆ (Reads.atCut r y (i + 1)).node.ac.observations := by
  obtain ⟨hE, hO⟩ := tryHead_pools A (eraseFrame (fgBeforeCall r y i p).toFrame) (evtTime r i) self
  rw [hW] at hE hO
  obtain ⟨hE', hO'⟩ := entry_pools_atCut hv he
  exact ⟨fun x hx => hE' (hE ▸ hx), fun x hx => hO' (hO ▸ hx)⟩

/-- **The prior call frame's blocks are held at the next cut**, with root, slot and bid. -/
theorem priorWalk_frame_atCut {y : V} {i p : Nat} :
    ∀ D ∈ (eraseFrame (fgBeforeCall r y i p).toFrame).tree,
      ∃ D₀ ∈ (Reads.atCut r y (i + 1)).node.fg.tree,
        D₀.root = D.root ∧ D₀.slot = D.slot ∧ D₀.acPayload.bid = D.acPayload.bid := by
  rintro D ⟨D₀, hD₀, rfl⟩
  exact ⟨D₀, (fgBeforeCall_sub_atCut (r := r) (Nat.lt_succ_self i)).1 hD₀.1, rfl, rfl, rfl⟩

/-- **Fresh FULL readiness at a cast from a native prior walk's whole-frame FULL domain.** The
prior walk (entry `p` of event `i < j`, replayed by `hW`) is by the preceding slot's deadline
`ts (a.slot − 1) + Δ`, which is before the cast's freeze `ts (a.slot − 1) + 3Δ`. -/
theorem freshFullReady_of_priorWalk (hv : (epbsSystem ep V).Valid r) {y : V} {j : Nat}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r y j)
    {a : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a)
    {A₀ : State (Fintype.card V)} (hA₀ : CastState r y j q a A₀)
    {i p : Nat} (hij : i < j) {e : LogEntry (Family.params (Reads.atCut r y i))}
    {ℓ : ACLabel (epbsAC (Family.params (Reads.atCut r y i)))}
    (he : (eventLog r y i)[p]? = some e)
    {A : State (Family.params (Reads.atCut r y i)).n}
    {self : Fin (Family.params (Reads.atCut r y i)).n}
    (hW : AC.tryHead (Family.params (Reads.atCut r y i)) A
      (eraseFrame (fgBeforeCall r y i p).toFrame) (evtTime r i) self = (e.acPost, ℓ.emits))
    (hdl : evtTime r i ≤ 4 * r.1.ΔAC * ((a.slot : Int) - 1) + r.1.ΔAC) {X : Nat}
    (hdom : AC.domain (Family.params (Reads.atCut r y i)) A
      (eraseFrame (fgBeforeCall r y i p).toFrame)
      (eraseFrame (fgBeforeCall r y i p).toFrame).tree ⟨X, .full⟩) :
    let sp := Family.params (Reads.atCut r y j)
    AC.freshFullReady sp A₀ q.frame (sp.slot q.time) ⟨X, .full⟩ := by
  intro sp
  have hΔ := r.1.ΔAC_pos
  obtain ⟨-, hjt, hlo, hhi⟩ := head_cast_sends hv hq ha
  have hslot : sp.slot q.time = a.slot := by
    apply ProtocolBlocks.slot_of_mem
    · change 4 * r.1.ΔAC * (a.slot : Int) ≤ q.time
      rw [← hjt]; exact hlo
    · change q.time < 4 * r.1.ΔAC * ((a.slot + 1 : Nat) : Int)
      rw [← hjt]; push_cast; linarith
  have hkf : r.2.cutTime (i + 1) < AC.freeze sp (sp.slot q.time) := by
    rw [hslot]
    change evtTime r i < 4 * r.1.ΔAC * ((a.slot : Int) - 1) + 3 * r.1.ΔAC
    linarith
  obtain ⟨hE, hO⟩ := priorWalk_pools_atCut hv he hW
  exact freshFullReady_of_prior_domain hv hq ha hA₀ (Nat.succ_le_of_lt hij) hkf hdom hE hO
    priorWalk_frame_atCut

end Consensus.EpbsGoldilocks

end
