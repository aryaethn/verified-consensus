module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.RecordedDomainTransport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.EffTargetLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SuccessorCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Seed
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.InheritedLockLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockService
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.HeadEntries
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.DeadlineFrame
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
    (∀ B ∈ q.frame.tree, B.root = X → ReadyPayload B A₀.holds A₀.sampled id) ∧
    A₀.targetStamp ⟨X, .full⟩ < Goldilocks.AC.ETime.of (AC.freeze sp (sp.slot q.time)) ∧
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

/-- Transport a prior native unlock's line to a deadline cast. Only a terminal FULL clip
at the anchor itself still needs its separate receipt calculation. -/
theorem priorWalk_inherited_start_or_full {g lo hi : Time} {M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g) (hnet : NetService r g hi)
    (hWindow : FrameWindow r lo hi M top J)
    {y : V} {i j p : Nat} {q : Tally (Fintype.card V)} {a : HeadVote (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y j) (hqa : q.emittedHead = some a)
    (hy : r.2.point.HonestAt y q.time) (hjl : lo ≤ evtTime r j) (hjh : evtTime r j ≤ hi)
    (hg : g ≤ slotStart r (a.slot - 1)) (hs : 0 < a.slot)
    (hij : i < j) (hp : p < (eventLog r y i).length) (hil : lo ≤ evtTime r i)
    (hclock : evtTime r i ≤ slotStart r (a.slot - 1) + r.1.ΔAC)
    {A : State (Fintype.card V)} (hA : CastState r y j q a A) (hΦ : FrameOK q.frame)
    {aq : Node} {dq : Node → Prop} (hd : q.walkDomain = some (aq, dq))
    (hf : aq ≠ ⟨q.frame.F.root, .pending⟩) (hroot : ∃ B ∈ q.frame.tree, B.root = aq.root)
    {U : State (Fintype.card V)} {k : Lock} {t : Time}
    {D : Declaration (Fintype.card V) Node} {batch : Nat}
    (hk : k ∈ (AC.unlock (Family.params (Reads.atCut r y i)) U
      (eraseFrame (fgBeforeCall r y i p).toFrame) t D batch).locks)
    (hpath : RunExtends r aq k.target) :
    (dq ⟨aq.root, .pending⟩ ∧ (aq.status = .pending ∨ dq aq)) ∨
      ∃ W ∈ q.frame.viableHeads, aq = ⟨W.root, .full⟩ ∧ dq ⟨W.root, .pending⟩ ∧
        AC.domain (Family.params (Reads.atCut r y i)) U
          (eraseFrame (fgBeforeCall r y i p).toFrame)
          (eraseFrame (fgBeforeCall r y i p).toFrame).tree aq := by
  have hv := hh.1.1
  obtain ⟨hSend, hjt, -, -⟩ := head_cast_sends hv hq hqa
  have hj := hSend.2.1
  have hyj : r.2.point.HonestAt y (evtTime r j) := hjt ▸ hy
  have hyi : r.2.point.HonestAt y (evtTime r i) := fun h =>
    hyj (r.2.point.faultyAt_mono (Family.evtTime_le_evtTime hv hij.le hj) h)
  have hin := (castState_iff.mp hA).2.2.2.2.2.2.1
  have castPath {z : Node} (h : RunExtends r aq z) (hz : ∃ B ∈ q.frame.tree, B.root = z.root) :=
    runExtends_in_cast hv hh.1.2 hq hqa (Nat.succ_le_of_lt hj) hyj h hroot hz
  rcases inherited_lock_below_viable hv (hij.trans hj) hyi hk hpath with
    hF | ⟨x, hx, -, W, hWt, -, hWV, h⟩
  · obtain ⟨e, he, ℓ, hc, -, hfr⟩ := Family.mem_talliesAt_frame hv hq hqa
    obtain ⟨p', he'⟩ := List.mem_iff_getElem?.mp he
    let st := fgBeforeCall r y j p'
    rw [acCall_frame_eq_replay he' hc] at hfr
    have hsub : st.tree ⊆ HonestBlocks r := fgBeforeCall_honestBlocks hv hj hyj
    obtain ⟨hTree, hAnc⟩ := fgBeforeCall_F_anc y p hij
    obtain ⟨hTree', hAnc'⟩ := fgBeforeCall_mono (r := r) y j (Nat.zero_le p')
    have hzero : fgBeforeCall r y j 0 = (Reads.atCut r y j).node.fg := by simp [fgBeforeCall]
    rw [hzero] at hTree' hAnc'
    have hFF := hTree' (hTree
      (Goldilocks.Store.cache_invariants _ _ _ _ (reachable_fgBeforeCall (r := r) y i p)).1)
    have hDesc : Goldilocks.Anc st.tree (fgBeforeCall r y i p).F st.F :=
      (hAnc.mono hTree').trans hAnc'
    have hle := runExtends_pending_of_anc (honestChildBinds hv hh.1.2) (hsub hFF)
      (hDesc.mono hsub) .pending
    have hFroot : q.frame.F.root = st.F.root := by rw [hfr]; rfl
    have ha := castPath (hFroot ▸ runExtends_trans (hF ▸ hpath) hle)
      ⟨q.frame.F, hΦ.rooted.1, rfl⟩
    obtain ⟨-, -, -, -, -, -, -, hAnch⟩ := castFrame_facts hv hq hqa
    exact (hf (extends_antisymm hΦ.finite hΦ.coherent.1 ha (hAnch aq hroot))).elim
  obtain ⟨hW, hline⟩ := dq_below_priorWalkWitness hh hnet hWindow hq hqa hy hjl hjh hg hs
    hij hp hil hclock hWt hWV hA hΦ hd
  have hWr : ∃ B ∈ q.frame.tree, B.root = W.root := ⟨eraseBlock W, hΦ.viableHeads_subset hW, rfl⟩
  rcases h with h | ⟨s', hne, hX, hax⟩
  · exact Or.inl (walkStart_of_selected_line hin hΦ hd hroot hline (Or.inl (castPath h hWr)))
  have ha := castPath (hX ▸ hax) hWr
  rcases extends_split_cases hne ha with he | h
  · cases s' with
    | pending => exact (hne rfl).elim
    | empty => exact Or.inl (walkStart_of_selected_line hin hΦ hd hroot (W := eraseBlock W)
        hline (Or.inr ⟨hW, he⟩))
    | full => exact Or.inr ⟨eraseBlock W, hW, he, hline _ .refl, (hX.trans he.symm) ▸ hx⟩
  · exact Or.inl (walkStart_of_selected_line hin hΦ hd hroot hline (Or.inl h))

/-- A terminal FULL clip of a viable head is selected by the pre-freeze receipts of
the prior native walk, not by a current-slot binding proposal. -/
theorem dq_full_of_priorWalk {y : V} {j : Nat} (hv : (epbsSystem ep V).Valid r)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r y j)
    {a : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a)
    {A : State (Fintype.card V)} (hA : CastState r y j q a A)
    {i p : Nat} (hij : i < j) {e : LogEntry (Family.params (Reads.atCut r y i))}
    {ℓ : ACLabel (epbsAC (Family.params (Reads.atCut r y i)))}
    (he : (eventLog r y i)[p]? = some e)
    {U : State (Fintype.card V)} {self : Fin (Fintype.card V)}
    (hW : AC.tryHead (Family.params (Reads.atCut r y i)) U
      (eraseFrame (fgBeforeCall r y i p).toFrame) (evtTime r i) self = (e.acPost, ℓ.emits))
    (hdl : evtTime r i ≤ 4 * r.1.ΔAC * ((a.slot : Int) - 1) + r.1.ΔAC)
    {W : Beacon (Fintype.card V)} (hWV : W ∈ q.frame.viableHeads) (hΦ : FrameOK q.frame)
    {dq : Node → Prop} (hd : q.walkDomain = some (⟨W.root, .full⟩, dq))
    (hP : dq ⟨W.root, .pending⟩)
    (hdom : AC.domain (Family.params (Reads.atCut r y i)) U
      (eraseFrame (fgBeforeCall r y i p).toFrame)
      (eraseFrame (fgBeforeCall r y i p).toFrame).tree ⟨W.root, .full⟩) :
    dq ⟨W.root, .full⟩ := by
  classical
  have hin := (castState_iff.mp hA).2.2.2.2.2.2.1
  obtain ⟨D, hD, hDr, -⟩ := ((walkDomain_voter_iff hin hd _).mp hP).1
  have hDt : D ∈ q.frame.tree := by
    have h := hD.1
    rw [voterDomainSet_eq (sp := Family.params (Reads.atCut r y j))
      (A := A) (Φ := q.frame) (t := q.time)] at h
    split at h
    · exact h
    · exact (voterSet_iff.mp h).1
  have hDW : D = W := hΦ.coherent.1 hDt (hΦ.viableHeads_subset hWV) hDr
  subst D
  obtain ⟨hready, hstamp, hfresh⟩ := freshFullReady_of_priorWalk hv hq ha hA hij he hW hdl hdom
  exact (walkDomain_voter_iff hin hd _).mpr ⟨⟨W, hD, rfl,
    Or.inr ⟨fun _ => hready W hDt rfl, Or.inl hWV⟩⟩,
    Or.inr (Or.inr (Or.inl hstamp)), hfresh⟩

/-- Resolve a retained pre-cut anchor by the previous slot's native HEAD walk, or return
the indexed confirmation which superseded that walk's lock. An older optimistic writer reads
the preceding batch; an older regular writer reads the batch two slots back. -/
theorem priorWalk_start_or_later_write {g hi : Time} {s M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g) (hnet : NetService r g hi)
    (hWindow : FrameWindow r (slotStart r s) hi M top J)
    (hslack : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s)
    {y : V} {j : Nat} {q : Tally (Fintype.card V)} {a : HeadVote (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y j) (hqa : q.emittedHead = some a)
    (hy : r.2.point.HonestAt y q.time) (hjl : slotStart r (s + 1) ≤ evtTime r j)
    (hjh : evtTime r j ≤ hi) (hg : g ≤ slotStart r (a.slot - 1)) (hs : 0 < a.slot)
    {aq : Node} {dq : Node → Prop} (hd : q.walkDomain = some (aq, dq))
    (hf : aq ≠ ⟨q.frame.F.root, .pending⟩) (hroot : ∃ B ∈ q.frame.tree, B.root = aq.root)
    {L : Lock} (hL : L ∈ (Reads.atCut r y j).node.ac.locks) (hLs : L.slot ≠ a.slot)
    (haL : Extends q.frame aq L.target) :
    (dq ⟨aq.root, .pending⟩ ∧ (aq.status = .pending ∨ dq aq)) ∨
      ∃ i p x, slotStart r s ≤ evtTime r i ∧ i < j ∧ WrittenBy r L (j + 1) y i p x ∧
        ((p.kind = .optimistic ∧ L.fast = true ∧ L.slot + 1 = a.slot) ∨
          (p.kind = .regular ∧ L.slot + 2 = a.slot)) := by
  have hv := hh.1.1
  have htime := (head_cast_sends hv hq hqa).2.1
  have hyj : r.2.point.HonestAt y (evtTime r j) := htime ▸ hy
  have hj := (head_cast_sends hv hq hqa).1.2.1
  have hΔ := r.1.ΔAC_pos
  have hlow : slotStart r s ≤ slotStart r (s + 1) :=
    mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (Nat.le_succ s)) (by positivity)
  obtain ⟨i, hij, p, e, ℓ, he, hc, hV, hslot, hil, hclock⟩ :=
    priorWalk_transition_of_window hv hh.2.2 hslack hq hqa hy hjl
  rcases priorWalk_retained_at_cast hv he hc hV hij hq hqa (by rw [hslot]; omega) hyj
      hL rfl rfl (LocalExtends.refl L.target) with h | ⟨U, self, hW, -, -, -, k, hk, -, -, hLk⟩
  · obtain ⟨i', p', x, hii', hi'j, hw, hopt⟩ := h
    have hmono := Family.evtTime_le_evtTime hv hii' (hi'j.trans hj)
    have hi0 : 0 ≤ evtTime r i := by
      unfold slotStart at hil
      exact le_trans (by positivity : 0 ≤ 4 * r.1.ΔAC * (s : Int)) hil
    have hprev : slotStart r (a.slot - 1) ≤ evtTime r i :=
      (ProtocolBlocks.ts_le_iff_le_slot (Family.params (Reads.atCut r y i)) hi0
        (↑(a.slot - 1 : Nat))).mpr (by rw [hslot])
    have hlo := hprev.trans hmono
    have hhi := (Family.evtTime_le_evtTime hv hi'j.le hj).trans (head_cast_sends hv hq hqa).2.2.2
    obtain ⟨-, hi'l, -, hp', hps, -, hconf, -⟩ := writtenBy_iff.mp hw
    have hpt : p'.time = evtTime r i' := (tally_frame_retained r.2 hv y i' hi'l p' hp').1
    refine Or.inr ⟨i', p', x, hil.trans hmono, hi'j, hw, ?_⟩
    have hΔ' : 0 ≤ 4 * r.1.ΔAC := by positivity
    have ha' : ((a.slot - 1 : Nat) : Int) = (a.slot : Int) - 1 := by omega
    unfold slotStart at hlo
    rw [ha', mul_sub, mul_one] at hlo
    rcases Compat.confirms_iff.mp hconf with ⟨hr, -⟩ | ⟨ho, -⟩
    · obtain ⟨-, -, -, -, C, hC, -⟩ := Family.regular_event hv y hp' hr
      have ht : p'.time = 4 * r.1.ΔAC * ((p'.slot + 1 : Nat) : Int) + 2 * r.1.ΔAC :=
        (AC.regTally_iff.mp hC).1
      rw [hpt, hps, Nat.cast_add, Nat.cast_one, mul_add, mul_one] at ht
      refine Or.inr ⟨hr, ?_⟩
      apply Nat.le_antisymm
      · by_contra! hgt
        have hle : (a.slot : Int) ≤ (L.slot : Int) + 1 := by omega
        have hm := mul_le_mul_of_nonneg_left hle hΔ'
        rw [mul_add, mul_one] at hm
        linarith only [hm, hhi, ht, hΔ]
      · by_contra! hlt
        have hle : (L.slot : Int) + 2 ≤ (a.slot : Int) - 1 := by omega
        have hm := mul_le_mul_of_nonneg_left hle hΔ'
        rw [mul_add, mul_sub, mul_one] at hm
        linarith only [hm, hlo, ht, hΔ]
    · have hO := AC.optTally_iff.mp (Family.optimistic_event hv y hp' ho)
      have ht : p'.time < 4 * r.1.ΔAC * p'.slot + 2 * r.1.ΔAC := hO.2.1
      have h0 : 0 ≤ p'.time := hpt.symm ▸ hi0.trans hmono
      have ht₀ : 4 * r.1.ΔAC * p'.slot ≤ p'.time :=
        (ProtocolBlocks.ts_le_iff_le_slot (Family.params (Reads.atCut r y i')) h0
          (p'.slot : Int)).mpr (by rw [hO.1])
      rw [hps, hpt] at ht ht₀
      refine Or.inl ⟨ho, hopt ho, ?_⟩
      apply Nat.le_antisymm
      · by_contra! hgt
        have hle : (a.slot : Int) + 1 ≤ L.slot := by omega
        have hm := mul_le_mul_of_nonneg_left hle hΔ'
        rw [mul_add, mul_one] at hm
        linarith only [hm, hhi, ht₀, hΔ]
      · by_contra! hlt
        have hle : (L.slot : Int) + 2 ≤ a.slot := by omega
        have hm := mul_le_mul_of_nonneg_left hle hΔ'
        rw [mul_add] at hm
        linarith only [hm, hlo, ht, hΔ]
  have hpath := runExtends_trans (runExtends_of_tally hv hj hyj hq haL) hLk
  have hp := (List.getElem?_eq_some_iff.mp he).1
  have hΦ := deadline_cast_frame_ok hv hq hqa
  obtain ⟨A, hA⟩ := castState_of_tally hv hq hqa
  rcases priorWalk_inherited_start_or_full hh hnet hWindow hq hqa hy (hlow.trans hjl) hjh hg hs
      hij hp hil hclock hA hΦ hd hf hroot hk hpath with h | ⟨W, hWV, heq, hP, hdom⟩
  · exact Or.inl h
  subst aq
  have hcast : ((a.slot - 1 : Nat) : Int) = (a.slot : Int) - 1 := by omega
  change evtTime r i ≤ 4 * r.1.ΔAC * (a.slot - 1 : Nat) + r.1.ΔAC at hclock
  rw [hcast] at hclock
  exact Or.inl ⟨hP, Or.inr (dq_full_of_priorWalk hv hq hqa hA hij he hW hclock hWV hΦ hd hP hdom)⟩

/-- A regular writer after the prior walk reads the batch two slots back. Its ballot slot
can precede the frame window even though the writer is inside the window. -/
theorem deadline_walk_start_or_gate_of_later_regular {g hi : Time} {s M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g) (hnet : NetService r g hi)
    (hWindow : FrameWindow r (slotStart r s) hi M top J)
    (hslack : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s) (hhi : hi ≤ r.2.horizon)
    {y : V} {j : Nat} {q : Tally (Fintype.card V)} {a : HeadVote (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y j) (hqa : q.emittedHead = some a)
    (hy : r.2.point.HonestAt y q.time) (hjl : slotStart r (s + 1) ≤ evtTime r j)
    (hjh : evtTime r j ≤ hi) (hg : g ≤ slotStart r (a.slot - 1)) (hs : 0 < a.slot)
    {aq : Node} {dq : Node → Prop} (hd : q.walkDomain = some (aq, dq))
    (hf : aq ≠ ⟨q.frame.F.root, .pending⟩) (hroot : ∃ B ∈ q.frame.tree, B.root = aq.root)
    {L : Lock} (hL : L ∈ (Reads.atCut r y j).node.ac.locks) (haL : Extends q.frame aq L.target)
    {i : Nat} {p : Tally (Fintype.card V)} {x : Node}
    (hil : slotStart r s ≤ evtTime r i) (hij : i < j)
    (hw : WrittenBy r L (j + 1) y i p x) (hreg : p.kind = .regular) (hLs : L.slot + 2 = a.slot) :
    let sp := Family.params (Reads.atCut r y j)
    ∀ A, WalkInput sp q false A →
      (dq ⟨aq.root, .pending⟩ ∧ (aq.status = .pending ∨ dq aq)) ∨
        let H := AC.beacon sp q.frame (AC.walk sp A q.frame q.time false).2.1
        H ∈ q.frame.viableHeads ∨ ∃ C ∈ q.frame.viableHeads,
          C.parent = some H.root ∧ C.slot = sp.slot q.time := by
  sorry

end Consensus.EpbsGoldilocks

end
