module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.WalkHeadDeadline
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReady
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockSlots
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.HeadEntries
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.TallyIndex
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Invariant
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.EarlyCut
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # Receipts of the emitting HEAD state

The run-level receipt inputs of the older-split availability lemma (`hready`, `hEarly` of
`older_binding_in_voter_domain`), on the state that the emitting `tryHead` reads: every
FULL-binding parent of the cast frame is ready in it, and a frame block received before the
freeze has its frame ancestors, and their FULL-binding parents, received before the freeze. -/

public section

namespace Consensus.EpbsGoldilocks

namespace AC

variable {sp : Goldilocks.AC.ACParams}

open Classical in
private theorem optimistic_keeps (R : State sp.n) (Φ : Frame sp.n) (t : Time) :
    (∃ xs, (optimistic sp R Φ t).tallies = xs ++ R.tallies) ∧
      (optimistic sp R Φ t).envelopes = R.envelopes ∧
      (optimistic sp R Φ t).observations = R.observations ∧
      (optimistic sp R Φ t).blocks = R.blocks := by
  unfold optimistic record
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    split <;> split <;> (try split) <;> first | exact ⟨[], rfl⟩ | exact ⟨[_], rfl⟩ | rfl

private theorem receive_keeps (R : State sp.n) (t : Time) (m : Message sp.n) :
    (receive sp R t m).tallies = R.tallies ∧ R.envelopes ⊆ (receive sp R t m).envelopes ∧
      R.observations ⊆ (receive sp R t m).observations ∧
      (receive sp R t m).blocks = R.blocks := by
  cases m <;> dsimp only [receive] <;> (try split) <;>
    exact ⟨rfl, by simp, by simp, rfl⟩

open Classical in
/-- **The input of an emitting AC call's `tryHead`.** A step that emits a HEAD is `tryHead` on
a state that extends the erased pre-state: its tallies prepend the pre-state's, it keeps the
payload pools and the erased block log, and any further block entry is stamped with the call
time. A tick emits only from the erased pre-state itself. -/
theorem step_head_input {pre : State sp.n} {Ψ : Frame sp.n} {t : Time} {self : Fin sp.n}
    {c : (epbsAC sp).Call} {em : Em sp} {v : HeadVote sp.n}
    (hem : em ∈ ((epbsAC sp).step self pre Ψ t c).2) (hv : em.msg = .head v) :
    ∃ A, (epbsAC sp).step self pre Ψ t c = tryHead sp A (eraseFrame Ψ) t self ∧
      (∃ ys, A.tallies = ys ++ pre.tallies) ∧ pre.envelopes ⊆ A.envelopes ∧
      pre.observations ⊆ A.observations ∧ (eraseState pre).blocks ⊆ A.blocks ∧
      (∀ x ∈ A.blocks, x ∈ (eraseState pre).blocks ∨ x.2 = t) ∧
      (c = .tick → A = eraseState pre) := by
  let Φ := eraseFrame Ψ
  cases c with
  | message m =>
    obtain ⟨⟨xs, hxs⟩, hoE, hoO, hoB⟩ := optimistic_keeps (receive sp (eraseState pre) t m) Φ t
    obtain ⟨hrT, hrE, hrO, hrB⟩ := receive_keeps (eraseState pre) t m
    refine ⟨optimistic sp (receive sp (eraseState pre) t m) Φ t, rfl, ⟨xs, ?_⟩, ?_, ?_, ?_, ?_,
      fun h => by cases h⟩
    · rw [hxs, hrT]; rfl
    · rw [hoE]; exact hrE
    · rw [hoO]; exact hrO
    · rw [hoB, hrB]
    · intro x hx; rw [hoB, hrB] at hx; exact Or.inl hx
  | block B =>
    let S := eraseState pre
    let B' := eraseBlock B
    let U := if ∃ C u, (C,u) ∈ S.blocks ∧ C.root = B'.root then S else
        {S with blocks := (B',t) :: S.blocks}
    obtain ⟨⟨xs, hxs⟩, hoE, hoO, hoB⟩ := optimistic_keeps U Φ t
    have hU : U.tallies = pre.tallies ∧ U.envelopes = pre.envelopes ∧
        U.observations = pre.observations ∧ S.blocks ⊆ U.blocks ∧
        ∀ x ∈ U.blocks, x ∈ S.blocks ∨ x.2 = t := by
      unfold U
      split
      · exact ⟨rfl, rfl, rfl, fun _ h => h, fun x hx => Or.inl hx⟩
      · refine ⟨rfl, rfl, rfl, fun _ h => List.mem_cons_of_mem _ h, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | h
        · exact Or.inr rfl
        · exact Or.inl h
    refine ⟨optimistic sp U Φ t, rfl, ⟨xs, by rw [hxs, hU.1]⟩, ?_, ?_, ?_, ?_,
      fun h => by cases h⟩
    · rw [hoE, hU.2.1]
    · rw [hoO, hU.2.2.1]
    · rw [hoB]; exact hU.2.2.2.1
    · intro x hx; rw [hoB] at hx; exact hU.2.2.2.2 x hx
  | proposal | toFG | restart => cases hem
  | tick =>
    change em ∈ (tick sp (eraseState pre) Φ t self).2 at hem
    have hstep : (epbsAC sp).step self pre Ψ t .tick = tryHead sp (eraseState pre) Φ t self := by
      change tick sp (eraseState pre) Φ t self = _
      unfold tick at hem ⊢
      dsimp only at hem ⊢
      by_cases hj : joined sp (eraseState pre) t
      swap
      · simp only [hj, not_false_eq_true, ↓reduceIte] at hem
        cases hem
      simp only [hj, not_true_eq_false, ↓reduceIte] at hem ⊢
      by_cases hd : t = sp.ts (sp.slot t) + sp.Δ
      · exact ite_eq_left_iff.mpr fun h => absurd hd h
      rw [ite_eq_right_iff.mpr fun h => absurd h hd] at hem
      split at hem
      · generalize (if sp.slot t = 0 then eraseState pre else
          regular sp (eraseState pre) Φ t (sp.slot t - 1)) = U at hem
        split at hem
        · obtain rfl := List.mem_singleton.mp hem
          cases hv
        · cases hem
      · cases hem
    exact ⟨eraseState pre, hstep, ⟨[], rfl⟩, fun _ h => h, fun _ h => h, fun _ h => h,
      fun x hx => Or.inl hx, fun _ => rfl⟩

open Classical in
private theorem stamp_fold_lt {α : Type} {ok : α → Prop} {d : Time} :
    ∀ (entries : List (α × Time)) (u : Goldilocks.AC.ETime),
      entries.foldl (fun u e => if ok e.1 then min u (Goldilocks.AC.ETime.of e.2) else u) u <
          Goldilocks.AC.ETime.of d →
        u < Goldilocks.AC.ETime.of d ∨
          ∃ e ∈ entries, ok e.1 ∧ Goldilocks.AC.ETime.of e.2 < Goldilocks.AC.ETime.of d := by
    intro entries
    induction entries with
    | nil => intro u h; exact Or.inl (by simpa using h)
    | cons e es ih =>
      intro u hf
      rw [List.foldl_cons] at hf
      rcases ih _ hf with h | ⟨x, hx, hok, hlt⟩
      · by_cases hk : ok e.1
        · rw [ite_eq_left hk, min_lt_iff] at h
          rcases h with h | h
          · exact Or.inl h
          · exact Or.inr ⟨e, List.mem_cons_self, hk, h⟩
        · rw [ite_eq_right hk] at h
          exact Or.inl h
      · exact Or.inr ⟨x, List.mem_cons_of_mem _ hx, hok, hlt⟩

/-- A stamp before a cut has a matching entry before it. -/
theorem stamp_entry_of_lt {α : Type} {entries : List (α × Time)} {ok : α → Prop}
    {d : Time} (h : State.stamp entries ok < Goldilocks.AC.ETime.of d) :
    ∃ e ∈ entries, ok e.1 ∧ e.2 < d := by
  classical
  rcases stamp_fold_lt entries ⊤ (by simpa only [State.stamp] using h) with h | ⟨e, he, hok, hlt⟩
  · exact absurd h (not_lt.mpr le_top)
  · exact ⟨e, he, hok, by simpa [Goldilocks.AC.ETime.of] using hlt⟩

open Classical in
/-- A `tryHead` emission's read point keeps the input's block log. -/
theorem tryHead_readPoint_blocks {A : State sp.n} {Φ : Frame sp.n} {t : Time} {self : Fin sp.n}
    {em : Em sp} (he : em ∈ (tryHead sp A Φ t self).2) : em.readPoint.blocks = A.blocks := by
  have hwB : (walk sp A Φ t false).1.blocks = A.blocks := rfl
  unfold tryHead at he
  dsimp only at he
  split at he
  · cases he
  generalize walk sp A Φ t false = w at he hwB
  obtain ⟨U, H, d⟩ := w
  dsimp only at he hwB
  split at he
  · cases he
  split at he
  · cases he
  obtain rfl := List.mem_singleton.mp he
  exact hwB

end AC

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **The emitting HEAD state.** An emitted HEAD's tally is cast by an AC entry of its event
whose `tryHead` reads a state `A` recorded by the tally's `WalkInput`, in the entry's erased
frame at the event time; `A` keeps the entry's payload pools and erased block log, and its
other block entries are stamped at the event time. -/
theorem emitting_head_state (hv : (epbsSystem ep V).Valid r) {y : V} {j : Nat}
    {q : Tally (Fintype.card V)} {a : HeadVote (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y j) (hqa : q.emittedHead = some a) :
    let sp := Family.params (Reads.atCut r y j)
    ∃ (p : Nat) (e : LogEntry sp) (ℓ : Goldilocks.ACLabel (epbsAC sp)) (A : State sp.n)
      (self : Fin sp.n) (em : AC.Em sp),
      (eventLog r y j)[p]? = some e ∧ e.cut = .ac ℓ ∧ q.frame = eraseFrame ℓ.frame ∧
      q.time = evtTime r j ∧ em ∈ (AC.tryHead sp A q.frame q.time self).2 ∧
      em.msg = .head a ∧ WalkInput sp q false A ∧ e.acPre.envelopes ⊆ A.envelopes ∧
      e.acPre.observations ⊆ A.observations ∧ (eraseState e.acPre).blocks ⊆ A.blocks ∧
      ∀ x ∈ A.blocks, x ∈ (eraseState e.acPre).blocks ∨ x.2 = evtTime r j := by
  intro sp
  obtain ⟨-, i, hi, -, -, -, huniq, -⟩ := walkInput_of_head_cast_emit_order r hv hq hqa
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
  have hdelta' := hdelta
  rw [tallyDelta_eq, hqs, List.length_append, Nat.add_sub_cancel, List.take_left] at hdelta'
  obtain ⟨em, hem0, hm⟩ := (hcast q hdelta' a hqa).1
  obtain ⟨A, hstep, ⟨ys, hys⟩, hE, hO, hB, hB', -⟩ := AC.step_head_input hem0 hm
  have hemA : em ∈ (AC.tryHead sp A (eraseFrame ℓ.frame) (evtTime r j) self).2 := by
    rw [← hstep]; exact hem0
  have hemℓ : em ∈ ℓ.emits := by rw [hr] at hem0; exact hem0
  obtain ⟨self', A', q', hem', -, hrp', hq'v, hq'Φ, hq't, hW', -⟩ :=
    eventLog_head_tally hv (List.mem_of_getElem? he) hcut hemℓ hm
  obtain ⟨⟨q0, hrp0⟩, hE0, hO0, xs, hxs⟩ := AC.tryHead_readPoint hemA
  obtain ⟨-, hE', hO', -⟩ := AC.tryHead_readPoint hem'
  have hq0 : q' = q0 ∧ A'.tallies = A.tallies := List.cons.inj (hrp'.symm.trans hrp0)
  -- `q'` is a new tally of the entry, so it is `q`
  have hpost : e.acPost.tallies = xs ++ q' :: ys ++ e.acPre.tallies := by
    have h := congrArg (fun z => z.1.tallies) hr
    rw [hstep] at h
    simp only at h
    rw [← h, hxs, hrp0, hys, hq0.1]
    simp
  have hq'qs : q' ∈ tallyDelta e := by
    rw [tallyDelta_eq, hpost, List.length_append, Nat.add_sub_cancel, List.take_left]
    simp
  obtain ⟨i', hi'⟩ := List.mem_iff_getElem?.mp ((mem_talliesAt_iff hv).mpr ⟨p, e, he, hq'qs⟩)
  have hqq : q' = q := by
    have := huniq i' q' hi' (by rw [hq'v]; exact Option.some_ne_none _)
    subst this
    exact Option.some.inj (hi'.symm.trans hi)
  subst hqq
  have hBl : A'.blocks = A.blocks := by
    rw [← AC.tryHead_readPoint_blocks hem', AC.tryHead_readPoint_blocks hemA]
  refine ⟨p, e, ℓ, A', self', em, he, hcut, hq'Φ, hq't, ?_, hm, hW', ?_, ?_, ?_, ?_⟩
  · rw [hq'Φ, hq't]; exact hem'
  · rw [← hE', hE0]; exact hE
  · rw [← hO', hO0]; exact hO
  · rw [hBl]; exact hB
  · rw [hBl]; exact hB'

omit [Fintype V] [DecidableEq V] in
private theorem eraseBlock_root' {n : Nat} (B : Beacon n) : (eraseBlock B).root = B.root := by
  cases B; rfl

open Goldilocks.AC (ETime freeze) in
/-- **The receipt inputs of the older-split availability lemma, on the emitting HEAD state.**
For an emitted HEAD of a positive slot, one state `A` recorded by the tally's `WalkInput` emits
the HEAD, has every FULL-binding parent of the cast frame ready (`hready` of
`older_binding_in_voter_domain`), and, for each frame block received before the freeze, has
its frame ancestors and their FULL-binding parents received before the freeze (`hEarly`). -/
theorem walkHeadReceipts (hv : (epbsSystem ep V).Valid r) {y : V} {j : Nat}
    {q : Tally (Fintype.card V)} {a : HeadVote (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y j) (hqa : q.emittedHead = some a) (hs : 0 < a.slot) :
    let sp := Family.params (Reads.atCut r y j)
    ∃ A, WalkInput sp q false A ∧
      (∃ self em, em ∈ (AC.tryHead sp A q.frame q.time self).2 ∧ em.msg = .head a) ∧
      (∀ B ∈ q.frame.tree, ∀ C ∈ q.frame.tree, ChildBinds B C .full →
        ReadyPayload B A.holds A.sampled id) ∧
      (∀ W ∈ q.frame.tree, A.targetStamp ⟨W.root, .pending⟩ <
        ETime.of (freeze sp (sp.slot q.time)) →
        (∀ C ∈ q.frame.tree, q.frame.Anc C W → A.targetStamp ⟨C.root, .pending⟩ <
          ETime.of (freeze sp (sp.slot q.time))) ∧
        (∀ B ∈ q.frame.tree, ∀ C ∈ q.frame.tree, q.frame.Anc C W → ChildBinds B C .full →
          A.targetStamp ⟨B.root, .full⟩ < ETime.of (freeze sp (sp.slot q.time)))) := by
  intro sp
  obtain ⟨p, e, ℓ, A, self, em, he, hcut, hΦ, ht, hem, hm, hW, hE, hO, hB, hB'⟩ :=
    emitting_head_state hv hq hqa
  refine ⟨A, hW, ⟨self, em, hem, hm⟩, ?_, ?_⟩
  · -- `hready`: a FULL-binding edge of the call frame
    intro B hB C hC hbind
    have hax : Extends q.frame ⟨B.root, .full⟩ ⟨C.root, .pending⟩ :=
      Relation.ReflTransGen.single ⟨B, hB, rfl, Or.inr ⟨rfl, C, hC, rfl, hbind⟩⟩
    have hne : (⟨B.root, .full⟩ : Node) ≠ ⟨C.root, .pending⟩ := by simp
    rw [hΦ] at hB hax
    obtain ⟨P, ⟨u, hu⟩, hb, w, hw⟩ := armed_call_ready_below hv he hcut hax hne B hB .refl
    exact ⟨P, ⟨u, hE hu⟩, hb, w, hO hw⟩
  -- `hEarly`
  intro W hW hWs
  let f := freeze sp (sp.slot q.time)
  obtain ⟨ev, hev, -⟩ := cast_event r hv hq hqa
  have hjl : j < r.2.events.length := (List.getElem?_eq_some_iff.mp hev).1
  have hemj : e ∈ eventLog r y j := List.mem_of_getElem? he
  have hslot : a.slot = sp.slot q.time := by
    obtain ⟨-, -, -, h, -⟩ := walkInput_of_head_cast_kept r hv hq hqa
    exact h
  have hΔ : 0 < sp.Δ := r.1.ΔAC_pos
  -- the cast is after the freeze of its slot
  have hq0 : 0 ≤ q.time := by
    rw [ht]
    exact (hv.in_horizon _ (List.mem_of_getElem? hev)).1.trans_eq (by
      simp only [evtTime, Model.Run.cutTime, hev])
  have hqf : f < q.time := by
    have h : sp.toParams.slotTime (sp.slot q.time) ≤ q.time :=
      Nat.findGreatest_spec (P := fun s => sp.toParams.slotTime s ≤ q.time) (Nat.zero_le _)
        (by rw [sp.slotTime_eq]; simpa using hq0)
    rw [sp.slotTime_eq] at h
    simp only [f, Goldilocks.AC.freeze, Goldilocks.AC.ACParams.ts] at h ⊢
    nlinarith
  have hf0 : 0 < f := by
    simp only [f, Goldilocks.AC.freeze, Goldilocks.AC.ACParams.ts]
    have : (1 : Int) ≤ (sp.slot q.time : Int) := by rw [← hslot]; exact_mod_cast hs
    nlinarith
  -- W's receipt is an event-start receipt, so W was accepted at an early cut
  simp only [State.targetStamp, reduceCtorEq, ↓reduceIte] at hWs
  obtain ⟨x, hx, hxr, hxt⟩ := AC.stamp_entry_of_lt hWs
  have hxold : x.2 ≠ evtTime r j := fun h => absurd (h ▸ hxt) (not_lt.mpr (ht ▸ hqf.le))
  rcases hB' x hx with hx0 | hx0
  swap
  · exact absurd hx0 hxold
  obtain ⟨x0, hx0', rfl⟩ := List.mem_map.mp hx0
  have hold : x0 ∈ (Reads.atCut r y j).node.ac.blocks := by
    rcases entry_blocks_old hv he x0 hx0' with h | h
    · exact h
    · exact absurd h hxold
  obtain ⟨K, hKj, D, hDK, hDe, hKf⟩ : ∃ K ≤ j, ∃ D ∈ (Reads.atCut r y K).node.fg.tree,
      eraseBlock D = x0.1 ∧ r.2.cutTime K < f := by
    rcases block_entry_inserted r hv y j x0 hold with hg | ⟨k, hk, hkt, D, hD, hacc⟩
    · obtain ⟨D, hD0, hDe⟩ :=
        (blockCorrespondence_iff.mp (blockCorrespondence_atCut r y 0)).2.1 _ _ hg
      exact ⟨0, Nat.zero_le _, D, hD0, hDe, hf0⟩
    · refine ⟨k + 1, hk, D, Family.accept_tree hv hacc, hD, ?_⟩
      change evtTime r k < f
      rw [← hkt]; exact hxt
  -- the frame's blocks are the call store's, erased; `W` is `D`
  have hfr := acCall_frame_eq_replay he hcut
  have hT1 := (fgBeforeCall_tree_bounds (r := r) y j p).2
  have hr1 := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y (j + 1))).1
  have hinj1 := (Goldilocks.Store.accepted_tree _ _ _ _ hr1).2.1.1
  have hframe : q.frame.tree = eraseBlock '' (fgBeforeCall r y j p).toFrame.tree := by
    rw [hΦ, hfr]; rfl
  have hT1' : ∀ X ∈ (fgBeforeCall r y j p).toFrame.tree,
      X ∈ (Reads.atCut r y (j + 1)).node.fg.tree := fun X hX => hT1 hX.1
  have hD1 : D ∈ (Reads.atCut r y (j + 1)).node.fg.tree :=
    Family.fg_blocks_mono hv y (by omega) hDK
  have hDW : D.root = W.root := by
    rw [← hxr]
    change D.root = (eraseBlock x0.1).root
    rw [← hDe]; rfl
  have hKeep : ∀ x ∈ (Reads.atCut r y j).node.ac.blocks,
      x ∈ A.blocks ∨ (eraseBlock x.1, x.2) ∈ A.blocks :=
    fun x hx => Or.inl (hB (blocks_before_entry hv hemj hx))
  have hmono : ∀ {X Z : Beacon (Fintype.card V)}, (fgBeforeCall r y j p).toFrame.Anc X Z →
      (Reads.atCut r y (j + 1)).node.fg.Anc X Z := by
    intro X Z h
    induction h with
    | refl => exact .refl
    | tail _ h ih => exact ih.tail ⟨hT1' _ h.1, hT1' _ h.2.1, h.2.2⟩
  have hlow : ∀ C ∈ q.frame.tree, q.frame.Anc C W →
      ∃ C₀ ∈ (Reads.atCut r y K).node.fg.tree, eraseBlock C₀ = C := by
    intro C hC hCW
    rw [hframe] at hC
    obtain ⟨C₀, hC₀, rfl⟩ := hC
    have hroot : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root)
        (fgBeforeCall r y j p).toFrame.tree :=
      fun X hX Y hY h => hinj1 (hT1' X hX) (hT1' Y hY) h
    have hCW' : (eraseFrame (fgBeforeCall r y j p).toFrame).Anc (eraseBlock C₀) W := by
      rw [← hfr, ← hΦ]; exact hCW
    obtain ⟨W₀, hW₀, hW₀e, hanc⟩ := anc_of_anc_erase hroot hC₀ hCW'
    have hWD : W₀ = D := hinj1 (hT1' _ hW₀) hD1 (by
      change W₀.root = D.root
      rw [hDW, ← hW₀e]; rfl)
    subst hWD
    have hanc1 : (Reads.atCut r y (j + 1)).node.fg.Anc C₀ W₀ := hmono hanc
    exact ⟨C₀, Family.anc_stored hv y (by omega) hDK hanc1, rfl⟩
  refine ⟨fun C hC hCW => ?_, fun B hB C hC hCW hbind => ?_⟩
  · obtain ⟨C₀, hC₀, rfl⟩ := hlow C hC hCW
    exact cast_pending_stamp_of_early_cut hv hjl hKj hC₀ hKf hKeep
  · obtain ⟨C₀, hC₀, rfl⟩ := hlow C hC hCW
    have hrK := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y K)).1
    have hp : C₀.parent = some B.root := hbind.1
    obtain ⟨X, hX, hXr⟩ := Store.parent_held hrK hC₀ hp
    have hX1 : X ∈ (Reads.atCut r y (j + 1)).node.fg.tree :=
      Family.fg_blocks_mono hv y (by omega) hX
    rw [hframe] at hB
    obtain ⟨B₀, hB₀, rfl⟩ := hB
    have hXB : X = B₀ := hinj1 hX1 (hT1' _ hB₀) (by
      change X.root = B₀.root
      rw [hXr]; rfl)
    subst hXB
    have hXb : (Reads.atCut r y K).node.fg.blocks (eraseBlock X).root = some X := by
      exact hXr ▸ hX
    have hKl : K ≤ r.2.events.length := by omega
    obtain ⟨P, ⟨u, hu⟩, hb, -⟩ := full_parent_ready hv hKl hC₀ hp hXb hbind.2.2
    obtain ⟨m, hm, hmu, -⟩ := envelope_receipt_cut r.2 hv y hKl hu
    have hut : u ≤ r.2.cutTime K := by
      have := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono m K hm hKl
      change r.2.cutTime m ≤ r.2.cutTime K at this
      rw [hmu] at this; exact this
    obtain ⟨w, hwt, hw⟩ := block_entry_of_early_cut hv hjl hKj hX
    have hwA : (eraseBlock X, w) ∈ A.blocks := by
      rcases hKeep _ hw with h | h
      · exact h
      · rwa [Family.blocks_erased hv y j _ hw] at h
    have huA : (P, u) ∈ A.envelopes :=
      hE ((payload_before_entry hv y j p e he).1 _ (envelope_mono r.2 hv y hKj hjl.le hu))
    simp only [State.targetStamp, ↓reduceIte, max_lt_iff]
    exact ⟨stamp_lt_of_entry hwA rfl (hwt.trans_lt hKf),
      stamp_lt_of_entry huA ⟨eraseBlock X, w, hwA, rfl, hb⟩ (hut.trans_lt hKf)⟩

end Consensus.EpbsGoldilocks

end
