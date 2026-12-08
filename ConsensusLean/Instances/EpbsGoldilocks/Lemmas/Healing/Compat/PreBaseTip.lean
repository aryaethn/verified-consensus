module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Relayed
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.HealedSources
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ReadProtection
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OptimisticWriteLock
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordWriter
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ReadProtection
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.ParentHighRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlotRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RegularSource
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ReadCuts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.RegularTallyNative
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OptimisticWriteLock
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointStatus
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusNoSplit
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.OptimisticFull
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore

/-! # Confirmed tips whose record predates the opening's regular read

`PreBaseTipCovered` (`HealedSources`) at the base `d = ts(B.slot) + 6Δ`, the time of the regular
read of the opening's slot. A ready reader's record evolves after `d` only by confirmation writes
at events after `d`, which are post-base confirmation outputs (`ConfRecord`); so its record is
either such an output or its record at the last cut before those events. That record extends the
opening `⟨B, PENDING⟩` (D3's opening protection at `d`, for a reader ready then) and is below a
reset source (`BelowResetSource`).
`preBaseTipCovered_of_parts` composes these; it covers every non-floor tip, whatever its record's
writer. -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- The regular update's record is the old one or its unvetoed confirmation `b`. -/
private theorem regular_lc_cases {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} {s : Nat} {b : Node}
    (hc : Confirmation.getConfirmation Φ s { A.headView Φ s ⊤ with support :=
      (A.headView Φ s (Goldilocks.AC.ETime.of (sp.ts s + 2 * sp.Δ))).support } = some b) :
    (AC.regular sp A Φ t s).latestConfirmed = A.latestConfirmed ∨
      (¬ AC.veto sp A Φ t b ∧ (AC.regular sp A Φ t s).latestConfirmed = b) := by
  classical
  unfold AC.regular
  dsimp only
  rw [hc]
  dsimp only
  by_cases hveto : AC.veto sp A Φ t b
  · simp [hveto]
  · simp only [hveto, ↓reduceIte, not_false_eq_true, true_and]
    unfold AC.record
    split
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- **A regular write with an honest-majority early support on `b`** writes `b` and installs the
fast lock `⟨b, s, fast⟩`. -/
private theorem regular_write_lock {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {s : Nat} {t : Time} {b x : Node} (finite : Φ.tree.Finite)
    (root : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree)
    (candidate : Confirmation.Candidate Φ s b) (hgen : b.root ≠ sp.genesisRoot)
    {seats H : Finset (Fin sp.n)} (sub : H ⊆ seats) (size : seats.card = sp.committeeSize)
    (majority : 2 * (seats \ H).card < seats.card)
    (part : (A.headView Φ s ⊤).participants ⊆ seats)
    (support : ∀ k ∈ H, ∃ a ∈ (A.headView Φ s ⊤).held, a.signer = k ∧
      a ∈ (A.headView Φ s (Goldilocks.AC.ETime.of (sp.ts s + 2 * sp.Δ))).support ∧
      a.target = b ∧ ∀ a' ∈ (A.headView Φ s ⊤).held, a'.signer = k → a' = a)
    (hx : (AC.regular sp A Φ t s).latestConfirmed = x)
    (hnx : ¬ Extends Φ x A.latestConfirmed) :
    x = b ∧ ∃ e, (⟨b, s, true, e⟩ : Lock) ∈ (AC.regular sp A Φ t s).locks := by
  classical
  obtain ⟨hc, hlock⟩ := regularLock_of_majority (t := t) finite root candidate hgen sub size
    majority part support
  rcases regular_lc_cases (t := t) hc with h | ⟨hv, h⟩
  · exact absurd (h ▸ hx ▸ Relation.ReflTransGen.refl) hnx
  · have hcmp : Extends Φ b (AC.anchor sp A Φ t) ∨ Extends Φ (AC.anchor sp A Φ t) b := by
      by_contra hn
      exact hv ⟨fun h => hn (Or.inl h), fun h => hn (Or.inr h)⟩
    exact ⟨hx.symm.trans h, _, (hlock hcmp).2⟩

/-- The premises of `regularLock_of_majority` for the regular update of slot `s` from `A` in
frame `Φ` on `b`: a finite rooted frame, `b` a non-genesis candidate, and an honest strict
majority of the seats with a unique early supporting HEAD for `b`. -/
def RegularMajority (sp : Goldilocks.AC.ACParams) (A : State sp.n) (Φ : Frame sp.n) (s : Nat)
    (b : Node) : Prop :=
  Φ.tree.Finite ∧ Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree ∧
    Confirmation.Candidate Φ s b ∧ b.root ≠ sp.genesisRoot ∧
    ∃ seats H : Finset (Fin sp.n), H ⊆ seats ∧ seats.card = sp.committeeSize ∧
      2 * (seats \ H).card < seats.card ∧ (A.headView Φ s ⊤).participants ⊆ seats ∧
      ∀ k ∈ H, ∃ a ∈ (A.headView Φ s ⊤).held, a.signer = k ∧
        a ∈ (A.headView Φ s (Goldilocks.AC.ETime.of (sp.ts s + 2 * sp.Δ))).support ∧
        a.target = b ∧ ∀ a' ∈ (A.headView Φ s ⊤).held, a'.signer = k → a' = a

theorem regularMajority_iff {sp : Goldilocks.AC.ACParams} {A : State sp.n} {Φ : Frame sp.n}
    {s : Nat} {b : Node} : RegularMajority sp A Φ s b ↔
    Φ.tree.Finite ∧ Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree ∧
      Confirmation.Candidate Φ s b ∧ b.root ≠ sp.genesisRoot ∧
      ∃ seats H : Finset (Fin sp.n), H ⊆ seats ∧ seats.card = sp.committeeSize ∧
        2 * (seats \ H).card < seats.card ∧ (A.headView Φ s ⊤).participants ⊆ seats ∧
        ∀ k ∈ H, ∃ a ∈ (A.headView Φ s ⊤).held, a.signer = k ∧
          a ∈ (A.headView Φ s (Goldilocks.AC.ETime.of (sp.ts s + 2 * sp.Δ))).support ∧
          a.target = b ∧ ∀ a' ∈ (A.headView Φ s ⊤).held, a'.signer = k → a' = a :=
  Iff.rfl

set_option backward.isDefEq.respectTransparency false in
/-- **A logged regular write leaves its fast lock at the end of its event.** A record write of
`x` by the regular disjunct of `RecordWrite` at entry `p` of `v`'s event `a` is the event's
native tick at a regular phase, slot `s + 1`; when the regular update of slot `s` from the
node's state at the cut has an honest majority on `b`, then `x = b` and `⟨b, s, fast⟩` is among
`v`'s locks at cut `a + 1`. -/
private theorem regular_write_held (hv : (epbsSystem ep V).Valid r) {v : V} {a p : Nat}
    {en : LogEntry (Family.params (Reads.atCut r v a))}
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r v a)))} {x b : Node}
    {lo : Nat} (he : (eventLog r v a)[p]? = some en) (hc : en.cut = .ac ℓ)
    (hq : ∃ q ∈ en.acPost.tallies.take (en.acPost.tallies.length - en.acPre.tallies.length),
      q.kind = .regular ∧ q.frame = eraseFrame ℓ.frame ∧
      Confirmation.getConfirmation q.frame q.slot q.heads = some x ∧
      ¬ AC.veto (Family.params (Reads.atCut r v a)) (eraseState en.acPre) (eraseFrame ℓ.frame)
        (evtTime r a) x ∧
      ¬ Extends (eraseFrame ℓ.frame) x en.acPre.latestConfirmed)
    (hx : en.acPost.latestConfirmed = x)
    (hmaj : ∀ t s, r.2.events[a]? = some (.tick v t) →
      (Family.params (Reads.atCut r v a)).slot t = s + 1 →
      lo ≤ s ∧ RegularMajority (Family.params (Reads.atCut r v a))
        (eraseState { (Reads.atCut r v a).node.ac with
          input := Blocks.encodeTxs (Model.mempool r.2.inbox v t) })
        (eraseFrame (Goldilocks.Node.frame (Reads.atCut r v a).node)) s b) :
    x = b ∧ a < r.2.events.length ∧ ∃ s e, lo ≤ s ∧
      (⟨b, s, true, e⟩ : Lock) ∈ (Reads.atCut r v (a + 1)).node.ac.locks := by
  classical
  let sp := Family.params (Reads.atCut r v a)
  obtain ⟨q, hqm, hk, -, -, -, hnx⟩ := hq
  have hmem := List.mem_of_getElem? he
  obtain ⟨self, hstep⟩ := eventLog_ac_step r hv hmem hc
  have hnr : ℓ.call ≠ .restart := by
    intro hr
    rw [hr] at hstep
    have h : en.acPost.tallies = en.acPre.tallies :=
      (congrArg (fun z => z.1.tallies) hstep).symm
    rw [h, Nat.sub_self, List.take_zero] at hqm
    cases hqm
  obtain ⟨qs, hqs, hreg⟩ := AC.regular_step_with_frame en.acPre ℓ.frame (evtTime r a) self
    ℓ.call hnr
  rw [congrArg Prod.fst hstep] at hqs
  rw [hqs, List.length_append, Nat.add_sub_cancel, List.take_left] at hqm
  obtain ⟨hcall, hqt, hRT, -⟩ := hreg q hqm hk
  obtain ⟨t, hev, hpre, hfr⟩ := tick_entry_native hmem hc hcall
  have hta : evtTime r a = t := by simp [evtTime, Model.Run.cutTime, hev, Model.Event.time]
  obtain ⟨hqtime, hjoin, -⟩ := AC.regTally_iff.mp hRT
  have hph : t = sp.ts (q.slot + 1 : Nat) + 2 * sp.Δ := by rw [← hta, ← hqt]; exact hqtime
  have hd : 0 < sp.Δ := sp.toParams.hΔ
  have hslot : sp.slot t = q.slot + 1 := by
    refine ProtocolBlocks.slot_of_mem sp (q.slot + 1) ?_ ?_
    · rw [hph]; exact le_add_of_nonneg_right (Int.mul_nonneg (by decide) hd.le)
    · rw [hph]
      simp only [Goldilocks.AC.ACParams.ts, Nat.cast_add, Nat.cast_one]
      linarith only [hd]
  have hphase : t = sp.ts (sp.slot t) + 2 * sp.Δ := by rw [hslot]; exact hph
  have hjoin' : AC.joined sp (eraseState en.acPre) t := by rw [← hta, ← hqt]; exact hjoin
  have hpost : en.acPost = (AC.tick sp (eraseState en.acPre) (eraseFrame ℓ.frame) t self).1 := by
    rw [hcall, hta] at hstep
    exact (congrArg Prod.fst hstep).symm
  have hRL := AC.tick_regular_read_fields (Φ := eraseFrame ℓ.frame) self hjoin' hslot hphase
  rw [← hpost] at hRL
  have hM := hmaj t q.slot hev hslot
  rw [← hpre, ← hfr] at hM
  obtain ⟨hlo, hfin, hroot, hcand, hgen, seats, H, hsub, hsize, hmajor, hpart, hsupp⟩ := hM
  obtain ⟨hxb, e, hlock⟩ := regular_write_lock (t := t) hfin hroot hcand hgen hsub hsize hmajor
    hpart hsupp (hRL.2.symm.trans hx) hnx
  refine ⟨hxb, (List.getElem?_eq_some_iff.mp hev).1, q.slot, e, hlo, ?_⟩
  -- the end of the event: the regular phase keeps the tick's locks
  have hawake : r.1.awake v t = true := hv.tick_awake v t (List.mem_of_getElem? hev)
  have hs : r.2.ownKey v ∈ r.2.sel (.localDuty : Role) := by
    rw [show r.2.sel .localDuty = Finset.univ from hv.selValid .localDuty]
    exact Finset.mem_univ _
  have step : Reads.atCut r v (a + 1) = (r.2.tick (r.2.stateBefore a v) v t).1.st := by
    change (r.2.stateBefore (a + 1) v).st = _
    rw (config := {transparency := .default}) [r.2.stateBefore_succ hev]
    rw [Model.Run.step, Function.update_self]
  obtain ⟨-, hL, -⟩ := tick_regularPhase_read_fields v (r.2.stateBefore a v) t hawake hs hphase
  rw [step, hL]
  have hT := AC.tick_regular_read_fields
    (A := eraseState { (Reads.atCut r v a).node.ac with
      input := Blocks.encodeTxs (Model.mempool r.2.inbox v t) })
    (Φ := eraseFrame (Goldilocks.Node.frame (Reads.atCut r v a).node))
    (Reads.atCut r v a).key (hpre ▸ hjoin') hslot hphase
  have hact : (Family.act ((Model.protoOf (epbsFamily ep) r.1).clock (r.2.stateBefore a v).st t
      (Model.mempool r.2.inbox v t)) (Duty.tick t)).1.node.ac.locks =
      (AC.tick sp (eraseState { (Reads.atCut r v a).node.ac with
        input := Blocks.encodeTxs (Model.mempool r.2.inbox v t) })
        (eraseFrame (Goldilocks.Node.frame (Reads.atCut r v a).node)) t
        (Reads.atCut r v a).key).1.locks := rfl
  rw [hact, hT.1, ← hpre, ← hfr]
  exact hlock

set_option backward.isDefEq.respectTransparency false in
/-- **A logged unvetoed regular result leaves its fast lock at the end of its event** (as
`regular_write_held`, for any regular result `b` that is not vetoed, record write or not). -/
private theorem regular_result_held (hv : (epbsSystem ep V).Valid r) {v : V} {a p : Nat}
    {en : LogEntry (Family.params (Reads.atCut r v a))}
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r v a)))} {b : Node}
    {lo : Nat} (he : (eventLog r v a)[p]? = some en) (hc : en.cut = .ac ℓ)
    {q : Tally (Fintype.card V)}
    (hqm : q ∈ en.acPost.tallies.take (en.acPost.tallies.length - en.acPre.tallies.length))
    (hk : q.kind = .regular)
    (hveto : ¬ AC.veto (Family.params (Reads.atCut r v a)) (eraseState en.acPre)
      (eraseFrame ℓ.frame) (evtTime r a) b)
    (hmaj : ∀ t s, r.2.events[a]? = some (.tick v t) →
      (Family.params (Reads.atCut r v a)).slot t = s + 1 →
      lo ≤ s ∧ RegularMajority (Family.params (Reads.atCut r v a))
        (eraseState { (Reads.atCut r v a).node.ac with
          input := Blocks.encodeTxs (Model.mempool r.2.inbox v t) })
        (eraseFrame (Goldilocks.Node.frame (Reads.atCut r v a).node)) s b) :
    a < r.2.events.length ∧ ∃ e, lo ≤ q.slot ∧
      (⟨b, q.slot, true, e⟩ : Lock) ∈ (Reads.atCut r v (a + 1)).node.ac.locks := by
  classical
  let sp := Family.params (Reads.atCut r v a)
  have hmem := List.mem_of_getElem? he
  obtain ⟨self, hstep⟩ := eventLog_ac_step r hv hmem hc
  have hnr : ℓ.call ≠ .restart := by
    intro hr
    rw [hr] at hstep
    have h : en.acPost.tallies = en.acPre.tallies :=
      (congrArg (fun z => z.1.tallies) hstep).symm
    rw [h, Nat.sub_self, List.take_zero] at hqm
    cases hqm
  obtain ⟨qs, hqs, hreg⟩ := AC.regular_step_with_frame en.acPre ℓ.frame (evtTime r a) self
    ℓ.call hnr
  rw [congrArg Prod.fst hstep] at hqs
  rw [hqs, List.length_append, Nat.add_sub_cancel, List.take_left] at hqm
  obtain ⟨hcall, hqt, hRT, -⟩ := hreg q hqm hk
  obtain ⟨t, hev, hpre, hfr⟩ := tick_entry_native hmem hc hcall
  have hta : evtTime r a = t := by simp [evtTime, Model.Run.cutTime, hev, Model.Event.time]
  obtain ⟨hqtime, hjoin, -⟩ := AC.regTally_iff.mp hRT
  have hph : t = sp.ts (q.slot + 1 : Nat) + 2 * sp.Δ := by rw [← hta, ← hqt]; exact hqtime
  have hd : 0 < sp.Δ := sp.toParams.hΔ
  have hslot : sp.slot t = q.slot + 1 := by
    refine ProtocolBlocks.slot_of_mem sp (q.slot + 1) ?_ ?_
    · rw [hph]; exact le_add_of_nonneg_right (Int.mul_nonneg (by decide) hd.le)
    · rw [hph]
      simp only [Goldilocks.AC.ACParams.ts, Nat.cast_add, Nat.cast_one]
      linarith only [hd]
  have hphase : t = sp.ts (sp.slot t) + 2 * sp.Δ := by rw [hslot]; exact hph
  have hjoin' : AC.joined sp (eraseState en.acPre) t := by rw [← hta, ← hqt]; exact hjoin
  have hpost : en.acPost = (AC.tick sp (eraseState en.acPre) (eraseFrame ℓ.frame) t self).1 := by
    rw [hcall, hta] at hstep
    exact (congrArg Prod.fst hstep).symm
  have hRL := AC.tick_regular_read_fields (Φ := eraseFrame ℓ.frame) self hjoin' hslot hphase
  rw [← hpost] at hRL
  have hM := hmaj t q.slot hev hslot
  rw [← hpre, ← hfr] at hM
  obtain ⟨hlo, hfin, hroot, hcand, hgen, seats, H, hsub, hsize, hmajor, hpart, hsupp⟩ := hM
  have hcmp : Extends (eraseFrame ℓ.frame) b (AC.anchor sp (eraseState en.acPre)
      (eraseFrame ℓ.frame) t) ∨ Extends (eraseFrame ℓ.frame) (AC.anchor sp
      (eraseState en.acPre) (eraseFrame ℓ.frame) t) b := by
    by_contra hn
    exact (hta ▸ hveto) ⟨fun h => hn (Or.inl h), fun h => hn (Or.inr h)⟩
  have hlock := ((regularLock_of_majority (t := t) (b := b) hfin hroot hcand hgen hsub hsize
    hmajor hpart hsupp).2 hcmp).2
  refine ⟨(List.getElem?_eq_some_iff.mp hev).1,
    AC.fastExpiry sp (eraseState en.acPre) (eraseFrame ℓ.frame) t q.slot, hlo, ?_⟩
  -- the end of the event: the regular phase keeps the tick's locks
  have hawake : r.1.awake v t = true := hv.tick_awake v t (List.mem_of_getElem? hev)
  have hs : r.2.ownKey v ∈ r.2.sel (.localDuty : Role) := by
    rw [show r.2.sel .localDuty = Finset.univ from hv.selValid .localDuty]
    exact Finset.mem_univ _
  have step : Reads.atCut r v (a + 1) = (r.2.tick (r.2.stateBefore a v) v t).1.st := by
    change (r.2.stateBefore (a + 1) v).st = _
    rw (config := {transparency := .default}) [r.2.stateBefore_succ hev]
    rw [Model.Run.step, Function.update_self]
  obtain ⟨-, hL, -⟩ := tick_regularPhase_read_fields v (r.2.stateBefore a v) t hawake hs hphase
  rw [step, hL]
  have hT := AC.tick_regular_read_fields
    (A := eraseState { (Reads.atCut r v a).node.ac with
      input := Blocks.encodeTxs (Model.mempool r.2.inbox v t) })
    (Φ := eraseFrame (Goldilocks.Node.frame (Reads.atCut r v a).node))
    (Reads.atCut r v a).key (hpre ▸ hjoin') hslot hphase
  have hact : (Family.act ((Model.protoOf (epbsFamily ep) r.1).clock (r.2.stateBefore a v).st t
      (Model.mempool r.2.inbox v t)) (Duty.tick t)).1.node.ac.locks =
      (AC.tick sp (eraseState { (Reads.atCut r v a).node.ac with
        input := Blocks.encodeTxs (Model.mempool r.2.inbox v t) })
        (eraseFrame (Goldilocks.Node.frame (Reads.atCut r v a).node)) t
        (Reads.atCut r v a).key).1.locks := rfl
  rw [hact, hT.1, ← hpre, ← hfr]
  exact hlock

/-- The reset family's source slot is at most a drained slot. -/
private theorem resetSlot_le_of_drained {g aR z : Time} {u : Nat} (hD : DrainedAt ep r g aR u z) :
    (g / (4 * r.1.ΔAC)).toNat + 2 ≤ u := by
  have hL : (0 : Time) < 4 * r.1.ΔAC := Int.mul_pos (by decide) r.1.ΔAC_pos
  have ha : resetCut r g ≤ aR := by
    obtain ⟨y, i, att, hy, signed, height, time⟩ := hD.2.2.2.1.2.1.1
    by_contra! hle
    have ht := time ▸ hle
    rw [max_eq_left ht.le] at hy
    have hh := signed_height_le_at_resetCut hy signed ht.le
    omega
  have hs : drainTime ep r aR ≤ u := hD.2.2.2.2.1
  unfold resetCut at ha
  unfold drainTime at hs
  have hq : 0 ≤ max g 0 / (4 * r.1.ΔAC) := Int.ediv_nonneg (le_max_right g 0) hL.le
  have hdiv : ((max g 0 / (4 * r.1.ΔAC)).toNat + 3 : Nat) ≤ aR / (4 * r.1.ΔAC) :=
    (Int.le_ediv_iff_mul_le hL).2 (by rw [mul_comm]; exact ha)
  have hgG : g / (4 * r.1.ΔAC) ≤ max g 0 / (4 * r.1.ΔAC) :=
    Int.ediv_le_ediv hL (le_max_left g 0)
  have h1 := Int.toNat_le_toNat hgG
  have h2 : (max g 0 / (4 * r.1.ΔAC)).toNat + 3 ≤ (aR / (4 * r.1.ΔAC)).toNat := by
    have := Int.toNat_le_toNat hdiv
    rwa [Int.toNat_natCast] at this
  omega

/-- **Named input (G1): a ready reader after the opening's regular read was ready at it.** -/
def ReadyAtOpening (r : (epbsSystem ep V).Run) (d z : Time) : Prop :=
  ∀ v i, ReadyCut r v i → d < r.2.cutTime i → r.2.cutTime i ≤ z → ReadyRead ep r v d

theorem readyAtOpening_iff {d z : Time} : ReadyAtOpening r d z ↔
    ∀ v i, ReadyCut r v i → d < r.2.cutTime i → r.2.cutTime i ≤ z → ReadyRead ep r v d :=
  Iff.rfl

/-- **`ReadyAtOpening` in a run drained at the opening's slot**: after GST every honest node is
awake, so a reader ready later was ready at the regular read (`readyRead_batch_of_drained`). -/
theorem readyAtOpening_of_drained {g a z : Time} {s : Nat} (drained : DrainedAt ep r g a s z) :
    ReadyAtOpening r (slotStart r s + 6 * r.1.ΔAC) z := by
  intro v i hvi hd hiz
  have hslot : 0 ≤ slotStart r s :=
    mul_nonneg (mul_nonneg (by decide) r.1.ΔAC_pos.le) (Int.natCast_nonneg s)
  have h0 : (0 : Time) ≤ r.2.cutTime i := (add_nonneg hslot
    (mul_nonneg (by decide) r.1.ΔAC_pos.le : (0 : Time) ≤ 6 * r.1.ΔAC)).trans hd.le
  exact readyRead_batch_of_drained drained hd.le
    (show ReadyRead ep r v (r.2.cutTime i) from ⟨h0, hiz.trans drained.2.2.2.2.2, hvi.2⟩)

/-- **Named input: a record extending the opening is below a reset source.** At an honest cut
whose events are all at or before `d`, a record extending `⟨B, PENDING⟩` is below the target of a
reset-family source (`ResetSources`). -/
def BelowResetSource (r : (epbsSystem ep V).Run) (g : Time) (B : Beacon (Fintype.card V))
    (d z : Time) : Prop :=
  ∀ v N, HonestCut r v N → (∀ k < N, evtTime r k ≤ d) →
    RunExtends r ⟨B.root, .pending⟩ (Reads.atCut r v N).node.ac.latestConfirmed →
    RefinedSourceOf r (ResetSources r g z) (Reads.atCut r v N).node.ac.latestConfirmed

theorem belowResetSource_iff {g : Time} {B : Beacon (Fintype.card V)} {d z : Time} :
    BelowResetSource r g B d z ↔ ∀ v N, HonestCut r v N → (∀ k < N, evtTime r k ≤ d) →
      RunExtends r ⟨B.root, .pending⟩ (Reads.atCut r v N).node.ac.latestConfirmed →
      RefinedSourceOf r (ResetSources r g z) (Reads.atCut r v N).node.ac.latestConfirmed :=
  Iff.rfl

/-- **Named input: a record extending the opening at the base is in the healed family.** At an
honest cut by `z` whose events are all at or before `d`, a record extending `⟨B, PENDING⟩` is
below an effective reset-family source or is a confirmation output after the base `b`
(`HealedQ`). -/
def PreRecordCovered (r : (epbsSystem ep V).Run) (g : Time) (B : Beacon (Fintype.card V))
    (b d z : Time) : Prop :=
  ∀ v N, HonestCut r v N → r.2.cutTime N ≤ z → (∀ k < N, evtTime r k ≤ d) →
    RunExtends r ⟨B.root, .pending⟩ (Reads.atCut r v N).node.ac.latestConfirmed →
    HealedQ r g b z (fun _ _ => True) (Reads.atCut r v N).node.ac.latestConfirmed

theorem preRecordCovered_iff {g : Time} {B : Beacon (Fintype.card V)} {b d z : Time} :
    PreRecordCovered r g B b d z ↔
    ∀ v N, HonestCut r v N → r.2.cutTime N ≤ z → (∀ k < N, evtTime r k ≤ d) →
      RunExtends r ⟨B.root, .pending⟩ (Reads.atCut r v N).node.ac.latestConfirmed →
      HealedQ r g b z (fun _ _ => True) (Reads.atCut r v N).node.ac.latestConfirmed :=
  Iff.rfl

/-- A record write is a confirmation event of its writer. -/
private theorem confirmedEventAt_of_write {v : V} {a p : Nat}
    {en : LogEntry (Family.params (Reads.atCut r v a))} {ℓ} (he : (eventLog r v a)[p]? = some en)
    (hc : en.cut = .ac ℓ) {x : Node} (hw : Compat.RecordWrite en ℓ (evtTime r a) x) :
    ∃ m, ConfirmedEventAt r v a p x m := by
  rcases (Compat.recordWrite_iff.mp hw).2 with ⟨U, hU, hsel, -⟩ | ⟨q, hq, hk, -, hsel, -, -⟩
  · exact ⟨_, confirmedEventAt_iff.mpr ⟨en, he, ℓ, hc, Or.inr ⟨rfl, U, hU, hsel⟩⟩⟩
  · exact ⟨q.slot, confirmedEventAt_iff.mpr ⟨en, he, ℓ, hc, Or.inl ⟨q, hq, hk, rfl, hsel⟩⟩⟩

/-- **After `N`, the record is unchanged or a post-base confirmation output.** -/
private theorem record_after (hv : (epbsSystem ep V).Valid r) {d z : Time} {v : V} {N : Nat} :
    ∀ k, N ≤ k → k ≤ r.2.events.length → r.2.cutTime k ≤ z →
      r.2.point.HonestAt v (r.2.cutTime k) → (∀ m, N ≤ m → m < k → d < evtTime r m) →
      (Reads.atCut r v k).node.ac.latestConfirmed = (Reads.atCut r v N).node.ac.latestConfirmed ∨
        ConfRecord r d z (fun _ _ => True) (Reads.atCut r v k).node.ac.latestConfirmed := by
  intro k hNk
  induction k, hNk using Nat.le_induction with
  | base => exact fun _ _ _ _ => Or.inl rfl
  | succ k hNk ih =>
    intro hk hkz hvk hd
    have hle : r.2.cutTime k ≤ r.2.cutTime (k + 1) := cutTime_le hv (Nat.le_succ k) hk
    rcases Compat.lastWrite_atCut r hv v k with h | ⟨p, en, he, ℓ, hc, hw⟩
    · rw [h]
      exact ih (by omega) (hle.trans hkz) (fun hf => hvk (r.2.point.faultyAt_mono hle hf))
        (fun m h1 h2 => hd m h1 (by omega))
    · right
      obtain ⟨m, hm⟩ := confirmedEventAt_of_write he hc hw
      exact confRecord_iff.mpr ⟨v, k, p, m, hm, hd k hNk (by omega), hkz, hvk, trivial⟩

/-- A node below a reader's finalized floor stays below its later floors (as
`floor_coverage_mono`). -/
private theorem floor_mono (hclean : CleanRun r) {y : V} {j k : Nat}
    (hjk : j ≤ k) (hk : HonestCut r y k) {x : Node}
    (hx : RunExtends r x ⟨(Reads.atCut r y j).node.fg.F.root, .pending⟩) :
    RunExtends r x ⟨(Reads.atCut r y k).node.fg.F.root, .pending⟩ := by
  have hsub := store_subset_honestBlocks hclean.1 hk.1 hk.2
  have hF : (Reads.atCut r y j).node.fg.F ∈ (Reads.atCut r y k).node.fg.tree :=
    Family.fg_blocks_mono hclean.1 y hjk
      (blockCorrespondence_iff.mp (blockCorrespondence_atCut r y j)).2.2.2
  exact runExtends_trans hx (runExtends_pending_of_anc (honestChildBinds hclean.1 hclean.2)
    (hsub hF) ((Family.F_anc_le hclean.1 y hjk).mono hsub) .pending)

/-- Events before the cut ending time `u` are at most `u`. -/
private theorem evtTime_le_of_lt_endCut (hv : (epbsSystem ep V).Valid r) {u : Time} {j : Nat}
    (h : j < ((epbsSystem ep V).trace r).endCut u) : evtTime r j ≤ u := by
  have hk : ((epbsSystem ep V).trace r).endCut u ≤ r.2.events.length := Nat.findGreatest_le _
  have hle : r.2.cutTime (((epbsSystem ep V).trace r).endCut u) ≤ u :=
    Nat.findGreatest_of_ne_zero rfl (Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le j) h))
  obtain ⟨k, hk'⟩ : ∃ k, ((epbsSystem ep V).trace r).endCut u = k + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos (by omega)).symm⟩
  rw [hk'] at h hk hle
  exact (Family.evtTime_le_evtTime hv (Nat.le_of_lt_succ h) (by omega)).trans hle

set_option backward.isDefEq.respectTransparency false in
/-- **`PreBaseTipCovered` at the opening's regular read** from the opening protection at the end
cut of `d` (`ProtectedPrefixAt`, D3's opening-protection input), `ReadyAtOpening` and
`PreRecordCovered`. After the end cut `N` of `d` the record is unchanged or a post-base
confirmation output (`lastWrite_atCut`). An unchanged record is above the tip, which is above the
reader's floor (`confirmedReadAtCut_record_or_floor`); protection puts `⟨B, PENDING⟩` below the
floor at `N` (hence below the floor now) or below the record at `N`. -/
theorem preBaseTipCovered_of_parts (hclean : CleanRun r) {g d z : Time}
    {B : Beacon (Fintype.card V)}
    (hkeep : ∀ y, ReadyRead ep r y d →
      ProtectedPrefixAt r y (((epbsSystem ep V).trace r).endCut d) ⟨B.root, .pending⟩)
    (hready : ReadyAtOpening r d z) {b : Time} (hbd : b ≤ d) (hS : PreRecordCovered r g B b d z) :
    PreBaseTipCovered r g b z d (fun _ _ => True) := by
  have hv := hclean.1
  refine preBaseTipCovered_iff.mpr ?_
  intro v i hvi hd hiz hne _
  have hcut : HonestCut r v i := ⟨hvi.1, hvi.2.1⟩
  obtain ⟨hfl, hrec⟩ := confirmedReadAtCut_record_or_floor r v i
  have hrec := hrec.resolve_left hne
  have hx := runExtends_of_honestCut hv hcut hrec
  set N := ((epbsSystem ep V).trace r).endCut d with hNdef
  have hNi : N ≤ i := batch_endCut_le_of_later hv hd
  have hbefore : ∀ k < N, evtTime r k ≤ d := fun k hk => evtTime_le_of_lt_endCut hv hk
  have hafter : ∀ k, N ≤ k → k < i → d < evtTime r k := fun k hNk hki => by
    by_contra hn
    exact absurd (event_lt_endCut (by have := hvi.1; omega) (not_lt.mp hn)) (not_lt.mpr hNk)
  rcases record_after hv (d := d) (z := z) (N := N) i hNi hvi.1 hiz hvi.2.1 hafter with
    heq | hconf
  · have hNle : r.2.cutTime N ≤ r.2.cutTime i := cutTime_le hv hNi hvi.1
    have hNcut : HonestCut r v N :=
      ⟨hNi.trans hvi.1, fun hf => hvi.2.1 (r.2.point.faultyAt_mono hNle hf)⟩
    have hBN : RunExtends r ⟨B.root, .pending⟩ (Reads.atCut r v N).node.ac.latestConfirmed := by
      rcases protectedPrefixAt_iff.mp (hkeep v (hready v i hvi hd hiz)) with hfloor | ⟨-, hBr, -⟩
      · rw [← heq]
        exact runExtends_trans (runExtends_trans (floor_mono hclean hNi hcut hfloor)
          (runExtends_of_honestCut hv hcut hfl)) hx
      · exact runExtends_of_honestCut hv hNcut hBr
    exact ⟨_, hS v N hNcut (hNle.trans hiz) hbefore hBN, heq ▸ hx⟩
  · obtain ⟨w, e, p, m, hm, hde, hez, hon, -⟩ := confRecord_iff.mp hconf
    exact ⟨_, healedQ_iff.mpr (Or.inr (confRecord_iff.mpr
      ⟨w, e, p, m, hm, lt_of_le_of_lt hbd hde, hez, hon, trivial⟩)), hx⟩

/-- **Named input (G4): the last record write at or before `d` above the opening leaves a source
lock on it.** A confirmation write of a record `x` extending `⟨B, PENDING⟩`, by a node honest
then, at an event at or before `d`, whose value is the node's record at the end of the event, has
a source lock of slot at least `slot(g) + 2` held at a cut by `z` whose target extends `x`: the
fast lock the optimistic write pushes on `x` (re-pushed by every later selection in the event),
or the regular write's fast lock. -/
def WrittenLockHeld (r : (epbsSystem ep V).Run) (g : Time) (B : Beacon (Fintype.card V))
    (d z : Time) : Prop :=
  ∀ v a (p : Nat) (en : LogEntry (Family.params (Reads.atCut r v a))) ℓ x,
    (eventLog r v a)[p]? = some en → en.cut = .ac ℓ → r.2.point.HonestAt v (evtTime r a) →
    evtTime r a ≤ d → Compat.RecordWrite en ℓ (evtTime r a) x →
    (Reads.atCut r v (a + 1)).node.ac.latestConfirmed = x → RunExtends r ⟨B.root, .pending⟩ x →
    ∃ l n, SourceLock r ((g / (4 * r.1.ΔAC)).toNat + 2) l n ∧ n ≤ r.2.events.length ∧
      r.2.cutTime n ≤ z ∧ RunExtends r x l.target

theorem writtenLockHeld_iff {g : Time} {B : Beacon (Fintype.card V)} {d z : Time} :
    WrittenLockHeld r g B d z ↔
      ∀ v a (p : Nat) (en : LogEntry (Family.params (Reads.atCut r v a))) ℓ x,
      (eventLog r v a)[p]? = some en → en.cut = .ac ℓ → r.2.point.HonestAt v (evtTime r a) →
      evtTime r a ≤ d → Compat.RecordWrite en ℓ (evtTime r a) x →
      (Reads.atCut r v (a + 1)).node.ac.latestConfirmed = x →
      RunExtends r ⟨B.root, .pending⟩ x →
      ∃ l n, SourceLock r ((g / (4 * r.1.ΔAC)).toNat + 2) l n ∧ n ≤ r.2.events.length ∧
        r.2.cutTime n ≤ z ∧ RunExtends r x l.target := Iff.rfl

/-- The writer of the record at a cut, with the record unchanged from the end of its event. -/
private theorem latestConfirmed_lastWriter (hv : (epbsSystem ep V).Valid r) (y : V) :
    ∀ i, (Reads.atCut r y i).node.ac.latestConfirmed = ⟨ep.genesisRoot, .pending⟩ ∨
      ∃ j < i, (Reads.atCut r y (j + 1)).node.ac.latestConfirmed =
          (Reads.atCut r y i).node.ac.latestConfirmed ∧
        ∃ (p : Nat) (e : LogEntry (Family.params (Reads.atCut r y j))),
          (eventLog r y j)[p]? = some e ∧ ∃ ℓ, e.cut = .ac ℓ ∧
            Compat.RecordWrite e ℓ (evtTime r j) (Reads.atCut r y i).node.ac.latestConfirmed := by
  intro i
  induction i with
  | zero => exact Or.inl rfl
  | succ j ih =>
    rcases Compat.lastWrite_atCut r hv y j with h | ⟨p, e, he, ℓ, hℓ, hw⟩
    · rw [h]
      rcases ih with h' | ⟨j', hj', hl, p, e, he, ℓ, hℓ, hw⟩
      · exact Or.inl h'
      · exact Or.inr ⟨j', by omega, hl, p, e, he, ℓ, hℓ, hw⟩
    · exact Or.inr ⟨j, Nat.lt_succ_self j, rfl, p, e, he, ℓ, hℓ, hw⟩

/-- **Named input (G4, regular writes): an honest majority for the opening at a regular
update above it.** At an honest node's tick at or before `d` that runs the regular update of
slot `s` and ends with a record extending `⟨B, PENDING⟩`, `B.slot ≤ s` and the update has an
honest strict majority with early support on `⟨B, PENDING⟩` (`RegularMajority`, the premises of
`regularLock_of_majority`; `regularInput_supporters` supplies the seats from the early HEADs). -/
def RegularWriteMajority (r : (epbsSystem ep V).Run) (B : Beacon (Fintype.card V)) (d : Time) :
    Prop :=
  ∀ v a t s, r.2.events[a]? = some (.tick v t) → r.2.point.HonestAt v t → t ≤ d →
    (Family.params (Reads.atCut r v a)).slot t = s + 1 →
    RunExtends r ⟨B.root, .pending⟩ (Reads.atCut r v (a + 1)).node.ac.latestConfirmed →
    B.slot ≤ s ∧ RegularMajority (Family.params (Reads.atCut r v a))
      (eraseState { (Reads.atCut r v a).node.ac with
        input := Blocks.encodeTxs (Model.mempool r.2.inbox v t) })
      (eraseFrame (Goldilocks.Node.frame (Reads.atCut r v a).node)) s ⟨B.root, .pending⟩

theorem regularWriteMajority_iff {B : Beacon (Fintype.card V)} {d : Time} :
    RegularWriteMajority r B d ↔
    ∀ v a t s, r.2.events[a]? = some (.tick v t) → r.2.point.HonestAt v t → t ≤ d →
      (Family.params (Reads.atCut r v a)).slot t = s + 1 →
      RunExtends r ⟨B.root, .pending⟩ (Reads.atCut r v (a + 1)).node.ac.latestConfirmed →
      B.slot ≤ s ∧ RegularMajority (Family.params (Reads.atCut r v a))
        (eraseState { (Reads.atCut r v a).node.ac with
          input := Blocks.encodeTxs (Model.mempool r.2.inbox v t) })
        (eraseFrame (Goldilocks.Node.frame (Reads.atCut r v a).node)) s ⟨B.root, .pending⟩ :=
  Iff.rfl

/-- **G4 for a regular write.** The last record write of `x ⪰ ⟨B, PENDING⟩` in an event at or
before `d`, by the regular disjunct of `RecordWrite`, leaves the fast lock `⟨x, s, fast⟩` at the
end of the event (`regular_write_held`), a source lock of the reset family (`s ≥ B.slot ≥ u`,
above the reset slot in a drained run). -/
theorem regularWrite_lockHeld (hv : (epbsSystem ep V).Valid r) {g aR z d : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z) {B : Beacon (Fintype.card V)} (hu : u ≤ B.slot)
    (hdz : d ≤ z) (hM : RegularWriteMajority r B d) {v : V} {a p : Nat}
    {en : LogEntry (Family.params (Reads.atCut r v a))}
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r v a)))} {x : Node}
    (he : (eventLog r v a)[p]? = some en) (hc : en.cut = .ac ℓ)
    (hva : r.2.point.HonestAt v (evtTime r a)) (had : evtTime r a ≤ d)
    (hreg : ∃ q ∈ en.acPost.tallies.take (en.acPost.tallies.length - en.acPre.tallies.length),
      q.kind = .regular ∧ q.frame = eraseFrame ℓ.frame ∧
      Confirmation.getConfirmation q.frame q.slot q.heads = some x ∧
      ¬ AC.veto (Family.params (Reads.atCut r v a)) (eraseState en.acPre) (eraseFrame ℓ.frame)
        (evtTime r a) x ∧
      ¬ Extends (eraseFrame ℓ.frame) x en.acPre.latestConfirmed)
    (hx : en.acPost.latestConfirmed = x)
    (hlast : (Reads.atCut r v (a + 1)).node.ac.latestConfirmed = x)
    (hBx : RunExtends r ⟨B.root, .pending⟩ x) :
    ∃ l n, SourceLock r ((g / (4 * r.1.ΔAC)).toNat + 2) l n ∧ n ≤ r.2.events.length ∧
      r.2.cutTime n ≤ z ∧ RunExtends r x l.target := by
  obtain ⟨hxb, hal, s, e, hlo, hl⟩ := regular_write_held (b := ⟨B.root, .pending⟩) (lo := B.slot)
    hv he hc hreg hx fun t s hev hs => by
      have hta : evtTime r a = t := by simp [evtTime, Model.Run.cutTime, hev, Model.Event.time]
      exact hM v a t s hev (hta ▸ hva) (hta ▸ had) hs (hlast ▸ hBx)
  have hσ := resetSlot_le_of_drained hD
  refine ⟨⟨⟨B.root, .pending⟩, s, true, e⟩, a + 1,
    sourceLock_iff.mpr (Or.inr ⟨hal, v, hva, hl, hσ.trans (hu.trans hlo)⟩), hal, had.trans hdz, ?_⟩
  obtain ⟨G0, hG0, -⟩ := hBx
  exact hxb ▸ ⟨G0, hG0, .refl⟩

/-- An honest block is at an honest cut. -/
private theorem honestBlock_highCut {T : Beacon (Fintype.card V)} (hT : T ∈ HonestBlocks r) :
    ∃ x i, i ≤ r.2.events.length ∧ r.2.point.HonestAt x (r.2.cutTime i) ∧
      T ∈ (Reads.atCut r x i).node.fg.tree := by
  obtain ⟨x, i, t, hi, ht0, hle, hx, hT⟩ := hT
  refine ⟨x, i, hi, fun hf => hx (r.2.point.faultyAt_mono ?_ hf), hT⟩
  rcases i with _ | i
  · exact ht0
  · exact hle i (Nat.lt_succ_self i)

set_option backward.isDefEq.respectTransparency false in
/-- **`BelowResetSource` in a drained run** from `WrittenLockHeld`: the record extending the
opening is not the genesis record (the reset seed is strictly below the opening,
`seed_below_proposal_of_drained`), so it was written at an event at or before `d`
(`latestConfirmed_writer`), and its source lock is high: the record's block is above the seed
(`height_lt_of_highAnchor`). -/
theorem belowResetSource_of_writtenLock [Nonempty V] (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z d : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z) {avail : PayloadId → Time → Prop}
    (hAdm : Relayed r avail) {i : Nat} {B : Beacon (Fintype.card V)}
    (hB : HonestProposal r i B) (hu : u ≤ B.slot) (hBz : slotStart r B.slot ≤ z)
    (hBH : B ∈ HonestBlocks r) (hW : WrittenLockHeld r g B d z) :
    BelowResetSource r g B d z := by
  intro v N hN hle hBx
  have hcoh := heldBlocks_coherent hv hnc
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    hcoh.1.mono honestBlocks_subset_held
  obtain ⟨X, hXH, hXh, hXB, hXne⟩ := seed_below_proposal_of_drained hv hnc hD hAdm hB hu hBz
  -- the record's block, above the opening
  obtain ⟨G0, -, hext⟩ := id hBx
  obtain ⟨T, hT, hTr, hBT⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, G0, ∅⟩) hinj hBH hext
  rcases latestConfirmed_lastWriter hv v N with hg | ⟨a, haN, hlast, p, en, he, ℓ, hc, hw⟩
  · -- the genesis record: its block is the genesis block, with no parent
    exfalso
    obtain ⟨w, k, hk, hwk, hTk⟩ := honestBlock_highCut hT
    have hreach := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r w k)).1
    have hstore := Goldilocks.Store.accepted_tree _ _ _ _ hreach
    have hTg : T = (Family.params (Reads.atCut r w k)).toParams.genesisBlock
        (epbsAC (Family.params (Reads.atCut r w k))).genesisPayload :=
      hstore.2.1.1 hTk hstore.2.2.1 (hTr.trans (by rw [hg]; rfl))
    have hpar : T.parent = none := by rw [hTg]; rfl
    have hroot : ∀ {Y : Beacon (Fintype.card V)},
        Goldilocks.Anc (HonestBlocks r) Y T → Y = T := by
      intro Y hY
      rcases hY.cases_tail with h | ⟨P, -, hPT⟩
      · exact h.symm
      · exact absurd (hpar.symm.trans hPT.2.2) (by simp)
    exact hXne ((hroot (hXB.trans hBT)).trans (hroot hBT).symm)
  have hNle : r.2.cutTime (a + 1) ≤ r.2.cutTime N := cutTime_le hv (by omega) hN.1
  have hva : r.2.point.HonestAt v (evtTime r a) :=
    fun hf => hN.2 (r.2.point.faultyAt_mono hNle hf)
  obtain ⟨l, n, hl, hn, hnz, hlx⟩ :=
    writtenLockHeld_iff.mp hW v a p en ℓ _ he hc hva (hle a haN) hw hlast hBx
  obtain ⟨G1, -, hext'⟩ := id hlx
  have hext'' : Extends ⟨HonestBlocks r, G1, ∅⟩
      ⟨T.root, (Reads.atCut r v N).node.ac.latestConfirmed.status⟩ l.target := by
    rw [hTr]; exact hext'
  obtain ⟨T', hT', hT'r, hTT'⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, G1, ∅⟩) hinj hT hext''
  obtain ⟨w, k, hk, hwk, hTk⟩ := honestBlock_highCut hT'
  have hhigh : HighAt r (resetHeight r g) l.target.root :=
    highAt_iff.mpr ⟨w, k, hk, hwk, T', hTk, hT'r,
      height_lt_of_highAnchor hv hnc hXH hXh ((hXB.trans hBT).trans hTT') hTk⟩
  exact refinedSourceOf_iff.mpr
    ⟨l, n, resetSources_iff.mpr ⟨highSourceLock_iff.mpr ⟨hl, hhigh⟩, hn, hnz⟩, hlx⟩

/-- A time after the reset snapshot is in a slot above the reset family's source slot. -/
private theorem resetSlot_lt_of_after {g t : Time} {L : Family.Local ep (Model.pubOf r.1)}
    (h : resetCut r g < t) : (g / (4 * r.1.ΔAC)).toNat + 3 ≤ (Family.params L).slot t := by
  let sp := Family.params L
  have hL : (0 : Time) < 4 * r.1.ΔAC := Int.mul_pos (by decide) r.1.ΔAC_pos
  let k : Nat := (max g 0 / (4 * r.1.ΔAC)).toNat + 3
  have hts : sp.ts k = resetCut r g := rfl
  have hd : 0 < sp.Δ := sp.toParams.hΔ
  have hk : sp.slot (sp.ts k) = k := by
    refine ProtocolBlocks.slot_of_mem sp k le_rfl ?_
    simp only [Goldilocks.AC.ACParams.ts, Nat.cast_add, Nat.cast_one]
    linarith only [hd]
  have h0 : 0 ≤ sp.ts k := by
    simp only [Goldilocks.AC.ACParams.ts]
    exact Int.mul_nonneg (Int.mul_nonneg (by decide) hd.le) (Int.natCast_nonneg _)
  have hmono := ProtocolBlocks.slot_mono sp h0 (hts ▸ h.le)
  rw [hk] at hmono
  have hgG := Int.toNat_le_toNat (Int.ediv_le_ediv hL (le_max_left g 0))
  change _ ≤ sp.slot t
  omega

/-- A confirmation output that is not a vetoed regular result: a regular result not vetoed in its
call, or a successful optimistic selection (`ConfirmedEvent` without the vetoed regular case). -/
def UnvetoedEvent (r : (epbsSystem ep V).Run) (v : V) (i p : Nat) (w : Node) : Prop :=
  ∃ e, (eventLog r v i)[p]? = some e ∧ ∃ ℓ, e.cut = .ac ℓ ∧
    ((∃ q ∈ e.acPost.tallies.take (e.acPost.tallies.length - e.acPre.tallies.length),
      q.kind = .regular ∧ Confirmation.getConfirmation q.frame q.slot q.heads = some w ∧
      ¬ AC.veto (Family.params (Reads.atCut r v i)) (eraseState e.acPre) (eraseFrame ℓ.frame)
        (evtTime r i) w) ∨
    let sp := Family.params (Reads.atCut r v i)
    let t := evtTime r i
    let Φ := eraseFrame ℓ.frame
    ∃ U, OptimisticInput e ℓ t U ∧ Confirmation.optimisticSelect sp Φ t
      (AC.joined sp U t) (AC.veto sp U Φ t) (U.headView Φ (sp.slot t) ⊤) = some w)

theorem unvetoedEvent_iff {v : V} {i p : Nat} {w : Node} : UnvetoedEvent r v i p w ↔
    ∃ e, (eventLog r v i)[p]? = some e ∧ ∃ ℓ, e.cut = .ac ℓ ∧
      ((∃ q ∈ e.acPost.tallies.take (e.acPost.tallies.length - e.acPre.tallies.length),
        q.kind = .regular ∧ Confirmation.getConfirmation q.frame q.slot q.heads = some w ∧
        ¬ AC.veto (Family.params (Reads.atCut r v i)) (eraseState e.acPre) (eraseFrame ℓ.frame)
          (evtTime r i) w) ∨
      let sp := Family.params (Reads.atCut r v i)
      let t := evtTime r i
      let Φ := eraseFrame ℓ.frame
      ∃ U, OptimisticInput e ℓ t U ∧ Confirmation.optimisticSelect sp Φ t
        (AC.joined sp U t) (AC.veto sp U Φ t) (U.headView Φ (sp.slot t) ⊤) = some w) :=
  Iff.rfl

/-- **Named input: an honest majority for a regular result after the reset.** At an honest
node's tick in `(resetCut, d]` whose regular update of slot `s` returns a high `w`, the update has
an honest strict majority with early support on `w` (`RegularMajority`). -/
def RegularResultMajority (r : (epbsSystem ep V).Run) (g d : Time) : Prop :=
  ∀ v a t s w, r.2.events[a]? = some (.tick v t) → r.2.point.HonestAt v t →
    resetCut r g < t → t ≤ d → (Family.params (Reads.atCut r v a)).slot t = s + 1 →
    HighAt r (resetHeight r g) w.root →
    (∃ p : Nat, ∃ e : LogEntry (Family.params (Reads.atCut r v a)),
      (eventLog r v a)[p]? = some e ∧ ∃ ℓ, e.cut = .ac ℓ ∧
      ∃ q ∈ e.acPost.tallies.take (e.acPost.tallies.length - e.acPre.tallies.length),
        q.kind = .regular ∧ Confirmation.getConfirmation q.frame q.slot q.heads = some w) →
    RegularMajority (Family.params (Reads.atCut r v a))
      (eraseState { (Reads.atCut r v a).node.ac with
        input := Blocks.encodeTxs (Model.mempool r.2.inbox v t) })
      (eraseFrame (Goldilocks.Node.frame (Reads.atCut r v a).node)) s w

theorem regularResultMajority_iff {g d : Time} : RegularResultMajority r g d ↔
    ∀ v a t s w, r.2.events[a]? = some (.tick v t) → r.2.point.HonestAt v t →
      resetCut r g < t → t ≤ d → (Family.params (Reads.atCut r v a)).slot t = s + 1 →
      HighAt r (resetHeight r g) w.root →
      (∃ p : Nat, ∃ e : LogEntry (Family.params (Reads.atCut r v a)),
      (eventLog r v a)[p]? = some e ∧ ∃ ℓ, e.cut = .ac ℓ ∧
        ∃ q ∈ e.acPost.tallies.take (e.acPost.tallies.length - e.acPre.tallies.length),
          q.kind = .regular ∧ Confirmation.getConfirmation q.frame q.slot q.heads = some w) →
      RegularMajority (Family.params (Reads.atCut r v a))
        (eraseState { (Reads.atCut r v a).node.ac with
          input := Blocks.encodeTxs (Model.mempool r.2.inbox v t) })
        (eraseFrame (Goldilocks.Node.frame (Reads.atCut r v a).node)) s w :=
  Iff.rfl

/-- **Named inputs for optimistic selections after the reset**: for an honest optimistic
selection of a high `w` at entry `p` of an event in `(resetCut, d]`, `SelectionStable` (later
selections of the event re-select `w`), `WriteDomain` (P2: off the slot's committee, `w` stays
in the domain), `DeadlineClip`, and `w`'s block in every later call frame of the event, from `p`
on. -/
def OptimisticSelectionInputs (r : (epbsSystem ep V).Run) (g d : Time) : Prop :=
  ∀ v i p w, r.2.point.HonestAt v (evtTime r i) → resetCut r g < evtTime r i →
    evtTime r i ≤ d → HighAt r (resetHeight r g) w.root →
    (∃ e, (eventLog r v i)[p]? = some e ∧ ∃ ℓ, e.cut = .ac ℓ ∧
      let sp := Family.params (Reads.atCut r v i)
      let t := evtTime r i
      let Φ := eraseFrame ℓ.frame
      ∃ U, OptimisticInput e ℓ t U ∧ Confirmation.optimisticSelect sp Φ t
        (AC.joined sp U t) (AC.veto sp U Φ t) (U.headView Φ (sp.slot t) ⊤) = some w) →
    SelectionStable r v i p w ∧ WriteDomain r v i p w ∧ DeadlineClip r v i p w ∧
      ∀ p' (e' : LogEntry (Family.params (Reads.atCut r v i))) ℓ', p ≤ p' →
        (eventLog r v i)[p']? = some e' → e'.cut = .ac ℓ' →
        ∃ X ∈ (eraseFrame ℓ'.frame).tree,
          (eraseFrame ℓ'.frame).Anc (eraseFrame ℓ'.frame).F X ∧ X.root = w.root

theorem optimisticSelectionInputs_iff {g d : Time} : OptimisticSelectionInputs r g d ↔
    ∀ v i p w, r.2.point.HonestAt v (evtTime r i) → resetCut r g < evtTime r i →
      evtTime r i ≤ d → HighAt r (resetHeight r g) w.root →
      (∃ e, (eventLog r v i)[p]? = some e ∧ ∃ ℓ, e.cut = .ac ℓ ∧
        let sp := Family.params (Reads.atCut r v i)
        let t := evtTime r i
        let Φ := eraseFrame ℓ.frame
        ∃ U, OptimisticInput e ℓ t U ∧ Confirmation.optimisticSelect sp Φ t
          (AC.joined sp U t) (AC.veto sp U Φ t) (U.headView Φ (sp.slot t) ⊤) = some w) →
      SelectionStable r v i p w ∧ WriteDomain r v i p w ∧ DeadlineClip r v i p w ∧
        ∀ p' (e' : LogEntry (Family.params (Reads.atCut r v i))) ℓ', p ≤ p' →
          (eventLog r v i)[p']? = some e' → e'.cut = .ac ℓ' →
          ∃ X ∈ (eraseFrame ℓ'.frame).tree,
            (eraseFrame ℓ'.frame).Anc (eraseFrame ℓ'.frame).F X ∧ X.root = w.root :=
  Iff.rfl

/-- **Every honest unvetoed confirmation of a high node after the reset is below a reset
source.** An `UnvetoedEvent` of `w` at an event in `(resetCut, d]` of a node honest then, with
`w`'s block above the reset height, has a source lock of the reset family held by `z` whose target
extends `w` (`RefinedSourceOf`). -/
def WrittenSourceLock (r : (epbsSystem ep V).Run) (g d z : Time) : Prop :=
  ∀ v i p w, r.2.point.HonestAt v (evtTime r i) → resetCut r g < evtTime r i →
    evtTime r i ≤ d → UnvetoedEvent r v i p w → HighAt r (resetHeight r g) w.root →
    RefinedSourceOf r (ResetSources r g z) w

theorem writtenSourceLock_iff {g d z : Time} : WrittenSourceLock r g d z ↔
    ∀ v i p w, r.2.point.HonestAt v (evtTime r i) → resetCut r g < evtTime r i →
      evtTime r i ≤ d → UnvetoedEvent r v i p w → HighAt r (resetHeight r g) w.root →
      RefinedSourceOf r (ResetSources r g z) w :=
  Iff.rfl

/-- An event with a logged entry is in the run. -/
private theorem lt_length_of_log {v : V} {i p : Nat}
    {e : LogEntry (Family.params (Reads.atCut r v i))} (he : (eventLog r v i)[p]? = some e) :
    i < r.2.events.length := by
  by_contra h
  have hn : r.2.events[i]? = none := List.getElem?_eq_none_iff.mpr (by omega)
  simp [eventLog, hn] at he

set_option backward.isDefEq.respectTransparency false in
/-- **`WrittenSourceLock` from its named inputs**: a regular result leaves its fast lock at the
end of its event (`regular_result_held`, from `RegularResultMajority`), an optimistic selection
leaves a fast lock on it (`optimistic_select_held`, from `OptimisticSelectionInputs`); both are
held at an honest cut by `d ≤ z`, of a slot above the reset family's. -/
theorem writtenSourceLock_of_parts (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g d z : Time} (hdz : d ≤ z)
    (hR : RegularResultMajority r g d) (hO : OptimisticSelectionInputs r g d) :
    WrittenSourceLock r g d z := by
  intro v i p w hva hres hd hU hH
  obtain ⟨e, he, ℓ, hc, hreg | hopt⟩ := hU
  · obtain ⟨q, hqm, hk, hq, hveto⟩ := hreg
    obtain ⟨hil, ex, hlo, hl⟩ := regular_result_held (lo := (g / (4 * r.1.ΔAC)).toNat + 2)
      hv he hc hqm hk hveto fun t s hev hs => by
        have hta : evtTime r i = t := by
          simp [evtTime, Model.Run.cutTime, hev, Model.Event.time]
        have hσ := resetSlot_lt_of_after (L := Reads.atCut r v i) (hta ▸ hres)
        exact ⟨by omega, hR v i t s w hev (hta ▸ hva) (hta ▸ hres) (hta ▸ hd) hs hH
          ⟨p, e, he, ℓ, hc, q, hqm, hk, hq⟩⟩
    refine refinedSourceOf_iff.mpr ⟨_, i + 1, resetSources_iff.mpr
      ⟨highSourceLock_iff.mpr ⟨sourceLock_iff.mpr (Or.inr ⟨hil, v, hva, hl, hlo⟩), hH⟩, hil,
        hd.trans hdz⟩, ?_⟩
    obtain ⟨x, k, hk, hxk, X, hX, hXr, -⟩ := highAt_iff.mp hH
    exact ⟨X, store_subset_honestBlocks hv hk hxk hX, .refl⟩
  · obtain ⟨U, hUi, hsel⟩ := hopt
    obtain ⟨hS, hD, hDC, hA⟩ := hO v i p w hva hres hd hH ⟨e, he, ℓ, hc, U, hUi, hsel⟩
    obtain ⟨l, hl, hf, hs, hxl, Y, hY, hYr⟩ :=
      optimistic_select_held hv hnc he hc hva hUi hsel hS hD hDC hA
    have hil := lt_length_of_log he
    have hσ := resetSlot_lt_of_after (L := Reads.atCut r v i) hres
    have hHl : HighAt r (resetHeight r g) l.target.root :=
      highAt_of_runExtends hv hnc hH (s := w.status) (y := l.target) (by cases w; exact hxl)
        hil hva ⟨Y, hY, hYr⟩
    exact refinedSourceOf_iff.mpr ⟨l, i + 1, resetSources_iff.mpr
      ⟨highSourceLock_iff.mpr ⟨sourceLock_iff.mpr (Or.inr ⟨hil, v, hva, hl, by omega⟩),
        hHl⟩, hil, hd.trans hdz⟩, hxl⟩

/-- An `UnvetoedEvent` of `w` with its confirmation slot `m`: the regular tally's slot, or the
slot of an optimistic selection's time. -/
def UnvetoedEventAt (r : (epbsSystem ep V).Run) (v : V) (i p : Nat) (w : Node) (m : Nat) :
    Prop :=
  ∃ e, (eventLog r v i)[p]? = some e ∧ ∃ ℓ, e.cut = .ac ℓ ∧
    ((∃ q ∈ e.acPost.tallies.take (e.acPost.tallies.length - e.acPre.tallies.length),
      q.kind = .regular ∧ Confirmation.getConfirmation q.frame q.slot q.heads = some w ∧
      ¬ AC.veto (Family.params (Reads.atCut r v i)) (eraseState e.acPre) (eraseFrame ℓ.frame)
        (evtTime r i) w ∧ q.slot = m) ∨
    let sp := Family.params (Reads.atCut r v i)
    let t := evtTime r i
    let Φ := eraseFrame ℓ.frame
    sp.slot t = m ∧ ∃ U, OptimisticInput e ℓ t U ∧ Confirmation.optimisticSelect sp Φ t
      (AC.joined sp U t) (AC.veto sp U Φ t) (U.headView Φ (sp.slot t) ⊤) = some w)

theorem unvetoedEventAt_iff {v : V} {i p : Nat} {w : Node} {m : Nat} :
    UnvetoedEventAt r v i p w m ↔
    ∃ e, (eventLog r v i)[p]? = some e ∧ ∃ ℓ, e.cut = .ac ℓ ∧
      ((∃ q ∈ e.acPost.tallies.take (e.acPost.tallies.length - e.acPre.tallies.length),
        q.kind = .regular ∧ Confirmation.getConfirmation q.frame q.slot q.heads = some w ∧
        ¬ AC.veto (Family.params (Reads.atCut r v i)) (eraseState e.acPre) (eraseFrame ℓ.frame)
          (evtTime r i) w ∧ q.slot = m) ∨
      let sp := Family.params (Reads.atCut r v i)
      let t := evtTime r i
      let Φ := eraseFrame ℓ.frame
      sp.slot t = m ∧ ∃ U, OptimisticInput e ℓ t U ∧ Confirmation.optimisticSelect sp Φ t
        (AC.joined sp U t) (AC.veto sp U Φ t) (U.headView Φ (sp.slot t) ⊤) = some w) :=
  Iff.rfl

set_option backward.isDefEq.respectTransparency false in
/-- **The reset source of a confirmation is its own fast lock, of its slot.** Under the named
inputs of `writtenSourceLock_of_parts`, an honest unvetoed confirmation of a high `w` of slot `m`
at an event in `(resetCut, d]` has a reset source above `w` of slot at most `m`: the fast lock
`⟨w, m, fast⟩` the confirmation installs. -/
theorem writtenSourceLockAt_of_parts (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g d z : Time} (hdz : d ≤ z)
    (hR : RegularResultMajority r g d) (hO : OptimisticSelectionInputs r g d)
    {v : V} {i p : Nat} {w : Node} {m : Nat} (hva : r.2.point.HonestAt v (evtTime r i))
    (hres : resetCut r g < evtTime r i) (hd : evtTime r i ≤ d)
    (hU : UnvetoedEventAt r v i p w m) (hH : HighAt r (resetHeight r g) w.root) :
    ∃ l n, ResetSources r g z l n ∧ RunExtends r w l.target ∧ l.slot ≤ m := by
  obtain ⟨x, k, hk, hxk, X, hX, hXr, -⟩ := highAt_iff.mp hH
  have hext : RunExtends r w w := ⟨X, store_subset_honestBlocks hv hk hxk hX, .refl⟩
  obtain ⟨e, he, ℓ, hc, hreg | ⟨hm, hopt⟩⟩ := hU
  · obtain ⟨q, hqm, hk', hq, hveto, rfl⟩ := hreg
    obtain ⟨hil, ex, hlo, hl⟩ := regular_result_held (lo := (g / (4 * r.1.ΔAC)).toNat + 2)
      hv he hc hqm hk' hveto fun t s hev hs => by
        have hta : evtTime r i = t := by
          simp [evtTime, Model.Run.cutTime, hev, Model.Event.time]
        have hσ := resetSlot_lt_of_after (L := Reads.atCut r v i) (hta ▸ hres)
        exact ⟨by omega, hR v i t s w hev (hta ▸ hva) (hta ▸ hres) (hta ▸ hd) hs hH
          ⟨p, e, he, ℓ, hc, q, hqm, hk', hq⟩⟩
    exact ⟨_, i + 1, resetSources_iff.mpr
      ⟨highSourceLock_iff.mpr ⟨sourceLock_iff.mpr (Or.inr ⟨hil, v, hva, hl, hlo⟩), hH⟩, hil,
        hd.trans hdz⟩, hext, le_rfl⟩
  · obtain ⟨U, hUi, hsel⟩ := hopt
    obtain ⟨hS, hD, hDC, hA⟩ := hO v i p w hva hres hd hH ⟨e, he, ℓ, hc, U, hUi, hsel⟩
    obtain ⟨l, hl, hf, hs, hxl, Y, hY, hYr⟩ :=
      optimistic_select_held hv hnc he hc hva hUi hsel hS hD hDC hA
    have hil := lt_length_of_log he
    have hσ := resetSlot_lt_of_after (L := Reads.atCut r v i) hres
    have hHl : HighAt r (resetHeight r g) l.target.root :=
      highAt_of_runExtends hv hnc hH (s := w.status) (y := l.target) (by cases w; exact hxl)
        hil hva ⟨Y, hY, hYr⟩
    exact ⟨l, i + 1, resetSources_iff.mpr
      ⟨highSourceLock_iff.mpr ⟨sourceLock_iff.mpr (Or.inr ⟨hil, v, hva, hl, by omega⟩),
        hHl⟩, hil, hd.trans hdz⟩, hxl, hs.trans_le hm.le⟩

/-- A time in a slot at or after a drained slot is after the reset snapshot. -/
private theorem after_resetCut_of_drained {g aR z t : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z) {L : Family.Local ep (Model.pubOf r.1)} (ht : 0 ≤ t)
    (hs : u ≤ (Family.params L).slot t) : resetCut r g < t := by
  have hL : (0 : Time) < 4 * r.1.ΔAC := Int.mul_pos (by decide) r.1.ΔAC_pos
  have ha : resetCut r g ≤ aR := by
    obtain ⟨y, i, att, hy, signed, height, time⟩ := hD.2.2.2.1.2.1.1
    by_contra! hle
    have ht' := time ▸ hle
    rw [max_eq_left ht'.le] at hy
    have hh := signed_height_le_at_resetCut hy signed ht'.le
    omega
  have hdr : drainTime ep r aR ≤ u := hD.2.2.2.2.1
  unfold drainTime at hdr
  have hdiv : ((max g 0 / (4 * r.1.ΔAC)).toNat + 3 : Nat) ≤ aR / (4 * r.1.ΔAC) :=
    (Int.le_ediv_iff_mul_le hL).2 (by rw [mul_comm]; exact ha)
  have h2 : (max g 0 / (4 * r.1.ΔAC)).toNat + 3 ≤ (aR / (4 * r.1.ΔAC)).toNat := by
    have := Int.toNat_le_toNat hdiv
    rwa [Int.toNat_natCast] at this
  have hse : ((Family.params L).slot t : Int) = t / (4 * r.1.ΔAC) :=
    ProtocolBlocks.slot_eq (Family.params L) ht
  have hsu : ((max g 0 / (4 * r.1.ΔAC)).toNat + 4 : Nat) ≤ t / (4 * r.1.ΔAC) := by
    have hn : (max g 0 / (4 * r.1.ΔAC)).toNat + 4 ≤ (Family.params L).slot t := by omega
    rw [← hse]; exact_mod_cast hn
  have hmul := (Int.le_ediv_iff_mul_le hL).1 hsu
  change 4 * r.1.ΔAC * (((max g 0 / (4 * r.1.ΔAC)).toNat + 3 : Nat) : Time) < t
  push_cast at hmul ⊢
  nlinarith [r.1.ΔAC_pos]

/-- **A confirmation of a node above the opening comes after the reset snapshot**: its candidate
block is in the call's store, hence of a slot at most the event's, and it descends from the
opening, of a slot at least the drained one. -/
private theorem write_after_resetCut (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z) {B T : Beacon (Fintype.card V)} (hu : u ≤ B.slot)
    (hT : T ∈ HonestBlocks r) (hBT : Goldilocks.Anc (HonestBlocks r) B T) {v : V} {a p : Nat}
    {en : LogEntry (Family.params (Reads.atCut r v a))}
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r v a)))} {s : Nat} {x : Node}
    (he : (eventLog r v a)[p]? = some en) (hc : en.cut = .ac ℓ)
    (hva : r.2.point.HonestAt v (evtTime r a)) (hTr : T.root = x.root)
    (hcand : Confirmation.Candidate (eraseFrame ℓ.frame) s x) : resetCut r g < evtTime r a := by
  have hinj := (heldBlocks_coherent hv hnc).1.mono (honestBlocks_subset_held (r := r))
  have hgeo {P Q : Beacon (Fintype.card V)} (h : Goldilocks.ParentIn (HonestBlocks r) P Q) :
      P.slot < Q.slot := by
    rcases honestChildBinds_iff.mp (honestChildBinds hv hnc) P h.1 Q h.2.1 h.2.2 with h | h <;>
      exact h.2.1
  have hal := lt_length_of_log he
  obtain ⟨C, hC, -, hCr, -⟩ := hcand
  obtain ⟨C0, hC0, rfl⟩ := hC
  rw [acCall_frame_eq_replay he hc] at hC0
  have hC0s := (fgBeforeCall_tree_bounds (r := r) v a p).2 hC0.1
  have hC0H := store_subset_honestBlocks hv (k := a + 1) hal hva hC0s
  have hCT : C0 = T := hinj hC0H hT (hCr.trans hTr.symm)
  have hslot := store_slot_le hv v (m := a) hal le_rfl (hCT ▸ hC0s)
  have hBTs := slot_le_of_frame_anc (Φ := ⟨HonestBlocks r, B, ∅⟩) hgeo hBT
  have h0 : 0 ≤ evtTime r a := (hv.in_horizon _ (List.getElem_mem hal)).1.trans_eq
    (Family.evtTime_of (List.getElem?_eq_getElem hal)).symm
  exact after_resetCut_of_drained (L := Reads.atCut r v (a + 1)) hD h0 (by omega)

/-- **A confirmation of a node above the opening is at or after the opening's slot start**: its
candidate block is in the call's store, hence of a slot at most the event's, and it descends from
the opening. -/
private theorem write_after_opening (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {B T : Beacon (Fintype.card V)}
    (hT : T ∈ HonestBlocks r) (hBT : Goldilocks.Anc (HonestBlocks r) B T) {v : V} {a p : Nat}
    {en : LogEntry (Family.params (Reads.atCut r v a))}
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r v a)))} {s : Nat} {x : Node}
    (he : (eventLog r v a)[p]? = some en) (hc : en.cut = .ac ℓ)
    (hva : r.2.point.HonestAt v (evtTime r a)) (hTr : T.root = x.root)
    (hcand : Confirmation.Candidate (eraseFrame ℓ.frame) s x) :
    slotStart r B.slot ≤ evtTime r a := by
  have hinj := (heldBlocks_coherent hv hnc).1.mono (honestBlocks_subset_held (r := r))
  have hgeo {P Q : Beacon (Fintype.card V)} (h : Goldilocks.ParentIn (HonestBlocks r) P Q) :
      P.slot < Q.slot := by
    rcases honestChildBinds_iff.mp (honestChildBinds hv hnc) P h.1 Q h.2.1 h.2.2 with h | h <;>
      exact h.2.1
  have hal := lt_length_of_log he
  obtain ⟨C, hC, -, hCr, -⟩ := hcand
  obtain ⟨C0, hC0, rfl⟩ := hC
  rw [acCall_frame_eq_replay he hc] at hC0
  have hC0s := (fgBeforeCall_tree_bounds (r := r) v a p).2 hC0.1
  have hC0H := store_subset_honestBlocks hv (k := a + 1) hal hva hC0s
  have hCT : C0 = T := hinj hC0H hT (hCr.trans hTr.symm)
  have hslot := store_slot_le hv v (m := a) hal le_rfl (hCT ▸ hC0s)
  have hBTs := slot_le_of_frame_anc (Φ := ⟨HonestBlocks r, B, ∅⟩) hgeo hBT
  have h0 : 0 ≤ evtTime r a := (hv.in_horizon _ (List.getElem_mem hal)).1.trans_eq
    (Family.evtTime_of (List.getElem?_eq_getElem hal)).symm
  exact (ProtocolBlocks.ts_le_iff_le_slot (Family.params (Reads.atCut r v (a + 1))) h0 _).mpr
    (by exact_mod_cast (show B.slot ≤ _ by omega))

set_option backward.isDefEq.respectTransparency false in
/-- **`PreRecordCovered` in a drained run, from the base `ts(B.slot) - 1`**: the genesis record is
below the reader's floor, hence below a reset source (`floor_refinedSource`); a written record
extending `⟨B, PENDING⟩` is a confirmation output of its writer at or after the opening's slot
start (`write_after_opening`), by the cut. -/
theorem preRecordCovered_of_drained (hv : (epbsSystem ep V).Valid r) [Nonempty V]
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z d : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z) {B : Beacon (Fintype.card V)}
    (hBH : B ∈ HonestBlocks r) : PreRecordCovered r g B (slotStart r B.slot - 1) d z := by
  intro v N hN hNz hbefore hBx
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    (heldBlocks_coherent hv hnc).1.mono honestBlocks_subset_held
  refine healedQ_iff.mpr ?_
  rcases Compat.latestConfirmed_writer r hv v N with hg | ⟨a, haN, p, en, he, ℓ, hc, hw⟩
  · left
    have hF := (blockCorrespondence_iff.mp (blockCorrespondence_atCut r v N)).2.2.2
    obtain ⟨l, n, hl, hFl⟩ := effSourceOf_iff.mp (floor_refinedSource hv hnc hD hN.1 hN.2 hNz)
    have hr := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r v N)).1
    have hacc := Goldilocks.Store.accepted_tree _ _ _ _ hr
    have hsub := store_subset_honestBlocks hv hN.1 hN.2
    have hgF := runExtends_pending_of_anc (honestChildBinds hv hnc) (hsub hacc.2.2.1)
      ((hacc.2.2.2 _ hF).mono hsub) .pending
    rw [hg]
    exact effSourceOf_iff.mpr ⟨l, n, hl, runExtends_trans hgF hFl⟩
  · right
    obtain ⟨G0, -, hext⟩ := id hBx
    obtain ⟨T, hT, hTr, hBT⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, G0, ∅⟩) hinj hBH hext
    have hat : evtTime r a ≤ r.2.cutTime N := cutTime_le hv (by omega) hN.1
    have hva : r.2.point.HonestAt v (evtTime r a) :=
      fun hf => hN.2 (r.2.point.faultyAt_mono hat hf)
    obtain ⟨m, hm⟩ := confirmedEventAt_of_write he hc hw
    have hcand : ∃ s, Confirmation.Candidate (eraseFrame ℓ.frame) s
        (Reads.atCut r v N).node.ac.latestConfirmed := by
      obtain ⟨-, hopt | hreg⟩ := Compat.recordWrite_iff.mp hw
      · obtain ⟨U, hUi, hsel, -⟩ := hopt
        refine ⟨(Family.params (Reads.atCut r v a)).slot (evtTime r a), ?_⟩
        have h := hsel
        unfold Confirmation.optimisticSelect at h
        dsimp only at h
        split at h
        · exact (Confirmation.deepest_spec h).1.1
        · cases h
      · obtain ⟨q, hq, hk', hqf, hconf, hveto, -⟩ := hreg
        refine ⟨q.slot, ?_⟩
        have h := (Confirmation.deepest_spec hconf).1.1
        rwa [hqf] at h
    obtain ⟨s, hcand⟩ := hcand
    have hge := write_after_opening hv hnc hT hBT he hc hva hTr hcand
    exact confRecord_iff.mpr ⟨v, a, p, m, hm, by linarith, hat.trans hNz, hva, trivial⟩

/-- **`PreBaseTipCovered` in a drained run at the base `ts(B.slot) - 1`**
(`preBaseTipCovered_of_parts`, `preRecordCovered_of_drained`). -/
theorem preBaseTipCovered_of_drained [Nonempty V] (hclean : CleanRun r) {g aR z : Time}
    {u : Nat} (hD : DrainedAt ep r g aR u z) {B : Beacon (Fintype.card V)}
    (hBH : B ∈ HonestBlocks r)
    (hkeep : ∀ y, ReadyRead ep r y (slotStart r B.slot + 6 * r.1.ΔAC) →
      ProtectedPrefixAt r y (((epbsSystem ep V).trace r).endCut
        (slotStart r B.slot + 6 * r.1.ΔAC)) ⟨B.root, .pending⟩)
    (hready : ReadyAtOpening r (slotStart r B.slot + 6 * r.1.ΔAC) z) :
    PreBaseTipCovered r g (slotStart r B.slot - 1) z (slotStart r B.slot + 6 * r.1.ΔAC)
      (fun _ _ => True) :=
  preBaseTipCovered_of_parts hclean hkeep hready (by linarith only [r.1.ΔAC_pos])
    (preRecordCovered_of_drained hclean.1 hclean.2 hD hBH)

set_option backward.isDefEq.respectTransparency false in
/-- **`WrittenLockHeld` from `WrittenSourceLock`** in a run drained at `u ≤ B.slot`: a record write
of `x ⪰ ⟨B, PENDING⟩` is an unvetoed confirmation (`RecordWrite`'s regular disjunct is not
vetoed), `x`'s block is above the reset seed (`seed_below_proposal_of_drained`), and the write
is after the reset snapshot (`write_after_resetCut`). -/
theorem writtenLockHeld_of_source [Nonempty V] (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z d : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z) {avail : PayloadId → Time → Prop}
    (hAdm : Relayed r avail) {i : Nat} {B : Beacon (Fintype.card V)}
    (hB : HonestProposal r i B) (hu : u ≤ B.slot) (hBz : slotStart r B.slot ≤ z)
    (hBH : B ∈ HonestBlocks r) (hW : WrittenSourceLock r g d z) : WrittenLockHeld r g B d z := by
  intro v a p en ℓ x he hc hva had hw _ hBx
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    (heldBlocks_coherent hv hnc).1.mono honestBlocks_subset_held
  obtain ⟨X, hXH, hXh, hXB, -⟩ := seed_below_proposal_of_drained hv hnc hD hAdm hB hu hBz
  obtain ⟨G0, -, hext⟩ := id hBx
  obtain ⟨T, hT, hTr, hBT⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, G0, ∅⟩) hinj hBH hext
  obtain ⟨w, k, hk, hwk, hTk⟩ := honestBlock_highCut hT
  have hH : HighAt r (resetHeight r g) x.root :=
    highAt_iff.mpr ⟨w, k, hk, hwk, T, hTk, hTr,
      height_lt_of_highAnchor hv hnc hXH hXh (hXB.trans hBT) hTk⟩
  obtain ⟨-, hopt | hreg⟩ := Compat.recordWrite_iff.mp hw
  · obtain ⟨U, hUi, hsel, -⟩ := hopt
    have hcand : Confirmation.Candidate (eraseFrame ℓ.frame)
        ((Family.params (Reads.atCut r v a)).slot (evtTime r a)) x := by
      have h := hsel
      unfold Confirmation.optimisticSelect at h
      dsimp only at h
      split at h
      · exact (Confirmation.deepest_spec h).1.1
      · cases h
    have hres := write_after_resetCut hv hnc hD hu hT hBT he hc hva hTr hcand
    obtain ⟨l, n, hl, hrx⟩ := refinedSourceOf_iff.mp
      (hW v a p x hva hres had ⟨en, he, ℓ, hc, Or.inr ⟨U, hUi, hsel⟩⟩ hH)
    obtain ⟨hls, hn, hnz⟩ := resetSources_iff.mp hl
    exact ⟨l, n, (highSourceLock_iff.mp hls).1, hn, hnz, hrx⟩
  · obtain ⟨q, hq, hk', hqf, hconf, hveto, -⟩ := hreg
    have hcand : Confirmation.Candidate (eraseFrame ℓ.frame) q.slot x := by
      have h := (Confirmation.deepest_spec hconf).1.1
      rwa [hqf] at h
    have hres := write_after_resetCut hv hnc hD hu hT hBT he hc hva hTr hcand
    obtain ⟨l, n, hl, hrx⟩ := refinedSourceOf_iff.mp
      (hW v a p x hva hres had ⟨en, he, ℓ, hc, Or.inl ⟨q, hq, hk', hconf, hveto⟩⟩ hH)
    obtain ⟨hls, hn, hnz⟩ := resetSources_iff.mp hl
    exact ⟨l, n, (highSourceLock_iff.mp hls).1, hn, hnz, hrx⟩

end Consensus.EpbsGoldilocks

end
