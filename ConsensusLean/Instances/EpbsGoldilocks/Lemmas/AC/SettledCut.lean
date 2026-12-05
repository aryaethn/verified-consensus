module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.SettledRun
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.Reads
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.OwnHeadProvenance
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.BuilderRelease
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Provenance.Attest

/-! # Empty outboxes at every cut

Every node of an ePBS run has an empty outbox at every event cut, and its release step is quiet
there: an event ends final (`tick_final`, `deliver_final`), a restart empties the outbox and the
HEAD pool, and a quiet release stays quiet at a later clock (in the same slot eligibility only
shrinks; in a later slot the node holds no block of that slot). -/

public section

namespace Consensus.EpbsGoldilocks.Family

open Wire Model

variable {ep : EpbsParams} {p : Model.Public}

/-! ## Quiet releases at a later clock -/

theorem params_slot_mono (L : Local ep p) {t u : Time} (h : t ≤ u) :
    (params L).slot t ≤ (params L).slot u := by
  change (params L).toParams.slotOf t ≤ (params L).toParams.slotOf u
  unfold Goldilocks.Params.slotOf
  exact Nat.findGreatest_mono (fun _ hs => hs.trans h) (Int.toNat_le_toNat h)

/-- **A release is quiet** when the node holds no non-genesis block of the clock's slot. -/
theorem quiet_of_noBlock {L : Local ep p}
    (h : ∀ e ∈ L.node.ac.blocks, e.1.slot = (params L).slot L.time → e.1.parent = none) :
    QuietRelease L := by
  classical
  rw [quietRelease_iff]
  unfold Family.release
  dsimp only
  split
  · rfl
  · rename_i B hB
    exfalso
    split at hB
    · cases hB
    obtain ⟨hm1, hm2⟩ := List.mem_filter.mp (List.mem_of_find?_eq_some hB)
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm1
    simp only [Bool.and_eq_true, beq_iff_eq] at hm2
    obtain ⟨⟨-, hs⟩, hp⟩ := hm2
    rw [h e he hs] at hp
    cases hp

/-- **A quiet release stays quiet in the same slot** at a later clock, with the same bids, blocks
and fewer HEAD supporters. -/
theorem QuietRelease.later_same {L U : Local ep p} (h : QuietRelease L) (hk : U.key = L.key)
    (ht : L.time ≤ U.time) (hs : (params U).slot U.time = (params L).slot L.time)
    (hrel : U.released = L.released) (hoff : U.offered = L.offered)
    (hres : U.reservations = L.reservations) (hblk : U.node.ac.blocks = L.node.ac.blocks)
    (hsupp : (U.node.ac.headView (Goldilocks.Node.frame U.node) ((params L).slot L.time)
        ⊤).support ⊆
      (L.node.ac.headView (Goldilocks.Node.frame L.node) ((params L).slot L.time) ⊤).support) :
    QuietRelease U := by
  classical
  rw [quietRelease_iff] at h ⊢
  unfold Family.release at h ⊢
  dsimp only at h ⊢
  rw [hs, hblk, hk, hrel, hoff, hres]
  split
  · rfl
  · rename_i B hB
    exfalso
    split at h
    · rename_i hn
      split at hB
      · cases hB
      split at hn
      · contradiction
      have hm := List.mem_of_find?_eq_some hB
      have he := List.find?_some hB
      refine List.find?_eq_none.mp hn B hm ?_
      simp only [decide_eq_true_eq] at he ⊢
      split_ifs at he ⊢ with hp hea
      · exact he
      · exact ⟨he.1, he.2⟩
      · refine ⟨he.1, ht.trans he.2.1, he.2.2.trans ?_⟩
        exact Finset.card_le_card (Finset.image_subset_image (Finset.filter_subset_filter _ hsupp))
    · have := congrArg List.length h
      simp at this

/-- **A quiet release stays quiet at a later clock**, with the same bids and blocks, fewer HEAD
supporters in the same slot, and held blocks of slot at most the earlier clock's. -/
theorem QuietRelease.later {L U : Local ep p} (h : QuietRelease L) (hk : U.key = L.key)
    (ht : L.time ≤ U.time) (hrel : U.released = L.released) (hoff : U.offered = L.offered)
    (hres : U.reservations = L.reservations) (hblk : U.node.ac.blocks = L.node.ac.blocks)
    (hsupp : (params U).slot U.time = (params L).slot L.time →
      (U.node.ac.headView (Goldilocks.Node.frame U.node) ((params L).slot L.time) ⊤).support ⊆
        (L.node.ac.headView (Goldilocks.Node.frame L.node) ((params L).slot L.time) ⊤).support)
    (hB : ∀ e ∈ L.node.ac.blocks, e.1.slot ≤ (params L).slot L.time) :
    QuietRelease U := by
  rcases (params_slot_mono L ht).lt_or_eq with hlt | heq
  · refine quiet_of_noBlock fun e he hs => ?_
    rw [hblk] at he
    have := hB e he
    change e.1.slot = (params L).slot U.time at hs
    exfalso
    omega
  · exact h.later_same hk ht heq.symm hrel hoff hres hblk (hsupp heq.symm)

/-- Held blocks have slot at most the lock-slot bound. -/
theorem blocks_slot_le {L : Local ep p} {c : Nat} (hh : Headers L)
    (hl : AC.LockSlot (sp := params L) c L.node) : ∀ e ∈ L.node.ac.blocks, e.1.slot ≤ c := by
  intro e he
  obtain ⟨-, -, D, hD, hDe⟩ := (headers_iff L).mp hh e he
  have hDr : D.root = e.1.root := by rw [← hDe]; rfl
  have hDt : D ∈ L.node.fg.tree := by
    change L.node.fg.blocks D.root = some D; rw [hDr]; exact hD
  rw [← hDe]
  exact (AC.lockSlot_iff.mp hl).1 D hDt

theorem lockSlot_mono {sp : Goldilocks.AC.ACParams} {c c' : Nat}
    {nd : Goldilocks.NodeState (epbsAC sp)} (h : AC.LockSlot c nd) (hc : c ≤ c') :
    AC.LockSlot c' nd := by
  obtain ⟨hT, hL⟩ := AC.lockSlot_iff.mp h
  refine AC.lockSlot_iff.mpr ⟨fun B hB => (hT B hB).trans hc, fun l hl => ?_⟩
  obtain ⟨h1, h2⟩ := hL l hl
  exact ⟨h1.trans hc, fun hp => (h2 hp).imp fun X hX => ⟨hX.1, hX.2.1, lt_of_lt_of_le hX.2.2 hc⟩⟩

theorem PendSlot.later {L U : Local ep p} (h : PendSlot L) (hp : U.pending ⊆ L.pending)
    (ht : L.time ≤ U.time) : PendSlot U := pendSlot_iff.mpr fun e he i hi =>
  (pendSlot_iff.mp h e (hp he) i hi).trans (params_slot_mono L ht)

/-! ## The cut invariant -/

/-- The state of a node at an event cut: an empty outbox, a quiet release, deferred items not
above the clock's slot, and the lock-slot bound at the clock's slot. -/
def CutOK (L : Local ep p) : Prop :=
  L.outbox = [] ∧ QuietRelease L ∧ PendSlot L ∧
    AC.LockSlot (sp := params L) ((params L).slot L.time) L.node ∧ MsgFwd L

theorem cutOK_iff {L : Local ep p} : CutOK L ↔ L.outbox = [] ∧ QuietRelease L ∧ PendSlot L ∧
    AC.LockSlot (sp := params L) ((params L).slot L.time) L.node ∧ MsgFwd L := Iff.rfl

/-- The clock-moved state of a cut state is quiet and its deferred items stay in slot. -/
theorem CutOK.at_time {L : Local ep p} (h : CutOK L) (hh : Headers L) {t : Time}
    (ht : L.time ≤ t) :
    QuietRelease { L with time := t } ∧ PendSlot { L with time := t } ∧
      AC.LockSlot (sp := params L) ((params L).slot t) L.node := by
  obtain ⟨-, hq, hps, hl, -⟩ := cutOK_iff.mp h
  refine ⟨hq.later rfl ht rfl rfl rfl rfl (fun hs => ?_) (blocks_slot_le hh hl),
    hps.later (fun _ h => h) ht, lockSlot_mono hl (params_slot_mono L ht)⟩
  change (params L).slot t = (params L).slot L.time at hs
  exact subset_rfl

/-- Deferred items stay in slot through every act at a clock not after `t`, ending at `t` if it
receives. -/
theorem act_pendSlot {L : Local ep p} {t : Time} (h : PendSlot L ∧ L.time ≤ t) (d : Duty)
    (hd : ∀ t', d = .receive t' → t' = t) :
    PendSlot (act L d).1 ∧ (act L d).1.time ≤ t := by
  classical
  have htime := (Prod.mk.inj (act_key_time L d)).2
  have hT : (act L d).1.time ≤ t := by
    rw [htime]
    cases d with
    | receive t' => exact (hd t' rfl).le
    | _ => exact h.2
  refine ⟨?_, hT⟩
  cases d with
  | receive t' =>
    obtain rfl := hd t' rfl
    let f := fun (U : Local ep p) (e : Object p.n × List (Item p.n × Nat)) => process U e.1 e.2
    let S : Local ep p := {L with time := t', inbox := []}
    have hS : PendSlot S := h.1.later (fun _ h => h) h.2
    have hF : PendSlot (L.inbox.foldl f S) :=
      List.foldlRecOn (motive := PendSlot) _ _ hS fun U hU e _ => process_pendSlot hU _ _
    exact hF.of_sub (fun _ h => h) rfl
  | tick t' => exact h.1.of_sub (fun x hx => hx) rfl
  | release =>
    exact (release_pendSlot h.1).of_sub (fun x hx => hx) rfl
  | retry =>
    exact (retry_pendSlot _ h.1).of_sub (fun x hx => hx) rfl
  | propose s =>
    refine h.1.of_sub ?_ htime
    simp only [Family.act]; split <;> exact fun x hx => hx
  | offer s =>
    refine h.1.of_sub ?_ htime
    simp only [Family.act]; split <;> exact fun x hx => hx
  | attest =>
    refine h.1.of_sub ?_ htime
    have := (attest_flags L).2.1
    rw [this]

theorem record_pendSlot {L : Local ep p} {t : Time} (h : PendSlot L ∧ L.time ≤ t) (o : Object p.n)
    (ds : List (Item p.n × Nat)) : PendSlot (recordOwn L o ds) ∧ (recordOwn L o ds).time ≤ t :=
  ⟨recordOwn_pendSlot h.1 o ds, (Prod.mk.inj (recordOwn_key_time L o ds)).2 ▸ h.2⟩

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **The cut invariant at every cut.** -/
theorem cutOK_atCut (r : (epbsSystem ep V).Run) (hv : (epbsSystem ep V).Valid r) (v : V)
    (i : Nat) : CutOK (Reads.atCut r v i) := by
  induction i with
  | zero =>
    refine cutOK_iff.mpr ⟨rfl, quiet_of_noBlock (fun e he _ => ?_),
      pendSlot_iff.mpr (fun e he => by cases he), AC.lockSlot_init _ _ rfl,
      msgFwd_of_nil rfl⟩
    change e ∈ [_] at he
    rw [List.mem_singleton.mp he]
    rfl
  | succ i ih =>
    cases he : r.2.events[i]? with
    | none =>
      unfold Reads.atCut at ih ⊢
      simpa only [Run.stateBefore, List.take_add_one, he, Option.toList_none,
        List.append_nil] using ih
    | some e =>
      have hil : i < r.2.events.length := (List.getElem?_eq_some_iff.mp he).1
      by_cases hw : e.node = v
      swap
      · unfold Reads.atCut at ih ⊢
        rw [r.2.stateBefore_succ he]
        cases e <;> simp only [Event.node] at hw <;>
          simpa only [Run.step, Function.update_of_ne (Ne.symm hw)] using ih
      set nd := r.2.stateBefore i v with hnd
      have hL : Reads.atCut r v i = nd.st := rfl
      have hcut : r.2.cutTime (i + 1) = e.time := by simp only [Run.cutTime, he]
      have hle : nd.st.time ≤ e.time := by
        have h1 : r.2.cutTime i ≤ e.time := hcut ▸
          ((sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono i (i + 1) (by omega)
            hil
        exact (key_time_queuedHeads r hv v hil.le).2.2.1.trans h1
      have hh : Headers nd.st := headers_atCut r v i
      have hn : AC.NodeChain (sp := params nd.st) nd.st.node := nodeChain_atCut r v i
      have hin : nd.st.inbox = [] := by
        refine ((FGProjection.RunCuts.queues_iff r.2).mp
          (FGProjection.RunCuts.runQueues r.2 i v)).2 ?_
        change r.2.ownKey v ∈ r.2.sel .localDuty
        rw [show r.2.sel .localDuty = Finset.univ from hv.selValid .localDuty]
        exact Finset.mem_univ _
      rw [hL] at ih
      unfold Reads.atCut
      rw [r.2.stateBefore_succ he]
      cases e with
      | tick w t =>
        change w = v at hw
        subst w
        simp only [Run.step, Function.update_self]
        obtain ⟨hq, hps, hl⟩ := ih.at_time hh hle
        have hF := tick_final r hv v nd t ((key_time_queuedHeads r hv v hil.le).2.1.trans hle) rfl
          hin (cutOK_iff.mp ih).1 hq hps hh hn hl (cutOK_iff.mp ih).2.2.2.2
        obtain ⟨hob, hqF, -, -, hsF, -, hlF⟩ := finalOK_iff.mp hF.1
        have hpF := r.2.tick_invariant (fun L => PendSlot L ∧ L.time ≤ t) nd v t
          (fun s d hd hs => act_pendSlot hs d fun t' ht' => by
            subst ht'
            change Duty.receive t' ∈ [.tick t] ++ _ ++ _ ++ [.receive t, .release, .attest, .retry]
              at hd
            simp at hd
            exact hd)
          (fun s o ds _ hs => record_pendSlot hs o ds) ⟨hps.of_sub (fun x hx => hx) rfl, le_rfl⟩
        exact cutOK_iff.mpr ⟨hob, hqF, hpF.1, hsF ▸ hlF, hF.2⟩
      | deliver w o t =>
        change w = v at hw
        subst w
        simp only [Run.step, Function.update_self]
        obtain ⟨hq, hps, hl⟩ := ih.at_time hh hle
        have hF := deliver_final r hv v nd o t rfl hin (cutOK_iff.mp ih).1 hq hps hh hn hl
          (lt_of_le_of_lt hle (lt_slotStart nd.st rfl))
        obtain ⟨hob, hqF, -, -, hsF, -, hlF⟩ := finalOK_iff.mp hF.1
        have hpF := r.2.deliver_invariant (fun L => PendSlot L ∧ L.time ≤ t) nd v o t
          (fun s d hd hs => act_pendSlot hs d fun t' ht' => by
            subst ht'
            change Duty.receive t' ∈ [.receive t, .release] at hd
            simp at hd
            exact hd)
          (fun s o ds _ hs => record_pendSlot hs o ds)
          ⟨(cutOK_iff.mp ih).2.2.1.of_sub (fun x hx => hx) rfl, hle⟩
        exact cutOK_iff.mpr ⟨hob, hqF, hpF.1, hsF ▸ hlF, hF.2⟩
      | restart w u =>
        change w = v at hw
        subst w
        simp only [Run.step, Function.update_self]
        obtain ⟨-, hq, -, hl, hm⟩ := cutOK_iff.mp ih
        have hblk : (eraseState nd.st.node.ac).blocks = nd.st.node.ac.blocks :=
          congrArg State.blocks hh.eraseState_eq
        refine cutOK_iff.mpr ⟨rfl, hq.later rfl hle rfl rfl rfl hblk (fun _ => ?_)
          (blocks_slot_le hh hl), pendSlot_iff.mpr (fun e he => by cases he),
          lockSlot_mono (AC.lockSlot_keep hl rfl rfl) (params_slot_mono nd.st hle),
          msgFwd_iff.mpr fun f hf => msgFwd_iff.mp hm f hf⟩
        intro x hx
        simp [State.headView, Pool.read] at hx
        obtain ⟨⟨y, hy, -⟩, -⟩ := hx
        have hy' : (x, y) ∈ ([] : List (Ballot _ Node × Time)) := hy
        cases hy'

/-- **Every node has an empty outbox at every event cut.** -/
theorem outbox_nil_atCut (r : (epbsSystem ep V).Run) (hv : (epbsSystem ep V).Valid r) (v : V)
    (i : Nat) : (Reads.atCut r v i).outbox = [] :=
  (cutOK_iff.mp (cutOK_atCut r hv v i)).1

/-- **Every queued forward names a message at every event cut**: a block forward queued in an
event is drained in that event. -/
theorem forwards_msg_atCut (r : (epbsSystem ep V).Run) (hv : (epbsSystem ep V).Valid r) (v : V)
    (k : Nat) : ∀ f ∈ (Reads.atCut r v k).forwards, f.2.1 ≠ none :=
  msgFwd_iff.mp (cutOK_iff.mp (cutOK_atCut r hv v k)).2.2.2.2

/-- **The release step is quiet at every event cut.** -/
theorem quietRelease_atCut (r : (epbsSystem ep V).Run) (hv : (epbsSystem ep V).Valid r) (v : V)
    (i : Nat) : QuietRelease (Reads.atCut r v i) :=
  (cutOK_iff.mp (cutOK_atCut r hv v i)).2.1

end Consensus.EpbsGoldilocks.Family

end
