module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Relayed
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.MsgRelease
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGAttObj
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockService
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.SettledCut
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.WrapRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.OwnCarriedRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.PendingRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.RoleRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.Trace
import ConsensusLean.Lemmas.Model.Objects

public section

/-! # Every honest send or admission has a designated publication

An honest send or admission of a networked message at an event is published in that event by
an object the node signs (`event_pub`): its own ballot candidate, or a signed forward carrying
the object the message arrived in. That object is the designated publication; no delivery of
it, before or after the release, has its part saying the message of a future slot
(`not_futureSlot_of_released`), so `NoEarlyCopy` holds of every valid run
(`noEarlyCopy_of_valid`). -/

namespace Consensus.EpbsGoldilocks

open Family Wire CallLog

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

/-- The event invariant holds at the node's cut, with any clock and any delivered object. -/
theorem eI_start {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r) (x : V) (i : Nat)
    (U : Local ep (Model.pubOf r.1)) (S : List (Model.protoOf (epbsFamily ep) r.1).Object)
    (hS : (r.2.stateBefore i x).seen ⊆ S)
    (hs : ∀ z ∈ U.seen, z ∈ (Reads.atCut r x i).seen)
    (hq : ∀ e ∈ U.pending ++ U.inbox, e ∈ (Reads.atCut r x i).pending ++ (Reads.atCut r x i).inbox ∨
      InCl S e.1)
    (hp : U.pending = (Reads.atCut r x i).pending) (hk : U.key = (Reads.atCut r x i).key)
    (hro : roles U = roles (Reads.atCut r x i)) :
    EI r.2 x ⟨U, S⟩ := by
  have hW := wCut_iff.mp (wcut_atCut r hv x i)
  have hP := (pendingOK_iff _).mp (pendingOK_atCut hv x i).1
  have hMI : MI (r.2.stateBefore i x).seen (Reads.atCut r x i) :=
    (mi_iff _ _).mpr ⟨hW.1, hW.2.1, fun e he => by
      rcases hP e he with h | h
      · obtain ⟨j, hj, -⟩ := h; exact ⟨j, hj⟩
      · obtain ⟨j, -, hj, -⟩ := (stale_iff _ _).mp h; exact ⟨j, hj⟩⟩
  have hMI' := hMI.mono hS
  obtain ⟨hh, hpt⟩ := roles_atCut r x i
  have hro' := (roles_eq U).symm.trans (hro.trans (roles_eq _))
  refine (eI_iff r.2 x _).mpr ⟨?_, hk.trans (FGProjection.RunCuts.key_stateBefore r.2
    (by exact (r.2.ownKey x).pos) i x),
    fun s hs' => ?_, fun s hs' => ?_, localDuty_selected hv x⟩
  · exact hMI'.keep (fun z hz => Or.inl (hs z hz)) hq (fun e he => Or.inl (hp ▸ he))
  · have h1 := (congrFun (congrArg Prod.fst hro') s).symm.trans hs'
    rw [hh] at h1
    exact of_decide_eq_true h1
  · have h1 := (congrFun (congrArg Prod.snd hro') s).symm.trans hs'
    rw [hpt] at h1
    exact of_decide_eq_true h1

/-- **An honest send or admission is published in its event** by an object the node signs. -/
theorem event_pub {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r) {x : V} {i : Nat}
    {m : Message (Fintype.card V)} (hs : SendOrAdmitAt r x i m) :
    Pub r.2 x (r.2.releasesAt i) m := by
  have hsend := released_of_sendOrAdmit hs
  obtain ⟨hn, -, e, he, ℓ, hc, hcase⟩ := hs
  have hea : EmitAdmit e m := (emitAdmit_iff _ _).mpr ⟨ℓ, hc, hcase⟩
  have hnil := outbox_nil_atCut r hv x (i + 1)
  have fin : ∀ (R : List (Model.protoOf (epbsFamily ep) r.1).Object),
      Track r.2 x R (r.2.stateBefore (i + 1) x) m → Pub r.2 x R m := by
    intro R hT
    rcases (track_iff _ _ _ _ _).mp hT with hp | hO
    · exact hp
    · obtain ⟨⟨ps, hps, -⟩, -⟩ := (outOK_iff _ _ _).mp hO
      change ((.data (.ac m), ps) : Candidate _) ∈ (Reads.atCut r x (i + 1)).outbox at hps
      rw [hnil] at hps
      cases hps
  rcases hsend with hev | ⟨o, hev⟩
  · have hst : r.2.stateBefore (i + 1) x =
        (tickLog r.2 (r.2.stateBefore i x) x (evtTime r i)).1.1 := by
      rw [Model.Run.stateBefore_succ r.2 hev, tickLog_state]
      simp only [Model.Run.step, Function.update_self]
    have hrel : r.2.releasesAt i = (tickLog r.2 (r.2.stateBefore i x) x (evtTime r i)).1.2 := by
      rw [tickLog_state]; simp only [Model.Run.releasesAt, hev]
    unfold eventLog at he
    rw [hev] at he
    simp only [ite_true] at he
    rw [hrel]
    refine fin _ ?_
    rw [hst]
    refine tickLog_pub hn _ _ (eI_start hv x i _ _ (List.Subset.refl _) (fun z hz => hz)
      (fun e he => Or.inl he) rfl rfl ?_) e he hea
    exact (roles_eq _).trans (roles_eq (Reads.atCut r x i)).symm
  · have hst : r.2.stateBefore (i + 1) x =
        (deliverLog r.2 (r.2.stateBefore i x) x o (evtTime r i)).1.1 := by
      rw [Model.Run.stateBefore_succ r.2 hev, deliverLog_state]
      simp only [Model.Run.step, Function.update_self]
    have hrel : r.2.releasesAt i =
        (deliverLog r.2 (r.2.stateBefore i x) x o (evtTime r i)).1.2 := by
      rw [deliverLog_state]; simp only [Model.Run.releasesAt, hev]
    unfold eventLog at he
    rw [hev] at he
    simp only [ite_true] at he
    rw [hrel]
    refine fin _ ?_
    rw [hst]
    refine deliverLog_pub hn _ _ _ (eI_start hv x i _ _ (List.subset_append_left _ _)
      (fun z hz => hz) (fun e he => ?_) rfl rfl ?_) e he hea
    · change e ∈ (Reads.atCut r x i).pending ++ ((Reads.atCut r x i).inbox ++ [_]) at he
      rcases List.mem_append.mp he with he | he
      · exact Or.inl (List.mem_append_left _ he)
      · rcases List.mem_append.mp he with he | he
        · exact Or.inl (List.mem_append_right _ he)
        · rw [List.mem_singleton.mp he]
          exact Or.inr (InCl.of_mem (List.mem_append_right _ List.mem_cons_self))
    · exact (roles_eq _).trans (roles_eq (Reads.atCut r x i)).symm

/-- An honest send or admission is a message call or an own emission of that message. -/
theorem msgCallAt_of_sendOrAdmit {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {x : V} {i : Nat} {m : Message (Fintype.card V)} (hs : SendOrAdmitAt r x i m) :
    MsgCallAt r x i m := by
  obtain ⟨hnw, hi, e, he, ℓ, hc, hcase⟩ := hs
  refine ⟨ℓ, ⟨hi, e, he, hc⟩, ?_⟩
  rcases hcase with hem | ⟨-, hpre, hpost⟩
  · exact Or.inr hem
  obtain ⟨self, hstep⟩ := eventLog_ac_step r hv he hc
  rcases AC.step_newHeld _ self e.acPre ℓ.frame (evtTime r i) ℓ.call m (by rintro x rfl; exact hnw)
    hpre
    (by rw [hstep]; exact hpost) with h | h
  · exact Or.inl h
  · rw [hstep] at h; exact Or.inr h

/-- **`NoEarlyCopy` holds of every valid run.** -/
theorem noEarlyCopy_of_valid {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r) :
    NoEarlyCopy r := by
  have hop : OwnPartsNow r := (ownPartsNow_iff r).mpr (Family.released_signed_parts_now hv)
  have hsn : SeenNotFuture r := (seenNotFuture_iff r).mpr (Family.seen_not_future hv)
  refine (noEarlyCopy_iff r).mpr fun x i m hx hs => ?_
  have hsend := released_of_sendOrAdmit hs
  obtain ⟨O, hO, hsig, hfg, o, ho, hm, ha⟩ := (pub_iff _ _ _ _).mp (event_pub hv hs)
  have hnf : ∀ y k t, r.2.events[k]? = some (.deliver y O t) →
      ¬ futureSlot {Reads.atCut r y k with time := t} o := fun y k t hek =>
    not_futureSlot_of_released hv hop hsn hx hsend hO hsig ho hek
  refine ⟨O, o, (designated_iff r x i m O o).mpr ⟨hO,
    Wire.not_isFGAtt_of_signer hsig hfg, ?_, hm, ha,
    fun y k t hek _ => hnf y k t hek, ?_⟩, fun y k t hek _ => hnf y k t hek⟩
  · rcases ho with ho | rfl
    · rw [Model.Obj.parts_eq]
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨o, ho, by
        rw [Model.Obj.parts_eq]; exact List.mem_cons_self⟩)
    · rw [Model.Obj.parts_eq]; exact List.mem_cons_self
  · rcases ho with ho | rfl
    · exact Or.inr ho
    · exact Or.inl ⟨hsig, msgCallAt_of_sendOrAdmit hv hs⟩

/-- **Message row of NetService from Healthy**, with `NoEarlyCopy` and `ReleaseCarriedSeen`
discharged from `Valid`. -/
theorem netService_message_of_valid {r : (epbsSystem ep V).Run}
    (hv : (epbsSystem ep V).Valid r) {g : Time}
    (hh : (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r)
    {z : Time} (hz : z ≤ r.2.horizon) :
    ∀ x i m, r.2.point.HonestAt x (evtTime r i) → SendOrAdmitAt r x i m →
    ∀ y j, r.2.point.HonestAt y (evtTime r j) → IsCall r y j → evtTime r j ≤ z →
      deadline r y j (max (evtTime r i) g) r.1.ΔAC ≤ evtTime r j →
      ∃ k ≤ j, (MsgCallAt r y k m ∨ (epbsAC (Family.params (Reads.atCut r y k))).holdsMsg
        (Reads.atCut r y k).node.ac m) ∧
        evtTime r k < deadline r y k (max (evtTime r i) g) r.1.ΔAC :=
  netService_message hv hh (noEarlyCopy_of_valid hv) ((releaseCarriedSeen_iff r).mpr
    fun _ _ _ hs _ hO _ ho _ hm => Family.release_carried_seen_own hv hs hO ho hm) hz

/-- **Block row of NetService from Healthy**, with `NoEarlyCopy` discharged from `Valid`. -/
theorem netService_block_of_valid {r : (epbsSystem ep V).Run}
    (hv : (epbsSystem ep V).Valid r) (hnc : ¬ (epbsSystem ep V).Excuse r)
    {avail : PayloadId → Time → Prop} (hadm : Relayed r avail) {g : Time}
    (hh : (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r)
    {z : Time} (hz : z ≤ r.2.horizon) :
    ∀ x i B, r.2.point.HonestAt x (evtTime r i) → (AcceptAt r x i B ∨ OwnBlockAt r x i B) →
    ∀ y j, r.2.point.HonestAt y (evtTime r j) → IsCall r y j → evtTime r j ≤ z →
      deadline r y j (max (evtTime r i) g) r.1.ΔAC ≤ evtTime r j →
      Goldilocks.Anc (HonestBlocks r) (Reads.atCut r y j).node.fg.F B →
      ∃ k ≤ j, AcceptAt r y k B ∧ evtTime r k < deadline r y k (max (evtTime r i) g) r.1.ΔAC :=
  netService_block hv hnc hadm hh (noEarlyCopy_of_valid hv) hz

end Consensus.EpbsGoldilocks

end
