module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlotRead
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.OutboxShape
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.ProposalInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Forwarding
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.OwnHeadProvenance
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Model.Objects

/-! # Locks at the proposer's read

The A1.1 proposer's read (`proposalRead`) holds exactly the locks of the cut before its event:
the clock, the slot-start tick and the recording of the carried outbox at `ts(s+1)` leave the AC
locks unchanged, since no pooled or recorded HEAD is of slot `s + 1` (`LockSlotRead`). -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks

namespace AC

open Goldilocks.AC (ACParams)

variable {sp : ACParams}

/-- `HeadsLe` depends only on the pooled HEADs. -/
private theorem headsLe_congr {c : Nat} {A B : State sp.n} (h : B.heads = A.heads)
    (hA : HeadsLe c A) : HeadsLe c B :=
  headsLe_iff.mpr fun e he => headsLe_iff.mp hA e (h ▸ he)

/-- **An AC message at a slot start keeps the locks** when no pooled or received HEAD is of the
new slot (the lock part of `onMessage_slotStart`). -/
theorem onMessage_slotStart_locks {s : Nat} {nd : Goldilocks.NodeState (epbsAC sp)}
    (hn : NodeChain nd) (h : LockSlot s nd) (hH : HeadsLe s nd.ac) (self : Fin sp.n) {t : Time}
    (hts : t = sp.ts (sp.slot t)) (hslot : sp.slot t = s + 1) (hcs : 0 < sp.committeeSize)
    (m : Message sp.n) (hm : ∀ v, m = .head v → v.slot ≤ s) :
    (Goldilocks.Node.onMessage self nd t m).1.ac.locks = nd.ac.locks := by
  obtain ⟨hr, -, -, -⟩ := nodeChain_iff.mp hn
  let Φ := eraseFrame (Goldilocks.Node.frame nd)
  let R := receive sp (eraseState nd.ac) t m
  have hR : HeadsLe s R :=
    headsLe_receive (A := eraseState nd.ac) (headsLe_congr (A := nd.ac) rfl hH) t m
      fun v hv => Or.inl (hm v hv)
  have hsel : Confirmation.optimisticSelect sp Φ t (joined sp R t) (veto sp R Φ t)
      (R.headView Φ (sp.slot t) ⊤) = none :=
    select_none_of_headsLe hR (by omega) hcs Φ
  obtain ⟨T, hT⟩ := optimistic_of_select_none sp R Φ t hsel
  have hΔ : (0 : Int) < sp.Δ := sp.toParams.hΔ
  have hlt : t < sp.ts (sp.slot t) + sp.Δ := by
    rw [← hts]; exact lt_add_of_pos_right _ hΔ
  have hno : ∀ B ∈ Φ.tree, B.slot ≠ sp.slot t := by
    rintro _ ⟨X, hX, rfl⟩ he
    have := (lockSlot_iff.mp h).1 X hX.1
    change X.slot = sp.slot t at he
    omega
  have hstep : (Goldilocks.Node.onMessage self nd t m).1.ac = {R with tallies := T} := by
    change (tryHead sp (optimistic sp R Φ t) Φ t self).1 = _
    rw [hT, tryHead_idle sp _ Φ t self (erase_F_mem hr) hlt hno]
  rw [hstep]; exact (receive_locks (A := eraseState nd.ac) (t := t) m).1

end AC

namespace Family

open Model Wire

variable {ep : EpbsParams} {p : Public} {ls : List Lock}

private def ReadLk (ls : List Lock) (s : Nat) (t : Time) (L : Local ep p) : Prop :=
  AC.LockSlot (sp := params L) s L.node ∧ AC.NodeChain (sp := params L) L.node ∧
    AC.HeadsLe s L.node.ac ∧ L.time = t ∧ L.atTick = true ∧ L.node.ac.locks = ls

private theorem ReadLk.frame {s : Nat} {t : Time} {L U : Local ep p} (h : ReadLk ls s t L)
    (_hk : U.key = L.key) (hn : U.node = L.node) (ht : U.time = L.time)
    (ha : U.atTick = L.atTick) : ReadLk ls s t U := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨?_, ?_, ?_, ht.trans h4, ha.trans h5, ?_⟩
  · rw [hn]; exact h1
  · rw [hn]; exact h2
  · rw [hn]; exact h3
  · rw [hn]; exact h6

private theorem committee_pos (L : Local ep p) : 0 < (params L).committeeSize := by
  change 0 < min p.n ep.headSeats
  exact lt_min (Nat.zero_lt_of_lt L.key.isLt) ep.headSeats_pos

private theorem ReadLk.message {s : Nat} {t : Time} {L : Local ep p} (h : ReadLk ls s t L)
    (hts : t = (params L).ts ((params L).slot t)) (hslot : (params L).slot t = s + 1)
    (m : Message p.n) (hm : ∀ v, m = .head v → v.slot ≤ s) :
    ReadLk ls s t (transition L (Goldilocks.Node.onMessage L.key L.node L.time m)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  subst h4
  obtain ⟨hl, hh⟩ := AC.onMessage_slotStart h2 h1 h3 L.key hts hslot (committee_pos L) m hm
  exact ⟨hl, AC.nodeChain_acCall h2 _ _ _, hh, rfl, h5,
    (AC.onMessage_slotStart_locks h2 h1 h3 L.key hts hslot (committee_pos L) m hm).trans h6⟩

private theorem ReadLk.publish {s : Nat} {t : Time} {L : Local ep p} (h : ReadLk ls s t L)
    (hts : t = (params L).ts ((params L).slot t)) (hslot : (params L).slot t = s + 1)
    (m : Message p.n) (hm : ∀ v, m = .head v → v.slot ≤ s) (origin : Option (Object p.n)) :
    ReadLk ls s t (Family.publish L origin (Goldilocks.Node.onMessage L.key L.node L.time m)) :=
  (h.message hts hslot m hm).frame rfl rfl rfl rfl

private theorem release_fields (L : Local ep p) :
    (Family.release L).key = L.key ∧ (Family.release L).node = L.node ∧
      (Family.release L).time = L.time ∧ (Family.release L).atTick = L.atTick := by
  unfold Family.release
  dsimp only
  split <;> exact ⟨rfl, rfl, rfl, rfl⟩

private theorem ReadLk.ingest {s : Nat} {t : Time} {L : Local ep p} (h : ReadLk ls s t L)
    (hts : t = (params L).ts ((params L).slot t)) (hslot : (params L).slot t = s + 1)
    {o : Object p.n} {m : Message p.n} (ho : o.msg = .data (.ac m))
    (hm : ∀ v, m = .head v → v.slot ≤ s) (ds : List (Item p.n × Nat)) :
    ReadLk ls s t (Family.ingest L o ds) := by
  classical
  unfold Family.ingest
  split
  · exact h
  split
  · exact h
  split
  · exact h
  split
  · exact h.frame rfl rfl rfl rfl
  dsimp only
  simp only [ho]
  split
  · exact (h.frame (U := { L with
      seen := o :: L.seen
      relay := if (∀ x, m ≠ Message.observation x) then o :: L.relay else L.relay })
      rfl rfl rfl rfl).publish hts hslot m hm (some o)
  · exact h.frame rfl rfl rfl rfl

private theorem ReadLk.recordOwn {s : Nat} {t : Time} {L : Local ep p} (h : ReadLk ls s t L)
    (hts : t = (params L).ts ((params L).slot t)) (hslot : (params L).slot t = s + 1)
    {o : Object p.n} {m : Message p.n} (ho : o.msg = .data (.ac m))
    (hm : ∀ v, m = .head v → v.slot ≤ s) (ds : List (Item p.n × Nat)) :
    ReadLk ls s t (Family.recordOwn L o ds) := by
  have hN : ReadLk ls s t (Family.noteProposals L [o] ds) := by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    exact ⟨AC.lockSlot_keep h1 rfl rfl, AC.nodeChain_keep h2 rfl rfl,
      AC.headsLe_congr (A := L.node.ac) rfl h3, h4, h5, h6⟩
  have hI := hN.ingest hts hslot ho hm ds
  have hR : ReadLk ls s t
      (Family.release (Family.ingest (Family.noteProposals L [o] ds) o ds)) := by
    obtain ⟨k, n, tm, a⟩ := release_fields (Family.ingest (Family.noteProposals L [o] ds) o ds)
    exact hI.frame k n tm a
  have h0 : L.atTick = true := h.2.2.2.2.1
  let S := Family.release (Family.ingest (Family.noteProposals L [o] ds) o ds)
  have hU : Family.retry (if L.atTick then 0 else S.pending.length) S = S := by
    simp only [h0, ↓reduceIte]
    rfl
  unfold Family.recordOwn
  dsimp only
  rw [hU]
  split
  · split
    · exact (hR.publish hts hslot _ (fun _ hv => by cases hv) none)
    · exact hR
  · exact hR

/-- Recording an own forwarding wrapper keeps the read facts: admission skips the wrapper. -/
private theorem ReadLk.recordOwn_fwd {s : Nat} {t : Time} {L : Local ep p} (h : ReadLk ls s t L)
    {o : Object p.n} (hw : Forwarding o) (ds : List (Item p.n × Nat)) :
    ReadLk ls s t (Family.recordOwn L o ds) := by
  have hN : ReadLk ls s t (Family.noteProposals L [o] ds) := by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    exact ⟨AC.lockSlot_keep h1 rfl rfl, AC.nodeChain_keep h2 rfl rfl,
      AC.headsLe_congr (A := L.node.ac) rfl h3, h4, h5, h6⟩
  have hI : Family.ingest (Family.noteProposals L [o] ds) o ds = Family.noteProposals L [o] ds := by
    unfold Family.ingest; exact ite_eq_left hw
  have hR : ReadLk ls s t
      (Family.release (Family.ingest (Family.noteProposals L [o] ds) o ds)) := by
    obtain ⟨k, n, tm, a⟩ := release_fields (Family.ingest (Family.noteProposals L [o] ds) o ds)
    rw [hI] at k n tm a ⊢
    exact hN.frame k n tm a
  have h0 : L.atTick = true := h.2.2.2.2.1
  let S := Family.release (Family.ingest (Family.noteProposals L [o] ds) o ds)
  have hU : Family.retry (if L.atTick then 0 else S.pending.length) S = S := by
    simp only [h0, ↓reduceIte]
    rfl
  unfold Family.recordOwn
  dsimp only
  rw [hU]
  split
  · rename_i e he
    obtain ⟨_, hf | ⟨_, hf⟩⟩ := hw <;> rw [hf] at he <;> cases he
  · exact hR

/-- Released objects are among the candidates. -/
private theorem mem_releaseAll {pub : Model.Public} {Out : Type} {P : Model.Protocol pub Out}
    {hash : P.Item → Nat} {k : Model.Key pub} {nd : Model.Node P} {cs : List P.Object}
    {o : P.Object}
    (ho : o ∈ (Model.releaseAll P hash k nd cs).2) : o ∈ cs := by
  induction cs generalizing nd with
  | nil => cases ho
  | cons c cs ih =>
    simp only [Model.releaseAll] at ho
    split at ho
    · rcases List.mem_cons.mp ho with rfl | ho
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih ho)
    · exact List.mem_cons_of_mem _ (ih ho)

section Run

variable {V : Type} [Fintype V] [DecidableEq V]

private theorem mem_signedCandidate {r : (epbsSystem ep V).Run} {v : V}
    {d : (protoOf (epbsFamily ep) r.1).Duty}
    {cs : List (Msg (protoOf (epbsFamily ep) r.1).Item (protoOf (epbsFamily ep) r.1).Body ×
      List (protoOf (epbsFamily ep) r.1).Object)} {o : (protoOf (epbsFamily ep) r.1).Object}
    (ho : o ∈ r.2.signedCandidate v d cs) : ∃ c ∈ cs, o.msg = c.1 := by
  unfold Run.signedCandidate at ho
  split at ho
  · obtain ⟨⟨m, ps⟩, hc, he⟩ := List.mem_filterMap.mp ho
    dsimp only at he
    split at he
    · cases he
      exact ⟨_, hc, rfl⟩
    · cases he
  · cases ho

/-- **The proposer's read holds the locks of the cut before its event.** At node `v`'s tick at
the start of slot `s + 1`, the state the proposal duty reads (after the clock, the slot-start tick
and the recording of the carried outbox) has the same AC locks as the cut before the event. -/
theorem locks_proposalRead (r : (epbsSystem ep V).Run) (hv : (epbsSystem ep V).Valid r)
    {v : V} {i s : Nat} {t : Time} (ht : t = 4 * r.1.ΔAC * (s + 1 : Nat))
    (he : r.2.events[i]? = some (Event.tick v t)) :
    (proposalRead ep r i v t).node.ac.locks = (Reads.atCut r v i).node.ac.locks := by
  have hil : i < r.2.events.length := (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨hHV, hch⟩ := nodeLiftOn_atCut r (lockSlotHV_lift _ s) v i
    (slotGuard_atCut r hv v hil.le s (events_before_slotStart r hv ht he))
  have hout := outboxAC_atCut r v i
  have hq := (key_time_queuedHeads r hv v hil.le).2.2.2.2
  let nd := r.2.stateBefore i v
  change LockSlotHV s nd.st at hHV
  change AC.NodeChain nd.st.node at hch
  change OutboxAC nd.st at hout
  change QueuedHeads nd.st at hq
  let P : Local ep (pubOf r.1) :=
    (protoOf (epbsFamily ep) r.1).clock nd.st t (mempool r.2.inbox v t)
  have hslot : (params P).slot t = s + 1 := ht ▸ slot_slotStart P s
  have hts : t = (params P).ts ((params P).slot t) := by
    rw [hslot]; exact ht
  have hP : ReadLk nd.st.node.ac.locks s t P := ⟨AC.lockSlot_keep (lockSlotHV_iff.mp hHV).1 rfl rfl,
    AC.nodeChain_keep hch rfl rfl,
    AC.headsLe_congr (A := nd.st.node.ac) rfl (lockSlotHV_iff.mp hHV).2.1, rfl, rfl, rfl⟩
  have hem : ((epbsAC (params P)).step P.key P.node.ac (Goldilocks.Node.frame P.node) t
      .tick) = (eraseState P.node.ac, []) := AC.tick_slotStart _ _ _ hts
  have hact : ReadLk nd.st.node.ac.locks s t (Family.act P (.tick t)).1 := by
    refine ⟨?_, AC.nodeChain_acCall hP.2.1 _ _ _, ?_, rfl, rfl, ?_⟩
    · exact AC.lockSlot_tick_start hP.1 P.key hts
    · change AC.HeadsLe s ((epbsAC (params P)).step P.key P.node.ac
        (Goldilocks.Node.frame P.node) t .tick).1
      rw [hem]
      exact AC.headsLe_congr (A := P.node.ac) rfl hP.2.2.1
    · change ((epbsAC (params P)).step P.key P.node.ac
        (Goldilocks.Node.frame P.node) t .tick).1.locks = _
      rw [hem]
      rfl
  have houts : ∀ c ∈ (Family.act P (.tick t)).2,
      c ∈ P.outbox ∨ ∃ f : Forward (pubOf r.1).n, c = forwardCandidate f := by
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    swap
    · obtain ⟨f, -, rfl⟩ := List.mem_map.mp hc
      exact Or.inr ⟨f, rfl⟩
    left
    change c ∈ P.outbox ++ _ at hc
    rcases List.mem_append.mp hc with hc | hc
    · exact hc
    · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hc
      change c ∈ List.map _ ((epbsAC (params P)).step P.key P.node.ac
        (Goldilocks.Node.frame P.node) t .tick).2 at hc
      rw [hem] at hc
      cases hc
  suffices h : ReadLk nd.st.node.ac.locks s t (r.2.dutyStep v ⟨P, nd.seen⟩ (.tick t)).1.st from
    h.2.2.2.2.2
  rw (config := {transparency := .default}) [r.2.dutyStep_eq]
  split
  swap
  · exact hP
  · refine releaseAll_invariant (ReadLk nd.st.node.ac.locks s t) _ _
      ⟨(Family.act P (.tick t)).1, nd.seen⟩ _ ?_ hact
    intro L o ds ho hL
    have ho' := mem_releaseAll ho
    obtain ⟨c, hc, hoc⟩ := mem_signedCandidate ho'
    rcases houts c hc with hcP | ⟨f, rfl⟩
    swap
    · obtain ⟨t', hf⟩ := forwardCandidate_msg f
      exact hL.recordOwn_fwd ⟨t', hf.imp hoc.trans fun ⟨m, hm⟩ => ⟨m, hoc.trans hm⟩⟩ ds
    obtain ⟨m, hm⟩ := (outboxAC_iff _).mp hout c hcP
    refine hL.recordOwn hts hslot (hoc.trans hm) (m := m) (fun a ha => ?_) ds
    subst ha
    have := ((queuedHeads_iff _).mp hq c hcP a hm).2
    have hvs := (lockSlotHV_iff.mp hHV).2.2
    exact_mod_cast this.trans hvs

end Run

end Family

end Consensus.EpbsGoldilocks

end
