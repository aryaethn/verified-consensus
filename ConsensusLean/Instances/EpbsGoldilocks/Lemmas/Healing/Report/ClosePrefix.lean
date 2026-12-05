module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.RegularClose
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PoolSeats
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.WriteRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Progress
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.ReportPair
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # The regular update at the first call of an awake tick event -/

public section

namespace Consensus.EpbsGoldilocks.CallLog

open Family

private theorem late_optimistic_locks {sp : Goldilocks.AC.ACParams} (A : State sp.n)
    (Φ : Frame sp.n) {t : Time} (ht : sp.ts (sp.slot t) + 2 * sp.Δ ≤ t) :
    (AC.optimistic sp A Φ t).locks = A.locks := by
  have h : ¬ t < sp.ts (sp.slot t) + 2 * sp.Δ := not_lt.mpr ht
  simp [AC.optimistic, Confirmation.optimisticSelect, h]

private theorem late_tryHead_locks {sp : Goldilocks.AC.ACParams} (A : State sp.n)
    (Φ : Frame sp.n) (k : Fin sp.n) {t : Time} (ht : sp.ts (sp.slot t) + 2 * sp.Δ ≤ t) :
    (AC.tryHead sp A Φ t k).1.locks = A.locks := by
  have hΔ : (0 : Int) < sp.Δ := sp.toParams.hΔ
  have hΔ' : sp.Δ < 2 * sp.Δ := by rw [two_mul]; exact lt_add_of_pos_right _ hΔ
  have h : sp.ts (sp.slot t) + sp.Δ < t := (add_lt_add_right hΔ' _).trans_le ht
  simp [AC.tryHead, h]

theorem receive_locks {sp : Goldilocks.AC.ACParams} (A : State sp.n)
    (t : Time) (m : Message sp.n) : (AC.receive sp A t m).locks = A.locks := by
  cases m <;> unfold AC.receive <;> dsimp only <;> try (split <;> rfl)

theorem late_message_locks {sp : Goldilocks.AC.ACParams}
    (nd : Goldilocks.NodeState (epbsAC sp)) (k : Fin sp.n) (m : Message sp.n)
    {t : Time} (ht : sp.ts (sp.slot t) + 2 * sp.Δ ≤ t) :
    (Goldilocks.Node.onMessage k nd t m).1.ac.locks = nd.ac.locks := by
  let Φ := eraseFrame (Goldilocks.Node.frame nd)
  change (AC.tryHead sp (AC.optimistic sp (AC.receive sp (eraseState nd.ac) t m) Φ t)
    Φ t k).1.locks = _
  rw [late_tryHead_locks _ _ _ ht, late_optimistic_locks _ _ ht, receive_locks]
  rfl

theorem late_block_locks {sp : Goldilocks.AC.ACParams}
    (nd : Goldilocks.NodeState (epbsAC sp)) (k : Fin sp.n) (B : Beacon sp.n)
    {t : Time} (ht : sp.ts (sp.slot t) + 2 * sp.Δ ≤ t) :
    (Goldilocks.Node.onBlock k nd t B).1.ac.locks = nd.ac.locks := by
  classical
  unfold Goldilocks.Node.onBlock
  split
  · rfl
  split
  · rfl
  · rename_i fg hfg
    let Φ := eraseFrame (Goldilocks.Node.frame {nd with fg := fg})
    let A := eraseState nd.ac
    let C := eraseBlock B
    let U := if ∃ D u, (D,u) ∈ A.blocks ∧ D.root = C.root then A else
      {A with blocks := (C,t) :: A.blocks}
    change (AC.tryHead sp (AC.optimistic sp U Φ t) Φ t k).1.locks = _
    rw [late_tryHead_locks _ _ _ ht, late_optimistic_locks _ _ ht]
    unfold U
    split <;> rfl

section Local

variable {ep : EpbsParams} {p : Model.Public}

private def lockClock (L : Local ep p) : List Lock × Time := (L.node.ac.locks, L.time)

private theorem late_ingest_locks (L : Local ep p) (o : Wire.Object p.n) (ds)
    (ht : (params L).ts ((params L).slot L.time) + 2 * (params L).Δ ≤ L.time) :
    lockClock (ingest L o ds) = lockClock L := by
  classical
  unfold ingest
  dsimp only
  split
  · rfl
  split
  · rfl
  split
  · rfl
  split
  · rfl
  split
  · rename_i m _
    split
    · exact Prod.ext (late_message_locks L.node L.key m ht) rfl
    · rfl
  · split <;> rfl
  · rfl
  · rename_i i _
    split
    · rename_i k s dg _ _
      split
      · let B := i.beacon ep.genesisRoot dg k
        let held := i.header.heads.held.filter fun v => v.slot + 1 = s
        let decl : Declaration p.n Node := ⟨held, i.header.heads.support ∩ held⟩
        let A := {L.node.ac with declarations := Function.update L.node.ac.declarations B.root decl}
        have h := late_block_locks {L.node with ac := A} L.key B ht
        split <;> exact Prod.ext h rfl
      · rfl
    · rfl

private theorem release_node_time (L : Local ep p) :
    (release L).node = L.node ∧ (release L).time = L.time := by
  unfold release
  dsimp only
  split <;> exact ⟨rfl, rfl⟩

private theorem late_retry_locks (k : Nat) (L : Local ep p)
    (ht : (params L).ts ((params L).slot L.time) + 2 * (params L).Δ ≤ L.time) :
    lockClock (retry k L) = lockClock L := by
  classical
  induction k generalizing L with
  | zero => rfl
  | succ k ih =>
    unfold retry
    split
    · rfl
    · rename_i e _
      let U := ingest {L with pending := L.pending.erase e} e.1 e.2
      have h := late_ingest_locks {L with pending := L.pending.erase e} e.1 e.2 ht
      change lockClock U = lockClock L at h
      obtain ⟨hn, hu⟩ := release_node_time U
      have htime := hu.trans (congrArg Prod.snd h)
      have h' := ih (release U) (by rwa [htime])
      exact h'.trans ((Prod.ext (congrArg (fun nd => nd.ac.locks) hn) hu).trans h)

private theorem late_ingest_release_locks (L : Local ep p) (o : Wire.Object p.n) (ds) (k : Nat)
    (ht : (params L).ts ((params L).slot L.time) + 2 * (params L).Δ ≤ L.time) :
    lockClock (retry k (release (ingest L o ds))) = lockClock L := by
  let U := ingest L o ds
  have hi := late_ingest_locks L o ds ht
  obtain ⟨hn, hu⟩ := release_node_time U
  have h : lockClock (release U) = lockClock L :=
    (Prod.ext (congrArg (fun nd => nd.ac.locks) hn) hu).trans hi
  exact (late_retry_locks k (release U) (by rwa [show (release U).time = L.time from
    congrArg Prod.snd h])).trans h

private theorem late_process_locks (L : Local ep p) (o : Wire.Object p.n) (ds)
    (ht : (params L).ts ((params L).slot L.time) + 2 * (params L).Δ ≤ L.time) :
    lockClock (process L o ds) = lockClock L := by
  unfold process
  refine List.foldlRecOn (motive := fun U => lockClock U = lockClock L) _ _ rfl ?_
  intro U h x _
  exact (late_ingest_release_locks U x ds _ (by rwa [show U.time = L.time from
    congrArg Prod.snd h])).trans h

private theorem late_recordOwn_locks (L : Local ep p) (o : Wire.Object p.n) (ds)
    (ht : (params L).ts ((params L).slot L.time) + 2 * (params L).Δ ≤ L.time) :
    lockClock (recordOwn L o ds) = lockClock L := by
  classical
  unfold recordOwn
  let S := noteProposals L [o] ds
  let U := retry (if L.atTick then 0 else (release (ingest S o ds)).pending.length)
    (release (ingest S o ds))
  have h : lockClock U = lockClock L := late_ingest_release_locks S o ds _ ht
  have hu : U.time = L.time := congrArg Prod.snd h
  change lockClock (match o.msg with
    | .data (.ac (.envelope e)) =>
      if e.signer = L.key ∧ Wire.authentic o (.envelope e) ∧
          (∃ B u, (B,u) ∈ U.node.ac.blocks ∧ e.Binds B id) then
        let W := publish U none (Goldilocks.Node.onMessage U.key U.node U.time
          (.observation ⟨e.slot,e.root,e.payload⟩))
        retry (if L.atTick then 0 else W.pending.length) W else U
    | _ => U) = lockClock L
  split
  · rename_i e _
    split
    · let m : Message p.n := .observation ⟨e.slot, e.root, e.payload⟩
      let W := publish U none (Goldilocks.Node.onMessage U.key U.node U.time m)
      have hw : lockClock W = lockClock U :=
        Prod.ext (late_message_locks U.node U.key m (by rwa [hu])) rfl
      have hW : W.time = L.time := hu
      exact (late_retry_locks _ W (by rwa [hW])).trans (hw.trans h)
    · exact h
  · exact h

private theorem late_act_prefix_locks (L : Local ep p) (d : Duty)
    (hd : d = .receive L.time ∨ d = .release ∨ ∃ s, d = .offer s)
    (ht : (params L).ts ((params L).slot L.time) + 2 * (params L).Δ ≤ L.time) :
    lockClock (actLog L d).1.1 = lockClock L := by
  rw [actLog_state]
  rcases hd with rfl | rfl | ⟨s, rfl⟩
  · let S : Local ep p := {L with inbox := []}
    let step := fun (U : Local ep p) (x : Wire.Object p.n × List (Wire.Item p.n × Nat)) =>
      process U x.1 x.2
    have h : lockClock (L.inbox.foldl step S) = lockClock L := by
      refine List.foldlRecOn (motive := fun U => lockClock U = lockClock L) _ _ rfl ?_
      intro U hU x _
      exact (late_process_locks U x.1 x.2 (by rwa [show U.time = L.time from
        congrArg Prod.snd hU])).trans hU
    exact h
  · obtain ⟨hn, hu⟩ := release_node_time L
    exact Prod.ext (congrArg (fun nd => nd.ac.locks) hn) hu
  · unfold act
    dsimp only
    split <;> rfl

end Local

section Engine

variable {V : Type} [Fintype V] {ep : EpbsParams} {E : Env V}
  (ρ : Model.Run (epbsFamily ep) E)

private theorem late_releaseAll_locks (y : V) (d : Option Duty) (nd : EngineNode ep E) (cs)
    (ht : (params nd.st).ts ((params nd.st).slot nd.st.time) + 2 * (params nd.st).Δ ≤ nd.st.time) :
    lockClock (releaseAllLog ρ y d nd cs).1.1.st = lockClock nd.st := by
  induction cs generalizing nd with
  | nil => rfl
  | cons c cs ih =>
    unfold releaseAllLog
    dsimp only
    split
    · let P := Model.protoOf (epbsFamily ep) E
      let a := recordOwnLog nd.st c (Model.digests (P := P) ρ.hash c) d
      let next : EngineNode ep E := ⟨a.1, nd.seen ++ [c]⟩
      have h : lockClock next.st = lockClock nd.st := by
        change lockClock a.1 = _
        rw [show a.1 = recordOwn nd.st c (Model.digests (P := P) ρ.hash c) from
          recordOwnLog_state _ _ _ _]
        exact late_recordOwn_locks _ _ _ ht
      exact (ih next (by rwa [show next.st.time = nd.st.time from congrArg Prod.snd h])).trans h
    · exact ih nd ht

private theorem late_duty_prefix_locks (y : V) (d : Duty) (nd : EngineNode ep E)
    (hd : d = .receive nd.st.time ∨ d = .release ∨ ∃ s, d = .offer s)
    (ht : (params nd.st).ts ((params nd.st).slot nd.st.time) + 2 * (params nd.st).Δ ≤ nd.st.time) :
    lockClock (dutyStepLog ρ y nd d).1.1.st = lockClock nd.st := by
  unfold dutyStepLog
  dsimp only
  split
  · have h := late_act_prefix_locks nd.st d hd ht
    refine (late_releaseAll_locks ρ y (some d) ⟨(actLog nd.st d).1.1, nd.seen⟩ _ ?_).trans h
    rw [show (actLog nd.st d).1.1.time = nd.st.time from congrArg Prod.snd h]
    exact ht
  · rfl

end Engine

private theorem runDutiesLog_cons {V : Type} [Fintype V] {ep : EpbsParams} {E : Env V}
    (ρ : Model.Run (epbsFamily ep) E) (nd : EngineNode ep E) (y : V) (d : Duty)
    (ds : List Duty) : (runDutiesLog ρ y nd (d :: ds)).2 = (dutyStepLog ρ y nd d).2 ++
      (runDutiesLog ρ y (dutyStepLog ρ y nd d).1.1 ds).2 := by
  let step := fun (r : (EngineNode ep E × List (Model.protoOf (epbsFamily ep) E).Object) ×
      List (LogEntry (params nd.st))) x =>
    let u := dutyStepLog ρ y r.1.1 x
    ((u.1.1, r.1.2 ++ u.1.2), r.2 ++ u.2)
  have acc (xs : List Duty) (start : EngineNode ep E) (sent es) :
      (xs.foldl step ((start, sent), es)).2 = es ++ (xs.foldl step ((start, []), [])).2 := by
    induction xs generalizing start sent es with
    | nil => simp
    | cons x xs ih =>
      simp only [List.foldl_cons, step, List.nil_append]
      rw [ih, ih (dutyStepLog ρ y start x).1.1 (dutyStepLog ρ y start x).1.2]
      exact List.append_assoc _ _ _
  change ((d :: ds).foldl step ((nd, []), [])).2 = _
  simp only [List.foldl_cons, step, List.nil_append]
  exact acc _ _ _ _

private theorem actLog_attest_head {ep : EpbsParams} {p : Model.Public} (L : Local ep p)
    (hp : (params L).toParams.IsPublic L.time) :
    ∃ e tail, (actLog L .attest).2 = e :: tail ∧ e.origin = .duty .attest ∧
      e.acPre = L.node.ac ∧ e.cut = (Goldilocks.Node.acToFG L.node L.time).2.1 := by
  classical
  unfold actLog
  rw [ite_eq_right (not_not_intro hp)]
  dsimp only
  split
  · exact ⟨_, [], rfl, rfl, rfl, rfl⟩
  · split <;> exact ⟨_, [_], rfl, rfl, rfl, rfl⟩

private noncomputable def closeReplay {sp : Goldilocks.AC.ACParams}
    (fg : Goldilocks.Store sp.toParams (epbsAC sp).Payload) (e : LogEntry sp) :=
  match e.cut with
  | .fg (.block B true) => (fg.onBlock B).getD fg
  | .fg (.attestation a) => fg.onAttestation a
  | _ => fg

private theorem closeReplay_duty {V : Type} [Fintype V] {ep : EpbsParams} {E : Env V}
    (ρ : Model.Run (epbsFamily ep) E) (nd : EngineNode ep E) (y : V) (d : Duty) :
    (dutyStepLog ρ y nd d).2.foldl closeReplay nd.st.node.fg =
      (dutyStepLog ρ y nd d).1.1.st.node.fg := by
  rw [← dutyStepLog_replay ρ y nd d]
  congr 1
  funext fg e
  cases he : e.cut with
  | ac l => simp [closeReplay, he]
  | fg l => cases l with
    | block B ok => cases ok <;> simp [closeReplay, he]
    | attest B a => simp [closeReplay, he]
    | attestation a => simp [closeReplay, he]

private theorem attest_suffix_locks {V : Type} [Fintype V] {ep : EpbsParams} {E : Env V}
    (ρ : Model.Run (epbsFamily ep) E) (y : V) (nd : EngineNode ep E) (ds tail : List Duty)
    (hd : ∀ d ∈ ds, d = .receive nd.st.time ∨ d = .release ∨ ∃ s, d = .offer s)
    (ht : (params nd.st).ts ((params nd.st).slot nd.st.time) + 2 * (params nd.st).Δ ≤ nd.st.time)
    (hp : (params nd.st).toParams.IsPublic nd.st.time) (hkey : ρ.ownKey y ∈ ρ.sel .fg) :
    ∃ pre e post, (runDutiesLog ρ y nd (ds ++ .attest :: tail)).2 = pre ++ e :: post ∧
      e.origin = .duty .attest ∧ e.acPre.locks = nd.st.node.ac.locks ∧
      e.acPre = (ρ.runDuties y nd ds).1.st.node.ac ∧
      ∃ ℓ, e.cut = .ac ℓ ∧ ℓ.call = .toFG ∧
        pre.foldl closeReplay nd.st.node.fg = (ρ.runDuties y nd ds).1.st.node.fg ∧
        ℓ.frame = (ρ.runDuties y nd ds).1.st.node.fg.toFrame := by
  induction ds generalizing nd with
  | nil =>
    have hs : ∃ rest, (dutyStepLog ρ y nd .attest).2 = (actLog nd.st .attest).2 ++ rest := by
      unfold dutyStepLog
      rw [ite_eq_left (show ρ.ownKey y ∈ ρ.sel ((Model.protoOf (epbsFamily ep) E).role .attest)
        from hkey)]
      exact ⟨_, rfl⟩
    obtain ⟨rest, hs⟩ := hs
    obtain ⟨e, after, he, ho, ha, hc⟩ := actLog_attest_head nd.st hp
    let more := (runDutiesLog ρ y (dutyStepLog ρ y nd .attest).1.1 tail).2
    refine ⟨[], e, after ++ rest ++ more, ?_, ho, congrArg State.locks ha, ha, ?_⟩
    · rw [List.nil_append, runDutiesLog_cons, hs, he]
      rfl
    · exact ⟨_, hc, rfl, rfl, rfl⟩
  | cons d ds ih =>
    let next := (dutyStepLog ρ y nd d).1.1
    have h := late_duty_prefix_locks ρ y d nd (hd d List.mem_cons_self) ht
    have htime : next.st.time = nd.st.time := congrArg Prod.snd h
    obtain ⟨pre, e, post, hlog, ho, hl, ha, ℓ, hc, hcall, hf, hf'⟩ := ih next
      (fun x hx => by rw [htime]; exact hd x (List.mem_cons_of_mem _ hx))
      (by rwa [htime]) (by rwa [htime])
    refine ⟨(dutyStepLog ρ y nd d).2 ++ pre, e, post, ?_, ho,
      hl.trans (congrArg Prod.fst h), ?_, ℓ, hc, hcall, ?_, ?_⟩
    · rw [List.cons_append, runDutiesLog_cons]
      change (dutyStepLog ρ y nd d).2 ++ (runDutiesLog ρ y next (ds ++ .attest :: tail)).2 = _
      rw [hlog, List.append_assoc]
    · erw [ρ.runDuties_cons y nd d ds, ← dutyStepLog_state ρ y nd d]
      exact ha
    · rw [List.foldl_append, closeReplay_duty]
      erw [ρ.runDuties_cons y nd d ds, ← dutyStepLog_state ρ y nd d]
      exact hf
    · erw [ρ.runDuties_cons y nd d ds, ← dutyStepLog_state ρ y nd d]
      exact hf'

private theorem tickLog_act_prefix {V : Type} [Fintype V] {ep : EpbsParams} {E : Env V}
    (ρ : Model.Run (epbsFamily ep) E) (nd : EngineNode ep E) (y : V) (t : Time)
    (hawake : E.awake y t) (hkey : ρ.ownKey y ∈ ρ.sel .localDuty) :
    ∃ tail, (tickLog ρ nd y t).2 =
      (actLog ((Model.protoOf (epbsFamily ep) E).clock nd.st t (Model.mempool ρ.inbox y t))
        (.tick t)).2 ++ tail := by
  unfold tickLog
  rw [ite_eq_left hawake]
  dsimp only
  let P := Model.protoOf (epbsFamily ep) E
  let start : EngineNode ep E := ⟨P.clock nd.st t (Model.mempool ρ.inbox y t), nd.seen⟩
  change ∃ tail, (runDutiesLog ρ y start (.tick t :: (P.duties t).tail)).2 ++ _ =
    (actLog start.st (.tick t)).2 ++ tail
  erw [runDutiesLog_cons ρ start y (.tick t) (P.duties t).tail]
  have hstep : ∃ tail, (dutyStepLog ρ y start (.tick t)).2 =
      (actLog start.st (.tick t)).2 ++ tail := by
    unfold dutyStepLog
    rw [ite_eq_left (show ρ.ownKey y ∈ ρ.sel (P.role (.tick t)) from hkey)]
    exact ⟨_, rfl⟩
  obtain ⟨tail, ht⟩ := hstep
  erw [ht]
  simp only [List.append_assoc]
  exact ⟨_, rfl⟩

/-- The first call of an awake tick event is the AC tick, before any release or
later duty. At the joined regular close its actual post-state has the update's locks. -/
theorem eventLog_regular_head {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
    (r : (epbsSystem ep V).Run) (y : V) {j : Nat} {t : Time} {s : Nat}
    (he : r.2.events[j]? = some (.tick y t)) (hawake : r.1.awake y t)
    (hv : r.2.ExecutionValid) :
    let L := (Model.protoOf (epbsFamily ep) r.1).clock (r.2.stateBefore j y).st t
      (Model.mempool r.2.inbox y t)
    AC.joined (params L) (eraseState L.node.ac) t → (params L).slot t = s + 1 →
    t = (params L).ts ((params L).slot t) + 2 * (params L).Δ →
    ∃ e, (eventLog r y j)[0]? = some e ∧ e.origin = .duty (.tick t) ∧
      e.acPre = L.node.ac ∧
      e.acPost.locks = (AC.regular (params L) (eraseState L.node.ac)
        (eraseFrame L.node.fg.toFrame) t s).locks := by
  intro L hjoin hslot ht
  have hkey : r.2.ownKey y ∈ r.2.sel .localDuty := by
    rw [show r.2.sel .localDuty = Finset.univ from hv.selValid .localDuty]
    exact Finset.mem_univ _
  obtain ⟨tail, hp⟩ := tickLog_act_prefix r.2 (r.2.stateBefore j y) y t hawake hkey
  obtain ⟨e, hlog, ho, hpre, hpost⟩ := actLog_tick_regular_locks L hjoin hslot ht
  refine ⟨e, ?_, ho, hpre, hpost⟩
  unfold eventLog
  rw [he]
  dsimp only
  rw [ite_eq_left (rfl : y = y)]
  change ((tickLog r.2 (r.2.stateBefore j y) y t).2)[0]? = some e
  erw [hp, hlog]
  rfl

private theorem healthy_restart_time_atCut {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} {g : Time}
    (hh : HealthyRun r g) (y : V) (i : Nat) :
    (Reads.atCut r y i).node.ac.restartTime ≤ (↑(max g 0) : WithBot Time) := by
  let Q := fun L : Local ep (Model.pubOf r.1) => L.node.ac.restartTime ≤ (↑(max g 0) : WithBot Time)
  change Q (r.2.stateBefore i y).st
  have ha (L : Local ep (Model.pubOf r.1)) d (h : Q L) : Q (act L d).1 := by
    unfold Q at h ⊢
    rwa [act_restartTime]
  have hr (L : Local ep (Model.pubOf r.1)) o ds (h : Q L) : Q (recordOwn L o ds) := by
    unfold Q at h ⊢
    rwa [recordOwn_restartTime]
  induction i with
  | zero => exact bot_le
  | succ i ih =>
    cases he : r.2.events[i]? with
    | none =>
      have hlen := List.getElem?_eq_none_iff.mp he
      unfold Model.Run.stateBefore at ih ⊢
      rwa [List.take_of_length_le (hlen.trans (Nat.le_succ i)), ← List.take_of_length_le hlen]
    | some e =>
      rw [r.2.stateBefore_succ he]
      by_cases hw : e.node = y
      · cases e with
        | tick w t =>
          change w = y at hw
          subst w
          rw [Model.Run.step, Function.update_self]
          exact r.2.tick_invariant Q _ y t (fun L d _ => ha L d) (fun L o ds _ => hr L o ds) ih
        | deliver w o t =>
          change w = y at hw
          subst w
          rw [Model.Run.step, Function.update_self]
          exact r.2.deliver_invariant Q _ y o t (fun L d _ => ha L d) (fun L x ds _ => hr L x ds) ih
        | restart w t =>
          change w = y at hw
          subst w
          rw [Model.Run.step, Function.update_self]
          exact WithBot.coe_le_coe.mpr (restart_event_le_gst_of_healthy hh.1.1 hh.2.2
            (List.mem_iff_getElem?.mpr ⟨i, he⟩))
      · cases e <;> simp only [Model.Event.node] at hw <;>
        rw [Model.Run.step, Function.update_of_ne (Ne.symm hw)] <;> exact ih

/-- The first call at the healthy closing tick performs the joined regular
update for the previous slot in the reader's pre-event frame. -/
theorem eventLog_healthy_regular_close {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} {g : Time} {s j : Nat} {y : V}
    (hh : HealthyRun r g) (hg : max g 0 ≤ slotStart r s)
    (he : r.2.events[j]? = some (.tick y (slotStart r (s + 1) + 2 * r.1.ΔAC))) :
    let t := slotStart r (s + 1) + 2 * r.1.ΔAC
    let L := (Model.protoOf (epbsFamily ep) r.1).clock (r.2.stateBefore j y).st t
      (Model.mempool r.2.inbox y t)
    let A := eraseState L.node.ac
    let Φ := eraseFrame L.node.fg.toFrame
    let D := {A.headView Φ s ⊤ with support :=
      (A.headView Φ s (Goldilocks.AC.ETime.of ((params L).ts s + 2 * (params L).Δ))).support}
    (params L).slot t = s + 1 ∧
    (⟨.regular, Φ, t, s, D, none, none, none⟩ : Tally _) ∈ Reads.talliesAt r y j ∧
    ∃ e, (eventLog r y j)[0]? = some e ∧
      e.acPre = L.node.ac ∧
      e.acPost.locks = (AC.regular (params L) (eraseState L.node.ac)
        (eraseFrame L.node.fg.toFrame) t s).locks := by
  let t := slotStart r (s + 1) + 2 * r.1.ΔAC
  let L := (Model.protoOf (epbsFamily ep) r.1).clock (r.2.stateBefore j y).st t
    (Model.mempool r.2.inbox y t)
  have hΔ := r.1.ΔAC_pos
  have hlo : slotStart r (s + 1) ≤ t := le_add_of_nonneg_right (by positivity)
  have hhi : t < slotStart r (s + 1 + 1) := by
    dsimp only [t, slotStart]
    simp only [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    linarith only [hΔ]
  have hs : (params L).slot t = s + 1 := ProtocolBlocks.slot_of_mem (params L) (s + 1) hlo hhi
  have ht : t = (params L).ts ((params L).slot t) + 2 * (params L).Δ := by rw [hs]; rfl
  have hj : AC.joined (params L) (eraseState L.node.ac) t := by
    unfold AC.joined
    rw [hs, show ((s + 1 : Nat) : Int) - 1 = s by omega]
    exact (healthy_restart_time_atCut hh y j).trans (WithBot.coe_le_coe.mpr hg)
  have hmem := List.mem_iff_getElem?.mpr ⟨j, he⟩
  have ha := hh.1.1.tick_awake y t hmem
  obtain ⟨e, hlog, -, hpre, hpost⟩ := eventLog_regular_head r y he ha hh.1.1 hj hs ht
  let A := eraseState L.node.ac
  let Φ := eraseFrame L.node.fg.toFrame
  let D := {A.headView Φ s ⊤ with support :=
    (A.headView Φ s (Goldilocks.AC.ETime.of ((params L).ts s + 2 * (params L).Δ))).support}
  let q : Tally _ := ⟨.regular, Φ, t, s, D, none, none, none⟩
  let U : Local ep (Model.pubOf r.1) := { L with
    node := (Goldilocks.Node.acCall L.key L.node t .tick).1 }
  have hreg : (AC.regular (params L) A Φ t s).tallies = q :: L.node.ac.tallies := by
    classical
    unfold AC.regular
    dsimp only
    split
    · rfl
    · simp only [AC.record]
      split_ifs <;> rfl
  have hU : ∃ qs, U.node.ac.tallies = qs ++ q :: L.node.ac.tallies := by
    have hhead : t ≠ (params L).ts ((params L).slot t) + (params L).Δ := by
      intro heq
      have hΔ' : 0 < (params L).Δ := hΔ
      linarith only [ht, heq, hΔ']
    change ∃ qs, (AC.tick (params L) A Φ t L.key).1.tallies = _
    unfold AC.tick
    rw [ite_eq_right (not_not_intro hj), ite_eq_right hhead, ite_eq_left ht, hs]
    simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
    split
    · exact ⟨[_], congrArg (List.cons _) hreg⟩
    · exact ⟨[], hreg⟩
  obtain ⟨pre, hpre'⟩ := hU
  have hmoved := nodeStepOn_tickCall r hh.1.1
    (Compat.wMoved_step r U _ (fun _ => True)) y he ha trivial (by
      have hstart : (tickPre r y j t []).1.st = L := by
        rw [tickPre_eq]
        rfl
      change Compat.WMoved r U { (tickPre r y j t []).1.st with
        node := (Goldilocks.Node.acCall (tickPre r y j t []).1.st.key
          (tickPre r y j t []).1.st.node t .tick).1 }
      rw [hstart]
      exact Compat.wMoved_refl (r := r) (P0 := U))
  obtain ⟨post, hpost', -⟩ := Compat.wMoved_iff.mp hmoved
  refine ⟨hs, (mem_talliesAt_of_append (qs := post ++ pre ++ [q]) ?_).mpr ?_, e, hlog, hpre, hpost⟩
  · rw [hpost', hpre']
    simp only [List.append_assoc, List.singleton_append]
    rfl
  · exact List.mem_append_right _ (List.mem_singleton_self q)

open Goldilocks.AC Compat in
/-- If the healthy casts name the same candidate and resolve above the reader's
floor, the exact regular tick installs its still-unexpired fast lock. -/
theorem healthy_close_fast_lock {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} {g z : Time} {s j : Nat} {y : V} {b : Node}
    (hh : HealthyRun r g) (hn : NetService r g z) (hz : z ≤ r.2.horizon)
    (hs : 1 ≤ s) (hg : g ≤ slotStart r (s - 1)) (hgs : max g 0 ≤ slotStart r s)
    (hf : slotStart r s + 3 * r.1.ΔAC ≤ z)
    (he : r.2.events[j]? = some (.tick y (slotStart r (s + 1) + 2 * r.1.ΔAC)))
    (hy : r.2.point.HonestAt y (evtTime r j))
    (hcasts : ∀ a i, EmittedAt r a i → a.slot = s →
      r.2.point.HonestAt (r.2.key a.signer) r.2.horizon → a.target = b)
    (hfloor : ∀ B ∈ HonestBlocks r, B.root = b.root →
      Goldilocks.Anc (HonestBlocks r) (Reads.atCut r y (j + 1)).node.fg.F B ∧
      B.slot ≤ s ∧ (B.slot = s → b.status = .pending)) :
    let t := slotStart r (s + 1) + 2 * r.1.ΔAC
    let L := (Model.protoOf (epbsFamily ep) r.1).clock (r.2.stateBefore j y).st t
      (Model.mempool r.2.inbox y t)
    let sp := params L
    let Φ := eraseFrame L.node.fg.toFrame
    let A := eraseState L.node.ac
    Φ.tree.Finite → Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree →
    Confirmation.Candidate Φ s b → b.root ≠ sp.genesisRoot →
    (Extends Φ b (AC.anchor sp A Φ t) ∨ Extends Φ (AC.anchor sp A Φ t) b) →
    ∃ e expiry, (eventLog r y j)[0]? = some e ∧
      (⟨b, s, true, expiry⟩ : Lock) ∈ e.acPost.locks ∧ sp.slot t ≤ expiry ∧ sp.slot t ≤ s + 2 := by
  classical
  intro t L sp Φ A hfin hkey hc hgen hanchor
  obtain ⟨hslot, hq, e, hlog, -, hpost⟩ := eventLog_healthy_regular_close hh hgs he
  let seats := r.2.sel (.c1 s)
  let H := seats.filter fun k => r.2.point.HonestAt (r.2.key k) r.2.horizon
  have hcard : seats.card = sp.committeeSize := by
    have h := (show r.2.ExecutionValid from hh.1.1).selValid (.c1 s)
    change seats.card = min ep.headSeats (Fintype.card V) at h
    exact h.trans (min_comm _ _)
  have hp : seats.Nonempty := Finset.card_pos.mp (by
    rw [hcard]
    exact lt_min (Fintype.card_pos_iff.mpr ⟨y⟩) ep.headSeats_pos)
  have hΔ := r.1.ΔAC_pos
  have hhf := seatHonestMajority_iff.mp (seatHonestMajority_of_healthy hh.2.2 (s := s)
    (show max g 0 ≤ slotStart r s + r.1.ΔAC by linarith only [hgs, hΔ])
    (show slotStart r s + r.1.ΔAC ≤ r.2.horizon by linarith only [hz, hf, hΔ])) hp
  have hdiff : seats \ H = seats.filter fun k => ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon := by
    ext k
    simp only [H, Finset.mem_sdiff, Finset.mem_filter]
    tauto
  have hpart : (A.headView Φ s ⊤).participants ⊆ seats := by
    intro k hk
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨-, -, -, -, _, hR, -, hAU, -, -⟩ := regular_event hh.1.1 y hq rfl
    obtain ⟨u, hu, hslot'⟩ := (AC.regTally_iff.mp hR).2.2.2.2.1 a ha
    change a.slot = s at hslot'
    have hseat := (seated_iff.mp (seated_atCut hh.1.1 y (j + 1))).2 _ (hAU _ hu)
    rw [hslot'] at hseat
    exact hseat
  have hlock := AC.regular_fast_lock_of_unanimous (t := t) hfin hkey hc hgen seats H
    (Finset.filter_subset _ _) hcard (hdiff.symm ▸ hhf) hpart (fun k hk => by
      obtain ⟨hks, hkh⟩ := Finset.mem_filter.mp hk
      obtain ⟨a, ha, hak, hsu, hu, i, hei, has⟩ :=
        healthy_regular_support_of_seat hh hn hz hs hg hf hq rfl rfl hy hks hkh
          (fun a i hai hak has B hB hr => by
            have ht := hcasts a i hai has (hak.symm ▸ hkh)
            simpa only [ht, has] using hfloor B hB (hr.trans (congrArg Node.root ht)))
      exact ⟨a, ha, hak, hsu, hcasts a i hei has (hak.symm ▸ hkh), hu⟩) hanchor
  have hle : sp.slot t ≤ s + 2 := by rw [hslot]; omega
  exact ⟨e, _, hlog, hpost.symm ▸ hlock, AC.slot_le_fastExpiry hle, hle⟩

/-- At an awake regular-close tick, a scheduled FG member's actual `.toFG` duty starts
with the exact locks installed by the first logged call, even if the frame has changed. -/
theorem eventLog_regular_attest_locks {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
    (r : (epbsSystem ep V).Run) (y : V) {j : Nat} {t : Time}
    (he : r.2.events[j]? = some (.tick y t)) (hawake : r.1.awake y t)
    (hv : r.2.ExecutionValid) (hkey : r.2.ownKey y ∈ r.2.sel .fg)
    (hmid : t % (4 * r.1.ΔAC) = 2 * r.1.ΔAC) :
    let L := (Model.protoOf (epbsFamily ep) r.1).clock (r.2.stateBefore j y).st t
      (Model.mempool r.2.inbox y t)
    (params L).ts ((params L).slot t) + 2 * (params L).Δ ≤ t →
    (params L).toParams.IsPublic t →
    ∃ (q : Nat) (e₀ e : LogEntry (params (r.2.stateBefore j y).st)),
      (eventLog r y j)[0]? = some e₀ ∧ (eventLog r y j)[q]? = some e ∧
      e.origin = .duty .attest ∧
      ∃ ℓ, e.cut = .ac ℓ ∧ ℓ.call = .toFG ∧ e.acPre.locks = e₀.acPost.locks ∧
        ℓ.frame = (fgBeforeCall r y j q).toFrame ∧
        ∃ ds tail, (Model.protoOf (epbsFamily ep) r.1).duties t = ds ++ .attest :: tail ∧
          let U := (tickPre r y j t ds).1.st
          e.acPre = U.node.ac ∧ fgBeforeCall r y j q = U.node.fg := by
  intro L ht hp
  let P := Model.protoOf (epbsFamily ep) r.1
  let nd : EngineNode ep r.1 := ⟨L, (r.2.stateBefore j y).seen⟩
  let a := actLog L (.tick t)
  let next := (dutyStepLog r.2 y nd (.tick t)).1.1
  have hlocal : r.2.ownKey y ∈ r.2.sel .localDuty := by
    rw [show r.2.sel .localDuty = Finset.univ from hv.selValid .localDuty]
    exact Finset.mem_univ _
  have hstep : dutyStepLog r.2 y nd (.tick t) =
      let b := releaseAllLog r.2 y (some (.tick t)) ⟨a.1.1, nd.seen⟩
        (r.2.signedCandidate y (.tick t) a.1.2)
      (b.1, a.2 ++ b.2) := by
    unfold dutyStepLog
    rw [ite_eq_left (show r.2.ownKey y ∈ r.2.sel (P.role (.tick t)) from hlocal)]
  have hnext : lockClock next.st = lockClock a.1.1 := by
    change lockClock (dutyStepLog r.2 y nd (.tick t)).1.1.st = _
    rw [hstep]
    exact late_releaseAll_locks r.2 y _ _ _ ht
  have htime : next.st.time = t := congrArg Prod.snd hnext
  let ds : List Duty := [.offer (((t / (4 * r.1.ΔAC)) : Int).toNat + 1), .receive t, .release]
  have hd : P.duties t = .tick t :: (ds ++ [.attest, .retry]) := by
    have hΔ : (0 : Int) < (params L).Δ := (params L).toParams.hΔ
    have hm : 2 * r.1.ΔAC ≠ 0 := mul_ne_zero (by decide) (ne_of_gt hΔ)
    change [Duty.tick t] ++ (if t > 0 ∧ t % (4 * r.1.ΔAC) = 0 then [_] else []) ++
      (if t % (4 * r.1.ΔAC) = 2 * r.1.ΔAC then [_] else []) ++ _ = _
    simp only [hmid, hm, and_false, ite_false, ite_true]
    rfl
  obtain ⟨pre, e, post, hrest, ho, hl, hA, ℓ, hc, hcall, hf, hF⟩ :=
    attest_suffix_locks r.2 y next ds [.retry] (by
      intro d hd
      rw [htime]
      simp only [ds, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl
      · exact Or.inr (Or.inr ⟨_, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)) (by rwa [htime]) (by rwa [htime]) hkey
  let e₀ := (a.2)[0]'(by exact Nat.zero_lt_succ 0)
  have h₀ : a.2 = [e₀] := rfl
  have hlock : a.1.1.node.ac.locks = e₀.acPost.locks := rfl
  let first := (dutyStepLog r.2 y nd (.tick t)).2
  have hfirst : first[0]? = some e₀ := by
    change (dutyStepLog r.2 y nd (.tick t)).2[0]? = _
    rw [hstep]
    change (a.2 ++ _)[0]? = _
    rw [h₀]
    rfl
  have hlog : ∃ rest, eventLog r y j = first ++ pre ++ e :: rest := by
    unfold eventLog
    rw [he]
    dsimp only
    rw [ite_eq_left (rfl : y = y)]
    unfold tickLog
    rw [ite_eq_left hawake]
    dsimp only
    rw [hd]
    change ∃ _, (runDutiesLog r.2 y nd (.tick t :: (ds ++ [.attest, .retry]))).2 ++ _ = _
    rw [runDutiesLog_cons]
    change ∃ _, (first ++ (runDutiesLog r.2 y next (ds ++ [.attest, .retry])).2) ++ _ = _
    rw [hrest]
    simp only [List.append_assoc, List.cons_append]
    exact ⟨_, rfl⟩
  obtain ⟨rest, hlog⟩ := hlog
  have hfg : fgBeforeCall r y j (first ++ pre).length = (r.2.runDuties y next ds).1.st.node.fg := by
    unfold fgBeforeCall
    rw [hlog, List.take_left]
    refine Eq.trans ?_ (show (first ++ pre).foldl closeReplay nd.st.node.fg = _ from by
      rw [List.foldl_append, show first = (dutyStepLog r.2 y nd (.tick t)).2 from rfl]
      erw [closeReplay_duty r.2 nd y (.tick t)]
      exact hf)
    congr 1
    funext fg e
    cases he : e.cut with
    | ac l => simp [closeReplay, he]
    | fg l => cases l with
      | block B ok => cases ok <;> simp [closeReplay, he]
      | attest B a => simp [closeReplay, he]
      | attestation a => simp [closeReplay, he]
  refine ⟨(first ++ pre).length, e₀, e, ?_, ?_, ho, ℓ, hc, hcall,
    hl.trans ((congrArg Prod.fst hnext).trans hlock), hF.trans (congrArg _ hfg).symm, ?_⟩
  · have hpos : 0 < first.length := List.getElem?_eq_some_iff.mp hfirst |>.choose
    rw [hlog, List.append_assoc, List.getElem?_append_left hpos]
    exact hfirst
  · rw [hlog, List.getElem?_append_right (by omega)]
    simp
  · refine ⟨.tick t :: ds, [.retry], hd, ?_⟩
    rw [tickPre_eq]
    erw [r.2.runDuties_cons y nd (.tick t) ds, ← dutyStepLog_state r.2 y nd (.tick t)]
    exact ⟨hA, hfg⟩

/-- Expose the actual duty prefix of the close report for provenance in its FG frame. -/
theorem close_attest_at_tick {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
    {r : (epbsSystem ep V).Run} {s j : Nat} {y : V}
    (hv : r.2.ExecutionValid)
    (he : r.2.events[j]? = some (.tick y (slotStart r (s + 1) + 2 * r.1.ΔAC)))
    (hawake : r.1.awake y (slotStart r (s + 1) + 2 * r.1.ΔAC)) :
    ∃ (q : Nat) (e₀ e : LogEntry (params (Reads.atCut r y j)))
      (ℓ : Goldilocks.ACLabel (epbsAC (params (Reads.atCut r y j)))),
      (eventLog r y j)[0]? = some e₀ ∧ (eventLog r y j)[q]? = some e ∧
      e.origin = .duty .attest ∧ e.cut = .ac ℓ ∧ ℓ.call = .toFG ∧
      e.acPre.locks = e₀.acPost.locks ∧ ℓ.frame = (fgBeforeCall r y j q).toFrame ∧
      (∃ pre tail, (Model.protoOf (epbsFamily ep) r.1).duties
          (slotStart r (s + 1) + 2 * r.1.ΔAC) = pre ++ .attest :: tail ∧
        let U := (tickPre r y j (slotStart r (s + 1) + 2 * r.1.ΔAC) pre).1.st
        e.acPre = U.node.ac ∧ fgBeforeCall r y j q = U.node.fg) := by
  let Δ := r.1.ΔAC
  let t := slotStart r (s + 1) + 2 * Δ
  have hΔ : 0 < Δ := r.1.ΔAC_pos
  have hkey : r.2.ownKey y ∈ r.2.sel .fg := by
    rw [show r.2.sel .fg = Finset.univ from hv.selValid .fg]
    exact Finset.mem_univ _
  have hmid : t % (4 * Δ) = 2 * Δ := by
    change (4 * Δ * ((s + 1 : Nat) : Int) + 2 * Δ) % (4 * Δ) = 2 * Δ
    rw [Int.add_emod, Int.mul_emod_right, zero_add, Int.emod_emod]
    exact Int.emod_eq_of_lt (Int.mul_nonneg (by decide) hΔ.le) (by linarith only [hΔ])
  let L := (Model.protoOf (epbsFamily ep) r.1).clock (r.2.stateBefore j y).st t
    (Model.mempool r.2.inbox y t)
  have hslot : (params L).slot t = s + 1 := by
    apply ProtocolBlocks.slot_of_mem
    · change slotStart r (s + 1) ≤ t
      dsimp only [t]
      exact le_add_of_nonneg_right (Int.mul_nonneg (by decide) hΔ.le)
    · change t < slotStart r (s + 1 + 1)
      dsimp only [t, slotStart]
      simp only [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
      linarith only [hΔ]
  have hlate : (params L).ts ((params L).slot t) + 2 * (params L).Δ ≤ t := by
    rw [hslot]
    exact le_rfl
  have hpublic : (params L).toParams.IsPublic t := by
    change Δ ∣ 4 * Δ * ((s + 1 : Nat) : Int) + 2 * Δ
    exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_left Δ 4) _) (dvd_mul_left Δ 2)
  obtain ⟨q, e₀, e, h₀, hq, ho, ℓ, hc, hcall, hl, hf, hU⟩ :=
    eventLog_regular_attest_locks r y he hawake hv hkey hmid hlate hpublic
  exact ⟨q, e₀, e, ℓ, h₀, hq, ho, hc, hcall, hl, hf, hU⟩

/-- At the next-slot midpoint tick the healthy reader's attestation uses the
regular-close locks, and its own pre-call state is joined and chained. -/
theorem healthy_close_attest_at_tick {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
    {r : (epbsSystem ep V).Run} {g : Time} {s j : Nat} {y : V}
    (hh : HealthyRun r g) (hg : max g 0 ≤ slotStart r s)
    (hz : slotStart r (s + 1) + 2 * r.1.ΔAC ≤ r.2.horizon)
    (hy : r.2.point.HonestAt y (slotStart r (s + 1) + 2 * r.1.ΔAC))
    (he : r.2.events[j]? = some (.tick y (slotStart r (s + 1) + 2 * r.1.ΔAC))) :
    ∃ (q : Nat) (e₀ e : LogEntry (params (Reads.atCut r y j)))
      (ℓ : Goldilocks.ACLabel (epbsAC (params (Reads.atCut r y j)))),
      (eventLog r y j)[0]? = some e₀ ∧ (eventLog r y j)[q]? = some e ∧
      e.origin = .duty .attest ∧ e.cut = .ac ℓ ∧ ℓ.call = .toFG ∧
      e.acPre.locks = e₀.acPost.locks ∧ ℓ.frame = (fgBeforeCall r y j q).toFrame ∧
      AC.joined (params (Reads.atCut r y j)) (eraseState e.acPre) (evtTime r j) ∧
      AC.LockChain (eraseFrame ℓ.frame) e.acPre := by
  let t := slotStart r (s + 1) + 2 * r.1.ΔAC
  have hstep : slotStart r (s + 1) = slotStart r s + 4 * r.1.ΔAC := by
    simp only [slotStart, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
  have hgt : max g 0 ≤ t := by dsimp only [t]; linarith only [hg, hstep, r.1.ΔAC_pos]
  have hawake := hh.2.2.2.1.2 y t hgt hz hy
  obtain ⟨q, e₀, e, ℓ, h₀, hq, ho, hc, hcall, hl, hf, pre, tail, hds, hA, hF⟩ :=
    close_attest_at_tick hh.1.1 he hawake
  let U := (tickPre r y j t pre).1.st
  obtain ⟨-, hChain, -⟩ := nodeStepOn_tickPre r
    ((nodeLift_true _).on fun _ => True).toStep y he hawake trivial hds trivial
  have hr : U.node.ac.restartTime ≤ (↑(max g 0) : WithBot Time) := by
    rw [show U = (tickPre r y j t pre).1.st from rfl, tickPre_eq]
    let Q := fun L : Local ep (Model.pubOf r.1) =>
      L.node.ac.restartTime ≤ (↑(max g 0) : WithBot Time)
    apply r.2.runDuties_invariant Q
    · intro L d _ h
      change (act L d).1.node.ac.restartTime ≤ (↑(max g 0) : WithBot Time)
      erw [act_restartTime L d]
      exact h
    · intro L o ds _ h
      change (recordOwn L o ds).node.ac.restartTime ≤ (↑(max g 0) : WithBot Time)
      erw [recordOwn_restartTime L o ds]
      exact h
    · exact healthy_restart_time_atCut hh y j
  have htime : evtTime r j = t := by simp only [evtTime, Model.Run.cutTime, he, Model.Event.time, t]
  have hs := (eventLog_healthy_regular_close hh hg he).1
  refine ⟨q, e₀, e, ℓ, h₀, hq, ho, hc, hcall, hl, hf, ?_, ?_⟩
  · unfold AC.joined
    rw [hA, htime]
    change U.node.ac.restartTime ≤
      (↑((params U).ts ((↑((params U).slot t) : Int) - 1)) : WithBot Time)
    change (params U).slot t = s + 1 at hs
    rw [hs, show ((s + 1 : Nat) : Int) - 1 = s by omega]
    exact hr.trans (WithBot.coe_le_coe.mpr hg)
  · rw [hA, hf, hF]
    exact (AC.nodeChain_iff.mp hChain).2.2.2

/-- Full participation supplies the actual `.toFG` cut at the next-slot midpoint
for each honest reader. -/
theorem exists_healthy_close_attest {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
    {r : (epbsSystem ep V).Run} {g : Time} {s : Nat} {y : V}
    (hh : HealthyRun r g) (hg : max g 0 ≤ slotStart r s)
    (hz : slotStart r (s + 1) + 2 * r.1.ΔAC ≤ r.2.horizon)
    (hy : r.2.point.HonestAt y (slotStart r (s + 1) + 2 * r.1.ΔAC)) :
    ∃ (j q : Nat) (e₀ e : LogEntry (params (Reads.atCut r y j)))
      (ℓ : Goldilocks.ACLabel (epbsAC (params (Reads.atCut r y j)))),
      r.2.events[j]? = some (.tick y (slotStart r (s + 1) + 2 * r.1.ΔAC)) ∧
      (eventLog r y j)[0]? = some e₀ ∧ (eventLog r y j)[q]? = some e ∧
      e.origin = .duty .attest ∧ e.cut = .ac ℓ ∧ ℓ.call = .toFG ∧
      e.acPre.locks = e₀.acPost.locks ∧ ℓ.frame = (fgBeforeCall r y j q).toFrame ∧
      AC.joined (params (Reads.atCut r y j)) (eraseState e.acPre) (evtTime r j) ∧
      AC.LockChain (eraseFrame ℓ.frame) e.acPre := by
  let t := slotStart r (s + 1) + 2 * r.1.ΔAC
  have hstep : slotStart r (s + 1) = slotStart r s + 4 * r.1.ΔAC := by
    simp only [slotStart, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
  have hgt : max g 0 ≤ t := by dsimp only [t]; linarith only [hg, hstep, r.1.ΔAC_pos]
  obtain ⟨j, he⟩ := List.mem_iff_getElem?.mp
    (hh.1.1.tick_total y t ((le_max_right g 0).trans hgt) hz hy (hh.2.2.2.1.2 y t hgt hz hy))
  obtain ⟨q, e₀, e, ℓ, h⟩ := healthy_close_attest_at_tick hh hg hz hy he
  exact ⟨j, q, e₀, e, ℓ, he, h⟩

/-- At the supplied close tick, uniqueness of the `.toFG` index identifies the
given call with the replay and lock transport witness, not a later state. -/
theorem regular_close_at_attest_index {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
    {r : (epbsSystem ep V).Run} {s j q : Nat} {y : V}
    {e : LogEntry (params (Reads.atCut r y j))}
    {ℓ : Goldilocks.ACLabel (epbsAC (params (Reads.atCut r y j)))}
    {g : Time} (hh : HealthyRun r g) (hg : max g 0 ≤ slotStart r s)
    (hz : slotStart r (s + 1) + 2 * r.1.ΔAC ≤ r.2.horizon)
    (hy : r.2.point.HonestAt y (slotStart r (s + 1) + 2 * r.1.ΔAC))
    (htick : r.2.events[j]? = some (.tick y (slotStart r (s + 1) + 2 * r.1.ΔAC)))
    (he : (eventLog r y j)[q]? = some e) (hc : e.cut = .ac ℓ)
    (ht : ℓ.call = .toFG) :
    ∃ e₀, (eventLog r y j)[0]? = some e₀ ∧
      e.acPre.locks = e₀.acPost.locks ∧ ℓ.frame = (fgBeforeCall r y j q).toFrame ∧
      AC.joined (params (Reads.atCut r y j)) (eraseState e.acPre) (evtTime r j) ∧
      AC.LockChain (eraseFrame ℓ.frame) e.acPre := by
  obtain ⟨q', e₀, e', ℓ', h₀, hq, _, hc', hcall, hlock, hf, hj, hchain⟩ :=
    healthy_close_attest_at_tick hh hg hz hy htick
  obtain rfl : q' = q := report_index_unique hq hc' hcall he hc ht
  obtain rfl : e' = e := Option.some.inj (hq.symm.trans he)
  obtain rfl : ℓ' = ℓ := Goldilocks.Cut.ac.inj (hc'.symm.trans hc)
  exact ⟨e₀, h₀, hlock, hf, hj, hchain⟩

end Consensus.EpbsGoldilocks.CallLog
