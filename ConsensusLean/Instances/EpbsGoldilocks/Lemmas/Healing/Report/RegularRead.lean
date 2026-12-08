module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.ClosePrefix
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.ReportFollow
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Reductions.FinalHeight
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.EarlyCut
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastAnchorNode
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastPayload
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.ReaderOld
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.ReaderWindowNode
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.WalkViews
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ReadCuts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.RestartBound
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Progress
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastOwnBallot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PoolSeats
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastRows
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CommitteeHalf
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.FirstTransfer
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposalHonest
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.WriteRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.Frame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.ProposalHeight
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CastWindow
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.ReportPair
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.RegularSupport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.NextSlotStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.FrameHeaders
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.SeedCandidacy
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # The node read after a regular close -/

public section

namespace Consensus.EpbsGoldilocks

open Family Model

variable {ep : EpbsParams} {p : Public}

private abbrev closeFields (L : Local ep p) : List Lock × Consensus.EpbsGoldilocks.Node × Time :=
  (L.node.ac.locks, L.node.ac.latestConfirmed, L.time)

private theorem late_head_record {sp : Goldilocks.AC.ACParams} (A : State sp.n)
    (Φ : Frame sp.n) (k : Fin sp.n) {t : Time}
    (ht : sp.ts (sp.slot t) + 2 * sp.Δ ≤ t) :
    (AC.tryHead sp (AC.optimistic sp A Φ t) Φ t k).1.latestConfirmed = A.latestConfirmed := by
  have hΔ := sp.toParams.hΔ
  have hhead : sp.ts (sp.slot t) + sp.Δ < t := by linarith
  have hopt : ¬ t < sp.ts (sp.slot t) + 2 * sp.Δ := not_lt.mpr ht
  simp [AC.tryHead, AC.optimistic, Confirmation.optimisticSelect, hhead, hopt]

private theorem late_message_record {sp : Goldilocks.AC.ACParams}
    (nd : Goldilocks.NodeState (epbsAC sp)) (k : Fin sp.n) (m : Message sp.n)
    {t : Time} (ht : sp.ts (sp.slot t) + 2 * sp.Δ ≤ t) :
    (Goldilocks.Node.onMessage k nd t m).1.ac.latestConfirmed = nd.ac.latestConfirmed := by
  let Φ := eraseFrame (Goldilocks.Node.frame nd)
  change (AC.tryHead sp (AC.optimistic sp (AC.receive sp (eraseState nd.ac) t m) Φ t)
    Φ t k).1.latestConfirmed = _
  rw [late_head_record _ _ _ ht]
  exact (AC.receive_locks m).2

private theorem late_block_record {sp : Goldilocks.AC.ACParams}
    (nd : Goldilocks.NodeState (epbsAC sp)) (k : Fin sp.n) (B : Beacon sp.n)
    {t : Time} (ht : sp.ts (sp.slot t) + 2 * sp.Δ ≤ t) :
    (Goldilocks.Node.onBlock k nd t B).1.ac.latestConfirmed = nd.ac.latestConfirmed := by
  classical
  unfold Goldilocks.Node.onBlock
  split
  · rfl
  split
  · rfl
  rename_i fg hfg
  let Φ := eraseFrame (Goldilocks.Node.frame {nd with fg := fg})
  let A := eraseState nd.ac
  let C := eraseBlock B
  let U := if ∃ D u, (D,u) ∈ A.blocks ∧ D.root = C.root then A else
    {A with blocks := (C,t) :: A.blocks}
  change (AC.tryHead sp (AC.optimistic sp U Φ t) Φ t k).1.latestConfirmed = _
  rw [late_head_record _ _ _ ht]
  unfold U
  split <;> rfl

private theorem late_ingest_fields (L : Local ep p) (o : Wire.Object p.n) (ds)
    (ht : (params L).ts ((params L).slot L.time) + 2 * (params L).Δ ≤ L.time) :
    closeFields (ingest L o ds) = closeFields L := by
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
    · exact Prod.ext (CallLog.late_message_locks L.node L.key m ht)
        (Prod.ext (late_message_record L.node L.key m ht) rfl)
    · rfl
  · split <;> rfl
  · rfl
  · rename_i i _
    split
    · rename_i k s dg _ _
      split
      · let B := i.beacon ep.genesisRoot dg k
        let held := i.header.heads.held.filter fun v => v.slot + 1 = s
        let decl : Declaration p.n Consensus.EpbsGoldilocks.Node :=
          ⟨held, i.header.heads.support ∩ held⟩
        let A := {L.node.ac with declarations := Function.update L.node.ac.declarations B.root decl}
        let nd := {L.node with ac := A}
        split <;> exact Prod.ext (CallLog.late_block_locks nd L.key B ht)
          (Prod.ext (late_block_record nd L.key B ht) rfl)
      · rfl
    · rfl

private theorem release_fields (L : Local ep p) : closeFields (release L) = closeFields L := by
  unfold release
  dsimp only
  split <;> rfl

private theorem late_retry_fields (n : Nat) (L : Local ep p)
    (ht : (params L).ts ((params L).slot L.time) + 2 * (params L).Δ ≤ L.time) :
    closeFields (retry n L) = closeFields L := by
  classical
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    unfold retry
    split
    · rfl
    · rename_i e _
      let S : Local ep p := {L with pending := L.pending.erase e}
      let U := release (ingest S e.1 e.2)
      have h : closeFields U = closeFields L :=
        (release_fields _).trans (late_ingest_fields S e.1 e.2 ht)
      exact (ih U (by rwa [show U.time = L.time from congrArg (Prod.snd ∘ Prod.snd) h])).trans h

private theorem late_ingest_release_fields (L : Local ep p) (o : Wire.Object p.n) (ds) (n : Nat)
    (ht : (params L).ts ((params L).slot L.time) + 2 * (params L).Δ ≤ L.time) :
    closeFields (retry n (release (ingest L o ds))) = closeFields L := by
  let U := release (ingest L o ds)
  have h : closeFields U = closeFields L :=
    (release_fields _).trans (late_ingest_fields L o ds ht)
  exact (late_retry_fields n U
    (by rwa [show U.time = L.time from congrArg (Prod.snd ∘ Prod.snd) h])).trans h

private theorem late_process_fields (L : Local ep p) (o : Wire.Object p.n) (ds)
    (ht : (params L).ts ((params L).slot L.time) + 2 * (params L).Δ ≤ L.time) :
    closeFields (process L o ds) = closeFields L := by
  unfold process
  refine List.foldlRecOn (motive := fun U => closeFields U = closeFields L) _ _ rfl ?_
  intro U h x _
  exact (late_ingest_release_fields U x ds _ (by rwa [show U.time = L.time from
    congrArg (Prod.snd ∘ Prod.snd) h])).trans h

private theorem late_recordOwn_fields (L : Local ep p) (o : Wire.Object p.n) (ds)
    (ht : (params L).ts ((params L).slot L.time) + 2 * (params L).Δ ≤ L.time) :
    closeFields (recordOwn L o ds) = closeFields L := by
  classical
  unfold recordOwn
  let S := noteProposals L [o] ds
  let U := retry (if L.atTick then 0 else (release (ingest S o ds)).pending.length)
    (release (ingest S o ds))
  have h : closeFields U = closeFields L := late_ingest_release_fields S o ds _ ht
  have hu : U.time = L.time := congrArg (Prod.snd ∘ Prod.snd) h
  change closeFields (match o.msg with
    | .data (.ac (.envelope e)) =>
      if e.signer = L.key ∧ Wire.authentic o (.envelope e) ∧
          (∃ B u, (B,u) ∈ U.node.ac.blocks ∧ e.Binds B id) then
        let W := publish U none (Goldilocks.Node.onMessage U.key U.node U.time
          (.observation ⟨e.slot,e.root,e.payload⟩))
        retry (if L.atTick then 0 else W.pending.length) W else U
    | _ => U) = closeFields L
  split
  · rename_i e _
    split
    · let m : Message p.n := .observation ⟨e.slot, e.root, e.payload⟩
      let W := publish U none (Goldilocks.Node.onMessage U.key U.node U.time m)
      have hlate : (params U).ts ((params U).slot U.time) + 2 * (params U).Δ ≤ U.time := by
        rwa [hu]
      have hw : closeFields W = closeFields U :=
        Prod.ext (CallLog.late_message_locks U.node U.key m hlate)
          (Prod.ext (late_message_record U.node U.key m hlate) rfl)
      have hW : W.time = L.time := hu
      exact (late_retry_fields _ W (by rwa [hW])).trans (hw.trans h)
    · exact h
  · exact h

private theorem late_act_fields (L : Local ep p) (d : Duty)
    (hd : (∀ t, d ≠ .tick t) ∧ (∀ t, d = .receive t → t = L.time))
    (ht : (params L).ts ((params L).slot L.time) + 2 * (params L).Δ ≤ L.time) :
    closeFields (act L d).1 = closeFields L := by
  classical
  cases d with
  | tick t => exact (hd.1 t rfl).elim
  | retry => exact late_retry_fields _ L ht
  | release => exact release_fields L
  | offer s => unfold act; dsimp only; split <;> rfl
  | propose s =>
    unfold act
    dsimp only
    split <;> (
      change ((AC.proposal (params L) (eraseState L.node.ac)
        (eraseFrame (Goldilocks.Node.frame L.node)) L.time).1.locks,
        (AC.proposal (params L) (eraseState L.node.ac)
        (eraseFrame (Goldilocks.Node.frame L.node)) L.time).1.latestConfirmed, L.time) = _
      unfold AC.proposal
      dsimp only
      split <;> rfl)
  | attest =>
    unfold act
    dsimp only
    split
    · rfl
    · split
      · rfl
      · split <;> rfl
  | receive t =>
    obtain rfl := hd.2 t rfl
    let S : Local ep p := {L with inbox := []}
    let step := fun (U : Local ep p) (x : Wire.Object p.n × List (Wire.Item p.n × Nat)) =>
      process U x.1 x.2
    have h : closeFields (L.inbox.foldl step S) = closeFields L := by
      refine List.foldlRecOn (motive := fun U => closeFields U = closeFields L) _ _ rfl ?_
      intro U hU x _
      exact (late_process_fields U x.1 x.2 (by rwa [show U.time = L.time from
        congrArg (Prod.snd ∘ Prod.snd) hU])).trans hU
    exact h

private theorem tick_regular_tally {sp : Goldilocks.AC.ACParams} (A : State sp.n) (Φ : Frame sp.n)
    {t : Time} {s : Nat} (self : Fin sp.n) (hjoin : AC.joined sp A t)
    (hslot : sp.slot t = s + 1) (ht : t = sp.ts (sp.slot t) + 2 * sp.Δ) :
    let D := {A.headView Φ s ⊤ with support := (A.headView Φ s
      (Goldilocks.AC.ETime.of (sp.ts s + 2 * sp.Δ))).support}
    let q : Tally sp.n := ⟨.regular, Φ, t, s, D, none, none, none⟩
    ∃ qs, (AC.tick sp A Φ t self).1.tallies = qs ++ A.tallies ∧ q ∈ qs := by
  classical
  intro D q
  have hr : (AC.regular sp A Φ t s).tallies = q :: A.tallies := by
    unfold AC.regular
    dsimp only
    split
    · rfl
    · split
      · rfl
      · unfold AC.record
        dsimp only
        split <;> rfl
  have hΔ := sp.toParams.hΔ
  have hhead : t ≠ sp.ts (sp.slot t) + sp.Δ := by intro e; linarith
  unfold AC.tick
  rw [ite_eq_right (not_not_intro hjoin), ite_eq_right hhead, ite_eq_left ht, hslot]
  simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
  split
  · obtain ⟨q', hq'⟩ : ∃ q', (AC.walk sp (AC.regular sp A Φ t s) Φ t false true).1.tallies =
        q' :: (AC.regular sp A Φ t s).tallies := ⟨_, rfl⟩
    refine ⟨[q', q], ?_, by simp⟩
    change (AC.walk sp (AC.regular sp A Φ t s) Φ t false true).1.tallies = _
    rw [hq', hr]; rfl
  · exact ⟨[q], hr, by simp⟩

private theorem headView_input {n : Nat} (A : State n) (Φ : Frame n) (s : Nat)
    (u : Goldilocks.AC.ETime) (input : _) :
    ({A with input := input} : State n).headView Φ s u = A.headView Φ s u := by
  unfold State.headView State.headStamp State.targetStamp
  rfl

private theorem regular_input_fields {sp : Goldilocks.AC.ACParams} (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) (s : Nat) (input : _) :
    let R := AC.regular sp {A with input := input} Φ t s
    let R₀ := AC.regular sp A Φ t s
    (R.locks, R.latestConfirmed) = (R₀.locks, R₀.latestConfirmed) := by
  classical
  have hl : AC.live sp {A with input := input} Φ t = AC.live sp A Φ t := by
    unfold AC.live AC.domain State.holds State.sampled
    rfl
  have hv (x : Consensus.EpbsGoldilocks.Node) :
      AC.veto sp {A with input := input} Φ t x = AC.veto sp A Φ t x := by
    unfold AC.veto AC.anchor
    rw [hl]
  have hf : AC.fastExpiry sp {A with input := input} Φ t s = AC.fastExpiry sp A Φ t s := by
    unfold AC.fastExpiry
    rw [hl]
  simp only [AC.regular, headView_input, hv, hl, hf]
  split
  · rfl
  · simp only [AC.record]
    split <;> (try split) <;> rfl

variable {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

set_option linter.unusedSectionVars false in
private theorem close_releaseAll (v : V) (nd : CallLog.EngineNode ep r.1) cs
    {t : Time} {fs : List Lock × Consensus.EpbsGoldilocks.Node × Time}
    (h : closeFields nd.st = fs) (hf : fs.2.2 = t)
    (ht : (params nd.st).ts ((params nd.st).slot t) + 2 * (params nd.st).Δ ≤ t) :
    closeFields (releaseAll (protoOf (epbsFamily ep) r.1) r.2.hash (r.2.ownKey v) nd cs).1.st =
      fs := by
  refine releaseAll_invariant (P := protoOf (epbsFamily ep) r.1)
    (fun L => closeFields L = fs) _ _ _ _ ?_ h
  intro L o ds _ hL
  have htime : L.time = t := (congrArg (Prod.snd ∘ Prod.snd) hL).trans hf
  exact (late_recordOwn_fields L o ds (by rwa [htime])).trans hL

set_option linter.unusedSectionVars false in
private theorem close_duties (v : V) (nd : CallLog.EngineNode ep r.1) (ds : List Duty)
    {t : Time} {fs : List Lock × Consensus.EpbsGoldilocks.Node × Time}
    (h : closeFields nd.st = fs) (hf : fs.2.2 = t)
    (ht : (params nd.st).ts ((params nd.st).slot t) + 2 * (params nd.st).Δ ≤ t)
    (hd : ∀ d ∈ ds, (∀ u, d ≠ .tick u) ∧ (∀ u, d = .receive u → u = t)) :
    closeFields (r.2.runDuties v nd ds).1.st = fs := by
  refine r.2.runDuties_invariant (fun L => closeFields L = fs) v ds nd ?_ ?_ h
  · intro L d hm hL
    have htime : L.time = t := (congrArg (Prod.snd ∘ Prod.snd) hL).trans hf
    obtain ⟨hn, hu⟩ := hd d hm
    exact (late_act_fields L d ⟨hn, by simpa only [htime] using hu⟩ (by rwa [htime])).trans hL
  · intro L o deps _ hL
    have htime : L.time = t := (congrArg (Prod.snd ∘ Prod.snd) hL).trans hf
    exact (late_recordOwn_fields L o deps (by rwa [htime])).trans hL

private theorem close_deliver (hv : r.2.ExecutionValid) (v : V)
    (nd : CallLog.EngineNode ep r.1) (o : (protoOf (epbsFamily ep) r.1).Object) {t : Time}
    (ht : (params nd.st).ts ((params nd.st).slot t) + 2 * (params nd.st).Δ ≤ t) :
    closeFields (r.2.deliver nd v o t).1.st =
      (nd.st.node.ac.locks, nd.st.node.ac.latestConfirmed, t) := by
  let P := protoOf (epbsFamily ep) r.1
  let start : CallLog.EngineNode ep r.1 := ⟨P.process nd.st o (digests r.2.hash o), nd.seen ++ [o]⟩
  let fs := (nd.st.node.ac.locks, nd.st.node.ac.latestConfirmed, t)
  have hsel : r.2.ownKey v ∈ r.2.sel (P.role (.receive t)) := by
    change r.2.ownKey v ∈ r.2.sel .localDuty
    rw [show r.2.sel .localDuty = Finset.univ from hv.selValid .localDuty]
    exact Finset.mem_univ _
  have hact : closeFields (P.act start.st (.receive t)).1 = fs := by
    let L : Local ep (pubOf r.1) := {start.st with time := t}
    change closeFields (act L (.receive t)).1 = closeFields L
    exact late_act_fields L _ ⟨by simp, by simp [L]⟩ ht
  have hstart : closeFields (r.2.dutyStep v start (.receive t)).1.st = fs := by
    rw (config := {transparency := .default}) [r.2.dutyStep_eq, ite_eq_left hsel]
    exact close_releaseAll (r := r) v _ _ hact rfl ht
  have hrest := close_duties (r := r) v _ [.release] hstart rfl ht (by simp)
  rw (config := {transparency := .default}) [r.2.deliver_eq]
  change closeFields (releaseAll P r.2.hash (r.2.ownKey v)
    (r.2.runDuties v start [.receive t, .release]).1 _).1.st = fs
  rw (config := {transparency := .default}) [r.2.runDuties_cons]
  exact close_releaseAll (r := r) v _ _ hrest rfl ht

private theorem close_tick (hv : r.2.ExecutionValid) (v : V) {j : Nat} {t : Time}
    (he : r.2.events[j]? = some (.tick v t)) (hw : r.1.awake v t = true)
    (ht : (params (Reads.atCut r v j)).ts ((params (Reads.atCut r v j)).slot t) +
      2 * (params (Reads.atCut r v j)).Δ ≤ t) :
    let L := (protoOf (epbsFamily ep) r.1).clock (Reads.atCut r v j) t (mempool r.2.inbox v t)
    closeFields (Reads.atCut r v (j + 1)) = closeFields (act L (.tick t)).1 := by
  intro L
  let P := protoOf (epbsFamily ep) r.1
  let nd := r.2.stateBefore j v
  let start : CallLog.EngineNode ep r.1 := ⟨P.clock nd.st t (mempool r.2.inbox v t), nd.seen⟩
  let rest := (P.duties t).tail
  have hd : P.duties t = .tick t :: rest := rfl
  have hL : start.st = L := rfl
  let fs := closeFields (act L (.tick t)).1
  have hf : fs.2.2 = t := rfl
  have hsel : r.2.ownKey v ∈ r.2.sel (P.role (.tick t)) := by
    change r.2.ownKey v ∈ r.2.sel .localDuty
    rw [show r.2.sel .localDuty = Finset.univ from hv.selValid .localDuty]
    exact Finset.mem_univ _
  have hfirst : closeFields (r.2.dutyStep v start (.tick t)).1.st = fs := by
    rw (config := {transparency := .default}) [r.2.dutyStep_eq, ite_eq_left hsel]
    have hact : closeFields (act start.st (.tick t)).1 = fs := by rw [hL]
    exact close_releaseAll (r := r) v _ _ hact hf ht
  have hrest := close_duties (r := r) v _ rest hfirst hf ht (by
    intro d hm
    change d ∈ (if t > 0 ∧ t % (4 * r.1.ΔAC) = 0 then [_] else []) ++
      (if t % (4 * r.1.ΔAC) = 2 * r.1.ΔAC then [_] else []) ++
      [Duty.receive t, .release, .attest, .retry] at hm
    split at hm <;> split at hm <;> simp_all <;> aesop)
  unfold Reads.atCut
  rw [r.2.stateBefore_succ he]
  simp only [Run.step, Function.update_self]
  rw (config := {transparency := .default}) [r.2.tick_of_awake _ v t hw, hd, r.2.runDuties_cons]
  exact close_releaseAll (r := r) v _ _ hrest hf ht

set_option maxHeartbeats 800000 in
-- The event induction elaborates dependent protocol objects at each event kind.
/-- At the next-slot midpoint, the reader still has the regular tick's locks and
record at the end of the timestamp. Headers agree across the pre-tick and read
frames, and pre-tick children of retained parents remain in the read frame.
The tick records the exact regular declaration before any delivery. -/
theorem regularClose_read (hv : (epbsSystem ep V).Valid r) {g : Time} {s jT : Nat} {v : V}
    (hH : (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r)
    (hgs : max g 0 ≤ slotStart r s)
    (hjT : r.2.events[jT]? = some (.tick v (slotStart r (s + 1) + 2 * r.1.ΔAC)))
    (hvT : r.2.point.HonestAt v (slotStart r (s + 1) + 2 * r.1.ΔAC)) :
    let T := slotStart r (s + 1) + 2 * r.1.ΔAC
    let P := Reads.atCut r v jT
    let L := localAt ep r v T
    let A := eraseState P.node.ac
    let Φ := eraseFrame (Goldilocks.Node.frame P.node)
    let Ψ := Goldilocks.Node.frame L.node
    let sp := params L
    L.time = T ∧ sp.slot T = s + 1 ∧
      L.node.ac.locks = (AC.regular sp A Φ T s).locks ∧
      L.node.ac.latestConfirmed = (AC.regular sp A Φ T s).latestConfirmed ∧
      (∀ C ∈ Φ.tree, ∀ D ∈ Ψ.tree, C.root = D.root → C = D) ∧
      (∀ C ∈ Ψ.tree, ∀ D ∈ Φ.tree, D.parent = some C.root → D ∈ Ψ.tree) ∧
      ∃ q ∈ Reads.talliesAt r v jT, q.kind = .regular ∧ q.slot = s ∧ q.frame = Φ ∧
        q.heads = {A.headView Φ s ⊤ with support := (A.headView Φ s
          (Goldilocks.AC.ETime.of ((params P).ts s + 2 * (params P).Δ))).support} := by
  intro T P L A Φ Ψ sp
  have hv' : r.2.ExecutionValid := hv
  have hΔ := r.1.ΔAC_pos
  have hstep : slotStart r (s + 1) = slotStart r s + 4 * r.1.ΔAC := by
    simp only [slotStart, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
  have hgT : max g 0 < T := by dsimp only [T]; linarith
  have hz : T ≤ r.2.horizon := (hv'.in_horizon _ (List.mem_of_getElem? hjT)).2
  have hw : r.1.awake v T := hH.2.1.2 v T hgT.le hz hvT
  have hslot : sp.slot T = s + 1 := by
    apply ProtocolBlocks.slot_of_mem
    · change slotStart r (s + 1) ≤ T
      dsimp only [T]
      linarith
    · change T < slotStart r (s + 1 + 1)
      dsimp only [T, slotStart]
      simp only [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
      linarith
  have hmid : T = sp.ts (sp.slot T) + 2 * sp.Δ := by rw [hslot]; rfl
  have hjoin : AC.joined sp A T := by
    unfold AC.joined
    rw [hslot]
    simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    exact (restartTime_le_gst hv hH v jT).trans (WithBot.coe_le_coe.mpr hgs)
  let k := ((epbsSystem ep V).trace r).endCut T
  have hk : k ≤ r.2.events.length := Nat.findGreatest_le _
  have hj : jT < r.2.events.length := (List.getElem?_eq_some_iff.mp hjT).1
  have hstamp : r.2.cutTime (jT + 1) = T := by simp [Run.cutTime, hjT, Event.time, T]
  have hjk : jT + 1 ≤ k := Nat.le_findGreatest (Nat.succ_le_of_lt hj) hstamp.le
  have hktop : r.2.cutTime k ≤ T := Nat.findGreatest_spec (P := fun i => r.2.cutTime i ≤ T)
    (Nat.succ_le_of_lt hj) hstamp.le
  have hmono : ∀ i j, i ≤ j → j ≤ r.2.events.length → r.2.cutTime i ≤ r.2.cutTime j :=
    ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
  let fs := ((AC.regular sp A Φ T s).locks, (AC.regular sp A Φ T s).latestConfirmed, T)
  have h₀ : closeFields (Reads.atCut r v (jT + 1)) = fs := by
    rw [close_tick hv' v hjT hw hmid.ge]
    let U := (protoOf (epbsFamily ep) r.1).clock P T (mempool r.2.inbox v T)
    let AU := eraseState U.node.ac
    let ticked := (AC.tick sp AU Φ T U.key).1
    let regular := AC.regular sp AU Φ T s
    have hjoin' : AC.joined sp AU T := hjoin
    have h : ticked.locks = regular.locks ∧ ticked.latestConfirmed = regular.latestConfirmed :=
      AC.tick_regular_read_fields (Φ := Φ) U.key hjoin' hslot hmid
    change (ticked.locks, ticked.latestConfirmed, T) = fs
    rw [h.1, h.2]
    exact congrArg (fun z : List Lock × Consensus.EpbsGoldilocks.Node => (z.1, z.2, T))
      (regular_input_fields A Φ T s U.node.ac.input)
  have hend : closeFields L = fs := by
    change closeFields (Reads.atCut r v k) = fs
    suffices h : ∀ i, jT + 1 ≤ i → i ≤ k → closeFields (Reads.atCut r v i) = fs by
      exact h k hjk le_rfl
    intro i hlo hhi
    induction i, hlo using Nat.le_induction with
    | base => exact h₀
    | succ i hlow ih =>
      have hi : i < r.2.events.length := by omega
      obtain ⟨e, he⟩ : ∃ e, r.2.events[i]? = some e :=
        ⟨r.2.events[i], List.getElem?_eq_getElem hi⟩
      have ht : r.2.cutTime (i + 1) = e.time := by simp only [Run.cutTime, he]
      have ht' : e.time = T := le_antisymm (ht ▸ (hmono _ _ hhi hk).trans hktop) (by
        rw [← ht, ← hstamp]
        exact hmono _ _ (by omega) (by omega))
      have ih := ih (by omega)
      change closeFields (r.2.stateBefore i v).st = fs at ih
      unfold Reads.atCut
      rw [r.2.stateBefore_succ he]
      by_cases hwv : e.node = v
      · cases e with
        | tick w t =>
          change w = v at hwv
          change t = T at ht'
          subst w t
          have hsame : r.2.events[jT] = r.2.events[i] := Option.some.inj
            ((List.getElem?_eq_getElem hj).symm.trans
              (hjT.trans (he.symm.trans (List.getElem?_eq_getElem hi))))
          exact (Nat.ne_of_lt hlow ((hv'.nodup.getElem_inj_iff).mp hsame)).elim
        | restart w t =>
          change w = v at hwv
          change t = T at ht'
          subst w t
          have hr := restart_event_le_gst_of_healthy hv hH (List.mem_of_getElem? he)
          exact (not_le_of_gt hgT hr).elim
        | deliver w o t =>
          change w = v at hwv
          change t = T at ht'
          subst w t
          simp only [Run.step, Function.update_self]
          rw [close_deliver hv' v (r.2.stateBefore i v) o hmid.ge]
          exact congrArg (fun z : List Lock × Consensus.EpbsGoldilocks.Node × Time =>
            (z.1, z.2.1, T)) ih
      · cases e <;> simp only [Event.node] at hwv <;>
          simpa only [Run.step, Function.update_of_ne (Ne.symm hwv)] using ih
  have hsub : Φ.tree ⊆ L.node.fg.tree := by
    rintro C ⟨B, hB, rfl⟩
    obtain ⟨⟨D,u⟩, hdu, hDB⟩ := List.mem_map.mp (Family.frame_header_retained r v jT B hB)
    change D = B at hDB
    have hErase : eraseBlock B = B := hDB ▸ blocks_erased hv v jT (D,u) hdu
    rw [hErase]
    have hheld : B ∈ P.node.fg.tree := hB.1
    exact store_tree_mono_le (r := r) (v := v) (i := jT) (m := k) (by omega) hk hheld
  have hroot := (Goldilocks.Store.accepted_tree _ _ _ L.node.fg
    (AC.nodeChain_iff.mp (Family.nodeChain_atCut r v k)).1).2.1.1
  refine ⟨congrArg (Prod.snd ∘ Prod.snd) hend, hslot, congrArg Prod.fst hend,
    congrArg (Prod.fst ∘ Prod.snd) hend,
    fun _ hC _ hD h => hroot (hsub hC) hD.1 h,
    fun _ hC _ hD hp => ⟨hsub hD, hC.2.tail ⟨hC.1, hsub hD, hp⟩⟩, ?_⟩
  let q : Tally sp.n := ⟨.regular, Φ, T, s, {A.headView Φ s ⊤ with support :=
    (A.headView Φ s (Goldilocks.AC.ETime.of (sp.ts s + 2 * sp.Δ))).support}, none, none, none⟩
  let U := (protoOf (epbsFamily ep) r.1).clock P T (mempool r.2.inbox v T)
  let U' : Local ep (pubOf r.1) :=
    {U with node := (Goldilocks.Node.acCall U.key U.node T .tick).1}
  have hjoin' : AC.joined sp (eraseState U.node.ac) T := hjoin
  obtain ⟨qs, hqs, hq⟩ := tick_regular_tally (eraseState U.node.ac) Φ U.key hjoin' hslot hmid
  have hmove : Compat.WMoved r U' (Reads.atCut r v (jT + 1)) :=
    Family.nodeStepOn_tickCall r hv (Compat.wMoved_step r U' _ (fun _ => True)) v hjT hw
      trivial (by rw [Family.tickPre_eq]; exact Compat.wMoved_refl)
  obtain ⟨pre, hpre, -⟩ := Compat.wMoved_iff.mp hmove
  have happ : (Reads.atCut r v (jT + 1)).node.ac.tallies = (pre ++ qs) ++ P.node.ac.tallies := by
    rw [hpre, List.append_assoc]
    exact congrArg (pre ++ ·) hqs
  refine ⟨_, (mem_talliesAt_of_append happ).mpr (List.mem_append_right _ hq), rfl, rfl, rfl, ?_⟩
  let AU : State sp.n := {A with input := U.node.ac.input}
  change {AU.headView Φ s ⊤ with
    support := (AU.headView Φ s
      (Goldilocks.AC.ETime.of (sp.ts s + 2 * sp.Δ))).support } = q.heads
  dsimp only [AU]
  rw [headView_input, headView_input]
  rfl

/-- If the close's post-event floor has not crossed the anchor, neither has the
floor of any earlier voter tally of this reader. The actual deadline unlock then
makes every stored close lock comparable with the pending anchor. -/
theorem final_anchor_reader_locks {g a z : Time} {B : Beacon (Fintype.card V)}
    (hh : HealthyRun r g) (hD : DrainedAt ep r g a B.slot z) (hB : B ∈ HonestBlocks r)
    (hs : 0 < B.slot) (hg : g ≤ slotStart r (B.slot - 1)) (hg₀ : max g 0 ≤ slotStart r B.slot)
    (hf : slotStart r B.slot + 3 * r.1.ΔAC ≤ z) (hF : CommitteeHonestHalf r B.slot)
    (hcasts : ∀ c k, EmittedAt r c k → c.slot = B.slot → c.target = ⟨B.root, .pending⟩)
    (hNext : ∀ c k, EmittedAt r c k → r.2.point.HonestAt (r.2.key c.signer) r.2.horizon →
      c.signer ∈ r.2.sel (.c1 c.slot) → B.slot ≤ c.slot → c.slot ≤ B.slot + 1 →
      RunExtends r ⟨B.root, .pending⟩ c.target)
    {y : V} {j : Nat}
    (hj : r.2.events[j]? = some (.tick y (slotStart r (B.slot + 1) + 2 * r.1.ΔAC)))
    (hy : r.2.point.HonestAt y (evtTime r j))
    (hpost : Goldilocks.Anc (HonestBlocks r) (Reads.atCut r y (j + 1)).node.fg.F B) :
    ∀ l ∈ (Reads.atCut r y j).node.ac.locks, NodesComparable r ⟨B.root, .pending⟩ l.target := by
  have hv := hh.1.1
  have hΔ := r.1.ΔAC_pos
  have hjl := (List.getElem?_eq_some_iff.mp hj).1
  have hjt : evtTime r j = slotStart r (B.slot + 1) + 2 * r.1.ΔAC := Family.evtTime_of hj
  let t := slotStart r (B.slot + 1) + r.1.ΔAC
  have htj : t < evtTime r j := by rw [hjt]; dsimp only [t]; linarith only [hΔ]
  have hth : t ≤ r.2.horizon :=
    htj.le.trans (hjt.symm ▸ (hv.in_horizon _ (List.mem_of_getElem? hj)).2)
  have hstep : slotStart r (B.slot + 1) = slotStart r B.slot + 4 * r.1.ΔAC := by
    simp only [slotStart, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
  have hgt : max g 0 ≤ t := by dsimp only [t]; linarith only [hstep, hg₀, hΔ]
  have hyt : r.2.point.HonestAt y t := fun h => hy (r.2.point.faultyAt_mono htj.le h)
  obtain ⟨d, hd⟩ := List.mem_iff_getElem?.mp
    (hv.tick_total y t ((le_max_right g 0).trans hgt) hth hyt (hh.2.2.2.1.2 y t hgt hth hyt))
  have hdl := (List.getElem?_eq_some_iff.mp hd).1
  have hdt : evtTime r d = t := Family.evtTime_of hd
  have hdj : d < j := by
    by_contra! h
    exact htj.not_ge (hdt ▸ Family.evtTime_le_evtTime hv h hdl)
  refine readerLocks_at_tick_node hv hh.1.2 hh.2.2 hB rfl hF hg₀ hd hj (hjt ▸ hy) hNext ?_
  intro q k hk hq hkind hslot st _ _ hframe hsub
  have hky : r.2.point.HonestAt y (r.2.cutTime (k + 1)) :=
    fun h => hy (r.2.point.faultyAt_mono (cutTime_le hv (by omega : k + 1 ≤ j + 1) hjl) h)
  have hpostB := (Family.F_anc_le hv y (show k + 1 ≤ j + 1 by omega)).mono
    (store_subset_honestBlocks hv (show j + 1 ≤ r.2.events.length by omega) hy)
  have hyd : r.2.point.HonestAt y (r.2.cutTime (d + 1)) := by
    change r.2.point.HonestAt y (evtTime r d)
    exact hdt.symm ▸ hyt
  obtain ⟨hb, hFb, H, hH, hvote⟩ := unlock_of_view hv hh.1.2 hD hB hs hg hf
    (fun c m hc _ _ hcs => congrArg Node.root (hcasts c m hc hcs))
    (fun c m hc hcs _ => congrArg Node.status (hcasts c m hc hcs))
    (by omega) hky hq hkind hslot (hpostB.trans hpost) (by omega) hyd hframe hsub
  exact ⟨hb, hFb, H, hH, fun k hk => by
    obtain ⟨c, h1, h2, h3, he⟩ := hvote k hk
    exact ⟨c, h1, h2, h3, he.symm ▸ Relation.ReflTransGen.refl⟩⟩

/-- At the logged final-anchor close, either report on the fixed pending line
or exhibit an earlier signed report strictly above the anchor's height. -/
theorem finalAnchorReportCover_of_drained (g a z : Time) : FinalAnchorReportCover r g a z := by
  refine (finalAnchorReportCover_iff r g a z).mpr ?_
  intro i B hh hP hs hgen hB hD hw hlogged y j q e ℓ _ htime hjz hy he _ hc hcall
  have hv := hh.1.1
  have hnc := hh.1.2
  have hΔ := r.1.ΔAC_pos
  have htick := (toFG_call_tick he hc hcall).1
  rw [htime] at htick
  have hstep : slotStart r (B.slot + 1) = slotStart r B.slot + 4 * r.1.ΔAC := by
    simp only [slotStart, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
  have hjt : evtTime r j = slotStart r B.slot + 6 * r.1.ΔAC := by
    rw [htime, hstep]; ring
  have hminus : slotStart r (B.slot - 1) = slotStart r B.slot - 4 * r.1.ΔAC := by
    have hcast : ((B.slot - 1 : Nat) : Int) = (B.slot : Int) - 1 := by omega
    simp only [slotStart, hcast, mul_sub, mul_one]
  have hg : g ≤ slotStart r (B.slot - 1) := by
    linarith only [hminus, hw, le_max_left g 0]
  have hg₀ : max g 0 ≤ slotStart r B.slot := by linarith only [hw, hΔ]
  have hf : slotStart r B.slot + 3 * r.1.ΔAC ≤ z := by linarith only [hjt, hjz, hΔ]
  have h5 : slotStart r B.slot + 5 * r.1.ΔAC ≤ z := by linarith only [hjt, hjz, hΔ]
  have hcasts : ∀ c k, EmittedAt r c k → c.slot = B.slot → c.target = ⟨B.root, .pending⟩ :=
    fun _ _ hc hs => final_anchor_casts_of_logged_casts hv
      (by linarith only [hf, hΔ] : slotStart r B.slot + r.1.ΔAC ≤ z) hlogged hc hs
  let _ : Nonempty V := ⟨y⟩
  have hF := committeeHonestHalf_of_healthy_gst hv hh.2.2
    (g_le_floor g _ (by linarith only [hΔ]))
  have hFs := committeeHonestHalf_of_healthy_gst hv hh.2.2 (σ := B.slot)
    ((le_max_left g 0).trans hg₀)
  have hK := jointCarryStep_of_rowSources hv hnc (g := g)
    (fun _ _ _ hdr _ => castRowSources_of_drained hv hnc hdr)
  obtain ⟨c, k, hk, hcs, hct, hkt, hvoted⟩ := final_anchor_seed_cast hh hD hB hs hg hg₀ hf hcasts
  have hkz : evtTime r k ≤ z := by linarith only [hkt, hf, hΔ]
  have hcr := congrArg Node.root hct
  have hNext := nextSlotBallot_above_of_pending_casts hv hnc hD hF hK
    (fun c k hc _ _ hcs => hcasts c k hc hcs) hB hs hg hf hk hkz hcs.ge hcs hcr h5 hvoted hFs
  have hkept : LineKeptByHonest r B (evtTime r j) := by
    refine lineKeptByHonest_iff.mpr fun c k hc hcH hkt' hcs' T hT hTr => ?_
    have hbefore : evtTime r k < 4 * r.1.ΔAC * (B.slot + 1 + 1 : Nat) := by
      change evtTime r k ≤ evtTime r j at hkt'
      rw [show 4 * r.1.ΔAC * ((B.slot + 1 + 1 : Nat) : Time) =
          slotStart r B.slot + 8 * r.1.ΔAC by
        simp only [slotStart, Nat.cast_add, Nat.cast_one, mul_add, mul_one]; ring]
      linarith only [hkt', hjt, hΔ]
    have hsl := emittedAt_slot_le hv hc hbefore
    obtain ⟨F, -, hext⟩ := runExtends_iff.mp
      (hNext c k hc hcH (emittedAt_seated hv hc) hcs' hsl)
    have hinj := (heldBlocks_coherent hv hnc).1.mono (honestBlocks_subset_held (r := r))
    obtain ⟨C, hC, hCr, hBC⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, F, ∅⟩) hinj hB hext
    obtain rfl : C = T := hinj hC hT (hCr.trans hTr.symm)
    exact Or.inr hBC
  obtain ⟨ha, p, hp, hheld, hseed⟩ := final_anchor_seed_at_proposal hh hD hB hF hK hP hk hcs hcr hkz
  have hi : evtTime r i = slotStart r B.slot := Family.evtTime_of hP.1.1
  have hpi : r.2.point.HonestAt (r.2.key B.proposer) (evtTime r i) :=
    fun h => hP.2 (r.2.point.faultyAt_mono (by rw [hi]; linarith only [hΔ]) h)
  have hdelay : max (evtTime r i) (max g 0) + r.1.ΔAC ≤ evtTime r j := by
    rw [hi, max_eq_left hg₀, hjt]; linarith only [hΔ]
  rcases final_anchor_report_of_drained hh hD hB hF hK hvoted hkept hs hg hg₀ hf hgen
    hp hpi hheld hseed (Or.inl ha) htick hy hjz hdelay he hc hcall hcasts
    (fun hpost l hl _ _ => final_anchor_reader_locks hh hD hB hs hg hg₀ hf hFs hcasts hNext
      htick hy hpost l hl) with hreport | ⟨x, k, p, Φ, E, C, hk, h⟩
  · exact Or.inl hreport
  · exact Or.inr ⟨x, k, p, Φ, E, C, Or.inl hk, h⟩

/-- In the frame window the floor after a next-slot cast stays below the
proposal, and the cast's actual call frame has the proposal as a viable head
already held by the voter before its freeze. -/
private theorem next_cast_window_line {g b : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g) (hnet : NetService r g b)
    (hW : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀) (hNb : slotStart r N + 2 * r.1.ΔAC ≤ b)
    {i : Nat} {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B) (hs : s₀ ≤ B.slot)
    (hBN : B.slot + 1 ≤ N) {v : V} {j : Nat} {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r v j) {a : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a)
    (has : a.slot = B.slot + 1) (hy : r.2.point.HonestAt v (evtTime r j)) :
    Goldilocks.Anc (HonestBlocks r) (Reads.atCut r v (j + 1)).node.fg.F B ∧
      (∃ k ≤ j, B ∈ (Reads.atCut r v k).node.fg.tree ∧
        r.2.cutTime k < Goldilocks.AC.freeze (Family.params (Reads.atCut r v j))
          ((Family.params (Reads.atCut r v j)).slot q.time)) ∧
      eraseBlock B ∈ q.frame.tree ∧ eraseBlock B ∈ q.frame.viableHeads := by
  have hv := hh.1.1
  have hΔ := r.1.ΔAC_pos
  have hmono {u v : Nat} (huv : u ≤ v) : slotStart r u ≤ slotStart r v :=
    mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr huv) (by linarith only [hΔ])
  have hstep : slotStart r (B.slot + 1) = slotStart r B.slot + 4 * r.1.ΔAC := by
    simp only [slotStart, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
  obtain ⟨hsend, -, hjlo, hjhi⟩ := head_cast_sends hv hq ha
  have hjl := hsend.2.1
  rw [has, ← slotStart] at hjlo hjhi
  have hjlo' : slotStart r s₀ ≤ evtTime r j := by linarith only [hmono hs, hstep, hjlo, hΔ]
  have hjhi' : evtTime r j ≤ slotStart r N + 2 * r.1.ΔAC :=
    by linarith only [hmono hBN, hjhi, hΔ]
  obtain ⟨p, e, hit, he, hc, hp, hpred, hstrict⟩ := own_proposal_height_index_of_healthy hh hB
  have hx : r.2.point.HonestAt (r.2.key B.proposer) (evtTime r i) := by
    refine fun hf => hB.2 (r.2.point.faultyAt_mono ?_ hf)
    rw [hit]; linarith only [hΔ]
  have hil := (isCall_of_log_index (r := r)
    (show p < (eventLog r (r.2.key B.proposer) i).length by omega)).1
  have hB' : B ∈ (fgBeforeCall r (r.2.key B.proposer) i (p + 1)).tree := by
    obtain ⟨_, _, _, _, _, _, hblocks, _, _⟩ :=
      Goldilocks.Store.onBlock_fields (fgBeforeCall_of_accepted_block he hc)
    change (fgBeforeCall r (r.2.key B.proposer) i (p + 1)).blocks B.root = some B
    rw [hblocks, Function.update_self]
    rfl
  have hilo : slotStart r s₀ ≤ evtTime r i := hit ▸ hmono hs
  have hihi : evtTime r i ≤ slotStart r N + 2 * r.1.ΔAC :=
    by rw [hit]; linarith only [hmono hBN, hstep, hΔ]
  obtain ⟨hmax, htop, -⟩ := hW _ i p (by omega) hx hilo hihi
  have hpost := closePostFloor_of_frameWindow hh hW hp hx hB' (by omega)
    (fun ht => by have := htop.mpr ht; omega) (by omega) hjl hy hjlo' hjhi'
    (by linarith only [hg, hΔ])
  have hpre := ((Family.F_anc_le hv v (Nat.le_succ j)).mono
    (store_subset_honestBlocks hv (show j + 1 ≤ r.2.events.length by omega) hy)).trans hpost
  have hseed : ∃ x k, k ≤ r.2.events.length ∧ r.2.point.HonestAt x (r.2.cutTime k) ∧
      B ∈ (Reads.atCut r x k).node.fg.tree ∧ r.2.cutTime k ≤ 4 * r.1.ΔAC * B.slot + r.1.ΔAC := by
    refine ⟨_, i + 1, by omega, hx, (fgBeforeCall_tree_bounds (r := r) _ i (p + 1)).2 hB', ?_⟩
    change evtTime r i ≤ _
    rw [hit]; exact le_add_of_nonneg_right hΔ.le
  have hprev : a.slot - 1 = B.slot := by omega
  have hGST : max g 0 ≤ slotStart r B.slot := by linarith only [hg, hmono hs, hΔ]
  obtain ⟨k, hkj, hkB, hkt⟩ := line_stored_before_cast_freeze hv hnet hy (hjhi'.trans hNb)
    hq ha (hprev.symm ▸ (le_max_left g 0).trans hGST) (show B.slot < a.slot by omega) hseed hpre
  obtain ⟨-, hfreeze, -⟩ := cast_times hv hq ha (by omega)
  obtain ⟨m, _, _, hm, -, -, hf⟩ := cast_call_store hv hq ha
  have hd : max (evtTime r i) (max g 0) + r.1.ΔAC ≤ evtTime r j := by
    rw [hit, max_eq_left hGST]; linarith only [hjlo, hstep, hΔ]
  have hV := rooted_viable_at_close_of_signed_admission hW hh he hc hp hx
    (List.getElem?_eq_some_iff.mp hm).1 hy hilo hihi hjlo' hjhi' hpred hstrict hnet
    (hjhi'.trans hNb) hd
  exact ⟨hpost, ⟨k, hkj, hkB, hfreeze.symm ▸ hkt⟩,
    hf.symm ▸ ⟨⟨B, ⟨hV.1, hV.2.1⟩, rfl⟩, ⟨B, hV, rfl⟩⟩⟩

/-- Slot unanimity propagates through the next slot's honest casts in the frame window.
The recorded cast frame supplies the viable witness, and the earlier casts supply the
comparable pre-walk locks. No drained reset is assumed. -/
theorem nextBallotsAbove_of_frameWindow {g b : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g) (hnet : NetService r g b)
    (hb : b ≤ r.2.horizon)
    (hW : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀) (hNb : slotStart r N + 2 * r.1.ΔAC ≤ b)
    {i : Nat} {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B) (hs : s₀ ≤ B.slot)
    (hBN : B.slot + 1 ≤ N) (hcasts : HeadsTargetProposal r B) :
    ∀ a j, EmittedAt r a j → r.2.point.HonestAt (r.2.key a.signer) r.2.horizon →
      a.signer ∈ r.2.sel (.c1 (B.slot + 1)) → a.slot = B.slot + 1 →
      RunExtends r ⟨B.root, .pending⟩ a.target := by
  classical
  have hv := hh.1.1
  have hnc := hh.1.2
  have hΔ := r.1.ΔAC_pos
  have hmono {u v : Nat} (huv : u ≤ v) : slotStart r u ≤ slotStart r v :=
    mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr huv) (by linarith only [hΔ])
  have hstep : slotStart r (B.slot + 1) = slotStart r B.slot + 4 * r.1.ΔAC := by
    simp only [slotStart, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
  have hs₀ : 0 < s₀ := by
    by_contra! h
    have hzero : s₀ = 0 := by omega
    have hts : slotStart r s₀ = 0 := by simp [hzero, slotStart]
    linarith only [hg, hts, le_max_right g 0, hΔ]
  have hpos : 0 < B.slot := by omega
  have hprev : slotStart r B.slot = slotStart r (B.slot - 1) + 4 * r.1.ΔAC := by
    conv_lhs => rw [show B.slot = (B.slot - 1) + 1 by omega]
    simp only [slotStart, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
  have hGST : max g 0 ≤ slotStart r B.slot := by linarith only [hg, hmono hs, hΔ]
  have hg' : g ≤ slotStart r (B.slot - 1) := by
    linarith only [hg, hmono hs, hprev, le_max_left g 0]
  have hservice : slotStart r B.slot + 3 * r.1.ΔAC ≤ b := by
    linarith only [hmono hBN, hNb, hstep, hΔ]
  let _ : Nonempty V := ⟨r.2.key B.proposer⟩
  have hBH := honestProposal_mem_honestBlocks hv hnc hB hpos
  have hF := committeeHonestHalf_of_healthy_gst hv hh.2.2 (σ := B.slot)
    ((le_max_left g 0).trans hGST)
  let K := r.2.sel (.c1 B.slot)
  let H := K.filter (fun k => r.2.point.HonestAt (r.2.key k) r.2.horizon)
  have hcard : K.card = min ep.headSeats (Fintype.card V) :=
    (show r.2.ExecutionValid from hv).selValid (.c1 B.slot)
  have hne : K.Nonempty := Finset.card_pos.mp (hcard ▸ lt_min ep.headSeats_pos Fintype.card_pos)
  have hbad := seatHonestMajority_iff.mp (seatHonestMajority_of_healthy hh.2.2 (s := B.slot)
    (show max g 0 ≤ slotStart r B.slot + r.1.ΔAC by linarith only [hGST, hΔ])
    (show slotStart r B.slot + r.1.ΔAC ≤ r.2.horizon by linarith only [hservice, hb, hΔ])) hne
  have hsplit := Finset.card_filter_add_card_filter_not (s := K)
    (fun k => r.2.point.HonestAt (r.2.key k) r.2.horizon)
  have hlarge : K.card < 2 * H.card := by
    change 2 * (K.filter _).card < K.card at hbad
    dsimp only [H]; omega
  have hcomm : min (Fintype.card V) ep.headSeats ≤ 2 * H.card := by
    rw [min_comm, ← hcard]; exact hlarge.le
  have hinj := (heldBlocks_coherent hv hnc).1.mono (honestBlocks_subset_held (r := r))
  intro a j
  induction j using Nat.strong_induction_on generalizing a with
  | _ j ih =>
  intro ha _ _ has
  obtain ⟨q, hq, hqa, hqh⟩ := emittedAt_iff.mp ha
  have hjl := emittedAt_lt_length hv ha
  have hy : r.2.point.HonestAt (r.2.key a.signer) (evtTime r j) :=
    (head_cast_sends hv hq hqa).2.1 ▸ hqh
  obtain ⟨hpost, ⟨k, hkj, hkB, hkf⟩, hBt, hV⟩ := next_cast_window_line hh hnet hW hg hNb
    hB hs hBN hq hqa has hy
  have hBj := Family.fg_blocks_mono hv _ hkj hkB
  have hreach := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r (r.2.key a.signer) (j + 1))).1
  have hcoh := heldBlocks_coherent hv hnc
  have hsub := store_subset_honestBlocks hv (show j + 1 ≤ r.2.events.length by omega) hy
  have hBpost := Family.fg_blocks_mono hv _ (Nat.le_succ j) hBj
  have hFpost := ProtocolBlocks.anc_of_anc_universe hreach (hcoh.mono honestBlocks_subset_held)
    hsub hpost hBpost
  obtain ⟨A, hOwn, hKeep, hkind, hslot, hdl, hJoin, hRoot, hWI, hHeads, hPtc, hBlocks,
    hKeyed, hEmit, hReceipts, hEnv, hObs, hDecl, -, hLocks, -⟩ :=
    walkInput_of_head_cast_locks_own hv hq hqa hy
  have hA : CastState r (r.2.key a.signer) j q a A := castState_iff.mpr
    ⟨hKeep, hkind, hslot, hdl, hJoin, hRoot, hWI, hHeads, hPtc, hBlocks,
      hKeyed, hEmit, hReceipts, hEnv, hObs, hDecl⟩
  let sp := Family.params (Reads.atCut r (r.2.key a.signer) j)
  have hview : AC.views sp A q.frame q.time false = q.heads := by
    have := congrArg (fun l : List (Tally _) => l.head?.map Tally.heads) hWI
    simpa [AC.walk] using this
  have hqslot : q.slot = B.slot := by
    obtain ⟨-, -, -, -, W, hVT, -⟩ := Family.voter_event hv _ hq hkind
    rw [(AC.voterTally_iff.mp hVT).2.1, ← hslot, has, Nat.add_sub_cancel]
  have hK : q.heads.participants ⊆ K := by
    intro n hn
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hn
    rw [← hview] at hc
    obtain ⟨hcs, hc⟩ := AC.views_held_counts hc
    have hcs' : c.slot = B.slot := by rwa [← hslot, has, Nat.add_sub_cancel] at hcs
    have seated {d : HeadVote (Fintype.card V)} {u : Time} (hd : (d, u) ∈ A.heads) :=
      (Compat.seated_iff.mp (Compat.seated_atCut hv (r.2.key a.signer) (j + 1))).2 _ (hHeads hd)
    rcases hc with h | ⟨_, hd, _, _, _, hds, _, hdk, _⟩
    · obtain ⟨⟨d, u⟩, hu, rfl⟩ := List.mem_map.mp h
      change d.slot = B.slot at hcs'
      have hd := seated hu
      rw [hcs'] at hd
      exact hd
    · obtain ⟨⟨d, u⟩, hu, rfl⟩ := List.mem_map.mp hd
      change d.slot = c.slot at hds
      change d.signer = c.signer at hdk
      have hd := seated hu
      rw [hdk, hds, hcs'] at hd
      exact hd
  have hVotes : ∀ n ∈ H, ∃ c ∈ q.heads.held, c.signer = n ∧ c ∈ q.heads.support ∧
      c.target = ⟨B.root, .pending⟩ ∧ ∀ d ∈ q.heads.held, d.signer = n → d = c := by
    intro n hn
    obtain ⟨hns, hnH⟩ := Finset.mem_filter.mp hn
    obtain ⟨c, jc, hc, hcn, hcs⟩ := honest_seat_casts hv hb hh.2.2.2.1.2
      B.slot hpos hg' hservice n hns hnH
    have hct := headsTargetProposal_iff.mp hcasts c jc hc hcs
    have hroot := congrArg Node.root hct
    have heq : ∀ C ∈ HonestBlocks r, C.root = c.target.root → C = B := fun C hC hCr =>
      hinj hC hBH (hCr.trans hroot)
    obtain ⟨hheld, hsup, -⟩ := voter_view_supports_honest_cast hv hnc hnet hc
      (hcn ▸ hnH) hpos hcs ((le_max_left g 0).trans hGST) hq hkind hqslot hy hservice
      (fun C hC hCr => heq C hC hCr ▸ hpost)
      (fun C hC hCr => (heq C hC hCr).symm ▸ ⟨hcs.ge, fun _ => congrArg Node.status hct⟩)
    refine ⟨c, hheld, hcn, hsup, hct, ?_⟩
    intro d hd hdn
    exact views_honest_unique hv ha hA (hview.symm ▸ hheld) (hview.symm ▸ hd)
      (hdn.trans hcn.symm) (hcn ▸ hnH)
  have hEarlier : NextLineBefore r B j := nextLineBefore_iff.mpr <| by
    intro c jc hjc hc hcH hcs hlo hhi
    rcases (by omega : c.slot = B.slot ∨ c.slot = B.slot + 1) with h | h
    · rw [headsTargetProposal_iff.mp hcasts c jc hc h]
      exact ⟨B, hBH, .refl⟩
    · exact ih jc hjc c hc hcH (h ▸ hcs) h
  have hRun : ∀ l ∈ A.locks, sp.slot q.time - 1 ≤ l.slot →
      (∃ X ∈ q.frame.tree, X.root = l.target.root) →
      NodesComparable r ⟨B.root, .pending⟩ l.target := by
    intro l hl hls _
    have hls' : B.slot ≤ l.slot := by simpa only [sp, ← hslot, has, Nat.add_sub_cancel] using hls
    refine castLocks_comparable hv hnc hF hjl hy hq hqa has rfl hEarlier ?_ hLocks hOwn l hl hls'
    intro q' hq' hk hlo
    have hle : q'.slot ≤ B.slot + 1 := by
      have := optimistic_slot_le_cast hv hq hqa hq' hk
      omega
    exact (committeeHonestHalf_iff.mp hF) q'.slot hlo (by
      change slotStart r q'.slot ≤ r.2.horizon
      linarith only [hmono hle, hmono hBN, hNb, hb, hΔ])
  have hAnchor := castAnchor_comparable_node hv hnc hjl hy hq hqa (P := ⟨B.root, .pending⟩)
    rfl hBj hFpost hWI H hcomm (fun n hn => by
      obtain ⟨c, hhc, hcn, hsup, hct, -⟩ := hVotes n hn
      exact ⟨c, hsup, hhc, hcn, hct ▸ .refl⟩) hRun
  obtain ⟨aq, dq, hqd⟩ : ∃ aq dq, q.walkDomain = some (aq, dq) := by
    have hw := congrArg (fun l : List (Tally _) => l.head?.bind Tally.walkDomain) hWI
    unfold AC.walk at hw
    simp only [List.head?_cons, Option.bind_some] at hw
    exact ⟨_, _, hw.symm⟩
  have hext := nextSlot_cast_above hv hq hqa hqd hkj hkB hkf hBt rfl
    (show B.slot + 1 = a.slot from has.symm) (by omega) (Or.symm (hAnchor aq dq hqd))
    H K (Finset.filter_subset _ _) hK hlarge
    (fun n hn => by
      obtain ⟨c, hc, hcn, hsup, hct, huniq⟩ := hVotes n hn
      exact ⟨c, hc, hcn, hsup, hct ▸ .refl, huniq⟩) hBt hV .refl
  exact nextSlot_cast_above_run hv hjl hy hq hqa ⟨eraseBlock B, hBt, rfl⟩ hext

/-- In a warm frame window, slot unanimity gives the deadline unlock quorum without a drained
reset: the close's floor bound applies to each earlier tally, and service puts the honest
seats' actual casts in that tally's view. The same window propagates the line to the next slot. -/
theorem closeStoredLocks_of_window_casts {g b : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g) (hnet : NetService r g b)
    (hb : b ≤ r.2.horizon)
    (hW : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀) (hNb : slotStart r N + 2 * r.1.ΔAC ≤ b)
    {i : Nat} {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B) (hs : s₀ ≤ B.slot)
    (hBN : B.slot + 1 ≤ N) (hcasts : HeadsTargetProposal r B) : CloseStoredLocks r B := by
  classical
  have hv := hh.1.1
  have hnc := hh.1.2
  have hΔ := r.1.ΔAC_pos
  have hmono {u v : Nat} (huv : u ≤ v) : slotStart r u ≤ slotStart r v :=
    mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr huv) (by linarith only [hΔ])
  have hstep : slotStart r (B.slot + 1) = slotStart r B.slot + 4 * r.1.ΔAC := by
    simp only [slotStart, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
  have hs₀ : 0 < s₀ := by
    by_contra! h
    have hzero : s₀ = 0 := by omega
    have hts : slotStart r s₀ = 0 := by simp [hzero, slotStart]
    linarith only [hg, hts, le_max_right g 0, hΔ]
  have hpos : 0 < B.slot := by omega
  have hprev : slotStart r B.slot = slotStart r (B.slot - 1) + 4 * r.1.ΔAC := by
    conv_lhs => rw [show B.slot = (B.slot - 1) + 1 by omega]
    simp only [slotStart, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
  have hGST : max g 0 ≤ slotStart r B.slot := by linarith only [hg, hmono hs, hΔ]
  have hg' : g ≤ slotStart r (B.slot - 1) := by
    linarith only [hg, hmono hs, hprev, le_max_left g 0]
  have hservice : slotStart r B.slot + 3 * r.1.ΔAC ≤ b := by
    linarith only [hmono hBN, hNb, hstep, hΔ]
  let _ : Nonempty V := ⟨r.2.key B.proposer⟩
  have hBH := honestProposal_mem_honestBlocks hv hnc hB hpos
  have hF := committeeHonestHalf_of_healthy_gst hv hh.2.2 (σ := B.slot)
    ((le_max_left g 0).trans hGST)
  have hph : ProposalAcceptHeight r B :=
    proposalAcceptHeight_iff.mpr ⟨i, own_proposal_height_index_of_healthy hh hB⟩
  have hNext := nextBallotsAbove_of_frameWindow hh hnet hb hW hg hNb hB hs hBN hcasts
  have hline : ∀ a j, EmittedAt r a j → r.2.point.HonestAt (r.2.key a.signer) r.2.horizon →
      a.signer ∈ r.2.sel (.c1 a.slot) → B.slot ≤ a.slot → a.slot ≤ B.slot + 1 →
      RunExtends r ⟨B.root, .pending⟩ a.target := by
    intro a j ha hH hseat hlo hhi
    rcases (by omega : a.slot = B.slot ∨ B.slot + 1 = a.slot) with h | h
    · rw [headsTargetProposal_iff.mp hcasts a j ha h]
      exact ⟨B, hBH, .refl⟩
    · exact hNext a j ha hH (h ▸ hseat) h.symm
  refine closeStoredLocks_iff.mpr fun y j hj hy => ?_
  have hjl := (List.getElem?_eq_some_iff.mp hj).1
  have hjt := Family.evtTime_of hj
  have hlen := List.length_pos_iff.mpr (Family.tick_isCall hv hj).2
  have hV := closeViable_at_of_proposalHeight hh hnet hW hg hNb hB hs hBN hph hj hy hlen
  have hmem : B ∈ (Reads.atCut r y j).node.fg.toFrame.tree := by
    simpa only [fgBeforeCall, List.take_zero, List.foldl_nil] using
      (show B ∈ (fgBeforeCall r y j 0).toFrame.tree from ⟨hV.1, hV.2.1⟩)
  have hpost := closePostFloor_of_proposalHeight hh hW hg hB hs hBN hph hj hy
  let t := slotStart r (B.slot + 1) + r.1.ΔAC
  have htj : t < evtTime r j := by rw [hjt]; dsimp only [t, Model.Event.time]; linarith only [hΔ]
  have htz : t ≤ r.2.horizon := htj.le.trans
    (hjt.symm ▸ (hv.in_horizon _ (List.mem_of_getElem? hj)).2)
  have hgt : max g 0 ≤ t := by dsimp only [t]; linarith only [hstep, hGST, hΔ]
  have hyj : r.2.point.HonestAt y (evtTime r j) := hjt ▸ hy
  have hyt : r.2.point.HonestAt y t := fun h => hyj (r.2.point.faultyAt_mono htj.le h)
  obtain ⟨d, hd⟩ := List.mem_iff_getElem?.mp
    (hv.tick_total y t ((le_max_right g 0).trans hgt) htz hyt (hh.2.2.2.1.2 y t hgt htz hyt))
  have hdl := (List.getElem?_eq_some_iff.mp hd).1
  have hdt : evtTime r d = t := Family.evtTime_of hd
  have hdj : d < j := by
    by_contra! h
    exact htj.not_ge (hdt ▸ Family.evtTime_le_evtTime hv h hdl)
  refine close_stored_locks_of_nodesComparable hh.1 hjl hyj hmem fun l hl _ _ => ?_
  refine readerLocks_at_tick_node hv hnc hh.2.2 hBH rfl hF hGST hd hj hy hline ?_ l hl
  intro q k hk hq hkind hslot st _ _ hframe hsub
  have hky : r.2.point.HonestAt y (r.2.cutTime (k + 1)) :=
    fun h => hyj (r.2.point.faultyAt_mono (cutTime_le hv (by omega : k + 1 ≤ j + 1) hjl) h)
  have hfloor := ((Family.F_anc_le hv y (show k + 1 ≤ j + 1 by omega)).mono
    (store_subset_honestBlocks hv (show j + 1 ≤ r.2.events.length by omega) hyj)).trans hpost
  have hcard : (r.2.sel (.c1 B.slot)).card = min ep.headSeats (Fintype.card V) :=
    (show r.2.ExecutionValid from hv).selValid (.c1 B.slot)
  have hne : (r.2.sel (.c1 B.slot)).Nonempty :=
    Finset.card_pos.mp (hcard ▸ lt_min ep.headSeats_pos Fintype.card_pos)
  let H := (r.2.sel (.c1 B.slot)).filter (fun k => r.2.point.HonestAt (r.2.key k) r.2.horizon)
  have htime : slotStart r B.slot + r.1.ΔAC ≤ b := by linarith only [hservice, hΔ]
  have hbad := seatHonestMajority_iff.mp (seatHonestMajority_of_healthy hh.2.2 (s := B.slot)
    (show max g 0 ≤ slotStart r B.slot + r.1.ΔAC by linarith only [hGST, hΔ])
    (htime.trans hb)) hne
  have hsplit := Finset.card_filter_add_card_filter_not (s := r.2.sel (.c1 B.slot))
    (fun k => r.2.point.HonestAt (r.2.key k) r.2.horizon)
  have hlarge : (r.2.sel (.c1 B.slot)).card < 2 * H.card := by dsimp only [H]; omega
  have hinj := (heldBlocks_coherent hv hnc).1.mono (honestBlocks_subset_held (r := r))
  have hvotes : ∀ n ∈ H, ∃ c ∈ q.heads.support, c ∈ q.heads.held ∧ c.signer = n ∧
      c.target = ⟨B.root, .pending⟩ ∧ ∃ X ∈ q.frame.tree, X.root = B.root := by
    intro n hn
    obtain ⟨hns, hnH⟩ := Finset.mem_filter.mp hn
    obtain ⟨c, m, hc, hcn, hcs⟩ := honest_seat_casts hv hb hh.2.2.2.1.2
      B.slot hpos hg' hservice n hns hnH
    have hct := headsTargetProposal_iff.mp hcasts c m hc hcs
    have hroot := congrArg Node.root hct
    have heq : ∀ C ∈ HonestBlocks r, C.root = c.target.root → C = B := fun C hC hCr =>
      hinj hC hBH (hCr.trans hroot)
    obtain ⟨hheld, hsup, X, hX, hXr⟩ := voter_view_supports_honest_cast hv hnc hnet hc
      (hcn ▸ hnH) hpos hcs ((le_max_left g 0).trans hGST) hq hkind hslot hky hservice
      (fun C hC hCr => heq C hC hCr ▸ hfloor)
      (fun C hC hCr => (heq C hC hCr).symm ▸ ⟨hcs.ge, fun _ => congrArg Node.status hct⟩)
    exact ⟨c, hsup, hheld, hcn, hct, X, hX, hXr.trans hroot⟩
  obtain ⟨n, hn⟩ := Finset.card_pos.mp (show 0 < H.card by omega)
  obtain ⟨_, _, _, _, _, X, hX, hXr⟩ := hvotes n hn
  rw [hframe] at hX
  obtain ⟨C, ⟨hC, hFC⟩, hCe⟩ := hX
  have hCr : C.root = B.root := (congrArg Goldilocks.Block.root hCe).trans hXr
  have hyd : r.2.point.HonestAt y (r.2.cutTime (d + 1)) := by
    change r.2.point.HonestAt y (evtTime r d)
    exact hdt.symm ▸ hyt
  obtain rfl : C = B := hinj (store_subset_honestBlocks hv (by omega) hyd (hsub hC)) hBH hCr
  refine ⟨hC, hFC, H, ?_, fun n hn => ?_⟩
  · change min (Fintype.card V) ep.headSeats ≤ 2 * H.card
    rw [min_comm, ← hcard]
    exact hlarge.le
  · obtain ⟨c, hsup, hheld, hcn, hct, -⟩ := hvotes n hn
    exact ⟨c, hsup, hheld, hcn, hct ▸ .refl⟩

/-- Main's healing report input, from warm slot unanimity and the later fast-lock carry.
The next-slot ancestry needed at the close is derived here, not a supplier premise. -/
theorem acHealing_report_follow
    (heads : ∀ (r : (epbsSystem ep V).Run) g b, HealthyRun r g → NetService r g b →
      CatchRun r g (2 * r.1.ΔAC) → b ≤ r.2.horizon → ∀ s₀ N M top J,
      FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J →
      max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀ → slotStart r N + 2 * r.1.ΔAC ≤ b →
      ∀ i B, HonestProposal r i B → s₀ + 2 * ep.k ≤ B.slot → B.slot + 1 ≤ N →
        HeadsTargetProposal r B)
    (carry : ∀ (r : (epbsSystem ep V).Run) g b s₀ N M top J,
      WindowFastCarry r g b s₀ N M top J) :
    ∀ (r : (epbsSystem ep V).Run) g b, HealthyRun r g → NetService r g b →
      CatchRun r g (2 * r.1.ΔAC) → b ≤ r.2.horizon → ∀ s₀ N M top J,
      FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J →
      max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀ → slotStart r N + 2 * r.1.ΔAC ≤ b →
      ∀ i B, HonestProposal r i B → s₀ + 2 * ep.k ≤ B.slot → B.slot + 1 ≤ N →
      ∀ y, r.2.point.HonestAt y (slotStart r (B.slot + 1) + 2 * r.1.ΔAC) →
      ∃ j p Φ E R, ReportEntry r y j p Φ E ∧ R ∈ Φ.tree ∧ eraseBlock R = E ∧
        R ∈ HonestBlocks r ∧ slotStart r B.slot ≤ evtTime r j ∧
        evtTime r j ≤ slotStart r (B.slot + 1) + 2 * r.1.ΔAC ∧
        Goldilocks.Anc (HonestBlocks r) B R ∧
        ∀ w k, r.2.point.HonestAt w (evtTime r k) → ∀ e ∈ eventLog r w k, ∀ ℓ, e.cut = .ac ℓ →
        ℓ.call = .proposal → ∀ d h, ((epbsAC (Family.params (Reads.atCut r w k))).proposal
          e.acPre ℓ.frame (evtTime r k)).2 = some (d, h) →
        slotStart r (B.slot + 3) ≤ evtTime r k → evtTime r k ≤ slotStart r N →
        ∃ D ∈ ℓ.frame.tree, eraseBlock D = d.head ∧ D ∈ HonestBlocks r ∧
          Goldilocks.Anc (HonestBlocks r) R D := by
  intro r g b hh hnet hcatch hb s₀ N M top J hW hg hNb
  have hcasts := heads r g b hh hnet hcatch hb s₀ N M top J hW hg hNb
  exact reportFollow_of_heads_locks hh hnet hcatch hb hW hg hNb hcasts
    (fun i B hB hwarm hBN => closeStoredLocks_of_window_casts hh hnet hb hW hg hNb
      hB (by omega) hBN (hcasts i B hB hwarm hBN)) (carry r g b s₀ N M top J)

end Consensus.EpbsGoldilocks

end
