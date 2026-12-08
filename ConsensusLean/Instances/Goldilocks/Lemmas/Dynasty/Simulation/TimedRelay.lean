module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedRun
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.PostCarrierDeadline
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.CarrierStamp
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.MicroCoherence
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedTraceFrames
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedBlockValidity
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.SourceRelease
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.OwnCarrier
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedOwnBlock
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.ProposalRelease
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.DeadlineWake
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.Deadline
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.Holding
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.ProcessingCut

public section

/-! # Awake deadlines and network holding on the native dynasty run -/

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape Goldilocks.Simulation
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

/-- The native reader is awake from the effective source-or-wake start
through its call, without replaying the stock FG handler. -/
theorem projectedTrace_deadline_awake (hv : rho.ExecutionValid)
    (hcol : ¬ rho.HashCollision) {y : Fin (Fintype.card V)} {j : Nat}
    (hy : rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time j))
    (hc : (projectedTrace S epochOf rho hn).IsCall y j)
    {τ : Time} (hτ : 0 ≤ τ) :
    ∃ a, τ ≤ a ∧ (projectedTrace S epochOf rho hn).deadline y j τ
        (S.params (pubOf E) hn).Δ = a + (S.params (pubOf E) hn).Δ ∧
      rho.point.AwakeOnClosed (rho.key y) a ((projectedTrace S epochOf rho hn).time j) := by
  have hr := projectedTrace_localRun S epochOf rho hn hv hcol
  obtain ⟨a, ha, heq, hw⟩ := (projectedTrace S epochOf rho hn).deadline_awake_of_call
    hr.time_mono hc (hr.awake_of_call y j hy hc)
    (fun u => hr.restart_at_wake y u _ hy)
    (fun k hk hkj => hr.sleep_of_restart y k (hr.antitone hkj hy) hk)
    hτ (S.params (pubOf E) hn).Δ
  refine ⟨a, ha, heq, fun u hau huj => ?_⟩
  exact ((nativeTrace_awake_iff S epochOf rho hn y u).mp
    ((projectedTrace_awake S epochOf rho hn y u).mp (hw u hau huj))).1

/-- Native normal network service gives holding before the reader's
deadline. Holding alone does not assert local admission. -/
theorem projectedTrace_publication_held_before_deadline (hv : rho.ExecutionValid)
    (hcol : ¬ rho.HashCollision) {b : Time} (hbh : b ≤ rho.horizon)
    (hnet : rho.log.SyncUntil rho.point b)
    {x y : Fin (Fintype.card V)} {j : Nat} {τ : Time}
    {o : Wire (Fintype.card V) S.vote}
    (hrel : rho.releases (rho.key x) o τ) (hx : rho.key x ∉ rho.faultyAt τ)
    (hrow : ¬ rho.log.fgAtt o)
    (hy : rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time j))
    (hc : (projectedTrace S epochOf rho hn).IsCall y j) (hτ : 0 ≤ τ)
    (hb : (projectedTrace S epochOf rho hn).deadline y j τ (S.params (pubOf E) hn).Δ ≤ b)
    (hd : (projectedTrace S epochOf rho hn).deadline y j τ (S.params (pubOf E) hn).Δ ≤
      (projectedTrace S epochOf rho hn).time j) :
    ∃ d, rho.log.Held rho.point (rho.key y) o d ∧
      d < (projectedTrace S epochOf rho hn).deadline y j τ (S.params (pubOf E) hn).Δ := by
  apply CommLog.held_before_deadline_of_awake (p := rho.point)
    (show E.ΔAC ≤ (S.params (pubOf E) hn).Δ from le_rfl) hbh
    (fun a ha hb hh hy hw => hnet.msgs _ _ _ hrel hx hrow _ a ha hb hh hy hw)
    (fun d hd _ hf => hy (rho.faultyAt_mono hd hf))
    (projectedTrace_deadline_awake S epochOf rho hn hv hcol hy hc hτ) hb hd

/-- After GST the same holding kernel uses the effective source time, with
delivery needed only for deadlines up to `cut`. -/
theorem projectedTrace_publication_held_before_upTo (hv : rho.ExecutionValid)
    (hcol : ¬ rho.HashCollision) {g cut : Time} (hcut : cut ≤ rho.horizon)
    (hnet : rho.log.Delivers rho.point
      (fun a => max a g + E.ΔAC - 1) (fun a => max a g + E.ΔFG - 1) cut)
    {x y : Fin (Fintype.card V)} {j : Nat} {τ : Time}
    {o : Wire (Fintype.card V) S.vote}
    (hrel : rho.releases (rho.key x) o τ) (hx : rho.key x ∉ rho.faultyAt τ)
    (hrow : ¬ rho.log.fgAtt o)
    (hy : rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time j))
    (hc : (projectedTrace S epochOf rho hn).IsCall y j) (hτ : 0 ≤ τ)
    (hb : (projectedTrace S epochOf rho hn).deadline y j (max τ g)
      (S.params (pubOf E) hn).Δ ≤ cut)
    (hd : (projectedTrace S epochOf rho hn).deadline y j (max τ g)
      (S.params (pubOf E) hn).Δ ≤ (projectedTrace S epochOf rho hn).time j) :
    ∃ d, rho.log.Held rho.point (rho.key y) o d ∧
      d < (projectedTrace S epochOf rho hn).deadline y j (max τ g)
        (S.params (pubOf E) hn).Δ := by
  apply CommLog.held_before_deadline_of_awake (p := rho.point)
    (show E.ΔAC ≤ (S.params (pubOf E) hn).Δ from le_rfl) hcut _
    (fun d hd _ hf => hy (rho.faultyAt_mono hd hf))
    (projectedTrace_deadline_awake S epochOf rho hn hv hcol hy hc
      (hτ.trans (le_max_left _ _))) hb hd
  intro a ha hc hh hy hw
  have hg : max a g = a := max_eq_left ((le_max_right τ g).trans ha)
  have hc' : max a g + E.ΔAC - 1 ≤ cut := hg.symm ▸ hc
  have hh' : max a g + E.ΔAC - 1 ≤ rho.horizon := hg.symm ▸ hh
  have hy' : rho.key y ∉ rho.faultyAt (max a g + E.ΔAC - 1) := hg.symm ▸ hy
  have hw' : rho.point.AwakeOnClosed (rho.key y) a (max a g + E.ΔAC - 1) := hg.symm ▸ hw
  have h := hnet.msgs _ _ _ hrel hx hrow _ a ((le_max_left τ g).trans ha)
    hc' hh' hy' hw'
  change rho.log.Held rho.point (rho.key y) o (max a g + E.ΔAC - 1) at h
  rwa [hg] at h

/-- `projectedTrace_publication_held_before_upTo` at the horizon cut. -/
theorem projectedTrace_publication_held_before_psync (hv : rho.ExecutionValid)
    (hcol : ¬ rho.HashCollision) {g : Time} (hnet : rho.log.PSync rho.point g)
    {x y : Fin (Fintype.card V)} {j : Nat} {τ : Time}
    {o : Wire (Fintype.card V) S.vote}
    (hrel : rho.releases (rho.key x) o τ) (hx : rho.key x ∉ rho.faultyAt τ)
    (hrow : ¬ rho.log.fgAtt o)
    (hy : rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time j))
    (hc : (projectedTrace S epochOf rho hn).IsCall y j) (hτ : 0 ≤ τ)
    (hb : (projectedTrace S epochOf rho hn).deadline y j (max τ g)
      (S.params (pubOf E) hn).Δ ≤ rho.horizon)
    (hd : (projectedTrace S epochOf rho hn).deadline y j (max τ g)
      (S.params (pubOf E) hn).Δ ≤ (projectedTrace S epochOf rho hn).time j) :
    ∃ d, rho.log.Held rho.point (rho.key y) o d ∧
      d < (projectedTrace S epochOf rho hn).deadline y j (max τ g)
        (S.params (pubOf E) hn).Δ :=
  projectedTrace_publication_held_before_upTo S epochOf rho hn hv hcol le_rfl hnet hrel hx hrow
    hy hc hτ hb hd

/-- A published post-event carrier is admitted before the reader's effective
deadline. Network holding and native traversal supply separate witnesses;
the source universe is taken after publication, not at the next event's time. -/
theorem projectedTrace_post_carrier_accepted_before_upTo (hv : rho.ExecutionValid)
    (hcol : ¬ rho.HashCollision) {g cut : Time} (hcut : cut ≤ rho.horizon)
    (hnet : rho.log.Delivers rho.point
      (fun a => max a g + E.ΔAC - 1) (fun a => max a g + E.ΔFG - 1) cut)
    (v : V) (a : Nat) {y : Fin (Fintype.card V)} {j : Nat} {τ : Time}
    {ea : Model.Event V
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object}
    (hea : rho.events[a]? = some ea)
    (htime : ea.time = τ)
    {o : Wire (Fintype.card V) S.vote}
    (ho : CarrierBlocks (stateAt S epochOf rho hn v (a + 1)).fg.tree o)
    {B : Blk (S.params (pubOf E) hn)} {p : Option (Wire (Fintype.card V) S.vote)}
    (hdecode : decodeForward (S.params (pubOf E) hn) (Model.digests rho.hash o) o =
      some (rho.ownKey v, τ, p, B))
    (hs : 0 < B.slot) (hrel : rho.releases v o τ) (hx : v ∉ rho.faultyAt τ)
    (hy : rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time j))
    (hj : (projectedTrace S epochOf rho hn).IsCall y j) (hτ : 0 ≤ τ)
    (hb : (projectedTrace S epochOf rho hn).deadline y j (max τ g)
      (S.params (pubOf E) hn).Δ ≤ cut)
    (hd : (projectedTrace S epochOf rho hn).deadline y j (max τ g)
      (S.params (pubOf E) hn).Δ ≤ (projectedTrace S epochOf rho hn).time j)
    {U : Set (Blk (S.params (pubOf E) hn))} (hU : Goldilocks.Coherent U)
    (hsrc : (stateAt S epochOf rho hn v (a + 1)).fg.tree ⊆ U)
    (hreader : ((nativeTrace S epochOf rho hn).state y j).fg.tree ⊆ U)
    (hFB : Goldilocks.Anc U ((nativeTrace S epochOf rho hn).state y j).fg.F B) :
    ∃ k < j, (nativeACTrace S epochOf rho hn).AcceptAt y k B ∧
      (nativeACTrace S epochOf rho hn).time k <
        (projectedTrace S epochOf rho hn).deadline y j (max τ g)
          (S.params (pubOf E) hn).Δ := by
  obtain ⟨c, hc⟩ := hj
  have hcall := (projectedTrace_callAt S epochOf rho hn y j c).mp hc
  have hrow : ¬ rho.log.fgAtt o := by
    rw [forwardObj_of_decodeForward _ _ _ _ _ _ hdecode]
    change ¬ isFGAtt (forwardObj (S.params (pubOf E) hn) (rho.ownKey v) τ p B)
    simp only [forwardObj, isFGAtt, IsAttObj, not_false_eq_true]
  have hrel' : rho.releases (rho.key (rho.ownKey v)) o τ := by
    simpa only [Model.Run.ownKey, rho.key.apply_symm_apply] using hrel
  have hx' : rho.key (rho.ownKey v) ∉ rho.faultyAt τ := by
    simpa only [Model.Run.ownKey, rho.key.apply_symm_apply] using hx
  obtain ⟨d, hh, hdD⟩ := projectedTrace_publication_held_before_upTo S epochOf rho hn hv hcol
    hcut hnet hrel' hx' hrow hy ⟨c, hc⟩ hτ hb hd
  obtain ⟨start, hstart, hdeadline, _⟩ :=
    projectedTrace_deadline_awake S epochOf rho hn hv hcol hy ⟨c, hc⟩
      (hτ.trans (le_max_left τ g))
  have hsource : ea.time < (projectedTrace S epochOf rho hn).deadline y j (max τ g)
      (S.params (pubOf E) hn).Δ := by
    rw [htime, hdeadline]
    exact lt_of_le_of_lt ((le_max_left τ g).trans hstart)
      (lt_add_of_pos_right _ E.ΔAC_pos)
  apply post_carrier_service_before_native_call S epochOf rho hn hv v a hea hsource ho hdecode hs
    hh hdD hcall (by simpa only [projectedTrace_time] using hd)
    _ hU hsrc hreader hFB
  intro i u he
  apply received_forward_stamp_le_of_stamp_at S epochOf rho hn hv he (.refl _)
    (x := rho.ownKey v)
  · exact hx'
  · exact hdecode

/-- `projectedTrace_post_carrier_accepted_before_upTo` at the horizon cut. -/
theorem projectedTrace_post_carrier_accepted_before_psync (hv : rho.ExecutionValid)
    (hcol : ¬ rho.HashCollision) {g : Time} (hnet : rho.log.PSync rho.point g)
    (v : V) (a : Nat) {y : Fin (Fintype.card V)} {j : Nat} {τ : Time}
    {ea : Model.Event V
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object}
    (hea : rho.events[a]? = some ea)
    (htime : ea.time = τ)
    {o : Wire (Fintype.card V) S.vote}
    (ho : CarrierBlocks (stateAt S epochOf rho hn v (a + 1)).fg.tree o)
    {B : Blk (S.params (pubOf E) hn)} {p : Option (Wire (Fintype.card V) S.vote)}
    (hdecode : decodeForward (S.params (pubOf E) hn) (Model.digests rho.hash o) o =
      some (rho.ownKey v, τ, p, B))
    (hs : 0 < B.slot) (hrel : rho.releases v o τ) (hx : v ∉ rho.faultyAt τ)
    (hy : rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time j))
    (hj : (projectedTrace S epochOf rho hn).IsCall y j) (hτ : 0 ≤ τ)
    (hb : (projectedTrace S epochOf rho hn).deadline y j (max τ g)
      (S.params (pubOf E) hn).Δ ≤ rho.horizon)
    (hd : (projectedTrace S epochOf rho hn).deadline y j (max τ g)
      (S.params (pubOf E) hn).Δ ≤ (projectedTrace S epochOf rho hn).time j)
    {U : Set (Blk (S.params (pubOf E) hn))} (hU : Goldilocks.Coherent U)
    (hsrc : (stateAt S epochOf rho hn v (a + 1)).fg.tree ⊆ U)
    (hreader : ((nativeTrace S epochOf rho hn).state y j).fg.tree ⊆ U)
    (hFB : Goldilocks.Anc U ((nativeTrace S epochOf rho hn).state y j).fg.F B) :
    ∃ k < j, (nativeACTrace S epochOf rho hn).AcceptAt y k B ∧
      (nativeACTrace S epochOf rho hn).time k <
        (projectedTrace S epochOf rho hn).deadline y j (max τ g)
          (S.params (pubOf E) hn).Δ :=
  projectedTrace_post_carrier_accepted_before_upTo S epochOf rho hn hv hcol le_rfl hnet v a hea
    htime ho hdecode hs hrel hx hy hj hτ hb hd hU hsrc hreader hFB

/-- A source honest at publication contributes its entire post-event tree
to the projected honest universe, even if the next event is much later. -/
theorem post_event_tree_in_honestBlocksAt (hv : rho.ExecutionValid)
    (v : V) {a : Nat}
    {ea : Model.Event V
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object}
    (hea : rho.events[a]? = some ea) (hx : v ∉ rho.faultyAt ea.time) :
    (stateAt S epochOf rho hn v (a + 1)).fg.tree ⊆
      (projectedTrace S epochOf rho hn).HonestBlocksAt
        (fun t => {y | rho.key y ∉ rho.faultyAt t}) := by
  intro B hB
  refine ⟨rho.ownKey v, nativeCutMap S epochOf rho hn (a + 1), ea.time,
    (hv.in_horizon _ (List.mem_of_getElem? hea)).1, ?_, ?_, ?_⟩
  · intro j hj
    have hlen : ∀ n, nativeCutMap S epochOf rho hn n =
        (nativeAddresses S epochOf rho hn n).length := by
      intro n
      induction n with
      | zero => rw [nativeCutMap_zero, nativeAddresses_zero]; rfl
      | succ n ih => rw [nativeCutMap_succ, nativeAddresses_succ, List.length_append, ih]
    have hj' : j < (nativeAddresses S epochOf rho hn (a + 1)).length := by
      rwa [hlen] at hj
    have haddr := List.getElem?_eq_getElem hj'
    generalize hpair : (nativeAddresses S epochOf rho hn (a + 1))[j]'hj' = addr at haddr
    obtain ⟨i, q⟩ := addr
    obtain ⟨e, he, hi, hidx, hq⟩ := nativeAddress_origin S epochOf rho hn haddr
    have hg : (timedCutsAt S epochOf rho hn e.node i)[q]? =
        some (timedCutsAt S epochOf rho hn e.node i)[q] := List.getElem?_eq_getElem hq
    have ht := (nativeTrace_at S epochOf rho hn he hg).2.1
    rw [projectedTrace_time, hidx, ht]
    have hc := timedCutsAt_clock S epochOf rho hn hv he rfl (List.mem_of_getElem? hg)
    rw [hc]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi | rfl
    · exact (Goldilocks.NodeAsChainShape.CanonicalTrace.keyLe_of_lt
        rho hv he hea hi).elim le_of_lt (fun h => h.1.le)
    · rw [hea] at he
      cases he
      exact le_rfl
  · change rho.key (rho.ownKey v) ∉ rho.faultyAt ea.time
    simpa only [Model.Run.ownKey, rho.key.apply_symm_apply] using hx
  · rw [projectedTrace_state_boundary, project_eq]
    change B ∈ (stateAt S epochOf rho hn (rho.key (rho.ownKey v)) (a + 1)).fg.tree
    simpa only [Model.Run.ownKey, rho.key.apply_symm_apply] using hB

/-- A fixed native publication supplies relay at the processing cut's own
deadline, including readers whose latest restart changes that deadline. -/
theorem projectedTrace_post_carrier_relay_upTo (hv : rho.ExecutionValid)
    (hcol : ¬ rho.HashCollision) {g cut : Time} (hcut : cut ≤ rho.horizon)
    (hnet : rho.log.Delivers rho.point
      (fun a => max a g + E.ΔAC - 1) (fun a => max a g + E.ΔFG - 1) cut)
    (v : V) (a : Nat) {y : Fin (Fintype.card V)} {j : Nat} {τ : Time}
    {ea : Model.Event V
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object}
    (hea : rho.events[a]? = some ea) (htime : ea.time = τ)
    {o : Wire (Fintype.card V) S.vote}
    (ho : CarrierBlocks (stateAt S epochOf rho hn v (a + 1)).fg.tree o)
    {B : Blk (S.params (pubOf E) hn)} {p : Option (Wire (Fintype.card V) S.vote)}
    (hdecode : decodeForward (S.params (pubOf E) hn) (Model.digests rho.hash o) o =
      some (rho.ownKey v, τ, p, B))
    (hs : 0 < B.slot) (hrel : rho.releases v o τ) (hx : v ∉ rho.faultyAt τ)
    (hy : rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time j))
    (hj : (projectedTrace S epochOf rho hn).IsCall y j) (hτ : 0 ≤ τ)
    (hb : (projectedTrace S epochOf rho hn).deadline y j (max τ g)
      (S.params (pubOf E) hn).Δ ≤ cut)
    (hd : (projectedTrace S epochOf rho hn).deadline y j (max τ g)
      (S.params (pubOf E) hn).Δ ≤ (projectedTrace S epochOf rho hn).time j)
    (hFB : Goldilocks.Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt
      (fun t => {y | rho.key y ∉ rho.faultyAt t}))
      ((projectedTrace S epochOf rho hn).state y j).fg.F B) :
    (projectedTrace S epochOf rho hn).BlockAcceptedBy y j (max τ g) B := by
  let tr := projectedTrace S epochOf rho hn
  let H := fun t => {y | rho.key y ∉ rho.faultyAt t}
  have hr := projectedTrace_localRun S epochOf rho hn hv hcol
  have hU := projectedTrace_honest_blocks_coherent S epochOf rho hn hv hcol
  have hsrc := post_event_tree_in_honestBlocksAt S epochOf rho hn hv v hea (htime ▸ hx)
  have reader (k : Nat) (hk : rho.key y ∉ rho.faultyAt (tr.time k)) :
      ((nativeTrace S epochOf rho hn).state y k).fg.tree ⊆ tr.HonestBlocksAt H := by
    apply nativeTrace_tree_in_honestBlocksAt S epochOf rho hn hv tr
      (funext (projectedTrace_time S epochOf rho hn))
      (fun _ _ => by rw [projectedTrace_state, project_eq]) H y k
    simpa only [H, Set.mem_ofPred_eq, tr, projectedTrace_time] using hk
  apply RunTrace.service_at_processing_cut_of_time_mono hr.time_mono hr.antitone
    (inScope := fun k => tr.deadline y k (max τ g) (S.params (pubOf E) hn).Δ ≤
      cut ∧ Goldilocks.Anc (tr.HonestBlocksAt H) (tr.state y k).fg.F B)
    (processed := fun k => tr.AcceptAt y k B) _ _ hy hj
    ⟨hb, hFB⟩ hd
  · intro k j hkj hy hscope
    refine ⟨(RunTrace.deadline_mono_cut_of_time_mono tr hr.time_mono y _ _ hkj).trans
      hscope.1, ?_⟩
    have h := (nativeTrace_finalized_anc S epochOf rho hn y hkj).mono (reader j hy)
    have hF : Goldilocks.Anc (tr.HonestBlocksAt H)
        (tr.state y k).fg.F (tr.state y j).fg.F := by
      change Goldilocks.Anc (tr.HonestBlocksAt H)
        ((projectedTrace S epochOf rho hn).state y k).fg.F
        ((projectedTrace S epochOf rho hn).state y j).fg.F
      rw [projectedTrace_state, projectedTrace_state, project_eq, project_eq]
      exact h
    exact hF.trans hscope.2
  · intro k hy hk hscope hd
    obtain ⟨l, hlk, ⟨ell, hl, hblock⟩, ht⟩ :=
      projectedTrace_post_carrier_accepted_before_upTo S epochOf rho hn hv hcol hcut hnet
        v a hea htime ho hdecode hs hrel hx hy hk hτ hscope.1 hd hU hsrc
        (reader k hy) (by
          have h := hscope.2
          change Goldilocks.Anc (tr.HonestBlocksAt H)
            ((projectedTrace S epochOf rho hn).state y k).fg.F B at h
          rw [projectedTrace_state, project_eq] at h
          exact h)
    obtain ⟨q, rfl, hq⟩ := nativeTrace_block_prev S epochOf rho hn
      ((nativeACTrace_callAt S epochOf rho hn _ _ _).mp hl) hblock
    have hq' := (projectedTrace_callAt S epochOf rho hn y q _).mpr hq
    refine ⟨q, by omega, ⟨_, hq'⟩, hq', ?_⟩
    rw [nativeACTrace_time_eq] at ht
    rw [projectedTrace_time]
    exact (nativeTrace_time_mono S epochOf rho hn hv (Nat.le_succ q)).trans_lt ht

/-- `projectedTrace_post_carrier_relay_upTo` at the horizon cut. -/
theorem projectedTrace_post_carrier_relay (hv : rho.ExecutionValid)
    (hcol : ¬ rho.HashCollision) {g : Time} (hnet : rho.log.PSync rho.point g)
    (v : V) (a : Nat) {y : Fin (Fintype.card V)} {j : Nat} {τ : Time}
    {ea : Model.Event V
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object}
    (hea : rho.events[a]? = some ea) (htime : ea.time = τ)
    {o : Wire (Fintype.card V) S.vote}
    (ho : CarrierBlocks (stateAt S epochOf rho hn v (a + 1)).fg.tree o)
    {B : Blk (S.params (pubOf E) hn)} {p : Option (Wire (Fintype.card V) S.vote)}
    (hdecode : decodeForward (S.params (pubOf E) hn) (Model.digests rho.hash o) o =
      some (rho.ownKey v, τ, p, B))
    (hs : 0 < B.slot) (hrel : rho.releases v o τ) (hx : v ∉ rho.faultyAt τ)
    (hy : rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time j))
    (hj : (projectedTrace S epochOf rho hn).IsCall y j) (hτ : 0 ≤ τ)
    (hd : (projectedTrace S epochOf rho hn).deadline y j (max τ g)
      (S.params (pubOf E) hn).Δ ≤ (projectedTrace S epochOf rho hn).time j)
    (hFB : Goldilocks.Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt
      (fun t => {y | rho.key y ∉ rho.faultyAt t}))
      ((projectedTrace S epochOf rho hn).state y j).fg.F B) :
    (projectedTrace S epochOf rho hn).BlockAcceptedBy y j (max τ g) B :=
  projectedTrace_post_carrier_relay_upTo S epochOf rho hn hv hcol le_rfl hnet v a hea htime ho
    hdecode hs hrel hx hy hj hτ (hd.trans ((nativeTrace_awake_iff S epochOf rho hn y _).mp
      ((projectedTrace_awake S epochOf rho hn y _).mp
        (projectedTrace_awake_of_call S epochOf rho hn hv hj))).2.2) hd hFB

theorem released_proposal_carrier (hv : rho.ExecutionValid)
    (hcol : ¬ rho.HashCollision) {x : Fin (Fintype.card V)} {i : Nat} {t : Time}
    {B : Blk (S.params (pubOf E) hn)}
    (hsend : rho.SendsAt (rho.key x) i t)
    (hrelease : blockObj (S.params (pubOf E) hn) B ∈ rho.releasesAt i)
    (hx : rho.key x ∉ rho.faultyAt t)
    (hpnone : B.parent ≠ none)
    (hroot : B.root = taggedRoot S.genesisRoot
      (rho.hash (headerOf (S.params (pubOf E) hn) B))) :
    ∃ p, let o := forwardObj (S.params (pubOf E) hn) x t p B
      rho.releases (rho.key x) o t ∧
      CarrierBlocks (stateAt S epochOf rho hn (rho.key x) (i + 1)).fg.tree o ∧
      decodeForward (S.params (pubOf E) hn) (Model.digests rho.hash o) o =
        some (x, t, p, B) := by
  obtain ⟨hs, he, ht, hsel, hrel⟩ := released_proposal_at_prefix S epochOf rho hn hv hsend hrelease
  let pre := proposalPrefix S epochOf rho (rho.key x) i t
  have hcan := hrel
  rw (config := { transparency := .default }) [rho.dutyStep_eq] at hcan
  rw (config := { transparency := .default }) [ite_eq_left hsel] at hcan
  have hmem := Model.releaseAll_subset _ _ _ _ _ hcan
  rw [proposal_candidates S epochOf rho hn _ _ B.slot hs hsel] at hmem
  unfold NodeAsChainShape.propose at hmem
  dsimp only [AsChainShape.adapter] at hmem
  rw [proposalPrefix_now S epochOf rho hn] at hmem
  split at hmem
  · simp only [Option.map_none, Option.toList_none] at hmem
    cases hmem
  · rename_i d p hp
    simp only [Option.map_some, Option.toList_some] at hmem
    have hmem := List.mem_singleton.mp hmem
    have ha := congrArg Model.Obj.auth hmem
    have hh := congrArg Model.Obj.msg hmem
    simp only [blockObj_eq, Model.Obj.auth] at ha
    simp only [blockObj_eq, Model.Obj.msg] at hh
    have ha := Model.Auth.signed.inj ha
    have hh := Model.Msg.item.inj hh
    have hpB : B.proposer = rho.ownKey (rho.key x) := by
      exact ha.1
    have hpar : B.parent = some d.head.root := by
      obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.mp hpnone
      have h := congrArg (fun h => parentRoot S.genesisRoot h.parent) hh
      change parentRoot S.genesisRoot (parentRef S.genesisRoot B.parent) =
        parentRoot S.genesisRoot (parentRef S.genesisRoot (some d.head.root)) at h
      simpa only [hr, parentRoot_parentRef] using h
    have hi := congrArg Blocks.Header.input hh
    have hinfo := congrArg (fun h => decodeInfo (Fintype.card V) h.info) hh
    change decodeInfo (Fintype.card V) (encodeInfo B.fgPayload B.acPayload) =
      decodeInfo (Fintype.card V) (encodeInfo
        (((proposalPrefix S epochOf rho (rho.key x) i t).st.1 hn).node.fg.proposalAttestations
          d.head) p) at hinfo
    change B.input = _ at hi
    simp only [decodeInfo_encodeInfo, Option.some.injEq, Prod.mk.injEq] at hinfo
    subst t
    obtain ⟨parent, h⟩ := scheduled_accepted_carrier_source S epochOf rho hn hv hcol hs he hsel
      hx hp B rfl hpB hpar hi hinfo.1 hinfo.2 hroot
    exact ⟨parent, by simpa only [Model.Run.ownKey, rho.key.symm_apply_apply] using h⟩

/-- Honest native acceptance relays by the restart-aware processing deadline,
for reader deadlines up to the delivery cut. Sources before GST are served from
GST. -/
theorem projectedTrace_relay_upTo (hv : rho.ExecutionValid)
    (hcol : ¬ rho.HashCollision) {g cut : Time} (hcut : cut ≤ rho.horizon)
    (hnet : rho.log.Delivers rho.point
      (fun a => max a g + E.ΔAC - 1) (fun a => max a g + E.ΔFG - 1) cut)
    (x : Fin (Fintype.card V)) (k : Nat) (B : Blk (S.params (pubOf E) hn))
    (hx : rho.key x ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time k))
    (ha : (projectedTrace S epochOf rho hn).AcceptAt x k B)
    (y : Fin (Fintype.card V)) (j : Nat)
    (hy : rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time j))
    (hj : (projectedTrace S epochOf rho hn).IsCall y j)
    (hb : (projectedTrace S epochOf rho hn).deadline y j
      (max ((projectedTrace S epochOf rho hn).time k) g) (S.params (pubOf E) hn).Δ ≤ cut)
    (hd : (projectedTrace S epochOf rho hn).deadline y j
      (max ((projectedTrace S epochOf rho hn).time k) g) (S.params (pubOf E) hn).Δ ≤
        (projectedTrace S epochOf rho hn).time j)
    (hFB : Goldilocks.Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt
      (fun t => {y | rho.key y ∉ rho.faultyAt t}))
      ((projectedTrace S epochOf rho hn).state y j).fg.F B) :
    (projectedTrace S epochOf rho hn).BlockAcceptedBy y j
      (max ((projectedTrace S epochOf rho hn).time k) g) B := by
  have hc := (projectedTrace_callAt S epochOf rho hn x k (.fg (.block B true))).mp ha
  have hxn : rho.key x ∉ rho.faultyAt ((nativeTrace S epochOf rho hn).time k) := by
    simpa only [projectedTrace_time] using hx
  obtain ⟨hroot, hpnone, _⟩ := nativeTrace_block_observed S epochOf rho hn hv hc hxn
  obtain ⟨Pb, _, hslot, _⟩ := nativeTrace_accept_parent S epochOf rho hn hc
  have hs : 0 < B.slot := Nat.zero_le Pb.slot |>.trans_lt hslot
  obtain ⟨a, t, hsend, ht, hsource⟩ :=
    nativeTrace_acceptance_carrier_or_proposal S epochOf rho hn hv hc
  have hkt : (projectedTrace S epochOf rho hn).time k = t := by
    rw [projectedTrace_time, ht]
  have hxt : rho.key x ∉ rho.faultyAt t := ht ▸ hxn
  have hτ : 0 ≤ t := hkt ▸ projectedTrace_time_nonneg S epochOf rho hn hv k
  have hcarrier : ∃ p, let o := forwardObj (S.params (pubOf E) hn) x t p B
      rho.releases (rho.key x) o t ∧
      CarrierBlocks (stateAt S epochOf rho hn (rho.key x) (a + 1)).fg.tree o ∧
      decodeForward (S.params (pubOf E) hn) (Model.digests rho.hash o) o =
        some (x, t, p, B) := by
    rcases hsource with hrelease | ⟨p, hr, hc, hd⟩
    · exact released_proposal_carrier S epochOf rho hn hv hcol hsend hrelease hxt hpnone hroot
    · exact ⟨p, ⟨a, hsend, hr⟩, hc, hd⟩
  obtain ⟨p, hrel, ho, hdecode⟩ := hcarrier
  have hevent : ∃ e, rho.events[a]? = some e ∧ e.time = t := by
    rcases hsend with he | ⟨o, he⟩
    · exact ⟨_, he, rfl⟩
    · exact ⟨_, he, rfl⟩
  obtain ⟨e, he, het⟩ := hevent
  rw [hkt] at hb hd ⊢
  apply projectedTrace_post_carrier_relay_upTo S epochOf rho hn hv hcol hcut hnet
    (rho.key x) a (p := p) he het ho ?_ hs hrel hxt hy hj hτ hb hd hFB
  simpa only [Model.Run.ownKey, rho.key.symm_apply_apply] using hdecode

/-- Honest native acceptance relays by the restart-aware processing deadline.
Only real reader calls are needed; their horizon bound follows from the run.
This is `projectedTrace_relay_upTo` at the horizon cut. -/
theorem projectedTrace_relay (hv : rho.ExecutionValid)
    (hcol : ¬ rho.HashCollision) {g : Time} (hnet : rho.log.PSync rho.point g)
    (x : Fin (Fintype.card V)) (k : Nat) (B : Blk (S.params (pubOf E) hn))
    (hx : rho.key x ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time k))
    (ha : (projectedTrace S epochOf rho hn).AcceptAt x k B)
    (_hg : g ≤ (projectedTrace S epochOf rho hn).time k)
    (y : Fin (Fintype.card V)) (j : Nat)
    (hy : rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time j))
    (hj : (projectedTrace S epochOf rho hn).IsCall y j)
    (hd : (projectedTrace S epochOf rho hn).deadline y j
      (max ((projectedTrace S epochOf rho hn).time k) g) (S.params (pubOf E) hn).Δ ≤
        (projectedTrace S epochOf rho hn).time j)
    (hFB : Goldilocks.Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt
      (fun t => {y | rho.key y ∉ rho.faultyAt t}))
      ((projectedTrace S epochOf rho hn).state y j).fg.F B) :
    (projectedTrace S epochOf rho hn).BlockAcceptedBy y j
      (max ((projectedTrace S epochOf rho hn).time k) g) B :=
  projectedTrace_relay_upTo S epochOf rho hn hv hcol le_rfl hnet x k B hx ha y j hy hj
    (hd.trans ((nativeTrace_awake_iff S epochOf rho hn y _).mp
      ((projectedTrace_awake S epochOf rho hn y _).mp
        (projectedTrace_awake_of_call S epochOf rho hn hv hj))).2.2) hd hFB

end Consensus.Goldilocks.Dynasty.Simulation

end
