module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Progress
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Lemmas.Model.Protection

public section

/-! # The restart time under Healthy

Under Healthy from `g`, every restart event is at or before `max g 0`
(`restart_event_le_gst_of_healthy`), and a node's AC restart time is the time of its latest
restart event (AC calls keep it), so at every cut it is at most `max g 0`. -/

namespace Consensus.EpbsGoldilocks

open Model

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]
  {r : (epbsSystem ep V).Run}

/-- **A node's restart time is at most GST under Healthy.** -/
theorem restartTime_le_gst {g : Time} (hv : (epbsSystem ep V).Valid r)
    (hH : (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r)
    (v : V) (i : Nat) :
    (Reads.atCut r v i).node.ac.restartTime ≤ ((max g 0 : Time) : WithBot Time) := by
  change (r.2.stateBefore i v).st.node.ac.restartTime ≤ _
  let Q := fun L : Family.Local ep (pubOf r.1) =>
    L.node.ac.restartTime ≤ ((max g 0 : Time) : WithBot Time)
  have ha (L : Family.Local ep (pubOf r.1)) (d : Duty) (h : Q L) : Q (Family.act L d).1 := by
    unfold Q at h ⊢
    rwa [act_restartTime]
  have hr (L : Family.Local ep (pubOf r.1)) o ds (h : Q L) : Q (Family.recordOwn L o ds) := by
    unfold Q at h ⊢
    rwa [recordOwn_restartTime]
  induction i with
  | zero => exact bot_le
  | succ i ih =>
    cases he : r.2.events[i]? with
    | none =>
      have hlen : r.2.events.length ≤ i := List.getElem?_eq_none_iff.mp he
      unfold Run.stateBefore at ih ⊢
      rwa [List.take_of_length_le (hlen.trans (Nat.le_succ i)), ← List.take_of_length_le hlen]
    | some e =>
      rw [r.2.stateBefore_succ he]
      by_cases hw : e.node = v
      · cases e with
        | tick w t =>
          change w = v at hw
          subst w
          rw [Run.step, Function.update_self]
          exact r.2.tick_invariant Q _ v t (fun L d _ => ha L d) (fun L o ds _ => hr L o ds) ih
        | deliver w o t =>
          change w = v at hw
          subst w
          rw [Run.step, Function.update_self]
          exact r.2.deliver_invariant Q _ v o t
            (fun L d _ => ha L d) (fun L x ds _ => hr L x ds) ih
        | restart w t =>
          change w = v at hw
          subst w
          rw [Run.step, Function.update_self]
          exact WithBot.coe_le_coe.mpr
            (restart_event_le_gst_of_healthy hv hH (List.mem_of_getElem? he))
      · cases e <;> simp only [Event.node] at hw <;>
        rw [Run.step, Function.update_of_ne (Ne.symm hw)] <;> exact ih

end Consensus.EpbsGoldilocks

end
