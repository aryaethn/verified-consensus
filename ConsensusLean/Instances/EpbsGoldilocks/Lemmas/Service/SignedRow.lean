module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Relayed
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.NoEarlyCopyRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGAttObj
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.ReceiptFG
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Seed
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.ReportPair
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.Trace
import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.ClientStep
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Reach
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Run
import ConsensusLean.Lemmas.Model.SysLog
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.Linarith

public section

/-! # NetService from Healthy: the signed row, and the whole service

An honest signature is released in its own tick event as the signer's FG object, signed in the
FG role, with a well-formed attestation (`signAt_fgObject`). Under Healthy, partial synchrony's
FG row has every node honest by `max τ g + ΔFG − 1` hold it (`held_fg_of_healthy`); a held FG
attestation was released by or delivered to the node, so it is in the node's `seen` after that
event and was processed by an attestation call no later (`ReceiptFG`). With the message and
block rows (`NoEarlyCopyRun`) this is `NetService r g r.2.horizon` (`netService_of_valid`), the
`healthy` field of `RegimeService` (`regimeService_healthy`). -/

namespace Consensus.EpbsGoldilocks

open Family Wire

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

open Goldilocks in
/-- **An honest signature's FG object.** A logged signature of `x` at event `i` is released in
that event, at its time, as an object saying the attestation, signed by the attestation's
validator in the FG role; the attestation is well formed. -/
theorem signAt_fgObject {r : (epbsSystem ep V).Run} {x : V} {i : Nat}
    {a : FG.Att (Fintype.card V)} (hs : SignAt r x i a) :
    ∃ O, r.2.SendsAt x i (evtTime r i) ∧ O ∈ r.2.releasesAt i ∧ O.msg = .data (.fg a) ∧
      O.auth = .signed a.val .fg ∧ a.WellFormed := by
  obtain ⟨t, O, hsend, hO, hm, hau⟩ := signAt_released_signed hs
  obtain ⟨q, -, B, Λ', hatt⟩ := signAt_attest hs
  unfold Store.attest at hatt
  have hval : a.val = r.2.ownKey x := by
    obtain ⟨h, -⟩ := FG.Record.createAtt_some hatt
    rw [h]
    exact atCut_key r x i
  obtain ⟨h1, h2, h3⟩ := Store.entry_input (reachable_fgBeforeCall (r := r) x i q)
    ((fgBeforeCall r x i q).σ B.root).Th
  refine ⟨O, ?_, hO, hm, hval ▸ hau, Compose.createAtt_wellFormed h1 h2 h3 hatt⟩
  rwa [(sendsAt_time hsend).1]

/-- Under Healthy, an honest FG attestation released at `τ ≥ 0` is held by every node honest at
`max τ g + ΔFG − 1`, if that time is within the horizon. -/
theorem held_fg_of_healthy {r : (epbsSystem ep V).Run} {g : Time}
    (hh : (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r)
    {x : V} {O : (Model.protoOf (epbsFamily ep) r.1).Object} {τ : Time}
    (hs : r.2.releases x O τ) (hx : r.2.point.HonestAt x τ)
    (hfg : (Model.protoOf (epbsFamily ep) r.1).isFGAtt O) (hτ : 0 ≤ τ) {y : V}
    (hdh : max τ g + r.1.ΔFG - 1 ≤ r.2.horizon)
    (hy : r.2.point.HonestAt y (max τ g + r.1.ΔFG - 1)) :
    CommLog.Held r.2.point r.2.log y O (max τ g + r.1.ΔFG - 1) := by
  obtain ⟨hp, ⟨-, haw⟩, -⟩ := hh
  have hd := (Model.sysOf_delivers_iff (O := epbsSchema) (F := epbsFamily ep) r.2 _ _ _).mp hp
  have := hd.fgAtts x O τ hs hx hfg y (max τ g) (le_max_left _ _)
    (by rw [max_eq_left (le_max_right τ g)]; exact hdh)
    (by rw [max_eq_left (le_max_right τ g)]; exact hdh)
    (by rw [max_eq_left (le_max_right τ g)]; exact hy)
    (by
      rw [max_eq_left (le_max_right τ g)]
      intro u hu hu'
      refine haw y u ?_ (hu'.trans hdh) (honestAt_of_le hu' hy)
      exact max_le ((le_max_right τ g).trans hu) (hτ.trans ((le_max_left τ g).trans hu)))
  rwa [max_eq_left (le_max_right τ g)] at this

/-- **Signed row of NetService from Healthy.** -/
theorem netService_signedRow_of_valid {r : (epbsSystem ep V).Run}
    (hv : (epbsSystem ep V).Valid r) {g : Time}
    (hh : (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r)
    {z : Time} (hz : z ≤ r.2.horizon) :
    ∀ x i a, r.2.point.HonestAt x (evtTime r i) → SignAt r x i a →
    ∀ y j, r.2.point.HonestAt y (evtTime r j) → IsCall r y j → evtTime r j ≤ z →
      deadline r y j (max (evtTime r i) g) r.1.ΔFG ≤ evtTime r j →
      ∃ k ≤ j, ProcessAttAt r y k a ∧
        evtTime r k < deadline r y k (max (evtTime r i) g) r.1.ΔFG := by
  intro x i a hx hsa y j hy hc _ hd
  obtain ⟨O, hsend, hO, hm, hau, hwf⟩ := signAt_fgObject hsa
  have hτ := evtTime_nonneg hv i
  generalize hτdef : evtTime r i = τ at hx hsend hτ hd ⊢
  have hj : j < r.2.events.length := hc.1
  have hge : ∀ k, max τ g + r.1.ΔFG ≤ deadline r y k (max τ g) r.1.ΔFG := by
    intro k
    unfold deadline
    cases lastRestart r y k with
    | none => exact le_refl _
    | some w =>
      simp only [Option.elim]
      linarith [le_max_left (max τ g) w]
  have hdj : max τ g + r.1.ΔFG - 1 < evtTime r j := by
    have := hge j
    linarith
  have hjh : evtTime r j ≤ r.2.horizon :=
    ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_le_horizon (j+1) hj
  have hheld := held_fg_of_healthy hh ⟨i, hsend, hO⟩ hx
    ((Wire.isFGAtt_iff O).mpr (Or.inr ⟨a, hm, hau⟩)) hτ (by linarith)
    (honestAt_of_le hdj.le hy)
  obtain ⟨t', ht', hsr, -⟩ := hheld
  -- the object is in `seen` after an event of `y` at a time at most the hold time
  obtain ⟨k, hkl, htk, hseen⟩ : ∃ k, k < r.2.events.length ∧ evtTime r k ≤ t' ∧
      O ∈ (Reads.atCut r y (k+1)).seen := by
    rcases hsr with ⟨k, hsk, hOk⟩ | ⟨k, hek⟩
    · obtain ⟨htk, hkl⟩ := sendsAt_time hsk
      exact ⟨k, hkl, htk.le, mem_seen_of_release_fg r hsk hOk hm⟩
    · refine ⟨k, (List.getElem?_eq_some_iff.mp hek).1, (evtTime_of_getElem hek).le, ?_⟩
      have hOp : O ∈ O.parts := by rw [Model.Obj.parts_eq]; exact List.mem_cons_self
      rcases mem_seen_of_deliver_fg hv hek hOp hm with h | h
      · exact h
      · exact absurd h (CallLog.not_futureSlot_of_fg hm)
  obtain ⟨k', hk', hcall⟩ := attCallAt_of_seen r y hseen hm hau hwf
  have hk't : evtTime r k' ≤ max τ g + r.1.ΔFG - 1 :=
    ((evtTime_mono hv (Nat.lt_succ_iff.mp hk') hkl).trans htk).trans ht'
  have hk'l : k' < r.2.events.length := lt_of_le_of_lt (Nat.lt_succ_iff.mp hk') hkl
  refine ⟨k', (lt_of_evtTime_lt hv hk'l (lt_of_le_of_lt hk't hdj)).le, Or.inl hcall, ?_⟩
  have := hge k'
  linarith

/-- **NetService from Healthy**, through the horizon. -/
theorem netService_of_valid {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {avail : PayloadId → Time → Prop}
    (hadm : Relayed r avail) {g : Time}
    (hh : (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r) :
    NetService r g r.2.horizon :=
  ⟨r.1.ΔFG_pos, netService_message_of_valid hv hh le_rfl,
    netService_block_of_valid hv hnc hadm hh le_rfl, netService_signedRow_of_valid hv hh le_rfl⟩

/-- **The `healthy` field of `RegimeService`.** -/
theorem regimeService_healthy : ∀ (r : (epbsSystem ep V).Run) g, (epbsSystem ep V).Valid r →
    ¬ (epbsSystem ep V).Excuse r → (∃ avail, Relayed r avail) →
    (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r →
    NetService r g r.2.horizon :=
  fun _ _ hv hnc ⟨_, hadm⟩ hh => netService_of_valid hv hnc hadm hh

end Consensus.EpbsGoldilocks

end
