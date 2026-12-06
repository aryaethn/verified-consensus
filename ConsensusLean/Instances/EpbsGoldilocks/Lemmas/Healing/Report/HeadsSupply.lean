module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.EarlySeed
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.GapCarry
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.OlderHeadRun
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.HeadsTargetAssembly
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastOwnBallot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Progress
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CommitteeHalf
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposalHonest
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OlderFastRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastVoterCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.Frame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.ProposalHeight
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.HeadsTarget
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Seed
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ReadCuts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.SeedCandidacy
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # report_follow's heads supplier: the older FULL readiness in the window

At an honest deadline cast of a warm honest proposal `Q` in a frame window, the older readiness
conjunct of `heads_target_proposal_of_window` (item 10): a cast-frame split `C` of slot below `k`
on `Q`'s line passing `OlderFullWins` is ready at `Q`'s proposal read. The gate's strict FULL
majority gives an honest FULL ballot, and `olderFull_proposalReady` applies. -/

public section

namespace Consensus.EpbsGoldilocks

open Family Model

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **The older FULL readiness at a window deadline cast** (item 10's older conjunct of
`heads_target_proposal_of_window`). At an honest cast `h` of an honest proposal `Q` of slot
`k + 1 ≤ N`, served through `slotStart N + 2Δ`, with `s₀ ≤ k`: every cast-frame split `C` on
`Q`'s line of slot below `k`, bound EMPTY towards `Q` and passing `OlderFullWins`, is ready at
`Q`'s proposal read (`olderFull_proposalReady`). -/
theorem olderReady_of_warm {g z : Time} {s₀ N : Nat}
    (hh : HealthyRun r g) (hnet : NetService r g z) (hzH : z ≤ r.2.horizon)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀) (hNz : slotStart r N + 2 * r.1.ΔAC ≤ z)
    {i : Nat} {Q : Beacon (Fintype.card V)} (hQ : HonestProposal r i Q) {k : Nat}
    (hQs : Q.slot = k + 1) (hQN : Q.slot ≤ N) (hsk : s₀ ≤ k)
    {y : V} {j : Nat} {q : Tally (Fintype.card V)} {h : HeadVote (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y j) (hh' : q.emittedHead = some h) (hs : h.slot = Q.slot)
    (hy : r.2.point.HonestAt y q.time) {A : State (Fintype.card V)}
    (hA : CastState r y j q h A) :
    let P := eraseState (proposalRead ep r i (r.2.key Q.proposer)
      (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac
    ∀ C D, C ∈ q.frame.tree → D ∈ q.frame.tree → ChildBinds C D .empty →
      Extends q.frame ⟨D.root, .pending⟩ ⟨Q.root, .pending⟩ → C.slot < k →
      OlderFullWins q.frame q.heads C → ReadyPayload C P.holds P.sampled id := by
  intro P C _ hC _ _ _ _ hG
  have hv := hh.1.1
  have hnc := hh.1.2
  have hΔ := r.1.ΔAC_pos
  have hmono {u w : Nat} (huw : u ≤ w) : slotStart r u ≤ slotStart r w :=
    mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr huw) (by linarith only [hΔ])
  have hsig := emitted_signer_key hv hq hh'
  subst hsig
  have ha : EmittedAt r h j := emittedAt_iff.mpr ⟨q, hq, hh', hy⟩
  have hjl : j < r.2.events.length := emittedAt_lt_length hv ha
  obtain ⟨-, hjt, hjlo, hjhi⟩ := head_cast_sends hv hq hh'
  have hyj : r.2.point.HonestAt (r.2.key h.signer) (evtTime r j) := hjt ▸ hy
  have hcut : r.2.cutTime (j + 1) = evtTime r j := by
    simp only [Model.Run.cutTime, evtTime, List.getElem?_eq_getElem hjl]
  have hyc : r.2.point.HonestAt (r.2.key h.signer) (r.2.cutTime (j + 1)) := hcut ▸ hyj
  have hk1 : 1 ≤ k := by omega
  have hsN : slotStart r h.slot + r.1.ΔAC ≤ z := by
    have := hmono (show h.slot ≤ N by omega); linarith only [this, hNz, hΔ]
  have hjz : r.2.cutTime (j + 1) ≤ z := by
    rw [hcut]
    have : evtTime r j ≤ slotStart r h.slot + r.1.ΔAC := hjhi
    linarith only [this, hsN]
  have hgk : g ≤ 4 * r.1.ΔAC * (k - 1 : Nat) := by
    have h1 := hmono (show s₀ ≤ k by omega)
    have h2 : slotStart r k = slotStart r (k - 1) + 4 * r.1.ΔAC := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega]
      simp only [slotStart, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    change g ≤ slotStart r (k - 1)
    linarith only [hg, h1, h2, le_max_left g 0]
  let _ : Nonempty V := ⟨r.2.key h.signer⟩
  have hCH : CommitteeHonestHalf r (k - 1) := committeeHonestHalf_of_healthy_gst hv hh.2.2 hgk
  have hgh : g ≤ 4 * r.1.ΔAC * (h.slot - 1 : Nat) := hgk.trans (by
    have := hmono (show k - 1 ≤ h.slot - 1 by omega); exact this)
  -- relays of the previous slot to the caster
  have hRH : RelayedHeads r (h.slot - 1) (r.2.key h.signer) j := by
    refine relayedHeads_iff.mpr ?_
    intro c i' hc hcs
    obtain ⟨qc, hqc, hqcc, hqch⟩ := emittedAt_iff.mp hc
    exact heads_relayed_at_cast hv hnet hq hh' hy (by omega) hgh (hcut ▸ hjz) _ c i' qc
      hqc hqcc hqch hcs
  -- the proposer's tick facts
  have hit : evtTime r i = slotStart r Q.slot := by
    simpa only [Event.time, slotStart] using Family.evtTime_of hQ.1.1
  have hyP : r.2.point.HonestAt (r.2.key Q.proposer) (evtTime r i) := fun hf =>
    hQ.2 (r.2.point.faultyAt_mono (by rw [hit]; exact le_add_of_nonneg_right hΔ.le) hf)
  have hzP : evtTime r i ≤ z := by
    rw [hit]; rw [hs] at hsN; linarith only [hsN, hΔ]
  have hkQ : slotStart r Q.slot = 4 * r.1.ΔAC * k + 4 * r.1.ΔAC := by
    simp only [slotStart, hQs, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
  have hgP : g ≤ 4 * r.1.ΔAC * k + r.1.ΔAC := by
    have := hmono (show k - 1 ≤ k by omega)
    change g ≤ slotStart r (k - 1) at hgk
    change slotStart r (k - 1) ≤ 4 * r.1.ΔAC * k at this
    linarith only [hgk, this, hΔ]
  have hrs : ∀ k' ≤ i, RestartAt r (r.2.key Q.proposer) k' →
      evtTime r k' ≤ 4 * r.1.ΔAC * k + r.1.ΔAC := fun k' _ hR => by
    obtain ⟨t, he⟩ := Family.restart_event hv hR
    rw [Family.evtTime_of he]
    refine (restart_event_le_gst_of_healthy hv hh.2.2 (List.mem_of_getElem? he)).trans ?_
    have := hmono (show s₀ ≤ k by omega)
    change max g 0 ≤ 4 * r.1.ΔAC * k + r.1.ΔAC
    have h0 : (0 : Time) ≤ 4 * r.1.ΔAC * k := by positivity
    exact max_le hgP (by linarith only [h0, hΔ])
  have hAwake : r.2.point.AwakeOnClosed (r.2.key Q.proposer) (4 * r.1.ΔAC * k)
      (4 * r.1.ΔAC * k + r.1.ΔAC + r.1.ΔAC) := by
    intro t hlo hhi
    have hsQ : slotStart r Q.slot + r.1.ΔAC ≤ z := hs ▸ hsN
    refine hh.2.2.2.1.2 _ t ?_ ((show t ≤ z by linarith only [hhi, hsQ, hkQ, hΔ]).trans hzH)
      (fun hf => hQ.2
      (r.2.point.faultyAt_mono (by linarith only [hhi, hkQ, hΔ]) hf))
    have h1 := hmono (show s₀ ≤ k by omega)
    change max g 0 ≤ t
    have : max g 0 ≤ 4 * r.1.ΔAC * k := by
      change max g 0 ≤ slotStart r k
      linarith only [hg, h1, hΔ]
    linarith only [this, hlo]
  obtain ⟨avail, hadm⟩ := hh.2.1
  refine olderFull_proposalReady hv hnc hadm.2.2.1 hadm.2.2.2 hh.2.2 hzH hnet hCH hgk ha hjz
    (by omega) hq hA hRH hQ.1 hQs (hs.trans hQs) hyP hzP hgP hrs hAwake hC hG

/-- **The window path's older-split readiness** (the `hrest` input of
`heads_target_proposal_of_window`, item 10's older FULL readiness). In report_follow's frame window,
with a warm honest proposal `Q` (`s₀ + 2k ≤ Q.slot`, `Q.slot + 1 ≤ N`): at every honest
deadline cast of `Q`'s slot, every older split `C` (slot below `k`) on `Q`'s line bound EMPTY
towards `Q`, FULL in the cast domain and passing `OlderFullWins`, is ready at `Q`'s proposal read
(`olderReady_of_warm`). -/
theorem olderSplitReady_of_window {g : Time} {s₀ N : Nat} (hh : HealthyRun r g)
    (hnet : NetService r g (slotStart r N + 2 * r.1.ΔAC))
    (hbH : slotStart r N + 2 * r.1.ΔAC ≤ r.2.horizon)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀)
    {i : Nat} {Q : Beacon (Fintype.card V)}
    (hQ : HonestProposal r i Q) (hmarg : s₀ + 2 * ep.k ≤ Q.slot) (hQN : Q.slot + 1 ≤ N) :
    ∀ (y : V) (j : Nat) (q : Tally (Fintype.card V)) (h : HeadVote (Fintype.card V)),
      q ∈ Reads.talliesAt r y j → q.emittedHead = some h → h.slot = Q.slot →
      q.time = slotStart r Q.slot + r.1.ΔAC → r.2.point.HonestAt y q.time →
      let sp := Family.params (Reads.atCut r y j)
      ∀ (k : Nat) (p : Tally (Fintype.card V)), Q.slot = k + 1 →
        p ∈ Reads.talliesAt r (r.2.key Q.proposer) i → p.kind = .proposer →
        let P := eraseState (proposalRead ep r i (r.2.key Q.proposer)
          (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac
        ∀ A ap aq dp dq, WalkInput sp q false A →
          CastState r y j q h A →
          (Reads.atCut r y j).node.ac.ptc ⊆ A.ptc → CastLocks r y j h A →
          p.walkDomain = some (ap, dp) → q.walkDomain = some (aq, dq) →
          (∀ C D, C ∈ q.frame.tree → D ∈ q.frame.tree → ChildBinds C D .empty →
            Extends p.frame ap ⟨C.root, .empty⟩ →
            Extends q.frame ⟨D.root, .pending⟩ ⟨Q.root, .pending⟩ →
            dq ⟨C.root, .full⟩ → C.slot < k → OlderFullWins q.frame q.heads C →
            ReadyPayload C P.holds P.sampled id) := by
  intro y j q h hq hh' hs _ hy sp k p hk _ _ P A ap aq dp dq _ hCS _ _ _ _
    C D hC hD hCD _ hDQ _ hCk hG
  have hk2 := ep.two_le_k
  exact olderReady_of_warm hh hnet hbH hg le_rfl hQ hk (by omega) (by omega)
    hq hh' hs hy hCS C D hC hD hCD hDQ hCk hG

end Consensus.EpbsGoldilocks

end
