module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Service
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.EarlyCut
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # A line held honestly before a voting deadline is stored before the next freeze

The pre-stop service (`ACServiceBefore.relay`) analogue of `line_stored_before_freeze_call`: a
block in an honest store by the slot-`l` voting deadline `4Δl + Δ`, `l ≤ s`, reaches a node
honest at an AC call at or after `4Δs + 3Δ`, with no restart after `4Δs`, at a cut before
`4Δs + 3Δ` (`line_stored_before_freeze_svc`). At a next-slot HEAD cast, every FULL ancestor of
such a block was then sampled before the voting deadline, in the state the cast reads
(`cast_full_line_ready_svc`). -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **A line held by an earlier voting deadline is stored before the freeze**, under the
pre-stop service. -/
theorem line_stored_before_freeze_svc (hv : (epbsSystem ep V).Valid r) {b₀ : Time}
    (hsvc : ACServiceBefore r b₀) {b : Beacon (Fintype.card V)}
    {v : V} {j q : Nat} (hvh : r.2.point.HonestAt v (evtTime r j))
    (hq : q < (eventLog r v j).length) {s : Nat}
    (hjlo : 4 * r.1.ΔAC * s + 3 * r.1.ΔAC ≤ evtTime r j)
    (hrs : ∀ i ≤ j, RestartAt r v i → evtTime r i ≤ 4 * r.1.ΔAC * s)
    (hb₀ : 4 * r.1.ΔAC * s + 2 * r.1.ΔAC ≤ b₀) {l : Nat} (hl : l ≤ s)
    (hx : ∃ x i, i ≤ r.2.events.length ∧ r.2.point.HonestAt x (r.2.cutTime i) ∧
      b ∈ (Reads.atCut r x i).node.fg.tree ∧ r.2.cutTime i ≤ 4 * r.1.ΔAC * l + r.1.ΔAC)
    (hFb : Goldilocks.Anc (HonestBlocks r) (fgBeforeCall r v j q).F b) :
    ∃ k ≤ j, b ∈ (Reads.atCut r v k).node.fg.tree ∧
      r.2.cutTime k < 4 * r.1.ΔAC * s + 3 * r.1.ΔAC := by
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hlaws := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  let T : Time := 4 * r.1.ΔAC * s
  have hT : 0 ≤ T := by dsimp [T]; positivity
  obtain ⟨x, i, hil, hxh, hbx, hit⟩ := hx
  rcases Family.tree_first x hbx with h0 | ⟨i', hi, hn, hD1⟩
  · refine ⟨0, Nat.zero_le _, h0, ?_⟩
    change (0 : Time) < T + 3 * r.1.ΔAC
    linarith
  obtain ⟨hAi, -⟩ := Family.new_block hv x hn hD1
  have hiTime : evtTime r i' ≤ r.2.cutTime i :=
    hlaws.cutTime_mono (i' + 1) i (Nat.succ_le_of_lt hi) hil
  have hi0 : 0 ≤ evtTime r i' := by
    have : r.2.cutTime 0 ≤ evtTime r i' :=
      hlaws.cutTime_mono 0 (i' + 1) (Nat.zero_le _) (hi.trans_le hil)
    exact this
  have hiHon : r.2.point.HonestAt x (evtTime r i') := fun hf =>
    hxh (r.2.point.faultyAt_mono hiTime hf)
  have hlT : (4 * r.1.ΔAC * l : Time) ≤ T := by dsimp [T]; gcongr
  have hd (k) (hk : k ≤ j) : deadline r v k (evtTime r i') r.1.ΔAC ≤ T + 2 * r.1.ΔAC := by
    have h := Family.deadline_le (r := r) (y := v) (k := k) (τ := evtTime r i')
      (δ := r.1.ΔAC) (fun l hl hR => hrs l (hl.trans hk) hR)
    have hmax : max (evtTime r i') T ≤ T + r.1.ΔAC := max_le (by linarith) (by linarith)
    linarith
  obtain ⟨k, p, e, hEarl, he, hcut, hkt⟩ := hsvc.relay x i' b hiHon hAi hi0 v j q hvh hq
    ((hd j le_rfl).trans hb₀) ((hd j le_rfl).trans (by linarith)) hFb
  have hkj : k ≤ j := by rcases hEarl with h | ⟨h, -⟩ <;> omega
  have ht := hkt.trans_le (hd k hkj)
  have hlt : k < j := lt_of_le_of_ne hkj (by rintro rfl; linarith)
  refine ⟨k + 1, hlt, Family.accept_tree hv ⟨?_, e, List.mem_of_getElem? he, hcut⟩, ?_⟩
  · by_contra hc
    simp [eventLog, List.getElem?_eq_none (Nat.le_of_not_lt hc)] at he
  · change evtTime r k < T + 3 * r.1.ΔAC
    linarith

/-- **FULL ancestors of an honestly held earlier block are ready at a later cast**, under the
pre-stop service: the block reaches the caster before freeze, and accepting its ancestry
supplied the samples, which the cast's input retains. -/
theorem cast_full_line_ready_svc (hv : (epbsSystem ep V).Valid r) {b₀ : Time}
    (hsvc : ACServiceBefore r b₀) {b : Beacon (Fintype.card V)}
    {v : V} {j : Nat} (hvh : r.2.point.HonestAt v (evtTime r j))
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {a : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a)
    (hb₀ : 4 * r.1.ΔAC * (a.slot - 1 : Nat) + 2 * r.1.ΔAC ≤ b₀) {l : Nat} (hl : l < a.slot)
    (hx : ∃ x i, i ≤ r.2.events.length ∧ r.2.point.HonestAt x (r.2.cutTime i) ∧
      b ∈ (Reads.atCut r x i).node.fg.tree ∧ r.2.cutTime i ≤ 4 * r.1.ΔAC * l + r.1.ΔAC)
    (hFb : Goldilocks.Anc (HonestBlocks r) (Reads.atCut r v j).node.fg.F b)
    {A : State (Fintype.card V)}
    (hEnv : ∀ x ∈ (Reads.atCut r v j).node.ac.envelopes, x ∈ A.envelopes)
    (hObs : ∀ x ∈ (Reads.atCut r v j).node.ac.observations, x ∈ A.observations) :
    let sp := Family.params (Reads.atCut r v j)
    ∀ B ∈ q.frame.tree, Extends q.frame ⟨B.root, .full⟩ ⟨b.root, .pending⟩ →
      ReadyPayload B A.holds (fun P => ∃ τ < sp.ts (sp.slot q.time) + sp.Δ,
        (⟨P.slot, P.root, P.payload⟩, τ) ∈ A.observations) id := by
  intro sp B hB hpath
  have hΔ := r.1.ΔAC_pos
  obtain ⟨-, hfreeze, hdl⟩ := cast_times hv hq ha (by omega)
  obtain ⟨⟨-, hjl, e, he, -⟩, -, hjlo, -⟩ := head_cast_sends hv hq ha
  have hs : (a.slot - 1) + 1 = a.slot := by omega
  have hslot : (a.slot : Time) = ((a.slot - 1 : Nat) : Time) + 1 := by exact_mod_cast hs.symm
  rw [hslot, mul_add, mul_one] at hjlo
  obtain ⟨k, hkj, hb, hkt⟩ := line_stored_before_freeze_svc hv hsvc hvh
    (List.length_pos_of_mem he) (by linarith) (head_cast_restarts hv hq ha) hb₀ (by omega) hx hFb
  obtain ⟨-, -, P, u, τ, hP, hu, -, hτ, hτle⟩ :=
    full_line_observations hv hjl hkj hq hb hEnv hObs hB hpath
  exact ⟨P, ⟨u, hu⟩, hP, τ, hτle.trans_lt ((hkt.trans_eq hfreeze.symm).trans hdl), hτ⟩

end Consensus.EpbsGoldilocks

end
