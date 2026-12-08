module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.EarlyCut
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Service
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Tree
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # The candidate line at a next-slot cast

An honest HEAD for `b` in slot `s` supplies the early acceptance of `b` at a slot-`(s+1)`
voter. The early store contains the whole accepted ancestry of `b`, including every FULL
binding child on that line. Admission of each such child required its parent's envelope
and sample; neither a fresh FULL edge nor a second sampling deadline is needed. -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks Goldilocks.AC Family

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- A line held honestly by an earlier voting deadline reaches a reader before freeze,
including when the service call is the tick at freeze itself. -/
theorem line_stored_before_freeze_call (hv : (epbsSystem ep V).Valid r)
    {g z : Time} (hnet : NetService r g z) {b : Beacon (Fintype.card V)}
    {v : V} {j : Nat} (hvh : r.2.point.HonestAt v (evtTime r j)) (hjz : evtTime r j ≤ z)
    (hc : IsCall r v j) {s : Nat} (hg : g ≤ 4 * r.1.ΔAC * s)
    (hjlo : 4 * r.1.ΔAC * s + 3 * r.1.ΔAC ≤ evtTime r j)
    (hrs : ∀ i ≤ j, RestartAt r v i → evtTime r i ≤ 4 * r.1.ΔAC * s)
    {l : Nat} (hl : l ≤ s)
    (hx : ∃ x i, i ≤ r.2.events.length ∧ r.2.point.HonestAt x (r.2.cutTime i) ∧
      b ∈ (Reads.atCut r x i).node.fg.tree ∧ r.2.cutTime i ≤ 4 * r.1.ΔAC * l + r.1.ΔAC)
    (hFb : Goldilocks.Anc (HonestBlocks r) (Reads.atCut r v j).node.fg.F b) :
    ∃ k ≤ j, b ∈ (Reads.atCut r v k).node.fg.tree ∧
      r.2.cutTime k < 4 * r.1.ΔAC * s + 3 * r.1.ΔAC := by
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  let T : Time := 4 * r.1.ΔAC * s
  obtain ⟨x, i, hil, hxh, hbx, hit⟩ := hx
  rcases tree_first x hbx with h0 | ⟨i', hi, hn, hD1⟩
  · exact ⟨0, Nat.zero_le _, h0, by
      change (0 : Time) < T + 3 * r.1.ΔAC
      have hT : 0 ≤ T := by dsimp [T]; positivity
      linarith⟩
  obtain ⟨hAi, -⟩ := new_block hv x hn hD1
  have hiTime : evtTime r i' ≤ r.2.cutTime i :=
    ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
      (i' + 1) i (Nat.succ_le_of_lt hi) hil
  have hiHon : r.2.point.HonestAt x (evtTime r i') := by
    intro hf
    exact hxh (r.2.point.faultyAt_mono hiTime hf)
  have hlT : (4 * r.1.ΔAC * l : Time) ≤ T := by
    dsimp [T]
    gcongr
  have hd (k) (hk : k ≤ j) :
      deadline r v k (max (evtTime r i') g) r.1.ΔAC ≤ T + 2 * r.1.ΔAC := by
    have h := deadline_le (r := r) (y := v) (k := k) (τ := max (evtTime r i') g)
      (δ := r.1.ΔAC) (fun l hl hR => hrs l (hl.trans hk) hR)
    change g ≤ T at hg
    have hmax : max (max (evtTime r i') g) T ≤ T + r.1.ΔAC :=
      max_le (max_le (by linarith) (by linarith)) (by linarith)
    linarith
  obtain ⟨k, hkj, hAk, hkt⟩ := hnet.block x i' b hiHon (Or.inl hAi) v j hvh hc hjz
    ((hd j le_rfl).trans (by linarith)) hFb
  have ht := hkt.trans_le (hd k hkj)
  have hlt : k < j := lt_of_le_of_ne hkj (by rintro rfl; linarith)
  exact ⟨k + 1, hlt, accept_tree hv hAk, by change evtTime r k < T + 3 * r.1.ΔAC; linarith⟩

/-- A line held honestly by an earlier slot's voting deadline reaches the caster before freeze. -/
theorem line_stored_before_cast_freeze (hv : (epbsSystem ep V).Valid r)
    {g z : Time} (hnet : NetService r g z) {b : Beacon (Fintype.card V)}
    {v : V} {j : Nat} (hvh : r.2.point.HonestAt v (evtTime r j)) (hjz : evtTime r j ≤ z)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {a : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a)
    (hg : g ≤ 4 * r.1.ΔAC * (a.slot - 1 : Nat)) {l : Nat} (hl : l < a.slot)
    (hx : ∃ x i, i ≤ r.2.events.length ∧ r.2.point.HonestAt x (r.2.cutTime i) ∧
      b ∈ (Reads.atCut r x i).node.fg.tree ∧ r.2.cutTime i ≤ 4 * r.1.ΔAC * l + r.1.ΔAC)
    (hFb : Goldilocks.Anc (HonestBlocks r) (Reads.atCut r v j).node.fg.F b) :
    ∃ k ≤ j, b ∈ (Reads.atCut r v k).node.fg.tree ∧
      r.2.cutTime k < 4 * r.1.ΔAC * (a.slot - 1 : Nat) + 3 * r.1.ΔAC := by
  obtain ⟨⟨-, hjl, e, he, -⟩, -, hjlo, -⟩ := head_cast_sends hv hq ha
  have hΔ := r.1.ΔAC_pos
  have hs : (a.slot - 1) + 1 = a.slot := by omega
  have hslot : (a.slot : Time) = ((a.slot - 1 : Nat) : Time) + 1 := by exact_mod_cast hs.symm
  rw [hslot, mul_add, mul_one] at hjlo
  exact line_stored_before_freeze_call hv hnet hvh hjz ⟨hjl, List.ne_nil_of_mem he⟩ hg
    (by linarith) (head_cast_restarts hv hq ha) (by omega) hx hFb

/-- **FULL ancestors of an earlier honest held block are ready at a later cast.** Relay the
block to the reader by freeze; accepting its ancestry supplies the samples, which the cast's
input retains. This is the `ready` test of `tryHead` at the candidate's PENDING node. -/
theorem cast_full_line_ready_of_relay (hv : (epbsSystem ep V).Valid r)
    {g z : Time} (hnet : NetService r g z) {b : Beacon (Fintype.card V)}
    {v : V} {j : Nat} (hvh : r.2.point.HonestAt v (evtTime r j)) (hjz : evtTime r j ≤ z)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {a : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a)
    (hg : g ≤ 4 * r.1.ΔAC * (a.slot - 1 : Nat)) {l : Nat} (hl : l < a.slot)
    (hx : ∃ x i, i ≤ r.2.events.length ∧ r.2.point.HonestAt x (r.2.cutTime i) ∧
      b ∈ (Reads.atCut r x i).node.fg.tree ∧ r.2.cutTime i ≤ 4 * r.1.ΔAC * l + r.1.ΔAC)
    (hFb : Goldilocks.Anc (HonestBlocks r) (Reads.atCut r v j).node.fg.F b)
    {A : State (Fintype.card V)}
    (hEnv : ∀ x ∈ (Reads.atCut r v j).node.ac.envelopes, x ∈ A.envelopes)
    (hObs : ∀ x ∈ (Reads.atCut r v j).node.ac.observations, x ∈ A.observations) :
    let sp := params (Reads.atCut r v j)
    ∀ B ∈ q.frame.tree, Extends q.frame ⟨B.root, .full⟩ ⟨b.root, .pending⟩ →
      ReadyPayload B A.holds (fun P => ∃ τ < sp.ts (sp.slot q.time) + sp.Δ,
        (⟨P.slot, P.root, P.payload⟩, τ) ∈ A.observations) id := by
  intro sp B hB hpath
  obtain ⟨-, hfreeze, hdl⟩ := cast_times hv hq ha (by omega)
  have hjl := (head_cast_sends hv hq ha).1.2.1
  obtain ⟨k, hkj, hb, hkt⟩ := line_stored_before_cast_freeze hv hnet hvh hjz hq ha hg hl hx hFb
  obtain ⟨-, -, P, u, τ, hP, hu, -, hτ, hτle⟩ :=
    full_line_observations hv hjl hkj hq hb hEnv hObs hB hpath
  exact ⟨P, ⟨u, hu⟩, hP, τ, hτle.trans_lt ((hkt.trans_eq hfreeze.symm).trans hdl), hτ⟩

/-- **FULL ancestors in a regular reader's own frame are ready.** A FULL node strictly
below a PENDING node must have a stored child binding it FULL. The cut already has the
envelope and sample required to admit that child. -/
theorem regular_full_line_ready (hv : (epbsSystem ep V).Valid r) {v : V} {k : Nat}
    (hk : k ≤ r.2.events.length) (b : Beacon (Fintype.card V)) :
    let L := Reads.atCut r v k
    let Ψ := Goldilocks.Node.frame L.node
    ∀ C ∈ Ψ.tree, Extends Ψ ⟨C.root, .full⟩ ⟨b.root, .pending⟩ →
      ReadyPayload C L.node.ac.holds L.node.ac.sampled id := by
  intro L Ψ C hC hpath
  rcases hpath.cases_head with he | ⟨_, ⟨D, hD, hDr, he | ⟨-, E, hE, -, hbind⟩⟩, -⟩
  · cases (congrArg Node.status he)
  · cases he.1
  have hr := (AC.nodeChain_iff.mp (nodeChain_atCut r v k)).1
  have hDC := (Store.accepted_tree _ _ _ _ hr).2.1.1 hD.1 hC.1 hDr
  subst D
  exact full_parent_ready (C := C) hv hk hE.1 hbind.1 hC.1 hbind.2.2

end Consensus.EpbsGoldilocks

end
