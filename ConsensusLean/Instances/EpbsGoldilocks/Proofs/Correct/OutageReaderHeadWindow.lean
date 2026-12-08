module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Relayed
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.OutageReaderObligations
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LockLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.EmitOnce
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Adopt
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReadClock
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.Timing
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.ReadHeadReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.RunFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.AnchorCompare
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.OutageHolderCastResolved
import Mathlib.Tactic.Ring
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # The in-window outage reader head

The raw head at a post-recovery read cut extends the source read `a` when the scored
declaration's voting deadline is inside the arming window: the walk follows a strict, unique,
resolved majority above `a` (`headReadAtCut_extends_of_majority`). Every honest ballot of the
scored slot is cast by its deadline and served, with its block, strictly before the support
cutoff, so it is held and resolved at the cut; counting at the read time, the participants are
ready holders or outage opponents with fewer opponents than holders, and each holder's cast
extends `a` by the slot-indexed carry (`OutagePostWindowCarry`; at the first restored slot
through its awake clause, from readiness at the cast deadline). The anchor comparison, the
domain along the anchor-to-`a` path and the split clause are the named input
`OutageReaderHeadDomain`. -/

public section

namespace Consensus.EpbsGoldilocks.Correct

open Goldilocks Goldilocks.AC ProtocolBlocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

/-- **Named input: the raw head's anchor and domain at a post-recovery read cut.** Above the
floor, `a` is comparable with the read cut's anchor, every node between the anchor and `a` is in
the walk domain, and every non-PENDING split on that path is of an earlier slot (a fresh FULL
split held) — the non-majority conditions of `headReadAtCut_extends_of_majority`. -/
def OutageReaderHeadDomain (ep : EpbsParams) (V : Type) [Fintype V] [DecidableEq V] : Prop :=
  ∀ (r : (epbsSystem ep V).Run) {avail T b₀ b₁ x y t},
    CleanRun r → Relayed r avail → OutagePolicy r T b₀ b₁ →
    ACServiceBefore r b₀ → PostStopService r b₁ → ReadyRead ep r x T →
    b₁ + 9 * r.1.ΔAC ≤ t → ReadyRead ep r y t →
    let k := ((epbsSystem ep V).trace r).endCut t
    let a := confirmedRead r x T
    let L := Reads.atCut r y k
    let sp := Family.params L
    let Φ := Goldilocks.Node.frame L.node
    let s := sp.slot L.time
    let an := AC.anchor sp L.node.ac Φ L.time
    Extends Φ ⟨Φ.F.root, .pending⟩ a →
    (Extends Φ a an ∨ Extends Φ an a) ∧
      (∀ u, Extends Φ an u → Extends Φ u a → AC.domain sp L.node.ac Φ Φ.tree u) ∧
      (∀ C ∈ Φ.tree, ∀ st, st ≠ .pending → Extends Φ an ⟨C.root, st⟩ →
        Extends Φ ⟨C.root, st⟩ a → C.slot < s ∧
          (s = C.slot + 1 → st = .full → FullHeld L.node.ac.holds id C))

open Classical in
/-- **A strict unique resolved majority above `a` from the holders' votes.** In a slot-`σ` ⊤
view of a reader's pool at cut `k`, when the participants are holders `H` (honest at the cut) or
opponents `O`, fewer opponents than holders, and every holder has a resolved vote above `a`,
the holders are a strict majority, each with a unique held ballot, resolved and above `a`. -/
theorem head_majority_of_resolved_holders {r : (epbsSystem ep V).Run}
    (hv : (epbsSystem ep V).Valid r) {y : V} {k σ : Nat} (hk : k ≤ r.2.events.length)
    {Φ : Frame (Fintype.card V)} {a : Node} {H O : Finset (Fin (Fintype.card V))}
    (hcount : O.card < H.card)
    (honest : ∀ q ∈ H, r.2.point.HonestAt (r.2.key q) (r.2.cutTime k))
    (hcover : ((Reads.atCut r y k).node.ac.headView Φ σ ⊤).participants ⊆ H ∪ O)
    (votes : ∀ q ∈ H, ∃ v ∈ ((Reads.atCut r y k).node.ac.headView Φ σ ⊤).support,
      v.signer = q ∧ Extends Φ a v.target) :
    let W := (Reads.atCut r y k).node.ac.headView Φ σ ⊤
    ∃ S : Finset (Fin (Fintype.card V)), S ⊆ W.participants ∧
      W.participants.card < 2 * S.card ∧
      ∀ q ∈ S, ∃ c ∈ W.held, c.signer = q ∧ c ∈ W.support ∧ Extends Φ a c.target ∧
        ∀ d ∈ W.held, d.signer = q → d = c := by
  intro W
  have supp_held : ∀ v ∈ W.support, v ∈ W.held := by
    intro v hv'
    exact Finset.mem_of_mem_filter v hv'
  have hsub : H ⊆ W.participants := by
    intro q hq
    obtain ⟨v, hvs, hvq, -⟩ := votes q hq
    exact Finset.mem_image.mpr ⟨v, supp_held v hvs, hvq⟩
  refine ⟨H, hsub, ?_, fun q hq => ?_⟩
  · have h1 : W.participants.card ≤ (H ∪ O).card := Finset.card_le_card hcover
    have h2 := Finset.card_union_le H O
    omega
  · obtain ⟨v, hvs, hvq, hva⟩ := votes q hq
    refine ⟨v, supp_held v hvs, hvq, hvs, hva, fun w hw hwq => ?_⟩
    obtain ⟨u, hu, hws⟩ := AC.mem_headView_held hw
    obtain ⟨u', hu', hvs'⟩ := AC.mem_headView_held (supp_held v hvs)
    obtain ⟨i, -, hi⟩ := pool_ballot_emitted hv hk hu (hwq.symm ▸ honest q hq)
    obtain ⟨i', -, hi'⟩ := pool_ballot_emitted hv hk hu' (hvq.symm ▸ honest q hq)
    exact honestEmitsOnce_iff.mp (honestEmitsOnce_of_run hv) w v i i' hi hi'
      (hwq.trans hvq.symm) (hws.trans hvs'.symm)

/-- **The raw head's score view is the scored slot's ⊤ view**: after the support cutoff the
current slot's, before it the previous slot's (`AC.views … true`), at a nonzero slot. -/
theorem head_scoreView_eq (sp : Goldilocks.AC.ACParams) (A : State sp.n) (Φ : Frame sp.n)
    (t : Time) (hs : sp.slot t ≠ 0) :
    (if sp.ts (sp.slot t) + 2 * sp.Δ ≤ t then A.headView Φ (sp.slot t) ⊤
      else AC.views sp A Φ t true) =
    A.headView Φ (if sp.ts (sp.slot t) + 2 * sp.Δ ≤ t then sp.slot t else sp.slot t - 1) ⊤ := by
  split_ifs
  · rfl
  · unfold AC.views; simp only [hs, ↓reduceDIte, ↓reduceIte]

/-- **The raw head of a post-recovery read scores a slot after the first restored one.** The
read time is past the first restored slot's update, so the reader's update tick before the read
is in the cut and its clock is past the next slot's support cutoff. -/
theorem head_scoredSlot_gt_restored {r : (epbsSystem ep V).Run}
    (hv : (epbsSystem ep V).Valid r) {T b₀ b₁ : Time} (hout : OutagePolicy r T b₀ b₁)
    {y : V} {t : Time} (hy : ReadyRead ep r y t) (ht : b₁ + 9 * r.1.ΔAC ≤ t)
    (hn : 0 < (Model.pubOf r.1).n) :
    let k := ((epbsSystem ep V).trace r).endCut t
    let L := Reads.atCut r y k
    let sp := Family.params L
    let s := sp.slot L.time
    let σ := if sp.ts s + 2 * sp.Δ ≤ L.time then s else s - 1
    outageRestoredLabel (clock ep (Model.pubOf r.1) hn) b₁ < σ ∧
      t - 6 * r.1.ΔAC < 4 * r.1.ΔAC * (σ : Int) ∧ 4 * r.1.ΔAC * (σ : Int) + r.1.ΔAC ≤ t := by
  intro k L sp s σ
  have hΔ := r.1.ΔAC_pos
  obtain ⟨hT, hlag, hstop, -⟩ := hout.1
  have hb₁ : 0 ≤ b₁ := by
    have : (0 : Time) ≤ ((4 * ep.k + 6 : Nat) : Time) * r.1.ΔAC := by positivity
    change T + ((4 * ep.k + 6 : Nat) : Time) * r.1.ΔAC ≤ b₀ at hlag
    linarith
  -- the update before the read
  have h6 : 0 ≤ t - 6 * r.1.ΔAC := by linarith
  let m := sp.slot (t - 6 * r.1.ΔAC)
  have hm₁ : 4 * r.1.ΔAC * (m : Int) ≤ t - 6 * r.1.ΔAC :=
    (ProtocolBlocks.ts_le_iff_le_slot sp h6 (m : Int)).mpr le_rfl
  have hm₂ : t - 6 * r.1.ΔAC < 4 * r.1.ΔAC * ((m + 1 : Nat) : Int) := by
    by_contra hc
    have h := (ProtocolBlocks.ts_le_iff_le_slot sp h6 ((m + 1 : Nat) : Int)).mp (not_lt.mp hc)
    change ((m + 1 : Nat) : Int) ≤ (m : Int) at h
    omega
  push_cast at hm₂
  have hdu : updateTime r m ≤ t := by unfold updateTime; linarith
  have hud : t ≤ updateTime r m + 4 * r.1.ΔAC := by unfold updateTime; linarith
  obtain ⟨k', hk', -⟩ := update_tick hv hy hdu hud
  have hk'l : k' < r.2.events.length := (List.getElem?_eq_some_iff.mp hk').1
  have hk'k : k' < k := by
    refine Nat.lt_of_succ_le (Nat.le_findGreatest (m := k' + 1) hk'l ?_)
    change r.2.cutTime (k' + 1) ≤ t
    simp only [Model.Run.cutTime, hk']
    exact hdu
  have hclock : updateTime r m ≤ L.time := clock_ge_of_event hv hk' rfl hk'k
  unfold updateTime at hclock
  have hL0 : 0 ≤ L.time := by
    have : (0 : Time) ≤ 4 * r.1.ΔAC * (m : Int) := by positivity
    linarith
  -- the current slot is past `m`
  have hsm : m + 1 ≤ s := by
    have h := (ProtocolBlocks.ts_le_iff_le_slot sp hL0 ((m + 1 : Nat) : Int)).mp (by
      change 4 * r.1.ΔAC * ((m + 1 : Nat) : Int) ≤ L.time
      push_cast; linarith)
    exact_mod_cast h
  -- the first restored slot is at most `m`
  have hj : outageRestoredLabel (clock ep (Model.pubOf r.1) hn) b₁ ≤ m := by
    have hbm : b₁ ≤ (clock ep (Model.pubOf r.1) hn).ts m + (clock ep (Model.pubOf r.1) hn).Δ := by
      change b₁ ≤ 4 * r.1.ΔAC * (m : Int) + r.1.ΔAC
      linarith
    classical
    have hex : ∃ s : Nat, b₁ ≤ (clock ep (Model.pubOf r.1) hn).ts s +
        (clock ep (Model.pubOf r.1) hn).Δ := ⟨m, hbm⟩
    simp only [outageRestoredLabel_eq, hex, ↓reduceDIte]
    exact Nat.find_min' hex hbm
  have hLt : L.time ≤ t := by
    have aux : ∀ k', k' ≤ r.2.events.length → (Reads.atCut r y k').time ≤ r.2.cutTime k' := by
      intro k' hk'
      obtain ⟨-, -, htk, -, -⟩ := Family.key_time_queuedHeads r hv y hk'
      cases k' <;> exact htk
    exact (aux k (Nat.findGreatest_le (P := fun n => r.2.cutTime n ≤ t) r.2.events.length)).trans
      (cutTime_endCut_le hv (by linarith))
  have hsL : 4 * r.1.ΔAC * (s : Int) ≤ L.time :=
    (ProtocolBlocks.ts_le_iff_le_slot sp hL0 (s : Int)).mpr le_rfl
  have hσm : m + 1 ≤ σ ∧ 4 * r.1.ΔAC * (σ : Int) + r.1.ΔAC ≤ L.time := by
    simp only [σ]
    split_ifs with hcut
    · refine ⟨hsm, ?_⟩
      change 4 * r.1.ΔAC * (s : Int) + 2 * r.1.ΔAC ≤ L.time at hcut
      linarith
    · have hs2 : m + 2 ≤ s := by
        by_contra hc
        have hseq : s = m + 1 := by omega
        apply hcut
        rw [hseq]
        change 4 * r.1.ΔAC * ((m + 1 : Nat) : Int) + 2 * r.1.ΔAC ≤ L.time
        push_cast; linarith
      refine ⟨by omega, ?_⟩
      have h1 : ((s - 1 : Nat) : Int) + 1 = (s : Int) := by
        have : s - 1 + 1 = s := by omega
        exact_mod_cast this
      have h2 : 4 * r.1.ΔAC * ((s - 1 : Nat) : Int) + 4 * r.1.ΔAC = 4 * r.1.ΔAC * (s : Int) := by
        rw [← h1]; ring
      linarith
  refine ⟨by omega, ?_, by linarith [hσm.2]⟩
  have : ((m + 1 : Nat) : Int) ≤ (σ : Int) := by exact_mod_cast hσm.1
  push_cast at this
  nlinarith

open Classical in
/-- **The raw head's participants and counts at a post-recovery read.** In the scored slot's
⊤ view of the read cut, the participants are ready holders `H` (ready at the read time) or
outage opponents `B`, there are fewer opponents than holders, and every holder is honest at the
read cut. -/
theorem head_cover_counts {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {T b₀ b₁ : Time} (hout : OutagePolicy r T b₀ b₁) {y : V} {t : Time}
    (hy : ReadyRead ep r y t) (ht : b₁ + 9 * r.1.ΔAC ≤ t) (Φ : Frame (Fintype.card V)) :
    let k := ((epbsSystem ep V).trace r).endCut t
    let L := Reads.atCut r y k
    let sp := Family.params L
    let s := sp.slot L.time
    let σ := if sp.ts s + 2 * sp.Δ ≤ L.time then s else s - 1
    let η := (12 * (ep.k : Time) + 7) * r.1.ΔAC
    let c := max ((epbsSystem ep V).cDur (epbsContract ep) r) (η - 1)
    let R := (r.2.point.retain t).readyAt c t
    let O := ((r.2.point.retain t).awakeIn (max 0 (t - η)) t \ R) ∪ r.2.point.faultyAt t
    let K := r.2.sel (.c1 σ)
    let H := K.filter fun q => r.2.key q ∈ R
    let B := K.filter fun q => r.2.key q ∈ O
    (L.node.ac.headView Φ σ ⊤).participants ⊆ H ∪ B ∧ B.card < H.card ∧
      ∀ q ∈ H, r.2.point.HonestAt (r.2.key q) (r.2.cutTime k) := by
  intro k L sp s σ η c R O K H B
  have hΔ := r.1.ΔAC_pos
  have hn : 0 < (Model.pubOf r.1).n := Fintype.card_pos_iff.mpr ⟨y⟩
  obtain ⟨-, hlow, hup⟩ := head_scoredSlot_gt_restored hv hout hy ht hn
  have hk : k ≤ r.2.events.length :=
    Nat.findGreatest_le (P := fun n => r.2.cutTime n ≤ t) r.2.events.length
  have ht0 : 0 ≤ t := hy.1
  have hkt : r.2.cutTime k ≤ t := cutTime_endCut_le hv ht0
  have hη : 7 * r.1.ΔAC ≤ η := by
    have : (0 : Time) ≤ 12 * (ep.k : Time) * r.1.ΔAC := by positivity
    change 7 * r.1.ΔAC ≤ (12 * (ep.k : Time) + 7) * r.1.ΔAC
    nlinarith
  have hσ0 : (0 : Time) ≤ 4 * r.1.ΔAC * (σ : Int) := by positivity
  have hws : max 0 (t - η) ≤ 4 * r.1.ΔAC * (σ : Int) := max_le hσ0 (by linarith)
  obtain ⟨hpart, -⟩ := outage_declaration_signers (z := t) hv hk
    (D := L.node.ac.headView Φ σ ⊤) (fun a ha => by
      obtain ⟨u, hu, hs⟩ := AC.mem_headView_held ha
      exact ⟨hs, Or.inl (List.mem_map.mpr ⟨(a, u), hu, rfl⟩)⟩) hws hkt
  have hne : (r.2.sel (.c1 σ)).Nonempty := by
    have hsel := (show r.2.ExecutionValid from hv).selValid (.c1 σ)
    change (r.2.sel (.c1 σ)).card = min ep.headSeats (Fintype.card V) at hsel
    exact Finset.card_pos.mp (by
      rw [hsel]; exact lt_min ep.headSeats_pos (Fintype.card_pos_iff.mpr ⟨y⟩))
  obtain ⟨hcount, -⟩ := outage_vote_signer_counts hout σ t hy.2.1 hne
    ⟨max_le (by linarith) (by linarith), hup⟩
  refine ⟨hpart, hcount, fun q hq hf => ?_⟩
  have hR : (r.2.point.retain t).Ready c (r.2.key q) t := (Finset.mem_filter.mp
    (Finset.mem_filter.mp hq).2).2
  exact hR.1 (r.2.point.faultyAt_mono hkt hf)

open Classical in
/-- **Every ready holder's scored-slot cast is held and resolved at a post-recovery read cut.**
Each holder of `head_cover_counts` (ready at the read time) cast a HEAD of the scored slot by its
deadline; post-stop service delivers it, its target block and, for a FULL target, the binding
envelope to the reader strictly before the support cutoff, so it is in the support of the
reader's scored-slot ⊤ view at the cut. -/
theorem head_holder_cast_resolved {r : (epbsSystem ep V).Run} {avail : PayloadId → Time → Prop}
    (clean : CleanRun r) (_adm : Relayed r avail) {T b₀ b₁ : Time}
    (hout : OutagePolicy r T b₀ b₁) (_pre : ACServiceBefore r b₀) (post : PostStopService r b₁)
    {y : V} {t : Time} (hy : ReadyRead ep r y t) (ht : b₁ + 9 * r.1.ΔAC ≤ t) :
    let k := ((epbsSystem ep V).trace r).endCut t
    let L := Reads.atCut r y k
    let sp := Family.params L
    let s := sp.slot L.time
    let σ := if sp.ts s + 2 * sp.Δ ≤ L.time then s else s - 1
    let η := (12 * (ep.k : Time) + 7) * r.1.ΔAC
    let c := max ((epbsSystem ep V).cDur (epbsContract ep) r) (η - 1)
    let R := (r.2.point.retain t).readyAt c t
    let H := (r.2.sel (.c1 σ)).filter fun q => r.2.key q ∈ R
    let Φ := Goldilocks.Node.frame L.node
    ∀ {a : Node}, Extends Φ ⟨Φ.F.root, .pending⟩ a →
    (∀ q ∈ H, ∀ (v : HeadVote (Fintype.card V)) (i : Nat), EmittedAt r v i → v.signer = q →
      v.slot = σ → RunExtends r a v.target) →
    ∀ q ∈ H, ∃ (v : HeadVote (Fintype.card V)) (i : Nat), EmittedAt r v i ∧ v.signer = q ∧
      v.slot = σ ∧ v ∈ (L.node.ac.headView Φ σ ⊤).support := by
  intro k L sp s σ η c R H Φ a hFa carry q hq
  have hv := clean.1
  have hΔ := r.1.ΔAC_pos
  have hn : 0 < (Model.pubOf r.1).n := Fintype.card_pos_iff.mpr ⟨y⟩
  have hfacts : outageRestoredLabel (clock ep (Model.pubOf r.1) hn) b₁ < σ ∧
      t - 6 * r.1.ΔAC < 4 * r.1.ΔAC * (σ : Int) ∧ 4 * r.1.ΔAC * (σ : Int) + r.1.ΔAC ≤ t :=
    head_scoredSlot_gt_restored hv hout hy ht hn
  obtain ⟨hj, hlow, hup⟩ := hfacts
  obtain ⟨m, hm⟩ : ∃ m, σ = m + 1 := ⟨σ - 1, by omega⟩
  -- the read clock is past the scored slot's support cutoff, and not after the read
  have hkl : k ≤ r.2.events.length :=
    Nat.findGreatest_le (P := fun n => r.2.cutTime n ≤ t) r.2.events.length
  have hLt : L.time ≤ t := by
    have aux : ∀ k', k' ≤ r.2.events.length → (Reads.atCut r y k').time ≤ r.2.cutTime k' := by
      intro k' hk'
      obtain ⟨-, -, htk, -, -⟩ := Family.key_time_queuedHeads r hv y hk'
      cases k' <;> exact htk
    exact (aux k hkl).trans (cutTime_endCut_le hv hy.1)
  have hL0 : 0 ≤ L.time := by
    obtain ⟨-, h0, -, -, -⟩ := Family.key_time_queuedHeads r hv y hkl
    exact h0
  have hσd : σ = if sp.ts s + 2 * sp.Δ ≤ L.time then s else s - 1 := rfl
  have hupd : 4 * r.1.ΔAC * (σ : Int) + 2 * r.1.ΔAC ≤ t := by
    refine le_trans ?_ hLt
    have hsL : 4 * r.1.ΔAC * (s : Int) ≤ L.time :=
      (ProtocolBlocks.ts_le_iff_le_slot sp hL0 (s : Int)).mpr le_rfl
    by_cases hcut : sp.ts s + 2 * sp.Δ ≤ L.time
    · simp only [hcut, ↓reduceIte] at hσd
      rw [hσd]; exact hcut
    · simp only [hcut, ↓reduceIte] at hσd
      have hs1 : 1 ≤ s := by omega
      have h1 : ((s - 1 : Nat) : Int) = (s : Int) - 1 := by omega
      rw [hσd, h1]
      change 4 * r.1.ΔAC * ((s : Int) - 1) + 2 * r.1.ΔAC ≤ L.time
      linarith
  have hσc : (σ : Int) = (m : Int) + 1 := by rw [hm]; push_cast; ring
  have hdu : updateTime r m ≤ t := by
    unfold updateTime; rw [hσc] at hupd; linarith
  have hud : t ≤ updateTime r m + 4 * r.1.ΔAC := by
    unfold updateTime; rw [hσc] at hlow; linarith
  have hb : b₁ ≤ 4 * r.1.ΔAC * m + r.1.ΔAC := by
    rw [hσc] at hlow; linarith
  obtain ⟨hseat, hqR⟩ := Finset.mem_filter.mp hq
  have hready : (r.2.point.retain t).Ready c (r.2.key q) t := (Finset.mem_filter.mp hqR).2
  have hhon (u : Time) (hu : u ≤ t) : r.2.point.HonestAt (r.2.key q) u :=
    fun hf => hready.1 (r.2.point.faultyAt_mono hu hf)
  have hη : 31 * r.1.ΔAC ≤ η := by
    have hk : (2 : Time) ≤ ep.k := by exact_mod_cast ep.two_le_k
    change 31 * r.1.ΔAC ≤ (12 * (ep.k : Time) + 7) * r.1.ΔAC
    nlinarith
  have hc : η - 1 ≤ c := le_max_right _ _
  have hσ' : 4 * r.1.ΔAC * ((m + 1 : Nat) : Int) = 4 * r.1.ΔAC * (σ : Int) := by rw [hm]
  have hrd : r.2.point.Ready ((epbsSystem ep V).cDur (epbsContract ep) r) (r.2.key q)
      (4 * r.1.ΔAC * ((m + 1 : Nat) : Int) + r.1.ΔAC) := by
    rw [hσ']
    refine ⟨hhon _ hup, fun u hu hu' => hready.2 u ?_ (hu'.trans hup)⟩
    have hcd : (epbsSystem ep V).cDur (epbsContract ep) r = 19 * r.1.ΔAC := rfl
    rw [hcd] at hu
    refine le_trans (max_le_max_left 0 ?_) hu
    have h1 : (1 : Time) ≤ r.1.ΔAC := hΔ
    linarith
  obtain ⟨v, i, hE, hsg, hvm, hsupp⟩ := holder_cast_resolved_at_read clean post hb hy hdu hud
    (a := a) hFa (hm ▸ hseat) hrd (hhon _ hdu)
    (fun v i hE hsg hvm => carry q hq v i hE hsg (hm ▸ hvm))
  exact ⟨v, i, hE, hsg, hm ▸ hvm, hm ▸ hsupp⟩

open Classical in
/-- **The outage raw head extends the source read at one post-recovery read** (run-local). The
raw head follows the scored slot's majority: the ready holders' casts are held and resolved
(`head_holder_cast_resolved`) and above `a` (the successor carry, the scored slot being after the
first restored one), and outnumber the opponents (`head_cover_counts`); the anchor and domain
conditions at this read are the triple `domain`. -/
theorem outageReaderHead_at_read {r : (epbsSystem ep V).Run} {avail : PayloadId → Time → Prop}
    {T b₀ b₁ : Time} {x y : V} {t : Time}
    (clean : CleanRun r) (adm : Relayed r avail) (hout : OutagePolicy r T b₀ b₁)
    (pre : ACServiceBefore r b₀) (post : PostStopService r b₁)
    (ht : b₁ + 9 * r.1.ΔAC ≤ t) (hy : ReadyRead ep r y t) :
    let hn : 0 < (Model.pubOf r.1).n := Fintype.card_pos_iff.mpr ⟨y⟩
    let j₁ := outageRestoredLabel (clock ep (Model.pubOf r.1) hn) b₁
    let k := ((epbsSystem ep V).trace r).endCut t
    let a := confirmedRead r x T
    let L := Reads.atCut r y k
    let sp := Family.params L
    let Φ := Goldilocks.Node.frame L.node
    let s := sp.slot L.time
    let an := AC.anchor sp L.node.ac Φ L.time
    (∀ (v : HeadVote (Fintype.card V)) (i : Nat), EmittedAt r v i → j₁ < v.slot →
      RunExtends r a v.target) →
    (Extends Φ ⟨Φ.F.root, .pending⟩ a →
      (Extends Φ a an ∨ Extends Φ an a) ∧
      (∀ u, Extends Φ an u → Extends Φ u a → AC.domain sp L.node.ac Φ Φ.tree u) ∧
      (∀ C ∈ Φ.tree, ∀ st, st ≠ .pending → Extends Φ an ⟨C.root, st⟩ →
        Extends Φ ⟨C.root, st⟩ a → C.slot < s ∧
          (s = C.slot + 1 → st = .full → FullHeld L.node.ac.holds id C))) →
    Extends Φ ⟨Φ.F.root, .pending⟩ a → Extends Φ a (headReadAtCut r y k) := by
  intro hn' j₁ k a L sp Φ s an hcarry domain hfloor
  have hv := clean.1
  have hnc := clean.2
  have hn : 0 < (Model.pubOf r.1).n := Fintype.card_pos_iff.mpr ⟨y⟩
  obtain ⟨d1, d2, d3⟩ := domain hfloor
  obtain ⟨hgt, -, -⟩ := head_scoredSlot_gt_restored hv hout hy ht hn
  obtain ⟨hcover, hcount, honest⟩ := head_cover_counts hv hout hy ht Φ
  have deliver := head_holder_cast_resolved clean adm hout pre post hy ht (a := a) hfloor
    (fun _ _ v i hE _ hvs => hcarry v i hE (by rw [hvs]; exact hgt))
  have hk : k ≤ r.2.events.length :=
    Nat.findGreatest_le (P := fun n => r.2.cutTime n ≤ t) r.2.events.length
  have hkt : r.2.cutTime k ≤ t := cutTime_endCut_le hv hy.1
  have hyk : r.2.point.HonestAt y (r.2.cutTime k) := fun hf =>
    hy.2.2.1 (r.2.point.faultyAt_mono hkt hf)
  let L := Reads.atCut r y k
  have hFΦ : Φ.F ∈ Φ.tree :=
    ⟨(blockCorrespondence_iff.mp (blockCorrespondence_atCut r y k)).2.2.2, .refl⟩
  have haΦ : ∃ B ∈ Φ.tree, B.root = a.root := root_of_extends ⟨Φ.F, hFΦ, rfl⟩ hfloor
  have hr := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y k)).1
  have hsub := store_subset_honestBlocks hv hk hyk
  -- the scored slot is nonzero
  have hgt' : outageRestoredLabel (clock ep (Model.pubOf r.1) hn) b₁ <
      (if sp.ts (sp.slot L.time) + 2 * sp.Δ ≤ L.time then sp.slot L.time
        else sp.slot L.time - 1) := hgt
  have hs0 : sp.slot L.time ≠ 0 := by
    intro h0
    rw [h0] at hgt'
    split_ifs at hgt' <;> omega
  refine headReadAtCut_extends_of_majority ⟨d1, d2, d3, ?_⟩
  rw [head_scoreView_eq sp L.node.ac Φ L.time hs0]
  refine head_majority_of_resolved_holders hv hk hcount honest hcover fun q hq => ?_
  obtain ⟨v, i, hE, hvq, hvs, hsupp⟩ := deliver q hq
  refine ⟨v, hsupp, hvq, ?_⟩
  have hta : RunExtends r a v.target := hcarry v i hE (by rw [hvs]; exact hgt)
  have hvΦ : ∃ B ∈ Φ.tree, B.root = v.target.root := by
    have h' := hsupp
    simp only [State.headView, Pool.read] at h'
    change v ∈ List.filter _ _ at h'
    have h := of_decide_eq_true (List.mem_filter.mp h').2
    beta_reduce at h
    unfold State.headStamp at h
    split_ifs at h with hc
    · obtain ⟨B, hB, hBr, -⟩ := hc
      exact ⟨B, hB, hBr⟩
    · exact absurd h (lt_irrefl _)
  exact extends_raw_of_erase (runExtends_to_frame hv hnc hr hsub haΦ hvΦ hta)

/-- **The outage raw head extends the source read, at any post-recovery read, from the head
domain and the carry** (the global inputs specialised to the read). -/
theorem outageReaderHead_of_domain_core (domain : OutageReaderHeadDomain ep V) :
    OutagePostWindowCarry ep V →
    ∀ (r : (epbsSystem ep V).Run) {avail T b₀ b₁ x y t},
      CleanRun r → Relayed r avail → OutagePolicy r T b₀ b₁ →
      ACServiceBefore r b₀ → PostStopService r b₁ → ReadyRead ep r x T →
      b₁ + 9 * r.1.ΔAC ≤ t → ReadyRead ep r y t →
      let k := ((epbsSystem ep V).trace r).endCut t
      let a := confirmedRead r x T
      let Φ := Goldilocks.Node.frame (Reads.atCut r y k).node
      Extends Φ ⟨Φ.F.root, .pending⟩ a → Extends Φ a (headReadAtCut r y k) :=
  fun carry r _ _ _ _ x _ _ clean adm hout pre post hx ht hy =>
    outageReaderHead_at_read (x := x) clean adm hout pre post ht hy
      (fun v i hE h => outagePostWindowCarry_iff.mp carry r clean adm hout pre post hx v i hE
        (Or.inl h))
      (domain r clean adm hout pre post hx ht hy)

/-- **`OutageReaderHeadInWindow` from the head domain.** -/
theorem outageReaderHeadInWindow_of_domain (domain : OutageReaderHeadDomain ep V) :
    OutageReaderHeadInWindow ep V :=
  outageReaderHeadInWindow_iff.mpr fun carry r _ _ _ _ _ _ _ clean adm hout pre post hx ht hy _ =>
    outageReaderHead_of_domain_core domain carry r clean adm hout pre post hx ht hy

/-- **`OutageReaderHeadLate` from the head domain**: the same majority, the scored slot being
after the first restored one at every post-recovery read. -/
theorem outageReaderHeadLate_of_domain (domain : OutageReaderHeadDomain ep V) :
    OutageReaderHeadLate ep V :=
  outageReaderHeadLate_iff.mpr fun carry r _ _ _ _ _ _ _ clean adm hout pre post hx ht hy _ =>
    outageReaderHead_of_domain_core domain carry r clean adm hout pre post hx ht hy

/-- **`OutageReaderHead` from the head domain and the slot-indexed carry.** -/
theorem outageReaderHead_of_domain (domain : OutageReaderHeadDomain ep V)
    (carry : OutagePostWindowCarry ep V) : OutageReaderHead ep V :=
  outageReaderHead_of_inWindow_of_late (outageReaderHeadInWindow_of_domain domain)
    (outageReaderHeadLate_of_domain domain) carry

end Consensus.EpbsGoldilocks.Correct

end
