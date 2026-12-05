module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Progress
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.FinalWindow.FinalHealHorizon
import ConsensusLean.ProtocolBlocks.Lemmas.FinalWindow.WindowAnchorRoute
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.ChainRows
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.CutStore
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

public section

/-! # Timing of the four final-window duties

Progress supplies duties, not proposals. The last duty leaves a full AC delay before
the read deadline, so all four proposer honesty holds are unclamped.
-/

namespace Consensus.EpbsGoldilocks

open Blocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
  {r : (epbsSystem ep V).Run}

private def finalRecurrence (ep : EpbsParams) (X : ℕ+) : Recurrence :=
  ⟨⟨[0, ep.fgSlots, 2 * ep.fgSlots, 3 * ep.fgSlots], by simp⟩, X, 1⟩

private theorem finalRecurrence_len (X : ℕ+) : (finalRecurrence ep X).len = X + 3 * ep.fgSlots := by
  unfold finalRecurrence Recurrence.len Pattern.span
  have h₂ : 2 * ep.fgSlots ≤ 3 * ep.fgSlots := by omega
  have h₁ : ep.fgSlots ≤ 3 * ep.fgSlots := by omega
  simp [max_eq_right h₂, max_eq_right h₁]

/-- The final recurrence yields four duties strictly after the query. Every selected key
is ready at its anchor and remains honest a full AC delay after it. -/
theorem final_window_duties {X : ℕ+} {start t stop : Time}
    (hprog : (epbsSystem ep V).prog (epbsProgress ep V) (epbsContract ep) .final X start stop r)
    (ht : max start 0 ≤ t)
    (hstop : t + (epbsSystem ep V).lat (epbsContract ep) .final X r ≤ stop)
    (hhor : t + (epbsSystem ep V).lat (epbsContract ep) .final X r ≤ r.2.horizon) :
    ∃ s : Nat, t < slotStart r s ∧
      slotStart r (s + 3 * ep.fgSlots) + r.1.ΔAC ≤
        t + (epbsSystem ep V).lat (epbsContract ep) .final X r ∧
      ∀ j : Fin 4, let u := s + (j : Nat) * ep.fgSlots
        (r.2.sel (.proposer u)).Nonempty ∧
          ∀ k ∈ r.2.sel (.proposer u), ReadyRead ep r (r.2.key k) (slotStart r u) ∧
            r.2.point.HonestAt (r.2.key k) (slotStart r u + r.1.ΔAC) := by
  let Δ := r.1.ΔAC
  have hΔ : 0 < Δ := r.1.ΔAC_pos
  let G : TimeGrid := ⟨4 * Δ, Int.mul_pos (by decide) hΔ⟩
  let ρ := finalRecurrence ep X
  have hgrid (s : Nat) : G.slotTime s = slotStart r s := by
    change (s : Time) * (4 * Δ) = 4 * Δ * s
    exact mul_comm _ _
  have hlat : (epbsSystem ep V).lat (epbsContract ep) .final X r =
      (ρ.len : Time) * G.slotLen + Δ := by
    change ((4 * ((X : Nat) + 3 * ep.fgSlots) + 1 : Nat) : Time) * Δ =
      (ρ.len : Time) * (4 * Δ) + Δ
    rw [finalRecurrence_len]
    push_cast
    ring
  have hrec : PatternRecurrence r.2.point r.2.key (fun s => r.2.sel (.proposer s)) G ρ
      ((epbsSystem ep V).cDur (epbsContract ep) r) start stop := hprog
  have hdeadline := hhor
  rw [hlat] at hstop hhor
  have hfit : t + (ρ.len : Time) * G.slotLen ≤ t + ((ρ.len : Time) * G.slotLen + Δ) :=
    add_le_add_right (le_add_of_nonneg_right hΔ.le) t
  obtain ⟨s, hs, hgap, hready⟩ := hrec t ht (hfit.trans hstop) (hfit.trans hhor)
  have hlast : G.slotTime (s + 3 * ep.fgSlots) + Δ ≤
      t + (epbsSystem ep V).lat (epbsContract ep) .final X r := by
    rw [hlat, finalRecurrence_len]
    change (s : Time) * (4 * Δ) ≤ t + (X : Nat) * (4 * Δ) at hgap
    change ((s + 3 * ep.fgSlots : Nat) : Time) * (4 * Δ) + Δ ≤
      t + ((((X : Nat) + 3 * ep.fgSlots : Nat) : Time) * (4 * Δ) + Δ)
    push_cast
    linarith only [hgap]
  refine ⟨s, (hgrid s) ▸ hs, (hgrid _) ▸ hlast, ?_⟩
  intro j
  have hj : (j : Nat) * ep.fgSlots ∈ ρ.pattern.offsets := by
    fin_cases j <;> simp [ρ, finalRecurrence]
  obtain ⟨hne, hk⟩ := hready _ hj
  refine ⟨hne, fun k hks => ?_⟩
  obtain ⟨hr, hh⟩ := hk k hks
  let u := s + (j : Nat) * ep.fgSlots
  have hu : u ≤ s + 3 * ep.fgSlots := Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (by have := j.isLt; omega)) _
  have hmono : G.slotTime u ≤ G.slotTime (s + 3 * ep.fgSlots) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hu) G.slotLen_pos.le
  have huH : G.slotTime u + Δ ≤ r.2.horizon :=
    (add_le_add_left hmono Δ).trans (hlast.trans hdeadline)
  change r.2.point.HonestAt (r.2.key k) (min (G.slotTime u + 1 * Δ) r.2.horizon) at hh
  rw [one_mul, min_eq_left huH, hgrid] at hh
  have hu0 : 0 ≤ G.slotTime u := mul_nonneg (Int.natCast_nonneg _) G.slotLen_pos.le
  have hub : G.slotTime u ≤ r.2.horizon := le_trans (le_add_of_nonneg_right hΔ.le) huH
  exact ⟨⟨(hgrid u) ▸ hu0, (hgrid u) ▸ hub, (hgrid u) ▸ hr⟩, hh⟩

/-- A scheduled ready duty with a full delay left in the horizon supplies an actual
honest proposal at that slot. -/
theorem final_anchor_proposal (hv : (epbsSystem ep V).Valid r) {s : Nat} (hs : 0 < s)
    (hh : slotStart r s + r.1.ΔAC ≤ r.2.horizon)
    (duty : HonestReadyIn r.2.point r.2.key (fun u => r.2.sel (.proposer u))
      s ((epbsSystem ep V).cDur (epbsContract ep) r) (slotStart r s) r.1.ΔAC) :
    ∃ i B, HonestProposal r i B ∧ B.slot = s ∧ B.root ≠ ep.genesisRoot ∧
      ReadyRead ep r (r.2.key B.proposer) (slotStart r s) := by
  obtain ⟨⟨k, hk⟩, allReady⟩ := duty
  obtain ⟨ready, honest⟩ := allReady k hk
  have h0 : 0 ≤ slotStart r s :=
    mul_nonneg (Int.mul_nonneg (by decide) r.1.ΔAC_pos.le) (Int.natCast_nonneg _)
  have hready : ReadyRead ep r (r.2.key k) (slotStart r s) :=
    ⟨h0, (le_add_of_nonneg_right r.1.ΔAC_pos.le).trans hh, ready⟩
  obtain ⟨i, B, proposed, signer, slot⟩ := exists_proposed_of_ready hs hk hv hready
  have hroot : B.root ≠ ep.genesisRoot := by
    obtain ⟨_, o, _, item, _, _, hB⟩ := proposed
    rw [hB]
    change Wire.taggedRoot ep.genesisRoot (r.2.hash item) ≠ ep.genesisRoot
    unfold Wire.taggedRoot
    split_ifs <;> omega
  change r.2.point.HonestAt (r.2.key k) (min (slotStart r s + r.1.ΔAC) r.2.horizon) at honest
  rw [min_eq_left hh] at honest
  exact ⟨i, B, ⟨proposed, by simpa only [signer, slot] using honest⟩, slot, hroot,
    signer.symm ▸ hready⟩

/-- Each selected duty in the advertised window gives its own actual proposal. -/
theorem final_window_proposals (hv : (epbsSystem ep V).Valid r) {s : Nat} (hs : 0 < s)
    (hh : slotStart r (s + 3 * ep.fgSlots) + r.1.ΔAC ≤ r.2.horizon)
    (duties : ∀ j ∈ [0, ep.fgSlots, 2 * ep.fgSlots, 3 * ep.fgSlots],
      HonestReadyIn r.2.point r.2.key (fun u => r.2.sel (.proposer u))
        (s + j) ((epbsSystem ep V).cDur (epbsContract ep) r) (slotStart r (s + j)) r.1.ΔAC) :
    ∃ (I : Fin 4 → Nat) (P : Fin 4 → Beacon (Fintype.card V)), ∀ j : Fin 4,
      let u := s + (j : Nat) * ep.fgSlots
      HonestProposal r (I j) (P j) ∧ (P j).slot = u ∧ (P j).root ≠ ep.genesisRoot ∧
        ReadyRead ep r (r.2.key (P j).proposer) (slotStart r u) := by
  have proposal (j : Fin 4) : ∃ i B,
      HonestProposal r i B ∧ B.slot = s + (j : Nat) * ep.fgSlots ∧ B.root ≠ ep.genesisRoot ∧
        ReadyRead ep r (r.2.key B.proposer) (slotStart r (s + (j : Nat) * ep.fgSlots)) := by
    have hoff : (j : Nat) * ep.fgSlots ≤ 3 * ep.fgSlots :=
      Nat.mul_le_mul_right _ (by have := j.isLt; omega)
    have htime : slotStart r (s + (j : Nat) * ep.fgSlots) ≤ slotStart r (s + 3 * ep.fgSlots) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.add_le_add_left hoff s)
        (Int.mul_nonneg (by decide) r.1.ΔAC_pos.le)
    have hj : (j : Nat) * ep.fgSlots ∈ [0, ep.fgSlots, 2 * ep.fgSlots, 3 * ep.fgSlots] := by
      fin_cases j <;> simp
    exact final_anchor_proposal hv (by omega) ((add_le_add_left htime _).trans hh) (duties _ hj)
  choose I P h using proposal
  exact ⟨I, P, h⟩

/-- Reuse the available reset supplier: a singleton query ending by heal can be
extended to a final-pattern query using the horizon through the fourth anchor. -/
theorem finalProg_to_available {X : ℕ+} {g : Time} {s : Nat} :
    let S := epbsSystem ep V
    let K := epbsContract ep
    let P := epbsProgress ep V
    S.prog P K .final X (S.ready K g r) r.2.horizon r →
    S.heal K .final X g r < slotStart r s →
    slotStart r (s + 3 * ep.fgSlots) + r.1.ΔAC ≤ r.2.horizon →
    S.prog P K .available X (S.ready K g r) (S.heal K .available X g r) r := by
  intro S K P hp hs hhor
  let Δ := r.1.ΔAC
  let G : TimeGrid := ⟨4 * Δ, Int.mul_pos (by decide) r.1.ΔAC_pos⟩
  let four := finalRecurrence ep X
  let one : Recurrence := ⟨Pattern.single, X, 1⟩
  let c := S.cDur K r
  let start := S.ready K g r
  let heal := S.heal K .available X g r
  have hp' : PatternRecurrence r.2.point r.2.key (fun u => r.2.sel (.proposer u)) G four
      c start r.2.horizon := hp
  change PatternRecurrence r.2.point r.2.key (fun u => r.2.sel (.proposer u)) G one c start heal
  intro t ht hend _
  have hsingle : one.len = X := by simp [one, Recurrence.len, Pattern.single, Pattern.span]
  rw [hsingle] at hend
  have hs' : heal < (4 * Δ) * (s : Time) := hs
  have hbound : (4 * Δ) * ((s + 3 * ep.fgSlots : Nat) : Time) + Δ ≤ r.2.horizon := hhor
  have hfit : t + (four.len : Time) * G.slotLen ≤ r.2.horizon := by
    rw [finalRecurrence_len]
    change t + ((X + 3 * ep.fgSlots : Nat) : Time) * (4 * Δ) ≤ r.2.horizon
    change t + (X : Time) * (4 * Δ) ≤ heal at hend
    push_cast at hbound ⊢
    linarith only [hend, hs', hbound, r.1.ΔAC_pos]
  obtain ⟨u, hafter, hgap, hready⟩ := hp' t ht hfit hfit
  refine ⟨u, hafter, hgap, ?_⟩
  intro j hj
  have hj0 : j = 0 := by simpa [one, Pattern.single] using hj
  subst j
  exact hready 0 (by simp [four, finalRecurrence])

/-- At the exact relay deadline the accepting event precedes the reader's call.
Normalize the deadline at both the consuming call and possible processing calls. -/
theorem finalRelay_at_deadline {g z : Time} {x y : V} {i j : Nat}
    {B : Beacon (Fintype.card V)} (net : NetService r g z)
    (hx : r.2.point.HonestAt x (evtTime r i)) (accept : AcceptAt r x i B)
    (hg : g ≤ evtTime r i) (hy : r.2.point.HonestAt y (evtTime r j))
    (call : IsCall r y j) (hz : evtTime r j ≤ z)
    (ht : evtTime r j = evtTime r i + r.1.ΔAC)
    (normalized : ∀ k ≤ j, deadline r y k (max (evtTime r i) g) r.1.ΔAC = evtTime r j)
    (hfloor : Goldilocks.Anc (HonestBlocks r) (Reads.atCut r y j).node.fg.F B) :
    ∃ k < j, AcceptAt r y k B ∧ evtTime r k < evtTime r i + r.1.ΔAC := by
  obtain ⟨k, hk, hB, htime⟩ := NetService.relay r net hx accept hg hy call hz
    (normalized j le_rfl).le hfloor
  rw [normalized k hk] at htime
  exact ⟨k, lt_of_le_of_ne hk (fun he => (lt_irrefl _ (he ▸ htime))), hB, ht ▸ htime⟩

/-- Restrict Healthy service to the consuming deadline. Catch-up is separate from
post-GST service, and the reset must already have happened by that deadline. -/
theorem resetPremisesUpTo_of_healthy {g a d : Time} (svc : RegimeService ep V)
    (healthy : HealthyRun r g) (hd : d ≤ r.2.horizon)
    (reset : IsReset r g a) (ha : a ≤ d)
    (snapshot : ∃ k < r.2.events.length, resetCut r g < evtTime r k ∧ evtTime r k ≤ d)
    (catchup : CatchRun r g (2 * r.1.ΔAC))
    (noRestart : ∀ y k, r.2.point.HonestAt y (evtTime r k) → RestartAt r y k →
      evtTime r k ≤ d → evtTime r k ≤ max g 0) :
    ResetPremisesUpTo ep r g a d := by
  have net := svc.healthy r g healthy.1.1 healthy.1.2 healthy.2.1 healthy.2.2
  refine ⟨⟨net.deltaF, ?_, ?_, ?_⟩, reset, ha, snapshot, catchup, noRestart⟩
  · intro x i m hx hm y j hy hc hj hdeadline
    exact net.message x i m hx hm y j hy hc (hj.trans hd) hdeadline
  · intro x i B hx hB y j hy hc hj hdeadline hfloor
    exact net.block x i B hx hB y j hy hc (hj.trans hd) hdeadline hfloor
  · intro x i row hx hrow y j hy hc hj hdeadline
    exact net.signedRow x i row hx hrow y j hy hc (hj.trans hd) hdeadline

/-- The first final query leaves room for the reset budget extended by the
ProtocolBlocks horizon reserve of `12 * fgSlots - 2` delays. -/
theorem final_reset_horizon_fit (X : ℕ+) (g : Time) (hspan : 3 * ep.fgSlots ≤ ep.timeout) :
    (epbsSystem ep V).ready (epbsContract ep) g r +
        ((resetCoeff ep X : Time) + (12 * (ep.fgSlots : Time) - 2)) * r.1.ΔAC ≤
      (epbsSystem ep V).heal (epbsContract ep) .final X g r := by
  have hspan' : 3 * (ep.fgSlots : Time) ≤ ep.timeout := by exact_mod_cast hspan
  have hfit := ProtocolBlocks.final_heal_horizon_fit
    (Ld := 2 * (ep.k : Time) + (X : Nat)) r.1.ΔAC_pos
    (Int.natCast_nonneg ep.k) (Int.natCast_nonneg (X : Nat)) hspan'
  have hcoeff : (resetCoeff ep X : Time) =
      16 * (2 * (ep.k : Time) + (X : Nat)) + 24 * ep.timeout + 24 * (X : Nat) + 40 := by
    unfold resetCoeff
    push_cast
    ring
  rw [hcoeff]
  change max g 0 + 19 * r.1.ΔAC + 1 + _ ≤ max g 0 +
    ((40 * ep.k + 28 * ep.timeout + 44 * (X : Nat) + 75 : Nat) : Time) * r.1.ΔAC
  push_cast
  convert add_le_add_right hfit (max g 0 + 19 * r.1.ΔAC) using 1 <;> ring

/-- Three height advances among the four held anchors put the first anchor below the
fourth anchor's replay finality. This is coverage by a held block, not yet by the live cache. -/
theorem final_window_replay_covers {s : Nat} {y : V} {k : Nat}
    (P : Fin 4 → Beacon (Fintype.card V)) (hspan : 3 * ep.fgSlots ≤ ep.timeout)
    (hslot : ∀ j, (P j).slot = s + (j : Nat) * ep.fgSlots) :
    let st := (Reads.atCut r y k).node.fg
    P 3 ∈ st.tree → st.Anc (P 0) (P 3) →
    (∀ i : Fin 3, (st.σ (P i.castSucc).root).h < (st.σ (P i.succ).root).h) →
    ∃ F, st.blocks (st.σ (P 3).root).F = some F ∧ st.Anc (P 0) F := by
  intro st hlast hline hstep
  have h₀ : (st.σ (P 0).root).h < (st.σ (P 1).root).h := hstep 0
  have h₁ : (st.σ (P 1).root).h < (st.σ (P 2).root).h := hstep 1
  have h₂ : (st.σ (P 2).root).h < (st.σ (P 3).root).h := hstep 2
  have hheight : (st.σ (P 0).root).h + 3 ≤ (st.σ (P 3).root).h := by omega
  refine ProtocolBlocks.coverage_of_anchor_window (reachable_atCut (r := r) y k)
    hlast hline hheight ?_
  change (P 3).slot ≤ (P 0).slot + ep.timeout
  rw [hslot 3, hslot 0]
  change s + 3 * ep.fgSlots ≤ s + 0 * ep.fgSlots + ep.timeout
  omega

open Goldilocks in
/-- The accepted height rises pass to the fourth store: each shared block has
the same replay state there as at its original acceptance. -/
theorem final_anchor_steps_at_last
    (I : Fin 4 → Nat) (P : Fin 4 → Beacon (Fintype.card V))
    (accepted : ∀ j, AcceptAt r (r.2.key (P j).proposer) (I j) (P j))
    {U : Set (Beacon (Fintype.card V))} (coherent : Set.InjOn Block.root U)
    (bound : ∀ j, (Reads.atCut r (r.2.key (P j).proposer) (I j + 1)).node.fg.tree ⊆ U)
    (restrict : ∀ B, Anc U B (P 3) →
      (Reads.atCut r (r.2.key (P 3).proposer) (I 3 + 1)).node.fg.Anc B (P 3))
    (line : ∀ j : Fin 3, Anc U (P j.castSucc) (P j.succ))
    (height : ∀ j : Fin 3,
      ((Reads.atCut r (r.2.key (P j.castSucc).proposer) (I j.castSucc + 1)).node.fg.σ
        (P j.castSucc).root).h <
      ((Reads.atCut r (r.2.key (P j.succ).proposer) (I j.succ + 1)).node.fg.σ
        (P j.succ).root).h) :
    let st := (Reads.atCut r (r.2.key (P 3).proposer) (I 3 + 1)).node.fg
    st.Anc (P 0) (P 3) ∧
      ∀ j : Fin 3, (st.σ (P j.castSucc).root).h < (st.σ (P j.succ).root).h := by
  intro st
  let localStore (j : Fin 4) := (Reads.atCut r (r.2.key (P j).proposer) (I j + 1)).node.fg
  have localMem (j : Fin 4) : P j ∈ (localStore j).tree := accepted_mem_post (accepted j)
  have toLast (j : Fin 4) : Anc U (P j) (P 3) := by
    fin_cases j
    · exact (line 0).trans ((line 1).trans (line 2))
    · exact (line 1).trans (line 2)
    · exact line 2
    · exact .refl
  have stored (j : Fin 4) : st.Anc (P j) (P 3) := restrict _ (toLast j)
  have state (j : Fin 4) : (localStore j).σ (P j).root = st.σ (P j).root := by
    have lastMem : P j ∈ st.tree := by
      rcases (stored j).cases_head with he | ⟨_, step, _⟩
      · exact he.symm ▸ localMem 3
      · exact step.1
    exact ProtocolBlocks.σ_eq_of_mem (reachable_atCut (r.2.key (P j).proposer) (I j + 1))
      (reachable_atCut (r.2.key (P 3).proposer) (I 3 + 1)) coherent
      (bound j) (bound 3) (localMem j) lastMem
  refine ⟨stored 0, fun j => ?_⟩
  rw [← state j.castSucc, ← state j.succ]
  exact height j

open Goldilocks in
/-- A later anchor extends the earlier one through its actual parent. Its height
rises either before that parent or at the child, where mature progress rows
force a crossing. Evaluate both cases in the accepting store. -/
theorem final_anchor_step_of_parent_rows (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {x y : V} {i j : Nat}
    {B C P : Beacon (Fintype.card V)} (first : AcceptAt r x i B) (second : AcceptAt r y j C)
    (hx : r.2.point.HonestAt x (evtTime r i)) (hy : r.2.point.HonestAt y (evtTime r j))
    (parent : C.parent = some P.root) (line : Anc (HonestBlocks r) B P)
    (input : let st := (Reads.atCut r y (j + 1)).node.fg
      let gp := (Family.params (Reads.atCut r y (j + 1))).toParams.fg
      P ∈ st.tree ∧ ((st.σ B.root).h < (st.σ P.root).h ∨
        (st.σ P.root).ThSlot + gp.δt ≤ C.slot ∧
          ∃ S : Finset (Fin (Fintype.card V)), gp.q ≤ S.card ∧
            ∀ v ∈ S, ∃ a : FG.Att (Fintype.card V), a.val = v ∧ a.h = (st.σ P.root).h ∧
              a.T = (st.σ P.root).Th ∧ (a ∈ C.fgPayload ∨ st.OnChain P a))) :
    Anc (HonestBlocks r) B C ∧
      ((Reads.atCut r x (i + 1)).node.fg.σ B.root).h <
        ((Reads.atCut r y (j + 1)).node.fg.σ C.root).h := by
  let st := (Reads.atCut r y (j + 1)).node.fg
  obtain ⟨hP, rises⟩ := input
  have hC := accepted_mem_post second
  have hB := accepted_mem_post first
  have sx := store_subset_honestBlocks hv (Nat.succ_le_of_lt first.1) hx
  have sy := store_subset_honestBlocks hv (Nat.succ_le_of_lt second.1) hy
  have coh := (heldBlocks_coherent hv hnc).mono honestBlocks_subset_held
  have bp := store_anc_of_honest_anc coh sy line hP
  have bc : st.Anc B C := bp.tail ⟨hP, hC, parent⟩
  have hBy : B ∈ st.tree := by
    rcases bp.cases_head with eq | ⟨_, step, _⟩
    · exact eq.symm ▸ hP
    · exact step.1
  have hr := reachable_atCut (r := r) y (j + 1)
  refine ⟨bc.mono sy, ?_⟩
  rw [ProtocolBlocks.σ_eq_of_mem (reachable_atCut x (i + 1)) hr coh.1 sx sy hB hBy]
  rcases rises with high | ⟨age, S, quorum, rows⟩
  · exact high.trans_le (Healing.h_le_of_store_anc hr (.single ⟨hP, hC, parent⟩))
  · have cross := ProtocolBlocks.cross_of_rows hr hC hP parent S quorum rows age
    have prior := Healing.h_le_of_store_anc hr bp
    omega

end Consensus.EpbsGoldilocks

end
