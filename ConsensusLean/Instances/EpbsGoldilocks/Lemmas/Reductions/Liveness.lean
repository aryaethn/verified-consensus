module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Reductions.Read
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Reductions.Safety
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ProposerTally
import ConsensusLean.Lemmas.Blocks.Facts
import ConsensusLean.Lemmas.Model.Mempool
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Timely proposal witnesses and the sleepy liveness reduction -/

public section

namespace Consensus.EpbsGoldilocks

open Blocks Model

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

/-- The engine produces a signed proposal when the selected proposer is ready. -/
def ReadyProposerRelease (ep : EpbsParams) (V : Type) [Fintype V] [DecidableEq V] : Prop :=
  ∀ (r : (epbsSystem ep V).Run) {s : Nat} {k : Fin (Fintype.card V)},
    0 < s → k ∈ r.2.sel (.proposer s) → (epbsSystem ep V).Valid r →
    ReadyRead ep r (r.2.key k) (slotStart r s) →
    ∃ i B, Proposed ep r i B ∧ B.proposer = k ∧ B.slot = s

/-- Positive-slot proposal input is the proposer's mempool at its execution tick. -/
theorem proposed_input {r : (epbsSystem ep V).Run} {i B}
    (hB : Proposed ep r i B) (hpos : 0 < B.slot) :
    Blocks.decodeTxs B.input = mempool r.2.inbox (r.2.key B.proposer) (evtTime r i) := by
  rw [proposed_time hB]
  obtain ⟨htick, o, ho, it, hm, _, he⟩ := hB
  have hin : B.input = it.input := congrArg (·.input) he
  rw [hin, released_item_input hpos htick ho hm, decode_encodeTxs]

set_option backward.isDefEq.respectTransparency false in
theorem tx_mem_mempool_of_ready {r : (epbsSystem ep V).Run} {g first t : Time} {x : Tx} {v : V}
    (hs : ((epbsSystem ep V).log r).PSync r.2.point g) (hx : r.2.point.SubmittedToSome x first)
    (hg : g ≤ first) (ht : first + r.1.ΔAC < t) (hready : ReadyRead ep r v t) :
    x ∈ mempool r.2.inbox v t := by
  obtain ⟨u, τ, hτ0, hτ, hu, hwu, hm⟩ := hx
  let a := max first (max 0 (t - (epbsSystem ep V).cDur (epbsContract ep) r - 1))
  have ha : first ≤ a := le_max_left ..
  have hga : g ≤ a := hg.trans ha
  have hd : a + r.1.ΔAC - 1 < t := by
    have hΔ := r.1.ΔAC_pos
    have hfirst : 0 ≤ first := hτ0.trans hτ
    change (0 : Int) < r.1.ΔAC at hΔ
    change (first : Int) + r.1.ΔAC < t at ht
    change (0 : Int) ≤ first at hfirst
    change max first (max (0 : Int) (t - 19 * r.1.ΔAC - 1)) + r.1.ΔAC - 1 < t
    rcases le_total first (max 0 (t - 19 * r.1.ΔAC - 1)) with h | h
    · rw [max_eq_right h, max_def]
      split <;> linarith [ht, hΔ, hfirst]
    · rw [max_eq_left h]
      linarith only [ht]
  have hnet := hs.txs u x τ hτ0 hu hwu hm v a (hτ.trans ha)
  change max a g + r.1.ΔAC - 1 ≤ r.2.horizon → _ at hnet
  simp only [max_eq_left hga] at hnet
  exact r.2.txHeld_mem_mempool
    (hnet (hd.le.trans hready.2.1) (hd.le.trans hready.2.1)
      (fun hf => hready.2.2.1 (r.2.point.faultyAt_mono hd.le hf))
      (fun w hw hwd => hready.2.2.2 w ((le_max_right _ _).trans hw) (hwd.trans hd.le))) hd

set_option backward.isDefEq.respectTransparency false in
/-- The singleton recurrence supplies a proposal strictly after the ingress
bound. The six remaining delays are reserved for the confirmed read. -/
theorem nonfinal_proposal_window (supply : ReadyProposerRelease ep V)
    (r : (epbsSystem ep V).Run) {cap : Capability} (hcap : cap = .available ∨ cap = .stable)
    (X : ℕ+) {first start deadline : Time} (hv : (epbsSystem ep V).Valid r)
    (hp : (epbsSystem ep V).prog (epbsProgress ep V) (epbsContract ep) cap X start r.2.horizon r)
    (h0 : max start 0 ≤ first)
    (hd : first + (epbsSystem ep V).lat (epbsContract ep) cap X r ≤ deadline)
    (hh : deadline ≤ r.2.horizon) :
    ∃ i B, HonestProposal r i B ∧ 0 < B.slot ∧ first < evtTime r i ∧
      ReadyRead ep r (r.2.key B.proposer) (evtTime r i) ∧ evtTime r i + 6 * r.1.ΔAC ≤ deadline ∧
      Blocks.decodeTxs B.input = mempool r.2.inbox (r.2.key B.proposer) (evtTime r i) := by
  have hcap' : cap ≠ .final := by rcases hcap with rfl | rfl <;> decide
  let G : TimeGrid := ⟨4 * r.1.ΔAC, Int.mul_pos (by decide) r.1.ΔAC_pos⟩
  let ρ : Recurrence := ⟨Pattern.single, X, 1⟩
  change PatternRecurrence r.2.point r.2.key (fun s => r.2.sel (.proposer s)) G
    ⟨if cap = .final then _ else Pattern.single, X, 1⟩ _ start r.2.horizon at hp
  rw [ite_eq_right hcap'] at hp
  change first + (↑(if cap = .final then 4 * ((X : Nat) + 3 * ep.fgSlots) + 1
        else 4 * (X : Nat) + 6) : Time) * r.1.ΔAC ≤ deadline at hd
  rw [ite_eq_right hcap'] at hd
  have hΔ := r.1.ΔAC_pos
  have hlen : first + (ρ.len : Time) * G.slotLen + 6 * r.1.ΔAC ≤ deadline := by
    simp only [ρ, Recurrence.len, Pattern.single, Pattern.span, G, List.foldr_cons,
      List.foldr_nil, Nat.max_self, Nat.add_zero]
    push_cast at hd
    linarith only [hd]
  have hfit : first + (ρ.len : Time) * G.slotLen ≤ r.2.horizon :=
    (by linarith : _ ≤ deadline) |>.trans hh
  obtain ⟨s, hs, hs', hgood⟩ := hp first h0 hfit hfit
  have hs0 : 0 ≤ first := (le_max_right start 0).trans h0
  have hgrid (j : Nat) : G.slotTime j = 4 * r.1.ΔAC * j := by
    simp only [TimeGrid.slotTime, G, mul_comm (↑j : Time) (4 * r.1.ΔAC)]
  have hspos : 0 < s := by
    apply Nat.pos_of_ne_zero
    intro he
    have h := hs
    rw [he, hgrid, Nat.cast_zero, mul_zero] at h
    exact (not_lt_of_ge hs0) h
  obtain ⟨hne, hpick⟩ := hgood 0 (by simp [Pattern.single])
  rw [Nat.add_zero] at hne hpick
  obtain ⟨k, hk⟩ := hne
  obtain ⟨hready, hstay⟩ := hpick k hk
  have hmargin : G.slotTime s + 6 * r.1.ΔAC ≤ deadline := (add_le_add_left hs' _).trans hlen
  have hread : ReadyRead ep r (r.2.key k) (G.slotTime s) :=
    ⟨hs0.trans hs.le, (by linarith : G.slotTime s ≤ deadline).trans hh, hready⟩
  have hreadySlot : ReadyRead ep r (r.2.key k) (slotStart r s) := by
    rw [slotStart, ← hgrid]
    exact hread
  obtain ⟨i, B, hB, hkey, hslot⟩ := supply r hspos hk hv hreadySlot
  have hBpos : 0 < B.slot := hslot ▸ hspos
  have htime : evtTime r i = G.slotTime s := by rw [proposed_time hB, hslot, hgrid]
  have hhonest : HonestProposal r i B := by
    refine ⟨hB, ?_⟩
    rw [hkey, hslot]
    rw [show slotStart r s = G.slotTime s from (hgrid s).symm]
    change r.2.point.HonestAt (r.2.key k)
      (min (G.slotTime s + (1 : Time) * r.1.ΔAC) r.2.horizon) at hstay
    rw [one_mul, min_eq_left (show G.slotTime s + r.1.ΔAC ≤ r.2.horizon by linarith)] at hstay
    exact hstay
  exact ⟨i, B, hhonest, hBpos, by rwa [htime], by rwa [hkey, htime],
    by rwa [htime], proposed_input hB hBpos⟩

namespace Correct

set_option backward.isDefEq.respectTransparency false in
theorem sleepyLive_of_readPoint (service : RegimeService ep V) (sleepy : SleepyLayer1 ep V)
    (supply : ReadyProposerRelease ep V)
    (localRead : LocalReadPoint ep V) :
    SleepyLive ep V := by
  intro cap out hcap hout X r hv ⟨hs, hp⟩
  by_cases hc : (epbsSystem ep V).Excuse r
  · exact Or.inr hc
  left
  have ho : out = .confirmed := by
    rcases hcap with rfl | rfl <;> exact (Option.some.inj hout).symm
  subst out
  have clean : CleanRun r := ⟨hv.1, hc⟩
  have run : SleepyRun r := ⟨clean, hv.2, hs⟩
  have frames := sleepy.frames r run
  have sync := service.sleepy r hv.1 hc hv.2 hs
  intro x t d hx hd hh v hv'
  let first := max t 0 + r.1.ΔAC
  have h0 : max (0 : Time) 0 ≤ first := by
    rw [max_self]
    exact add_nonneg (le_max_right t 0) r.1.ΔAC_pos.le
  obtain ⟨i, B, hB, hpos, ht, hready, hmargin, hinput⟩ :=
    nonfinal_proposal_window supply r hcap X hv.1 hp h0 hd hh
  have hread : ReadyRead ep r v d := ⟨by linarith [r.1.ΔAC_pos, le_max_right t 0], hh, hv'⟩
  obtain ⟨status, hm⟩ := confirmed_proposal_onChain localRead clean hB.1 hread
    (sleepy.ProposalCoverage r run sync frames i B hB.1 hready v d hmargin hread)
  have ht0 : 0 ≤ t := by obtain ⟨_, _, hτ, hτt, _⟩ := hx; exact hτ.trans hτt
  have htp : t + r.1.ΔAC < evtTime r i := (add_le_add_left (le_max_left t 0) _).trans_lt ht
  apply tx_mem_readAt_of_onChain hpos hm
  rw [hinput]
  exact tx_mem_mempool_of_ready hs.1 hx ht0 htp hready

end Correct
end Consensus.EpbsGoldilocks

end
