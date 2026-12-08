module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Relayed
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.NetService
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Protocol
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Service
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LockLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.ProposalReady
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Entries
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LockMove
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.Calls
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.Blocked
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Provenance.Provenance
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.OwnHeadProvenance
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.SampleTiming
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Lemmas.Tactic.Linarith
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun

public section

/-! # Relay of a HEAD ballot before the next slot's freeze

A HEAD ballot sent or admitted by an honest node before `ts(s) + 2Δ` reaches every honest node
whose relay deadline falls before the freeze `ts(s+1) − Δ = ts(s) + 3Δ` of the next slot; when the
receiver did not restart after `ts(s)`, its pool still holds the ballot, stamped before the
freeze, or two other slot-`s` ballots of the same signer (the equivocation cap of the pool)
(`head_held_before_freeze`). This is stock Goldilocks' `CarryAt.holds` under its `joined` premise
(`Milestones/Spec/AC/Premises.lean`), at the event cut of the receiver.

The AC pool only grows, with fixed stamps, except at a restart (`HeadStep`); an AC receipt of
the ballot, or the node's own emission of it, leaves it pooled or capped (`HeadIn`).

At a cast the premises of the head relay hold: a HEAD in a tally is the caster's send in its
slot's voting window (`head_cast_sends`), and the caster did not restart after the previous
slot's start (`head_cast_restarts`, the cast's `joined`). So the previous slot's honest casts are
held at every later cast (`heads_relayed_at_cast`).

Every pooled HEAD was admitted, or emitted, by its node at its stamp (`pool_head_admitted`), and
a regular tally reads the whole pre-call pool of its slot at `ts(s+1) + 2Δ`, supporting only
entries stamped before `ts(s) + 2Δ` (`AC.RegTally`). So two regular reads of one slot hold each
other's resolved support, or an equivocation of its signer (`regular_supporters_relayed`).

An envelope is relayed through the same message row (`envelope_held_before`). Envelopes survive
restarts, so that relay needs no restart premise. `envelope_sampled_before_freeze` combines it
with the availability service's sample (`sample_before_max`). Stock Goldilocks has no payload
and so no envelope analogue; the step exists because ePBS separates the block from its
payload. -/

namespace Consensus.EpbsGoldilocks
open Family in
/-- **A pooled HEAD was admitted, or emitted, by the node at its stamp.** Every entry `(a, u)` of
`y`'s HEAD pool at cut `i` was sent or admitted by `y` at an event `j < i` at time `u`. -/
theorem pool_head_admitted {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
    {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r) {y : V} {i : Nat}
    {a : HeadVote (Fintype.card V)} {u : Time} (h : (a, u) ∈ (Reads.atCut r y i).node.ac.heads) :
    ∃ j < i, SendOrAdmitAt r y j (.head a) ∧ evtTime r j = u := by
  induction i with
  | zero => cases h
  | succ i ih =>
    by_cases hi : (a, u) ∈ (Reads.atCut r y i).node.ac.heads
    · obtain ⟨j, hj, hs⟩ := ih hi
      exact ⟨j, by omega, hs⟩
    · obtain ⟨hs, hu⟩ := admitted_event hv y i h hi
      exact ⟨i, by omega, hs, hu.symm⟩

open Family Model in
/-- `head_held_before_freeze` for a sender or admitter at any time, with the relay row's start
`max τ g` in place of `τ` (an admission before the GST relays from the GST), the stamps
bounded by any `T` between the relay deadline `max (max τ g) ts(s) + Δ` and the freeze, and
a call of `y` at or after `T` (not only after the freeze). -/
theorem head_held_before_call {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
    {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r) {g z : Time}
    (hnet : NetService r g z) {x : V} {i : Nat} {a : HeadVote (Fintype.card V)}
    (hx : r.2.point.HonestAt x (evtTime r i)) (hs : SendOrAdmitAt r x i (.head a))
    {T : Time} (hT : max (max (evtTime r i) g) (4 * r.1.ΔAC * a.slot) + r.1.ΔAC ≤ T)
    (hT3 : T ≤ 4 * r.1.ΔAC * a.slot + 3 * r.1.ΔAC)
    {y : V} {k : Nat} (hy : r.2.point.HonestAt y (evtTime r k)) (hc : IsCall r y k)
    (hz : evtTime r k ≤ z) (hf : T ≤ evtTime r k)
    (hrs : ∀ j ≤ k, RestartAt r y j → evtTime r j ≤ 4 * r.1.ΔAC * a.slot) :
    let H := (Reads.atCut r y k).node.ac.heads
    (∃ u < T, (a, u) ∈ H) ∨
      ∃ a₁ a₂ : HeadVote (Fintype.card V), a₁ ≠ a₂ ∧ a₁ ≠ a ∧ a₂ ≠ a ∧
        a₁.signer = a.signer ∧ a₂.signer = a.signer ∧ a₁.slot = a.slot ∧ a₂.slot = a.slot ∧
        (∃ u < T, (a₁, u) ∈ H) ∧
        ∃ u < T, (a₂, u) ∈ H := by
  intro H
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hkl : k < r.2.events.length := hc.1
  have hd : deadline r y k (max (evtTime r i) g) r.1.ΔAC ≤ T :=
    (deadline_le (r := r) hrs).trans hT
  obtain ⟨k', hk'k, hcase, hlt⟩ := hnet.message x i (.head a) hx hs y k hy hc hz
    (hd.trans hf)
  have hdl := deadline_le (r := r) (y := y) (k := k') (τ := max (evtTime r i) g) (δ := r.1.ΔAC)
    (fun j hj hR => hrs j (hj.trans hk'k) hR)
  have hk'S : evtTime r k' < T := by linarith
  have hk'lt : k' < k := by
    rcases Nat.lt_or_eq_of_le hk'k with h | rfl
    · exact h
    · exact absurd (lt_of_lt_of_le hk'S hf) (lt_irrefl _)
  have hk'l : k' < r.2.events.length := by omega
  -- the ballot is pooled or capped at a cut `j₀ ∈ [k', k]`, stamped by event `k'`
  obtain ⟨j₀, hj₀k, hIn⟩ : ∃ j₀ ≤ k, AC.HeadIn a (evtTime r k') (Reads.atCut r y j₀).node.ac := by
    rcases hcase with ⟨ℓ, ⟨-, e, he, hecut⟩, hℓ⟩ | hhold
    · have hE : HeadEntry a e := headEntry_iff.mpr ⟨ℓ, hecut, hℓ⟩
      have hS : Sends r y k' := by
        cases hev : r.2.events[k']? with
        | none =>
          obtain ⟨-, h2⟩ := atCut_succ_other (r := r) y (i := k') (fun ev h => by simp [hev] at h)
          rw [h2] at he; cases he
        | some ev =>
          by_cases hn : ev.node = y
          · cases ev with
            | tick w t =>
              have hn' : w = y := hn
              rw [hn'] at hev
              exact sends_iff.mpr ⟨t, Or.inl hev⟩
            | deliver w o t =>
              have hn' : w = y := hn
              rw [hn'] at hev
              exact sends_iff.mpr ⟨t, Or.inr ⟨o, hev⟩⟩
            | restart w t =>
              have hn' : w = y := hn
              rw [hn'] at hev
              exact absurd hE (((atCut_succ_restart (r := r) y hev).2.2 e he).head a)
          · obtain ⟨-, h2⟩ := atCut_succ_other (r := r) y (i := k')
              (fun ev' h => by rw [hev] at h; cases h; exact hn)
            rw [h2] at he; cases he
      obtain ⟨t, hev⟩ := sends_iff.mp hS
      have ht : evtTime r k' = t := by
        rcases hev with hev | ⟨o, hev⟩ <;> exact evtTime_of hev
      have ht0 : 0 ≤ t := ht ▸ (evtTime_of (List.getElem?_eq_getElem hk'l)).symm ▸
        (hv.in_horizon _ (List.getElem_mem hk'l)).1
      have hP := poolInv hv y k'
      have hb := poolBound_atCut hv y hk'l hP
      rw [ht] at hb
      have hwin : (params (Reads.atCut r y k')).slot t ≤ a.slot + 1 := by
        by_contra hc
        have h1 := (ProtocolBlocks.ts_le_iff_le_slot (params (Reads.atCut r y k')) ht0
          ((a.slot : Int) + 1)).2 (by omega)
        have h2 : (4 * r.1.ΔAC * ((a.slot : Int) + 1) : Int) ≤ t := h1
        have h3 : (4 * r.1.ΔAC * ((a.slot : Int) + 1) : Int) =
            4 * r.1.ΔAC * a.slot + 4 * r.1.ΔAC := by ring
        rw [ht] at hk'S
        linarith
      exact ⟨k' + 1, hk'lt, ht ▸ (HeadFrame.event y ht0 hev).hit hb (poolInv_iff.mp hP).1 a hwin
        e he hE⟩
    · obtain ⟨u, hu⟩ : ∃ u, (a, u) ∈ (Reads.atCut r y k').node.ac.heads := hhold
      obtain ⟨e, he, -, hue⟩ := (poolInv_iff.mp (poolInv hv y k')).2.2 _ hu
      exact ⟨k', hk'k,
        AC.headIn_iff.mpr (Or.inl ⟨u, hue.trans (evtTime_le_evtTime hv he.le hk'l), hu⟩)⟩
  -- a ballot of slot `s` pooled at `j₀`, stamped by a tick or delivery of `y` before `j₀`
  obtain ⟨x₀, hx₀, hx₀s⟩ : ∃ x₀ ∈ (Reads.atCut r y j₀).node.ac.heads, x₀.1.slot = a.slot := by
    rcases AC.headIn_iff.mp hIn with ⟨u, -, hm⟩ | ⟨a₁, -, -, -, -, -, -, h₁, -, ⟨u₁, -, hm₁⟩, -⟩
    · exact ⟨_, hm, rfl⟩
    · exact ⟨_, hm₁, h₁⟩
  have hP₀ := poolInv_iff.mp (poolInv hv y j₀)
  obtain ⟨hx₀n, hx₀l⟩ := slotOk_iff.mp hP₀.2.1 x₀ hx₀
  obtain ⟨e, hej, hse', hxe⟩ := hP₀.2.2 x₀ hx₀
  obtain ⟨te, hse⟩ := sends_iff.mp hse'
  have hSx : (4 * r.1.ΔAC * a.slot : Int) ≤ x₀.2 :=
    (ProtocolBlocks.ts_le_iff_le_slot (params (Reads.atCut r y j₀)) hx₀n a.slot).2
      (by rw [← hx₀s]; exact_mod_cast hx₀l)
  -- so `y` did not restart in `[j₀, k)`
  have hno : ∀ j, j₀ ≤ j → j < k → ∀ w, r.2.events[j]? ≠ some (.restart y w) := by
    intro j h1 h2 w hj
    have hjt := hrs j h2.le (atCut_succ_restart (r := r) y hj).2.1
    have hjl : j < r.2.events.length := (List.getElem?_eq_some_iff.mp hj).1
    have hel : e < j := lt_of_lt_of_le hej h1
    have hk := List.pairwise_iff_getElem.mp hv.sorted e j (by omega) hjl hel
    have hej' := (List.getElem?_eq_some_iff.mp hj).2
    have hee : ∃ ev, r.2.events[e]? = some ev ∧ ev.phase ≠ 0 := by
      rcases hse with h | ⟨o, h⟩
      · exact ⟨_, h, by simp [Event.phase]⟩
      · exact ⟨_, h, by simp [Event.phase]⟩
    obtain ⟨ev, hev, hph⟩ := hee
    rw [(List.getElem?_eq_some_iff.mp hev).2, hej'] at hk
    have hte : evtTime r e = ev.time := evtTime_of hev
    have htj : evtTime r j = w := evtTime_of hj
    rw [hte] at hxe
    rw [htj] at hjt
    rcases hk with hk | ⟨hk, hk'⟩
    · change ev.time < w at hk
      linarith
    · simp [Event.phase] at hk'
      exact hph hk'
  have hgrow := heads_persist hv y hj₀k hno
  rcases AC.headIn_iff.mp hIn with
    ⟨u, hu, hm⟩ | ⟨a₁, a₂, h1, h2, h3, h4, h5, h6, h7, ⟨u₁, hu₁, hm₁⟩, u₂, hu₂, hm₂⟩
  · exact Or.inl ⟨u, lt_of_le_of_lt hu hk'S, hgrow _ hm⟩
  · exact Or.inr ⟨a₁, a₂, h1, h2, h3, h4, h5, h6, h7, ⟨u₁, lt_of_le_of_lt hu₁ hk'S, hgrow _ hm₁⟩,
      u₂, lt_of_le_of_lt hu₂ hk'S, hgrow _ hm₂⟩

open Family Model in
/-- `head_held_before_call` at a call after the freeze. -/
theorem head_held_before_of_max {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
    {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r) {g z : Time}
    (hnet : NetService r g z) {x : V} {i : Nat} {a : HeadVote (Fintype.card V)}
    (hx : r.2.point.HonestAt x (evtTime r i)) (hs : SendOrAdmitAt r x i (.head a))
    {T : Time} (hT : max (max (evtTime r i) g) (4 * r.1.ΔAC * a.slot) + r.1.ΔAC ≤ T)
    (hT3 : T ≤ 4 * r.1.ΔAC * a.slot + 3 * r.1.ΔAC)
    {y : V} {k : Nat} (hy : r.2.point.HonestAt y (evtTime r k)) (hc : IsCall r y k)
    (hz : evtTime r k ≤ z)
    (_hd : deadline r y k (max (evtTime r i) g) r.1.ΔAC ≤ 4 * r.1.ΔAC * a.slot + 3 * r.1.ΔAC)
    (hf : 4 * r.1.ΔAC * a.slot + 3 * r.1.ΔAC ≤ evtTime r k)
    (hrs : ∀ j ≤ k, RestartAt r y j → evtTime r j ≤ 4 * r.1.ΔAC * a.slot) :
    let H := (Reads.atCut r y k).node.ac.heads
    (∃ u < T, (a, u) ∈ H) ∨
      ∃ a₁ a₂ : HeadVote (Fintype.card V), a₁ ≠ a₂ ∧ a₁ ≠ a ∧ a₂ ≠ a ∧
        a₁.signer = a.signer ∧ a₂.signer = a.signer ∧ a₁.slot = a.slot ∧ a₂.slot = a.slot ∧
        (∃ u < T, (a₁, u) ∈ H) ∧
        ∃ u < T, (a₂, u) ∈ H :=
  head_held_before_call hv hnet hx hs hT hT3 hy hc hz (hT3.trans hf) hrs

open Family Model in
/-- `head_held_before_freeze` for a sender or admitter at any time, with the relay row's start
`max τ g` in place of `τ`: an admission before the GST relays from the GST. -/
theorem head_held_before_freeze_of_max {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
    {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r) {g z : Time}
    (hnet : NetService r g z) {x : V} {i : Nat} {a : HeadVote (Fintype.card V)}
    (hx : r.2.point.HonestAt x (evtTime r i)) (hs : SendOrAdmitAt r x i (.head a))
    (hτ : max (evtTime r i) g < 4 * r.1.ΔAC * a.slot + 2 * r.1.ΔAC)
    {y : V} {k : Nat} (hy : r.2.point.HonestAt y (evtTime r k)) (hc : IsCall r y k)
    (hz : evtTime r k ≤ z)
    (hd : deadline r y k (max (evtTime r i) g) r.1.ΔAC ≤ 4 * r.1.ΔAC * a.slot + 3 * r.1.ΔAC)
    (hf : 4 * r.1.ΔAC * a.slot + 3 * r.1.ΔAC ≤ evtTime r k)
    (hrs : ∀ j ≤ k, RestartAt r y j → evtTime r j ≤ 4 * r.1.ΔAC * a.slot) :
    let H := (Reads.atCut r y k).node.ac.heads
    (∃ u < 4 * r.1.ΔAC * a.slot + 3 * r.1.ΔAC, (a, u) ∈ H) ∨
      ∃ a₁ a₂ : HeadVote (Fintype.card V), a₁ ≠ a₂ ∧ a₁ ≠ a ∧ a₂ ≠ a ∧
        a₁.signer = a.signer ∧ a₂.signer = a.signer ∧ a₁.slot = a.slot ∧ a₂.slot = a.slot ∧
        (∃ u < 4 * r.1.ΔAC * a.slot + 3 * r.1.ΔAC, (a₁, u) ∈ H) ∧
        ∃ u < 4 * r.1.ΔAC * a.slot + 3 * r.1.ΔAC, (a₂, u) ∈ H := by
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have h1 : max (max (evtTime r i) g) (4 * r.1.ΔAC * a.slot) <
      4 * r.1.ΔAC * a.slot + 2 * r.1.ΔAC := max_lt hτ (by linarith)
  exact head_held_before_of_max hv hnet hx hs (by linarith) le_rfl hy hc hz hd hf hrs

open Family Model in
/-- **A HEAD ballot is held before the next slot's freeze.** Let an honest `x` send or admit,
after the GST `g` and before `ts(s) + 2Δ`, a HEAD ballot `a` of slot `s`. At an honest call of `y`
whose relay deadline for it, and the freeze `ts(s) + 3Δ` of slot `s + 1`, are not after the call,
and with `y` not restarted after `ts(s)` (stock Goldilocks' `joined`), `y`'s pool before the call
holds `a`, or two other slot-`s` ballots of its signer (the pool's equivocation cap), stamped
before the freeze. -/
theorem head_held_before_freeze {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
    {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r) {g z : Time}
    (hnet : NetService r g z) {x : V} {i : Nat} {a : HeadVote (Fintype.card V)}
    (hx : r.2.point.HonestAt x (evtTime r i)) (hs : SendOrAdmitAt r x i (.head a))
    (hg : g ≤ evtTime r i) (hτ : evtTime r i < 4 * r.1.ΔAC * a.slot + 2 * r.1.ΔAC)
    {y : V} {k : Nat} (hy : r.2.point.HonestAt y (evtTime r k)) (hc : IsCall r y k)
    (hz : evtTime r k ≤ z)
    (hd : deadline r y k (evtTime r i) r.1.ΔAC ≤ 4 * r.1.ΔAC * a.slot + 3 * r.1.ΔAC)
    (hf : 4 * r.1.ΔAC * a.slot + 3 * r.1.ΔAC ≤ evtTime r k)
    (hrs : ∀ j ≤ k, RestartAt r y j → evtTime r j ≤ 4 * r.1.ΔAC * a.slot) :
    let H := (Reads.atCut r y k).node.ac.heads
    (∃ u < 4 * r.1.ΔAC * a.slot + 3 * r.1.ΔAC, (a, u) ∈ H) ∨
      ∃ a₁ a₂ : HeadVote (Fintype.card V), a₁ ≠ a₂ ∧ a₁ ≠ a ∧ a₂ ≠ a ∧
        a₁.signer = a.signer ∧ a₂.signer = a.signer ∧ a₁.slot = a.slot ∧ a₂.slot = a.slot ∧
        (∃ u < 4 * r.1.ΔAC * a.slot + 3 * r.1.ΔAC, (a₁, u) ∈ H) ∧
        ∃ u < 4 * r.1.ΔAC * a.slot + 3 * r.1.ΔAC, (a₂, u) ∈ H := by
  have hmax : max (evtTime r i) g = evtTime r i := max_eq_left hg
  exact head_held_before_freeze_of_max hv hnet hx hs (by rw [hmax]; exact hτ) hy hc hz
    (by rw [hmax]; exact hd) hf hrs

open Family in
/-- **A block is accepted before the next slot's freeze.** Let an honest `x` accept, or propose,
after the GST `g` and before `ts(s) + 2Δ`, a block `B` above `y`'s finalized tip in the honest
blocks. At an honest call of `y` whose relay deadline for it, and the freeze `ts(s) + 3Δ` of slot
`s + 1`, are not after the call, and with `y` not restarted after `ts(s)`, `y` accepted `B` at an
earlier event before the freeze. -/
theorem block_accepted_before_freeze {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
    {r : (epbsSystem ep V).Run} {g z : Time} (hnet : NetService r g z) {s : Nat} {x : V}
    {i : Nat} {B : Beacon (Fintype.card V)} (hx : r.2.point.HonestAt x (evtTime r i))
    (hb : AcceptAt r x i B ∨ OwnBlockAt r x i B) (hg : g ≤ evtTime r i)
    (hτ : evtTime r i < 4 * r.1.ΔAC * s + 2 * r.1.ΔAC)
    {y : V} {k : Nat} (hy : r.2.point.HonestAt y (evtTime r k)) (hc : IsCall r y k)
    (hz : evtTime r k ≤ z)
    (hd : deadline r y k (evtTime r i) r.1.ΔAC ≤ 4 * r.1.ΔAC * s + 3 * r.1.ΔAC)
    (hf : 4 * r.1.ΔAC * s + 3 * r.1.ΔAC ≤ evtTime r k)
    (hrs : ∀ j ≤ k, RestartAt r y j → evtTime r j ≤ 4 * r.1.ΔAC * s)
    (ha : Goldilocks.Anc (HonestBlocks r) (Reads.atCut r y k).node.fg.F B) :
    ∃ k' < k, AcceptAt r y k' B ∧ evtTime r k' < 4 * r.1.ΔAC * s + 3 * r.1.ΔAC := by
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hmax : max (evtTime r i) g = evtTime r i := max_eq_left hg
  obtain ⟨k', hk'k, hacc, hlt⟩ := hnet.block x i B hx hb y k hy hc hz
    (by rw [hmax]; exact hd.trans hf) ha
  rw [hmax] at hlt
  have hdl := deadline_le (r := r) (y := y) (k := k') (τ := evtTime r i) (δ := r.1.ΔAC)
    (fun j hj hR => hrs j (hj.trans hk'k) hR)
  have hk'S : evtTime r k' < 4 * r.1.ΔAC * s + 3 * r.1.ΔAC := by
    have h1 : max (evtTime r i) (4 * r.1.ΔAC * s) < 4 * r.1.ΔAC * s + 2 * r.1.ΔAC :=
      max_lt hτ (by linarith)
    linarith
  refine ⟨k', ?_, hacc, hk'S⟩
  rcases Nat.lt_or_eq_of_le hk'k with h | rfl
  · exact h
  · exact absurd (lt_of_lt_of_le hk'S hf) (lt_irrefl _)

open Family in
/-- **A sent or admitted envelope is not rooted at genesis.** No AC call emits an envelope, and
a call adds only envelopes rooted away from genesis (`AC.envelopes_step_new`). -/
theorem envelope_root_ne_of_sendOrAdmit {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
    {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r) {x : V} {i : Nat}
    {P : Envelope (Fintype.card V)} (hs : SendOrAdmitAt r x i (.envelope P)) :
    P.root ≠ ep.genesisRoot := by
  obtain ⟨-, -, e, he, ℓ, hℓ, hcase⟩ := hs
  obtain ⟨self, hst⟩ := eventLog_ac_step r hv he hℓ
  rcases hcase with ⟨em, hem, hm⟩ | ⟨-, hpre, u, hu⟩
  · by_cases hc : ℓ.call = .restart
    · rw [hc] at hst
      have h2 := congrArg Prod.snd hst
      change [] = ℓ.emits at h2
      rw [← h2] at hem; cases hem
    · exact absurd hm ((AC.envelopes_step e.acPre ℓ.frame (evtTime r i) self ℓ.call hc).2.2 em
      (by rw [hst]; exact hem) P)
  · have hu' : (P, u) ∈
        ((epbsAC _).step self e.acPre ℓ.frame (evtTime r i) ℓ.call).1.envelopes := by
      rw [hst]; exact hu
    rcases AC.envelopes_step_new e.acPre ℓ.frame (evtTime r i) self ℓ.call _ hu' with h | h
    · exact absurd ⟨u, h⟩ hpre
    · exact h

open Family in
/-- **An envelope is held by a time `T`.** Let an honest `x` send or admit the envelope `P` after
the GST `g`. At an honest call of `y` whose relay deadline for it is at most `T`, itself not after
the call, `y` holds `P` before the call, stamped before `T`. Envelopes survive restarts, so unlike
`head_held_before_freeze` no restart premise is needed; `T = ts(s) + 3Δ` is the freeze of slot
`s + 1`. -/
theorem envelope_held_before_of_max {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
    {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r) {g z : Time}
    (hnet : NetService r g z) {x : V} {i : Nat} {P : Envelope (Fintype.card V)}
    (hx : r.2.point.HonestAt x (evtTime r i)) (hs : SendOrAdmitAt r x i (.envelope P))
    {y : V} {k : Nat} (hy : r.2.point.HonestAt y (evtTime r k))
    (hc : IsCall r y k) (hz : evtTime r k ≤ z) {T : Time}
    (hd : deadline r y k (max (evtTime r i) g) r.1.ΔAC ≤ T) (hf : T ≤ evtTime r k) :
    ∃ u < T, (P, u) ∈ (Reads.atCut r y k).node.ac.envelopes := by
  have hkl : k < r.2.events.length := hc.1
  obtain ⟨k', hk'k, hcase, hlt⟩ := hnet.message x i (.envelope P) hx hs y k hy hc hz
    (hd.trans hf)
  have hk'T : evtTime r k' < T :=
    lt_of_lt_of_le hlt ((deadline_mono hv hk'k _ _).trans hd)
  have hk'lt : k' < k := by
    rcases Nat.lt_or_eq_of_le hk'k with h | rfl
    · exact h
    · exact absurd (lt_of_lt_of_le hk'T hf) (lt_irrefl _)
  have hk'l : k' < r.2.events.length := by omega
  -- `P` is held at a cut `j₀ ≤ k' + 1`
  obtain ⟨j₀, hj₀, u, hu⟩ : ∃ j₀ ≤ k' + 1, ∃ u,
      (P, u) ∈ (Reads.atCut r y j₀).node.ac.envelopes := by
    rcases hcase with ⟨ℓ, ⟨-, e, he, hecut⟩, hℓ⟩ | hhold
    · have hE : EnvEntry P e := envEntry_iff.mpr ⟨ℓ, hecut, hℓ⟩
      obtain ⟨t, hev⟩ := sends_iff.mp (sends_of_entry he (fun h => h.env P hE))
      have ht0 : 0 ≤ t := by
        rcases hev with hev | ⟨o, hev⟩ <;>
          exact (hv.in_horizon _ (List.mem_of_getElem? hev)).1
      exact ⟨k' + 1, le_rfl, ((HeadFrame.event y ht0 hev).ehit P e he hE).resolve_right
        (envelope_root_ne_of_sendOrAdmit hv hs)⟩
    · obtain ⟨u, hu⟩ : ∃ u, (P, u) ∈ (Reads.atCut r y k').node.ac.envelopes := hhold
      exact ⟨k', Nat.le_succ k', u, hu⟩
  have hm := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  obtain ⟨i₀, hi₀, hcut, -⟩ := envelope_receipt_cut r.2 hv y (by omega) hu
  have hu' : u ≤ evtTime r k' := by
    have hcut' : r.2.cutTime i₀ = u := hcut
    rw [← hcut']
    have hk1 : k' + 1 ≤ r.2.events.length := by omega
    exact hm.cutTime_mono i₀ (k' + 1) (hi₀.trans hj₀) hk1
  exact ⟨u, lt_of_le_of_lt hu' hk'T,
    envelope_mono r.2 hv y (hj₀.trans (by omega)) hkl.le hu⟩

/-- `envelope_held_before_of_max` for a send or admission after the GST. -/
theorem envelope_held_before {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
    {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r) {g z : Time}
    (hnet : NetService r g z) {x : V} {i : Nat} {P : Envelope (Fintype.card V)}
    (hx : r.2.point.HonestAt x (evtTime r i)) (hs : SendOrAdmitAt r x i (.envelope P))
    (hg : g ≤ evtTime r i) {y : V} {k : Nat} (hy : r.2.point.HonestAt y (evtTime r k))
    (hc : IsCall r y k) (hz : evtTime r k ≤ z) {T : Time}
    (hd : deadline r y k (evtTime r i) r.1.ΔAC ≤ T) (hf : T ≤ evtTime r k) :
    ∃ u < T, (P, u) ∈ (Reads.atCut r y k).node.ac.envelopes :=
  envelope_held_before_of_max hv hnet hx hs hy hc hz (by rw [max_eq_left hg]; exact hd) hf

open Family in
/-- **An envelope and its payload's sample are held before the freeze.** Under
`envelope_held_before`'s premises with relay bound `D`, let the envelope bind `B`, whose payload
is available at `t`, and let `y` be honest and awake on `[w, ts(s) + 3Δ]` with
`max (max t w) D + Δ ≤ ts(s) + 3Δ ≤ horizon`. Then at a cut of `y` before `ts(s) + 3Δ`, `y`
holds `P`, first received at `e₀ < D`, and a sample of `B`'s payload. This combines the relay
with `sample_before_max` (ServiceR's third clause); stock Goldilocks has no payload, so no
analogue. -/
theorem envelope_sampled_before_freeze {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
    {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r) {g z : Time}
    (hnet : NetService r g z) {avail : PayloadId → Time → Prop} (hS : SampleService r avail)
    {x : V} {i : Nat} {P : Envelope (Fintype.card V)} {B : Beacon (Fintype.card V)}
    (hP : P.Binds B id) (hx : r.2.point.HonestAt x (evtTime r i))
    (hs : SendOrAdmitAt r x i (.envelope P)) (hg : g ≤ evtTime r i) {y : V} {k : Nat}
    (hy : r.2.point.HonestAt y (evtTime r k)) (hc : IsCall r y k) (hz : evtTime r k ≤ z)
    {D : Time} (hd : deadline r y k (evtTime r i) r.1.ΔAC ≤ D) (hf : D ≤ evtTime r k)
    {t w : Time} (ht : avail (payloadId B) t) (hw : 0 ≤ w)
    (hD : max (max t w) D + r.1.ΔAC ≤ 4 * r.1.ΔAC * P.slot + 3 * r.1.ΔAC)
    (hH : 4 * r.1.ΔAC * P.slot + 3 * r.1.ΔAC ≤ r.2.horizon)
    (hHon : r.2.point.HonestAt y (4 * r.1.ΔAC * P.slot + 3 * r.1.ΔAC))
    (hAwake : r.2.point.AwakeOnClosed y w (4 * r.1.ΔAC * P.slot + 3 * r.1.ΔAC)) :
    ∃ j ≤ r.2.events.length, r.2.cutTime j < 4 * r.1.ΔAC * P.slot + 3 * r.1.ΔAC ∧
      (∃ e₀ < D, (P, e₀) ∈ (Reads.atCut r y j).node.ac.envelopes) ∧
      ∃ receipt ≤ r.2.cutTime j,
        (payloadId B, receipt) ∈ Reads.samples (Reads.atCut r y j).node.ac := by
  obtain ⟨u, huD, hu⟩ := envelope_held_before hv hnet hx hs hg hy hc hz hd hf
  -- the first stamp `e₀` of `P` at `y`'s final cut
  have hkl : k < r.2.events.length := hc.1
  let Lf := (Reads.atCut r y r.2.events.length).node.ac.envelopes
  have huf : (P, u) ∈ Lf := envelope_mono r.2 hv y hkl.le le_rfl hu
  let Fs := Lf.toFinset.filter (fun q : Envelope (Fintype.card V) × Time => q.1 = P)
  obtain ⟨q, hq, hmin⟩ := Fs.exists_min_image Prod.snd
    ⟨(P, u), Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr huf, rfl⟩⟩
  obtain ⟨hqL, hqP⟩ := Finset.mem_filter.mp hq
  obtain ⟨P', e₀⟩ := q
  simp only at hqP
  subst hqP
  have hheld : (P', e₀) ∈ Lf := List.mem_toFinset.mp hqL
  have hfirst : ∀ τ, (P', τ) ∈ Lf → e₀ ≤ τ := fun τ hτ =>
    hmin (P', τ) (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hτ, rfl⟩)
  have he₀ : e₀ < D := lt_of_le_of_lt (hfirst u huf) huD
  have hle : max (max t w) e₀ + r.1.ΔAC ≤ 4 * r.1.ΔAC * P'.slot + 3 * r.1.ΔAC := by
    have := max_le_max (le_refl (max t w)) he₀.le
    linarith
  obtain ⟨j, hj, -, hjlt, hjP, hsam⟩ := sample_before_max hS hP ht hw hheld hfirst
    (hle.trans hH) (fun hf' => hHon (r.2.point.faultyAt_mono hle hf'))
    (fun τ h₁ h₂ => hAwake τ h₁ (h₂.trans hle))
  exact ⟨j, hj, lt_of_lt_of_le hjlt hle, ⟨e₀, he₀, hjP⟩, hsam⟩
open Family in
/-- **A cast is a send at a time in its slot's voting window.** An emitted HEAD `a` in a tally
of `v` at event `j` is sent by `v` at `j`, at the tally's time, which lies in
`[ts(a.slot), ts(a.slot) + Δ]`. -/
theorem head_cast_sends {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
    {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r) {v : V} {j : Nat}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {a : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a) :
    SendOrAdmitAt r v j (.head a) ∧ evtTime r j = q.time ∧
      4 * r.1.ΔAC * a.slot ≤ evtTime r j ∧ evtTime r j ≤ 4 * r.1.ΔAC * a.slot + r.1.ΔAC := by
  obtain ⟨e, he, het⟩ := cast_event r hv hq ha
  have hjl : j < r.2.events.length := (List.getElem?_eq_some_iff.mp he).1
  have ht : evtTime r j = q.time := (evtTime_of he).trans het
  obtain ⟨⟨c, hc, ℓ, hℓ, em, hem, hm⟩, -⟩ := mem_talliesAt hv hq ha
  obtain ⟨A, -, hs, hd, -⟩ := walkInput_of_head_cast r hv hq ha
  have h0 : 0 ≤ q.time := het ▸ (hv.in_horizon e (List.mem_of_getElem? he)).1
  have hts := (ProtocolBlocks.ts_le_iff_le_slot (params (Reads.atCut r v j)) h0
    ((params (Reads.atCut r v j)).slot q.time)).2 le_rfl
  rw [← hs] at hts hd
  refine ⟨⟨trivial, hjl, c, hc, ℓ, hℓ, Or.inl ⟨em, hem, hm⟩⟩, ht, ?_, ?_⟩
  · rw [ht]; exact hts
  · rw [ht]; exact hd

open Family in
/-- **A caster did not restart after the previous slot started.** With an emitted HEAD `a` in
a tally of `v` at event `j`, every restart of `v` up to `j` is at or before `ts(a.slot − 1)`
(the cast's `joined`). -/
theorem head_cast_restarts {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
    {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r) {v : V} {j : Nat}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {a : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a) :
    ∀ j' ≤ j, RestartAt r v j' → evtTime r j' ≤ 4 * r.1.ΔAC * (a.slot - 1 : Nat) := by
  intro j' hj' hR
  obtain ⟨w, hw⟩ := restart_event hv hR
  have hne : j' ≠ j := by
    rintro rfl
    obtain ⟨qs, hqs, -⟩ := tallies_event hv v j'
    have := atCut_succ_restart_tallies v hw
    have hqs' : qs = [] := by
      rw [this] at hqs
      have := congrArg List.length hqs
      simp only [List.length_append] at this
      exact List.eq_nil_of_length_eq_zero (by omega)
    simp only [Reads.talliesAt, hqs, hqs', List.nil_append, Nat.sub_self, List.take_zero,
      List.reverse_nil] at hq
    cases hq
  have hle := restart_le_atCut r hv v (lt_of_le_of_ne hj' hne) hw
  have hj := (mem_talliesAt hv hq ha).2.1
  obtain ⟨A, -, hs, -⟩ := walkInput_of_head_cast r hv hq ha
  unfold AC.joined at hj
  rw [← hs] at hj
  have hw' := WithBot.coe_le_coe.mp (hle.trans hj)
  rw [evtTime_of hw]
  refine hw'.trans ?_
  change 4 * r.1.ΔAC * ((a.slot : Int) - 1) ≤ 4 * r.1.ΔAC * ((a.slot - 1 : Nat) : Int)
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have : ((a.slot : Int) - 1) ≤ ((a.slot - 1 : Nat) : Int) := by omega
  nlinarith

open Family in
/-- **The previous slot's honest ballots are held at a cast.** Let `v` cast a HEAD `a` of slot
`s + 1 ≥ 1` at event `j`, honestly, with the GST `g` at or before `ts(s)` and `j` before `z`.
Then at the cut before `j`, `v` holds every honest slot-`s` cast, stamped before the freeze
`ts(s) + 3Δ`, or two other slot-`s` ballots of its signer so stamped. This discharges the head
relay from `NetService` (`head_held_before_freeze` with `head_cast_sends` and
`head_cast_restarts`). -/
theorem heads_relayed_at_cast {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
    {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r) {g z : Time}
    (hnet : NetService r g z) {v : V} {j : Nat} {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r v j) {a : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a)
    (hav : r.2.point.HonestAt v q.time) (h1 : 1 ≤ a.slot)
    (hg : g ≤ 4 * r.1.ΔAC * (a.slot - 1 : Nat)) (hz : evtTime r j ≤ z) :
    ∀ (x : V) (c : HeadVote (Fintype.card V)) (jc : Nat) (qc : Tally (Fintype.card V)),
      qc ∈ Reads.talliesAt r x jc → qc.emittedHead = some c → r.2.point.HonestAt x qc.time →
      c.slot = a.slot - 1 →
      let H := (Reads.atCut r v j).node.ac.heads
      let F := 4 * r.1.ΔAC * (a.slot - 1 : Nat) + 3 * r.1.ΔAC
      (∃ u, u < F ∧ (c, u) ∈ H) ∨
      ∃ c₁ c₂ : HeadVote (Fintype.card V), c₁ ≠ c₂ ∧ c₁ ≠ c ∧ c₂ ≠ c ∧
        c₁.signer = c.signer ∧ c₂.signer = c.signer ∧ c₁.slot = a.slot - 1 ∧
        c₂.slot = a.slot - 1 ∧ (∃ u, u < F ∧ (c₁, u) ∈ H) ∧ ∃ u, u < F ∧ (c₂, u) ∈ H := by
  intro x c jc qc hqc hc hxc hcs
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  obtain ⟨hsa, hta, hla, -⟩ := head_cast_sends hv hq ha
  obtain ⟨hsc, htc, hlc, hrc⟩ := head_cast_sends hv hqc hc
  have hrs := head_cast_restarts hv hq ha
  rw [hcs] at hlc hrc
  have hS : (4 * r.1.ΔAC * a.slot : Time) = 4 * r.1.ΔAC * (a.slot - 1 : Nat) + 4 * r.1.ΔAC := by
    have : (a.slot : Time) = ((a.slot - 1 : Nat) : Time) + 1 := by
      have : a.slot = (a.slot - 1) + 1 := by omega
      conv_lhs => rw [this]
      push_cast; ring
    rw [this]; ring
  have hcall : IsCall r v j := by
    obtain ⟨-, hjl, e, he, -⟩ := hsa
    exact ⟨hjl, List.ne_nil_of_mem he⟩
  have hd := deadline_le (r := r) (y := v) (k := j) (τ := evtTime r jc) (δ := r.1.ΔAC) hrs
  have hm : max (evtTime r jc) (4 * r.1.ΔAC * (a.slot - 1 : Nat)) ≤
      4 * r.1.ΔAC * (a.slot - 1 : Nat) + r.1.ΔAC := max_le hrc (by linarith)
  have key := head_held_before_freeze (a := c) hv hnet (htc ▸ hxc) hsc (hg.trans (hcs ▸ hlc))
    (by rw [hcs]; linarith) (hta ▸ hav) hcall hz
    (by rw [hcs]; linarith) (by rw [hcs]; linarith)
    (fun j' hj' hR => hcs ▸ hrs j' hj' hR)
  simp only [hcs] at key
  exact key
open Family in
/-- The reader half of the regular-read relay: a slot-`s` HEAD `a` sent or admitted by an honest
`x` at an event before `ts(s) + 2Δ` is held, or equivocated, by an honest regular read of slot
`s` within the service horizon. -/
private theorem regular_read_holds {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
    {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r) {g z : Time}
    (hnet : NetService r g z) {x : V} {j : Nat} {a : HeadVote (Fintype.card V)} {s : Nat}
    (hx : r.2.point.HonestAt x (evtTime r j)) (hsj : SendOrAdmitAt r x j (.head a))
    (hu : evtTime r j < 4 * r.1.ΔAC * s + 2 * r.1.ΔAC) (has : a.slot = s) {v₂ : V} {i₂ : Nat}
    {q₂ : Tally (Fintype.card V)} (hq₂ : q₂ ∈ Reads.talliesAt r v₂ i₂) (hk₂ : q₂.kind = .regular)
    (hs₂ : q₂.slot = s) (hh₂ : r.2.point.HonestAt v₂ (r.2.cutTime (i₂ + 1)))
    (hg : g ≤ 4 * r.1.ΔAC * s)
    (hz : r.2.cutTime (i₂ + 1) ≤ z ∨ 4 * r.1.ΔAC * s + 3 * r.1.ΔAC ≤ z) :
    a ∈ q₂.heads.held ∨ ∃ a₁ ∈ q₂.heads.held, ∃ a₂ ∈ q₂.heads.held,
      a₁ ≠ a₂ ∧ a₁ ≠ a ∧ a₂ ≠ a ∧ a₁.signer = a.signer ∧ a₂.signer = a.signer ∧
      a₁.slot = a.slot ∧ a₂.slot = a.slot := by
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  -- the reader: its tick at `ts(s) + 6Δ`, joined
  obtain ⟨hl₂, hne₂, hnr₂, hqt₂, A₂, hR₂, hA₂L, -, hA₂r, -⟩ := regular_event hv v₂ hq₂ hk₂
  obtain ⟨htime, hjoin, hheld, -⟩ := AC.regTally_iff.mp hR₂
  rw [hs₂] at htime
  have hc : IsCall r v₂ i₂ := ⟨hl₂, hne₂⟩
  have hS6 : (4 * r.1.ΔAC * (s + 1 : Nat) + 2 * r.1.ΔAC : Time) =
      4 * r.1.ΔAC * s + 6 * r.1.ΔAC := by push_cast; ring
  have hf : 4 * r.1.ΔAC * a.slot + 3 * r.1.ΔAC ≤ evtTime r i₂ := by
    rw [has]
    have : q₂.time ≤ evtTime r i₂ := hqt₂
    have h' : q₂.time = 4 * r.1.ΔAC * s + 6 * r.1.ΔAC := htime.trans hS6
    linarith
  -- no restart of `v₂` after `ts(s)`
  have hrs : ∀ j' ≤ i₂, RestartAt r v₂ j' → evtTime r j' ≤ 4 * r.1.ΔAC * a.slot := by
    intro j' hj' hR
    obtain ⟨w, hw⟩ := restart_event hv hR
    have hne : j' ≠ i₂ := by rintro rfl; exact hnr₂ w hw
    have hle := restart_le_atCut r hv v₂ (lt_of_le_of_ne hj' hne) hw
    rw [← hA₂r] at hle
    unfold AC.joined at hjoin
    have hsl : (params (Reads.atCut r v₂ i₂)).slot q₂.time = s + 1 := by
      refine ProtocolBlocks.slot_of_mem _ (s + 1) ?_ ?_
      · change 4 * r.1.ΔAC * ((s + 1 : Nat) : Int) ≤ q₂.time
        rw [htime]; change _ ≤ 4 * r.1.ΔAC * ((s + 1 : Nat) : Int) + 2 * r.1.ΔAC; linarith
      · change q₂.time < 4 * r.1.ΔAC * ((s + 1 + 1 : Nat) : Int)
        rw [htime]; change 4 * r.1.ΔAC * ((s + 1 : Nat) : Int) + 2 * r.1.ΔAC < _
        push_cast; linarith
    rw [hsl] at hjoin
    have hw' := WithBot.coe_le_coe.mp (hle.trans hjoin)
    rw [evtTime_of hw, has]
    refine hw'.trans (le_of_eq ?_)
    change 4 * r.1.ΔAC * (((s + 1 : Nat) : Int) - 1) = 4 * r.1.ΔAC * (s : Int)
    push_cast; ring
  have hτ : max (evtTime r j) g < 4 * r.1.ΔAC * a.slot + 2 * r.1.ΔAC := by
    rw [has]; exact max_lt hu (by linarith)
  have hd : deadline r v₂ i₂ (max (evtTime r j) g) r.1.ΔAC ≤
      4 * r.1.ΔAC * a.slot + 3 * r.1.ΔAC := by
    have h1 := deadline_le (r := r) (y := v₂) (k := i₂) (τ := max (evtTime r j) g)
      (δ := r.1.ΔAC) hrs
    have h2 : max (max (evtTime r j) g) (4 * r.1.ΔAC * a.slot) <
        4 * r.1.ΔAC * a.slot + 2 * r.1.ΔAC := max_lt hτ (by linarith)
    linarith
  have hy : r.2.point.HonestAt v₂ (evtTime r i₂) := hh₂
  have key : (∃ u < 4 * r.1.ΔAC * a.slot + 3 * r.1.ΔAC,
        (a, u) ∈ (Reads.atCut r v₂ i₂).node.ac.heads) ∨
      ∃ a₁ a₂ : HeadVote (Fintype.card V), a₁ ≠ a₂ ∧ a₁ ≠ a ∧ a₂ ≠ a ∧
        a₁.signer = a.signer ∧ a₂.signer = a.signer ∧ a₁.slot = a.slot ∧ a₂.slot = a.slot ∧
        (∃ u < 4 * r.1.ΔAC * a.slot + 3 * r.1.ΔAC,
          (a₁, u) ∈ (Reads.atCut r v₂ i₂).node.ac.heads) ∧
        ∃ u < 4 * r.1.ΔAC * a.slot + 3 * r.1.ΔAC,
          (a₂, u) ∈ (Reads.atCut r v₂ i₂).node.ac.heads := by
    rcases hz with hz | hdz
    · exact head_held_before_freeze_of_max hv hnet hx hsj hτ hy hc hz hd hf hrs
    -- the reader's tick at the freeze, within the service horizon; its pool persists to the read
    have hT0 : 0 ≤ 4 * r.1.ΔAC * a.slot + 3 * r.1.ΔAC := by positivity
    obtain ⟨k, hk⟩ := tick_before hv hc (fun w => hnr₂ w) hT0 hf hy
      (fun j' hj' hR => lt_of_le_of_lt (hrs j' hj' hR) (by linarith))
    have hkt : evtTime r k = 4 * r.1.ΔAC * a.slot + 3 * r.1.ΔAC := evtTime_of hk
    have hkl : k < r.2.events.length := (List.getElem?_eq_some_iff.mp hk).1
    have hki : k < i₂ := by
      by_contra hn
      have h1 := evtTime_le_evtTime hv (not_lt.mp hn) hkl
      have h2 : q₂.time ≤ evtTime r i₂ := hqt₂
      have h3 : q₂.time = 4 * r.1.ΔAC * s + 6 * r.1.ΔAC := htime.trans hS6
      rw [hkt, has] at h1
      linarith
    have hyk : r.2.point.HonestAt v₂ (evtTime r k) :=
      fun hf' => hy (r.2.point.faultyAt_mono (evtTime_le_evtTime hv hki.le hl₂) hf')
    have hdk : deadline r v₂ k (max (evtTime r j) g) r.1.ΔAC ≤
        4 * r.1.ΔAC * a.slot + 3 * r.1.ΔAC := by
      have h1 := deadline_le (r := r) (y := v₂) (k := k) (τ := max (evtTime r j) g)
        (δ := r.1.ΔAC) (fun j' hj' hR => hrs j' (hj'.trans hki.le) hR)
      have h2 : max (max (evtTime r j) g) (4 * r.1.ΔAC * a.slot) <
          4 * r.1.ΔAC * a.slot + 2 * r.1.ΔAC := max_lt hτ (by linarith)
      linarith
    have hpers := heads_persist hv v₂ hki.le fun j' h1 h2 w hw => by
      have hR := hrs j' (by omega) (atCut_succ_restart (r := r) v₂ hw).2.1
      have hm := evtTime_le_evtTime hv h1 (by omega : j' < r.2.events.length)
      linarith
    rcases head_held_before_freeze_of_max hv hnet hx hsj hτ hyk (tick_isCall hv hk)
        (by rw [hkt, has]; exact hdz) hdk hkt.ge
        (fun j' hj' hR => hrs j' (hj'.trans hki.le) hR) with
      ⟨u, hu, hm⟩ | ⟨a₁, a₂, h12, h1, h2, hs1, hs2, hl1, hl2, ⟨u₁, hu₁, hm₁⟩, u₂, hu₂, hm₂⟩
    · exact Or.inl ⟨u, hu, hpers _ hm⟩
    · exact Or.inr ⟨a₁, a₂, h12, h1, h2, hs1, hs2, hl1, hl2, ⟨u₁, hu₁, hpers _ hm₁⟩, u₂, hu₂,
        hpers _ hm₂⟩
  have inHeld : ∀ c : HeadVote (Fintype.card V), c.slot = a.slot →
      (∃ u, u < 4 * r.1.ΔAC * a.slot + 3 * r.1.ΔAC ∧
        (c, u) ∈ (Reads.atCut r v₂ i₂).node.ac.heads) → c ∈ q₂.heads.held := by
    rintro c hcs ⟨u', -, hu'⟩
    exact hheld c u' (hA₂L _ hu') (hcs.trans (has.trans hs₂.symm))
  rcases key with ⟨u', hu', hm⟩ | ⟨a₁, a₂, h12, h1, h2, hs1, hs2, hl1, hl2, hm1, hm2⟩
  · exact Or.inl (inHeld a rfl ⟨u', hu', hm⟩)
  · exact Or.inr ⟨a₁, inHeld a₁ hl1 hm1, a₂, inHeld a₂ hl2 hm2, h12, h1, h2, hs1, hs2, hl1, hl2⟩

open Family in
/-- **Regular reads of one slot hold each other's resolved support** (the refined lane's
`RegularRelayed r g z`, unfolded). Let honest `v₁` and `v₂` record regular tallies `q₁` and `q₂`
of slot `s` at events `i₁` and `i₂`, with the GST `g` at or before `ts(s)` and `i₂` within the
service horizon `z`. Then `q₂` holds every resolved supporter of `q₁`, or two other ballots of its
signer and slot. The supporter is in `v₁`'s pool stamped before the early cut `ts(s) + 2Δ`, so
`v₁` admitted or sent it then (`pool_head_admitted`); `v₂` reads at its tick at
`ts(s+1) + 2Δ = ts(s) + 6Δ`, joined, so not restarted after `ts(s)`; the relay is
`head_held_before_freeze_of_max`, into `v₂`'s pool before the read, which the read holds. -/
theorem regular_supporters_relayed {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
    {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r) {g z : Time}
    (hnet : NetService r g z) {v₁ v₂ : V} {i₁ i₂ : Nat} {q₁ q₂ : Tally (Fintype.card V)}
    {s : Nat} (hq₁ : q₁ ∈ Reads.talliesAt r v₁ i₁) (hk₁ : q₁.kind = .regular)
    (hs₁ : q₁.slot = s) (hh₁ : r.2.point.HonestAt v₁ (r.2.cutTime (i₁ + 1)))
    (hq₂ : q₂ ∈ Reads.talliesAt r v₂ i₂) (hk₂ : q₂.kind = .regular) (hs₂ : q₂.slot = s)
    (hh₂ : r.2.point.HonestAt v₂ (r.2.cutTime (i₂ + 1))) (hg : g ≤ 4 * r.1.ΔAC * s)
    (hz : r.2.cutTime (i₂ + 1) ≤ z) :
    ∀ a ∈ q₁.heads.support, a ∈ q₂.heads.held ∨ ∃ a₁ ∈ q₂.heads.held, ∃ a₂ ∈ q₂.heads.held,
      a₁ ≠ a₂ ∧ a₁ ≠ a ∧ a₂ ≠ a ∧ a₁.signer = a.signer ∧ a₂.signer = a.signer ∧
      a₁.slot = a.slot ∧ a₂.slot = a.slot := by
  intro a ha
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  -- the supporter: admitted by `v₁` before `ts(s) + 2Δ`
  obtain ⟨hl₁, -, -, -, A₁, hR₁, -, hA₁, -⟩ := regular_event hv v₁ hq₁ hk₁
  obtain ⟨u, hu, hau, has⟩ := (AC.regTally_iff.mp hR₁).2.2.2.1 a ha
  rw [hs₁] at hu has
  obtain ⟨j, hj, hsj, hju⟩ := pool_head_admitted hv (hA₁ _ hau)
  have hjt : evtTime r j ≤ evtTime r i₁ := evtTime_le_evtTime hv (by omega) hl₁
  have hx : r.2.point.HonestAt v₁ (evtTime r j) :=
    fun hf => hh₁ (r.2.point.faultyAt_mono hjt hf)
  exact regular_read_holds hv hnet hx hsj (by rw [hju]; exact hu) has hq₂ hk₂ hs₂ hh₂ hg
    (Or.inl hz)


open Family in
/-- `regular_supporters_relayed` with the reader's event unbounded: the service horizon `z`
need only cover the freeze `ts(s) + 3Δ`, at which the reader ticks before its read (it did not
restart after `ts(s)`, so it was awake, `tick_before`). -/
theorem regular_supporters_relayed' {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
    {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r) {g z : Time}
    (hnet : NetService r g z) {v₁ v₂ : V} {i₁ i₂ : Nat} {q₁ q₂ : Tally (Fintype.card V)}
    {s : Nat} (hq₁ : q₁ ∈ Reads.talliesAt r v₁ i₁) (hk₁ : q₁.kind = .regular)
    (hs₁ : q₁.slot = s) (hh₁ : r.2.point.HonestAt v₁ (r.2.cutTime (i₁ + 1)))
    (hq₂ : q₂ ∈ Reads.talliesAt r v₂ i₂) (hk₂ : q₂.kind = .regular) (hs₂ : q₂.slot = s)
    (hh₂ : r.2.point.HonestAt v₂ (r.2.cutTime (i₂ + 1))) (hg : g ≤ 4 * r.1.ΔAC * s)
    (hdz : 4 * r.1.ΔAC * s + 3 * r.1.ΔAC ≤ z) :
    ∀ a ∈ q₁.heads.support, a ∈ q₂.heads.held ∨ ∃ a₁ ∈ q₂.heads.held, ∃ a₂ ∈ q₂.heads.held,
      a₁ ≠ a₂ ∧ a₁ ≠ a ∧ a₂ ≠ a ∧ a₁.signer = a.signer ∧ a₂.signer = a.signer ∧
      a₁.slot = a.slot ∧ a₂.slot = a.slot := by
  intro a ha
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  -- the supporter: admitted by `v₁` before `ts(s) + 2Δ`
  obtain ⟨hl₁, -, -, -, A₁, hR₁, -, hA₁, -⟩ := regular_event hv v₁ hq₁ hk₁
  obtain ⟨u, hu, hau, has⟩ := (AC.regTally_iff.mp hR₁).2.2.2.1 a ha
  rw [hs₁] at hu has
  obtain ⟨j, hj, hsj, hju⟩ := pool_head_admitted hv (hA₁ _ hau)
  have hjt : evtTime r j ≤ evtTime r i₁ := evtTime_le_evtTime hv (by omega) hl₁
  have hx : r.2.point.HonestAt v₁ (evtTime r j) :=
    fun hf => hh₁ (r.2.point.faultyAt_mono hjt hf)
  exact regular_read_holds hv hnet hx hsj (by rw [hju]; exact hu) has hq₂ hk₂ hs₂ hh₂ hg
    (Or.inr hdz)

open Family in
/-- **A regular read holds an optimistic read's resolved support** of its slot (the refined lane's
`OptimisticRelayed r g z`, unfolded). An optimistic tally of slot `s` is recorded at an event
before `ts(s) + 2Δ` (`AC.OptTally`, `tally_frame_retained`), so each supporter in the reader's pool
was admitted by then (`pool_head_admitted`); the regular reader holds it as in
`regular_supporters_relayed`. -/
theorem optimistic_supporters_relayed {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
    {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r) {g z : Time}
    (hnet : NetService r g z) {v₁ v₂ : V} {i₁ i₂ : Nat} {q₁ q₂ : Tally (Fintype.card V)}
    {s : Nat} (hl₁ : i₁ < r.2.events.length) (hh₁ : r.2.point.HonestAt v₁ (r.2.cutTime (i₁ + 1)))
    (hq₁ : q₁ ∈ Reads.talliesAt r v₁ i₁) (hk₁ : q₁.kind = .optimistic) (hs₁ : q₁.slot = s)
    (hq₂ : q₂ ∈ Reads.talliesAt r v₂ i₂) (hk₂ : q₂.kind = .regular) (hs₂ : q₂.slot = s)
    (hh₂ : r.2.point.HonestAt v₂ (r.2.cutTime (i₂ + 1))) (hg : g ≤ 4 * r.1.ΔAC * s)
    (hz : r.2.cutTime (i₂ + 1) ≤ z) :
    ∀ a ∈ q₁.heads.support, a ∈ q₂.heads.held ∨ ∃ a₁ ∈ q₂.heads.held, ∃ a₂ ∈ q₂.heads.held,
      a₁ ≠ a₂ ∧ a₁ ≠ a ∧ a₂ ≠ a ∧ a₁.signer = a.signer ∧ a₂.signer = a.signer ∧
      a₁.slot = a.slot ∧ a₂.slot = a.slot := by
  intro a ha
  obtain ⟨hsl, hlt, hsup⟩ := AC.optTally_iff.mp (optimistic_event hv v₁ hq₁ hk₁)
  obtain ⟨u, hau, has⟩ := hsup a ha
  rw [hs₁] at has hlt
  have hqt : q₁.time = evtTime r i₁ := (tally_frame_retained r.2 hv v₁ i₁ hl₁ q₁ hq₁).1
  -- the stamp is at most the read's event time
  obtain ⟨e, he, -, hue⟩ := (poolInv_iff.mp (poolInv hv v₁ (i₁ + 1))).2.2 _ hau
  have hue' : u ≤ evtTime r i₁ := hue.trans (evtTime_le_evtTime hv (by omega) hl₁)
  obtain ⟨j, hj, hsj, hju⟩ := pool_head_admitted hv hau
  have hjt : evtTime r j ≤ evtTime r i₁ := evtTime_le_evtTime hv (by omega) hl₁
  have hx : r.2.point.HonestAt v₁ (evtTime r j) :=
    fun hf => hh₁ (r.2.point.faultyAt_mono hjt hf)
  have hu : evtTime r j < 4 * r.1.ΔAC * s + 2 * r.1.ΔAC := by
    have h1 : q₁.time < 4 * r.1.ΔAC * s + 2 * r.1.ΔAC := hlt
    rw [hju]; linarith
  exact regular_read_holds hv hnet hx hsj hu has hq₂ hk₂ hs₂ hh₂ hg (Or.inl hz)


open Family in
/-- `optimistic_supporters_relayed` with the reader's event unbounded: the service horizon `z`
need only cover the freeze `ts(s) + 3Δ`, at which the reader ticks before its read (it did not
restart after `ts(s)`, so it was awake, `tick_before`). -/
theorem optimistic_supporters_relayed' {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
    {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r) {g z : Time}
    (hnet : NetService r g z) {v₁ v₂ : V} {i₁ i₂ : Nat} {q₁ q₂ : Tally (Fintype.card V)}
    {s : Nat} (hl₁ : i₁ < r.2.events.length) (hh₁ : r.2.point.HonestAt v₁ (r.2.cutTime (i₁ + 1)))
    (hq₁ : q₁ ∈ Reads.talliesAt r v₁ i₁) (hk₁ : q₁.kind = .optimistic) (hs₁ : q₁.slot = s)
    (hq₂ : q₂ ∈ Reads.talliesAt r v₂ i₂) (hk₂ : q₂.kind = .regular) (hs₂ : q₂.slot = s)
    (hh₂ : r.2.point.HonestAt v₂ (r.2.cutTime (i₂ + 1))) (hg : g ≤ 4 * r.1.ΔAC * s)
    (hdz : 4 * r.1.ΔAC * s + 3 * r.1.ΔAC ≤ z) :
    ∀ a ∈ q₁.heads.support, a ∈ q₂.heads.held ∨ ∃ a₁ ∈ q₂.heads.held, ∃ a₂ ∈ q₂.heads.held,
      a₁ ≠ a₂ ∧ a₁ ≠ a ∧ a₂ ≠ a ∧ a₁.signer = a.signer ∧ a₂.signer = a.signer ∧
      a₁.slot = a.slot ∧ a₂.slot = a.slot := by
  intro a ha
  obtain ⟨hsl, hlt, hsup⟩ := AC.optTally_iff.mp (optimistic_event hv v₁ hq₁ hk₁)
  obtain ⟨u, hau, has⟩ := hsup a ha
  rw [hs₁] at has hlt
  have hqt : q₁.time = evtTime r i₁ := (tally_frame_retained r.2 hv v₁ i₁ hl₁ q₁ hq₁).1
  -- the stamp is at most the read's event time
  obtain ⟨e, he, -, hue⟩ := (poolInv_iff.mp (poolInv hv v₁ (i₁ + 1))).2.2 _ hau
  have hue' : u ≤ evtTime r i₁ := hue.trans (evtTime_le_evtTime hv (by omega) hl₁)
  obtain ⟨j, hj, hsj, hju⟩ := pool_head_admitted hv hau
  have hjt : evtTime r j ≤ evtTime r i₁ := evtTime_le_evtTime hv (by omega) hl₁
  have hx : r.2.point.HonestAt v₁ (evtTime r j) :=
    fun hf => hh₁ (r.2.point.faultyAt_mono hjt hf)
  have hu : evtTime r j < 4 * r.1.ΔAC * s + 2 * r.1.ΔAC := by
    have h1 : q₁.time < 4 * r.1.ΔAC * s + 2 * r.1.ΔAC := hlt
    rw [hju]; linarith
  exact regular_read_holds hv hnet hx hsj hu has hq₂ hk₂ hs₂ hh₂ hg (Or.inr hdz)

open Family Model in
/-- **The FULL edges below a relayed block are sampled before the voter's deadline** (the joint
lane's `LineSampled r P a.slot y j`, unfolded, at an honest cast of `a` by `y` at event `j`). An
honest node holds `P` by `ts l + Δ` for a slot `l < a.slot`, and `P` lies above `y`'s finalized
block. `P`'s acceptance is relayed to `y` by `ts(a.slot) − 2Δ`; every block of `P`'s line that `y`
stores by then binding its parent FULL was admitted only with that parent's payload ready
(`missingDependency`), so `y` holds a binding envelope and a sample of it, stamped before the
voter's deadline `ts(a.slot) + Δ`. Stock Goldilocks has no payload and no analogue. -/
theorem line_sampled_of_relay {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
    {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r) {g z : Time}
    (hnet : NetService r g z) {P : Beacon (Fintype.card V)} {a : HeadVote (Fintype.card V)}
    {j : Nat} {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key a.signer) j)
    (ha : q.emittedHead = some a) (hav : r.2.point.HonestAt (r.2.key a.signer) q.time)
    (hg : g ≤ 4 * r.1.ΔAC * (a.slot - 1 : Nat)) (hz : r.2.cutTime (j + 1) ≤ z) {l : Nat}
    (hl : l < a.slot)
    (hx : ∃ x i, i ≤ r.2.events.length ∧ r.2.point.HonestAt x (r.2.cutTime i) ∧
      P ∈ (Reads.atCut r x i).node.fg.tree ∧ r.2.cutTime i ≤ 4 * r.1.ΔAC * l + r.1.ΔAC)
    (hanc : Goldilocks.Anc (HonestBlocks r) (Reads.atCut r (r.2.key a.signer) j).node.fg.F P) :
    let y := r.2.key a.signer
    let st := (Reads.atCut r y j).node.fg
    ∀ C ∈ st.tree, ∀ D ∈ st.tree, D.parent = some C.root →
      D.acPayload.parentPayload = some C.acPayload.bid.digest → st.Anc D P →
      ∃ e : Envelope (Fintype.card V), (∃ u, (e, u) ∈ (Reads.atCut r y j).node.ac.envelopes) ∧
        e.Binds C id ∧ ∃ u', u' < 4 * r.1.ΔAC * a.slot + r.1.ΔAC ∧
          (⟨e.slot, e.root, e.payload⟩, u') ∈ (Reads.atCut r y j).node.ac.observations := by
  intro y st C hC D hD hDC hf hDP
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hm := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  obtain ⟨hsa, hta, hla, -⟩ := head_cast_sends hv hq ha
  have hrs := head_cast_restarts hv hq ha
  have hc : IsCall r y j := by
    obtain ⟨-, hjl, e, he, -⟩ := hsa
    exact ⟨hjl, List.ne_nil_of_mem he⟩
  have hjl : j < r.2.events.length := hc.1
  have hy : r.2.point.HonestAt y (evtTime r j) := hta ▸ hav
  have ha1 : 1 ≤ a.slot := by omega
  have hS : (4 * r.1.ΔAC * a.slot : Time) =
      4 * r.1.ΔAC * (a.slot - 1 : Nat) + 4 * r.1.ΔAC := by
    have : (a.slot : Time) = ((a.slot - 1 : Nat) : Time) + 1 := by
      have : a.slot = (a.slot - 1) + 1 := by omega
      conv_lhs => rw [this]
      push_cast; ring
    rw [this]; ring
  have hlS : (4 * r.1.ΔAC * l : Time) ≤ 4 * r.1.ΔAC * (a.slot - 1 : Nat) := by
    have : (l : Time) ≤ ((a.slot - 1 : Nat) : Time) := by exact_mod_cast (by omega : l ≤ a.slot - 1)
    nlinarith
  -- `y` stores `P` at a cut `m₀ ≤ j` all of whose events are before the deadline
  obtain ⟨m₀, hm₀j, hPm, hm₀t⟩ : ∃ m₀ ≤ j, P ∈ (Reads.atCut r y m₀).node.fg.tree ∧
      ∀ i < m₀, evtTime r i < 4 * r.1.ΔAC * a.slot + r.1.ΔAC := by
    obtain ⟨x, i, hil, hxh, hPx, hit⟩ := hx
    rcases tree_first x hPx with h0 | ⟨i', hi', hn, hP1⟩
    · exact ⟨0, Nat.zero_le _, h0, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    obtain ⟨hacc, -⟩ := new_block hv x hn hP1
    have hi't : evtTime r i' ≤ r.2.cutTime i := hm.cutTime_mono (i' + 1) i (by omega) hil
    have hxi : r.2.point.HonestAt x (evtTime r i') :=
      fun hf' => hxh (r.2.point.faultyAt_mono hi't hf')
    have hτ : max (evtTime r i') g ≤ 4 * r.1.ΔAC * (a.slot - 1 : Nat) + r.1.ΔAC :=
      max_le (by linarith) (by linarith)
    have hdl : ∀ k ≤ j, deadline r y k (max (evtTime r i') g) r.1.ΔAC ≤
        4 * r.1.ΔAC * (a.slot - 1 : Nat) + 2 * r.1.ΔAC := by
      intro k hk
      have h1 := deadline_le (r := r) (y := y) (k := k) (τ := max (evtTime r i') g)
        (δ := r.1.ΔAC) (fun j' hj' hR => hrs j' (hj'.trans hk) hR)
      have h2 : max (max (evtTime r i') g) (4 * r.1.ΔAC * (a.slot - 1 : Nat)) ≤
          4 * r.1.ΔAC * (a.slot - 1 : Nat) + r.1.ΔAC := max_le hτ (by linarith)
      linarith
    obtain ⟨k', hk'j, hAy, hlt⟩ := hnet.block x i' P hxi (Or.inl hacc) y j hy hc hz
      (by have := hdl j le_rfl; linarith) hanc
    have hk't : evtTime r k' < 4 * r.1.ΔAC * (a.slot - 1 : Nat) + 2 * r.1.ΔAC :=
      lt_of_lt_of_le hlt (hdl k' hk'j)
    have hk'lt : k' < j := by
      rcases Nat.lt_or_eq_of_le hk'j with h | rfl
      · exact h
      · exfalso; linarith
    refine ⟨k' + 1, hk'lt, accept_tree hv hAy, fun i hi => ?_⟩
    have := evtTime_le_evtTime hv (Nat.lt_succ_iff.mp hi) hAy.1
    linarith
  -- `D` is stored by `m₀`, and was admitted with its parent's payload ready
  have hDm := anc_stored hv y hm₀j hPm hDP
  rcases tree_first y hDm with h0 | ⟨iD, hiD, hn, hD1⟩
  · rw [tree_zero_parent h0] at hDC; cases hDC
  obtain ⟨-, ρ, C', hp, hC', hr⟩ := new_block hv y hn hD1
  have hρ : ρ = C.root := Option.some.inj (hp.symm.trans hDC)
  subst hρ
  have hC'j := fg_blocks_mono hv y (show iD + 1 ≤ j by omega) hC'
  have hCj : (Reads.atCut r y j).node.fg.blocks C.root = some C := hC
  rw [hCj] at hC'j
  obtain rfl := Option.some.inj hC'j
  obtain ⟨e, ⟨u, hu⟩, hb, ⟨u', hu'⟩⟩ := hr hf
  have hle : iD + 1 ≤ j := by omega
  refine ⟨e, ⟨u, envelope_mono r.2 hv y hle hjl.le hu⟩, hb, u', ?_,
    samples_mono r.2 y hle hu'⟩
  have h1 := sample_time_le_cut r.2 hv y (by omega) hu'
  have h2 := hm₀t iD hiD
  change u' ≤ evtTime r iD at h1
  linarith

open Family in
/-- **The previous slot's honest targets are resolved at a cast.** Let `v` cast a HEAD `a` of
slot `s + 1 ≥ 1` at event `j`, honestly, with the GST `g` at or before `ts(s)` and `j` before
`z`, and let an honest `x` cast a slot-`s` HEAD `c` at event `jc`, holding a block `Bc` of
`c`'s target root at the next cut, with `Bc` above `v`'s finalized block. Then at the cut before
`j`, `v` holds an AC block entry of `c`'s target root stamped before the freeze `ts(s) + 3Δ`,
and for a FULL target an envelope binding it, also so stamped. As stock relays the target
(S5Carry.lean:41-52, `honest_head_accepted_after_at`), from `NetService`'s block row; the
envelope is the one `x`'s cast readiness held (`AC.FullReady`), relayed by the message row. -/
theorem resolved_relayed {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
    {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r) {g z : Time}
    (hnet : NetService r g z) {a : HeadVote (Fintype.card V)} {j : Nat}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key a.signer) j)
    (ha : q.emittedHead = some a) (hav : r.2.point.HonestAt (r.2.key a.signer) q.time)
    (h1 : 1 ≤ a.slot) (hg : g ≤ 4 * r.1.ΔAC * (a.slot - 1 : Nat)) (hz : r.2.cutTime (j + 1) ≤ z)
    {c : HeadVote (Fintype.card V)} {jc : Nat} {qc : Tally (Fintype.card V)}
    (hqc : qc ∈ Reads.talliesAt r (r.2.key c.signer) jc) (hc : qc.emittedHead = some c)
    (hcv : r.2.point.HonestAt (r.2.key c.signer) qc.time) (hcs : c.slot = a.slot - 1)
    {Bc : Beacon (Fintype.card V)}
    (hBc : Bc ∈ (Reads.atCut r (r.2.key c.signer) (jc + 1)).node.fg.tree)
    (hBr : Bc.root = c.target.root)
    (hanc : Goldilocks.Anc (HonestBlocks r) (Reads.atCut r (r.2.key a.signer) j).node.fg.F Bc) :
    let y := r.2.key a.signer
    let F := 4 * r.1.ΔAC * (a.slot - 1 : Nat) + 3 * r.1.ΔAC
    (∃ B u, (B, u) ∈ (Reads.atCut r y j).node.ac.blocks ∧ B.root = c.target.root ∧ u < F) ∧
    (c.target.status = .full → ∃ B e u, (B, u) ∈ (Reads.atCut r y j).node.ac.blocks ∧
      B.root = c.target.root ∧ e.Binds B id ∧
      ∃ u', u' < F ∧ (e, u') ∈ (Reads.atCut r y j).node.ac.envelopes) := by
  intro y F
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  obtain ⟨hsa, hta, hla, -⟩ := head_cast_sends hv hq ha
  obtain ⟨-, htc, -, hrc⟩ := head_cast_sends hv hqc hc
  have hrs := head_cast_restarts hv hq ha
  rw [hcs] at hrc
  have hcall : IsCall r y j := by
    obtain ⟨-, hjl, e, he, -⟩ := hsa
    exact ⟨hjl, List.ne_nil_of_mem he⟩
  have hy : r.2.point.HonestAt y (evtTime r j) := hta ▸ hav
  have hjcl : jc < r.2.events.length := by
    obtain ⟨e, he, -⟩ := cast_event r hv hqc hc
    exact (List.getElem?_eq_some_iff.mp he).1
  have hS : (4 * r.1.ΔAC * a.slot : Time) =
      4 * r.1.ΔAC * (a.slot - 1 : Nat) + 4 * r.1.ΔAC := by
    have : (a.slot : Time) = ((a.slot - 1 : Nat) : Time) + 1 := by
      have : a.slot = (a.slot - 1) + 1 := by omega
      conv_lhs => rw [this]
      push_cast; ring
    rw [this]; ring
  have hfj : F ≤ evtTime r j := by simp only [F]; linarith
  -- an event of `x` up to `jc` is honest and its relay deadline at `y` is before the freeze
  have hxi {i : Nat} (hi : i ≤ jc) : r.2.point.HonestAt (r.2.key c.signer) (evtTime r i) :=
    fun hf' => hcv (r.2.point.faultyAt_mono (htc ▸ evtTime_le_evtTime hv hi hjcl) hf')
  have hdl {i : Nat} (hi : i ≤ jc) : ∀ k ≤ j, deadline r y k (max (evtTime r i) g) r.1.ΔAC ≤
      4 * r.1.ΔAC * (a.slot - 1 : Nat) + 2 * r.1.ΔAC := by
    intro k hk
    have h1 := deadline_le (r := r) (y := y) (k := k) (τ := max (evtTime r i) g)
      (δ := r.1.ΔAC) (fun j' hj' hR => hrs j' (hj'.trans hk) hR)
    have hi' := evtTime_le_evtTime hv hi hjcl
    have h2 : max (max (evtTime r i) g) (4 * r.1.ΔAC * (a.slot - 1 : Nat)) ≤
        4 * r.1.ΔAC * (a.slot - 1 : Nat) + r.1.ΔAC :=
      max_le (max_le (by linarith) (by linarith)) (by linarith)
    linarith
  -- the block entry
  have hent : ∃ u, (eraseBlock Bc, u) ∈ (Reads.atCut r y j).node.ac.blocks ∧ u < F := by
    rcases tree_first (r.2.key c.signer) hBc with h0 | ⟨i, hi, hn, hP1⟩
    · have h0' : Bc ∈ (Reads.atCut r y 0).node.fg.tree := h0
      obtain ⟨u, hu⟩ := (blockCorrespondence_iff.mp (blockCorrespondence_atCut r y 0)).1 Bc h0'
      have hu0 : u = 0 := by
        change (eraseBlock Bc, u) ∈ [((params (Reads.atCut r y 0)).toParams.genesisBlock
          (epbsAC (params (Reads.atCut r y 0))).genesisPayload, (0 : Time))] at hu
        exact (Prod.mk.inj (List.mem_singleton.mp hu)).2
      subst hu0
      exact ⟨0, blocks_persist hv y (Nat.zero_le j) hu, by simp only [F]; positivity⟩
    obtain ⟨hacc, -⟩ := new_block hv (r.2.key c.signer) hn hP1
    have hij : i ≤ jc := by omega
    obtain ⟨k', hk'j, hAy, hlt⟩ := hnet.block _ i Bc (hxi hij) (Or.inl hacc) y j hy hcall hz
      (by have := hdl hij j le_rfl; linarith) hanc
    have hk't : evtTime r k' < 4 * r.1.ΔAC * (a.slot - 1 : Nat) + 2 * r.1.ΔAC :=
      lt_of_lt_of_le hlt (hdl hij k' hk'j)
    have hk'lt : k' < j := by
      rcases Nat.lt_or_eq_of_le hk'j with h | rfl
      · exact h
      · exfalso; linarith
    obtain ⟨u, hu, hut⟩ := stored_block_entry hv y hAy.1 hk'lt (accept_tree hv hAy)
    exact ⟨u, hu, by simp only [F]; linarith⟩
  obtain ⟨u, hu, huF⟩ := hent
  refine ⟨⟨eraseBlock Bc, u, hu, hBr, huF⟩, fun hfull => ?_⟩
  -- the caster's frame block of the target is `Bc`, bound by an envelope it held
  obtain ⟨-, -, hfr, -⟩ := mem_talliesAt hv hqc hc
  obtain ⟨B', hB', hB'r, p, hp, hpb⟩ := AC.fullReady_iff.mp hfr (cast_frame_F_mem r hv hqc hc) hfull
  obtain ⟨D, hD, rfl⟩ := (tally_frame_retained r.2 hv (r.2.key c.signer) jc hjcl qc hqc).2 hB'
  have hDB : D = Bc := by
    have hD' : (Reads.atCut r (r.2.key c.signer) (jc + 1)).node.fg.blocks D.root = some D := hD
    have hBc' : (Reads.atCut r (r.2.key c.signer) (jc + 1)).node.fg.blocks Bc.root = some Bc :=
      hBc
    have hr : D.root = Bc.root := hB'r.trans hBr.symm
    rw [hr, hBc'] at hD'
    exact (Option.some.inj hD').symm
  subst hDB
  obtain ⟨i, hi, hs⟩ := envelope_admitted hv (r.2.key c.signer) hp
  have hij : i ≤ jc := by omega
  obtain ⟨u', hu'F, hu'⟩ := envelope_held_before_of_max hv hnet (hxi hij) hs hy hcall hz
    (T := F) (by have := hdl hij j le_rfl; simp only [F]; linarith) hfj
  exact ⟨eraseBlock D, p, u, hu, hBr, hpb, u', hu'F, hu'⟩

open Family in
/-- **A stored block's FULL-bound parent has its payload ready.** A block `D` in `y`'s store at
a cut `m ≤ length` whose header binds its stored parent `C` FULL: `y` holds an envelope binding
`C` and a sample of its payload at that cut. `D` was admitted only with that payload ready
(`missingDependency`), and envelopes and samples persist. Stock Goldilocks has no payload and
no analogue. -/
theorem full_parent_ready {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
    {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r) {y : V} {m : Nat}
    (hm : m ≤ r.2.events.length) {D C : Beacon (Fintype.card V)} {ρ : Nat}
    (hD : D ∈ (Reads.atCut r y m).node.fg.tree) (hp : D.parent = some ρ)
    (hC : (Reads.atCut r y m).node.fg.blocks ρ = some C)
    (hf : D.acPayload.parentPayload = some C.acPayload.bid.digest) :
    ReadyPayload C (Reads.atCut r y m).node.ac.holds (Reads.atCut r y m).node.ac.sampled id := by
  rcases tree_first y hD with h0 | ⟨i, hi, hn, hD1⟩
  · rw [tree_zero_parent h0] at hp; cases hp
  obtain ⟨-, ρ', C', hp', hC', hr⟩ := new_block hv y hn hD1
  obtain rfl : ρ' = ρ := Option.some.inj (hp'.symm.trans hp)
  have hC'm := fg_blocks_mono hv y (show i + 1 ≤ m by omega) hC'
  rw [hC] at hC'm
  obtain rfl := Option.some.inj hC'm
  obtain ⟨e, ⟨u, hu⟩, hb, ⟨u', hu'⟩⟩ := hr hf
  exact ⟨e, ⟨u, envelope_mono r.2 hv y (by omega) hm hu⟩, hb,
    ⟨u', samples_mono r.2 y (show i + 1 ≤ m by omega) hu'⟩⟩

open Family in
/-- `full_parent_ready` at the cut after `y` accepts `D`. -/
theorem full_parent_ready_of_accept {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
    {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r) {y : V} {i : Nat}
    {D C : Beacon (Fintype.card V)} {ρ : Nat} (hA : AcceptAt r y i D) (hp : D.parent = some ρ)
    (hC : (Reads.atCut r y (i + 1)).node.fg.blocks ρ = some C)
    (hf : D.acPayload.parentPayload = some C.acPayload.bid.digest) :
    ReadyPayload C (Reads.atCut r y (i + 1)).node.ac.holds
      (Reads.atCut r y (i + 1)).node.ac.sampled id :=
  full_parent_ready hv hA.1 (accept_tree hv hA) hp hC hf

end Consensus.EpbsGoldilocks

end
