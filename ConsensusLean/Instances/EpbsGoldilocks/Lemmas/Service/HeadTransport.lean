module
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.NetService
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Protocol
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.EarlierHead
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Service
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.HeadEntries
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposerCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.TallyIndex
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.SeatCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.SplitReady
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # Earlier HEAD transport at a deadline cast

The HEAD relay row: a HEAD ballot sent or admitted by an honest node reaches every honest node
whose relay deadline for it is not after its call, before that deadline (`HeadRelayRow`). It is
the HEAD part of the message rows of both `ACServiceBefore` and `PostStopService`, bounded by a
time `b` and relaying from a time `g`; `ACServiceBefore` supplies it from `0`
(`headRelayRow_of_service`), `PostStopService` from its stop time (`headRelayRow_of_postStop`).

With it, a ballot the proposer of slot `s + 1` admitted before its proposal is pooled, or capped
by two other ballots of its signer, at a voter's deadline cast `ts(s+1) + Δ`
(`head_held_of_row`, the relay argument of `head_held_before_of_max` from the row): so the
proposer's held names are backed at the voter's cast input (`transport_backed`). The two
resolution fields of `EarlierHeadTransport` stay explicit premises of
`earlierHeadTransport_of_deadline`. -/

public section

namespace Consensus.EpbsGoldilocks

open Family Model

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

/-- **The HEAD relay row through `b`, relaying from `g`**: a HEAD ballot sent or admitted by an
honest node reaches every honest AC call whose relay deadline for it (from the later of the
send and `g`) is not after the call nor after `b`: by an AC call at an event before that
deadline, or held after such an event. -/
def HeadRelayRow (r : (epbsSystem ep V).Run) (b g : Time) : Prop :=
  ∀ (x : V) (i : Nat) (a : HeadVote (Fintype.card V)), r.2.point.HonestAt x (evtTime r i) →
    SendOrAdmitAt r x i (.head a) → 0 ≤ evtTime r i →
    ∀ (y : V) (j : Nat), r.2.point.HonestAt y (evtTime r j) →
      (∃ (q : Nat) (e : LogEntry (Family.params (Reads.atCut r y j)))
        (ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y j)))),
        (eventLog r y j)[q]? = some e ∧ e.cut = .ac ℓ) →
      deadline r y j (max (evtTime r i) g) r.1.ΔAC ≤ b →
      deadline r y j (max (evtTime r i) g) r.1.ΔAC ≤ evtTime r j →
      ∃ k ≤ j, (MsgCallAt r y k (.head a) ∨
        (epbsAC (Family.params (Reads.atCut r y (k + 1)))).holdsMsg
          (Reads.atCut r y (k + 1)).node.ac (.head a)) ∧
        evtTime r k < deadline r y k (max (evtTime r i) g) r.1.ΔAC

theorem headRelayRow_iff {r : (epbsSystem ep V).Run} {b g : Time} : HeadRelayRow r b g ↔
    ∀ (x : V) (i : Nat) (a : HeadVote (Fintype.card V)), r.2.point.HonestAt x (evtTime r i) →
      SendOrAdmitAt r x i (.head a) → 0 ≤ evtTime r i →
      ∀ (y : V) (j : Nat), r.2.point.HonestAt y (evtTime r j) →
        (∃ (q : Nat) (e : LogEntry (Family.params (Reads.atCut r y j)))
        (ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y j)))),
        (eventLog r y j)[q]? = some e ∧ e.cut = .ac ℓ) →
        deadline r y j (max (evtTime r i) g) r.1.ΔAC ≤ b →
        deadline r y j (max (evtTime r i) g) r.1.ΔAC ≤ evtTime r j →
        ∃ k ≤ j, (MsgCallAt r y k (.head a) ∨
          (epbsAC (Family.params (Reads.atCut r y (k + 1)))).holdsMsg
            (Reads.atCut r y (k + 1)).node.ac (.head a)) ∧
          evtTime r k < deadline r y k (max (evtTime r i) g) r.1.ΔAC := Iff.rfl

variable {r : (epbsSystem ep V).Run}

/-- A HEAD relay at one receiver event. A receipt can be held either before or after
the serving event, depending on the service contract. -/
def HeadRelayed (r : (epbsSystem ep V).Run) (g : Time) (y : V) (j i : Nat)
    (a : HeadVote (Fintype.card V)) : Prop :=
  ∃ k ≤ j, (MsgCallAt r y k (.head a) ∨ ∃ c ≤ k + 1,
    ∃ u, (a, u) ∈ (Reads.atCut r y c).node.ac.heads) ∧
    evtTime r k < deadline r y k (max (evtTime r i) g) r.1.ΔAC

def HeadRelayAt (r : (epbsSystem ep V).Run) (g : Time) (y : V) (j : Nat) : Prop :=
  ∀ x i a, r.2.point.HonestAt x (evtTime r i) → SendOrAdmitAt r x i (.head a) →
    0 ≤ evtTime r i → deadline r y j (max (evtTime r i) g) r.1.ΔAC ≤ evtTime r j →
    HeadRelayed r g y j i a

theorem headRelayAt_iff {g : Time} {y : V} {j : Nat} : HeadRelayAt r g y j ↔
    ∀ x i a, r.2.point.HonestAt x (evtTime r i) → SendOrAdmitAt r x i (.head a) →
      0 ≤ evtTime r i → deadline r y j (max (evtTime r i) g) r.1.ΔAC ≤ evtTime r j →
      HeadRelayed r g y j i a := Iff.rfl

theorem headRelayed_iff {g : Time} {y : V} {j i : Nat} {a : HeadVote (Fintype.card V)} :
    HeadRelayed r g y j i a ↔ ∃ k ≤ j, (MsgCallAt r y k (.head a) ∨ ∃ c ≤ k + 1,
      ∃ u, (a, u) ∈ (Reads.atCut r y c).node.ac.heads) ∧
      evtTime r k < deadline r y k (max (evtTime r i) g) r.1.ΔAC := Iff.rfl

theorem HeadRelayAt.relay {g : Time} {y : V} {j : Nat} (h : HeadRelayAt r g y j)
    {x : V} {i : Nat} {a : HeadVote (Fintype.card V)}
    (hx : r.2.point.HonestAt x (evtTime r i)) (hs : SendOrAdmitAt r x i (.head a))
    (h0 : 0 ≤ evtTime r i) (hd : deadline r y j (max (evtTime r i) g) r.1.ΔAC ≤ evtTime r j) :
    HeadRelayed r g y j i a := h x i a hx hs h0 hd

theorem headRelayAt_of_row {b g : Time} (hrow : HeadRelayRow r b g) {y : V} {j : Nat}
    (hy : r.2.point.HonestAt y (evtTime r j))
    (hc : ∃ (q : Nat) (e : LogEntry (Family.params (Reads.atCut r y j)))
        (ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y j)))),
        (eventLog r y j)[q]? = some e ∧ e.cut = .ac ℓ)
    (hb : evtTime r j ≤ b) : HeadRelayAt r g y j := by
  intro x i a hx ha h0 hd
  obtain ⟨k, hk, hcall | hheld, ht⟩ := hrow x i a hx ha h0 y j hy hc (hd.trans hb) hd
  · exact ⟨k, hk, Or.inl hcall, ht⟩
  · exact ⟨k, hk, Or.inr ⟨k + 1, le_rfl, hheld⟩, ht⟩

theorem headRelayAt_of_net {g z : Time} (hnet : NetService r g z) {y : V} {j : Nat}
    (hy : r.2.point.HonestAt y (evtTime r j)) (hc : IsCall r y j)
    (hz : evtTime r j ≤ z) : HeadRelayAt r g y j := by
  intro x i a hx ha _ hd
  obtain ⟨k, hk, hcall | hheld, ht⟩ := hnet.message x i (.head a) hx ha y j hy hc hz hd
  · exact ⟨k, hk, Or.inl hcall, ht⟩
  · exact ⟨k, hk, Or.inr ⟨k, Nat.le_succ _, hheld⟩, ht⟩

/-- Envelope relay at the receiver event, after the GST-adjusted deadline. -/
def EnvelopeRelayAt (r : (epbsSystem ep V).Run) (g : Time) (y : V) (j : Nat) : Prop :=
  ∀ x i P, r.2.point.HonestAt x (evtTime r i) → SendOrAdmitAt r x i (.envelope P) →
    0 ≤ evtTime r i → deadline r y j (max (evtTime r i) g) r.1.ΔAC ≤ evtTime r j →
    (Reads.atCut r y j).node.ac.holds P

theorem envelopeRelayAt_of_net (hv : (epbsSystem ep V).Valid r) {g z : Time}
    (hnet : NetService r g z) {y : V} {j : Nat} (hy : r.2.point.HonestAt y (evtTime r j))
    (hc : IsCall r y j) (hz : evtTime r j ≤ z) : EnvelopeRelayAt r g y j := by
  intro x i P hx hs _ hd
  obtain ⟨u, -, hu⟩ := envelope_held_before_of_max hv hnet hx hs hy hc hz hd le_rfl
  exact ⟨u, hu⟩

/-- **The AC service supplies the HEAD relay row**: its message row serves the ballot at an
earlier entry before the deadline, by an AC call of it or held after that entry, hence held
after its event (`entry_heads_cut`). -/
theorem headRelayRow_of_service (hv : (epbsSystem ep V).Valid r) {b : Time}
    (hsvc : ACServiceBefore r b) : HeadRelayRow r b 0 := by
  intro x i a hx hs hi0 y j hy ⟨q, e, ℓ, he, hℓ⟩ hdb hdj
  rw [max_eq_left hi0] at hdb hdj ⊢
  obtain ⟨use, -, k, p, e', hearl, he', hcase, hlt, -⟩ :=
    hsvc.message x i (.head a) hx hs hi0 y j q e ℓ hy he hℓ hdb hdj
  have hkj : k ≤ j := by rcases hearl with h | ⟨h, -⟩ <;> omega
  have hkl : k < r.2.events.length := by
    by_contra! hi
    simp [eventLog, List.getElem?_eq_none hi] at he'
  have hmem := List.mem_of_getElem? he'
  refine ⟨k, hkj, ?_, hlt⟩
  rcases hcase with ⟨-, ℓ', hℓ', hcall⟩ | hhold | ⟨-, ⟨ℓ', hℓ', hcall⟩, -⟩
  · exact Or.inl ⟨ℓ', ⟨hkl, e', hmem, hℓ'⟩, Or.inl hcall⟩
  · obtain ⟨t, ht⟩ : ∃ t, (a, t) ∈ e'.acPost.heads := hhold
    exact Or.inr ⟨t, entry_heads_cut hv y hmem _ ht⟩
  · exact Or.inl ⟨ℓ', ⟨hkl, e', hmem, hℓ'⟩, Or.inl hcall⟩

/-- **The post-stop service supplies the HEAD relay row from the stop time `g`**, through any
`b`: the same serving argument as `headRelayRow_of_service`. -/
theorem headRelayRow_of_postStop (hv : (epbsSystem ep V).Valid r) {g : Time}
    (hps : PostStopService r g) (b : Time) : HeadRelayRow r b g := by
  intro x i a hx hs _ y j hy ⟨q, e, ℓ, he, hℓ⟩ _ hdj
  have hq : q < (eventLog r y j).length := (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨use, -, k, p, e', hearl, he', hcase, hlt, -⟩ :=
    hps.message x i (.head a) hx hs y j q hy hq hdj
  have hkj : k ≤ j := by rcases hearl with h | ⟨h, -⟩ <;> omega
  have hkl : k < r.2.events.length := by
    by_contra! hi
    simp [eventLog, List.getElem?_eq_none hi] at he'
  have hmem := List.mem_of_getElem? he'
  refine ⟨k, hkj, ?_, hlt⟩
  rcases hcase with ⟨-, ℓ', hℓ', hcall⟩ | hhold | ⟨-, ⟨ℓ', hℓ', hcall⟩, -⟩
  · exact Or.inl ⟨ℓ', ⟨hkl, e', hmem, hℓ'⟩, Or.inl hcall⟩
  · obtain ⟨t, ht⟩ : ∃ t, (a, t) ∈ e'.acPost.heads := hhold
    exact Or.inr ⟨t, entry_heads_cut hv y hmem _ ht⟩
  · exact Or.inl ⟨ℓ', ⟨hkl, e', hmem, hℓ'⟩, Or.inl hcall⟩

/-- **A relayed HEAD ballot is held at a later call** of a node that did not restart after the
ballot's slot started: pooled, or capped by two other ballots of its signer, stamped before
`T`. The relay argument of `head_held_before_of_max`, from the row; the call is before the end
of the slot after the ballot's. -/
theorem head_held_of_relayAt (hv : (epbsSystem ep V).Valid r) {g : Time}
    {i : Nat} {a : HeadVote (Fintype.card V)}
    {T : Time} (hT : max (max (evtTime r i) g) (4 * r.1.ΔAC * a.slot) + r.1.ΔAC ≤ T)
    (hT8 : T ≤ 4 * r.1.ΔAC * a.slot + 8 * r.1.ΔAC)
    {y : V} {k : Nat} (hrow : HeadRelayed r g y k i a) (hkl : k < r.2.events.length)
    (hf : T ≤ evtTime r k)
    (hrs : ∀ j ≤ k, RestartAt r y j → evtTime r j ≤ 4 * r.1.ΔAC * a.slot) :
    let H := (Reads.atCut r y k).node.ac.heads
    (∃ u < T, (a, u) ∈ H) ∨
      ∃ a₁ a₂ : HeadVote (Fintype.card V), a₁ ≠ a₂ ∧ a₁ ≠ a ∧ a₂ ≠ a ∧
        a₁.signer = a.signer ∧ a₂.signer = a.signer ∧ a₁.slot = a.slot ∧ a₂.slot = a.slot ∧
        (∃ u < T, (a₁, u) ∈ H) ∧
        ∃ u < T, (a₂, u) ∈ H := by
  intro H
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  obtain ⟨k', hk'k, hcase, hlt⟩ := hrow
  have hdl := deadline_le (r := r) (y := y) (k := k') (τ := max (evtTime r i) g)
    (δ := r.1.ΔAC)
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
      have hb' := poolBound_atCut hv y hk'l hP
      rw [ht] at hb'
      have hwin : (params (Reads.atCut r y k')).slot t ≤ a.slot + 1 := by
        by_contra hc'
        have h1 := (ProtocolBlocks.ts_le_iff_le_slot (params (Reads.atCut r y k')) ht0
          ((a.slot : Int) + 2)).2 (by omega)
        have h2 : (4 * r.1.ΔAC * ((a.slot : Int) + 2) : Int) ≤ t := h1
        have h3 : (4 * r.1.ΔAC * ((a.slot : Int) + 2) : Int) =
            4 * r.1.ΔAC * a.slot + 8 * r.1.ΔAC := by ring
        rw [ht] at hk'S
        linarith
      exact ⟨k' + 1, hk'lt, ht ▸ (HeadFrame.event y ht0 hev).hit hb' (poolInv_iff.mp hP).1 a hwin
        e he hE⟩
    · obtain ⟨c, hc, u, hu⟩ := hhold
      obtain ⟨e, he, -, hue⟩ := (poolInv_iff.mp (poolInv hv y c)).2.2 _ hu
      exact ⟨c, hc.trans hk'lt, AC.headIn_iff.mpr
        (Or.inl ⟨u, hue.trans (evtTime_le_evtTime hv (by omega) hk'l), hu⟩)⟩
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

theorem head_held_of_row (hv : (epbsSystem ep V).Valid r) {b g : Time}
    (hrow : HeadRelayRow r b g)
    {x : V} {i : Nat} {a : HeadVote (Fintype.card V)}
    (hx : r.2.point.HonestAt x (evtTime r i)) (hs : SendOrAdmitAt r x i (.head a))
    (hi0 : 0 ≤ evtTime r i)
    {T : Time} (hT : max (max (evtTime r i) g) (4 * r.1.ΔAC * a.slot) + r.1.ΔAC ≤ T)
    (hT8 : T ≤ 4 * r.1.ΔAC * a.slot + 8 * r.1.ΔAC)
    {y : V} {k : Nat} (hy : r.2.point.HonestAt y (evtTime r k))
    (hc : ∃ (q : Nat) (e : LogEntry (Family.params (Reads.atCut r y k)))
        (ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y k)))),
        (eventLog r y k)[q]? = some e ∧ e.cut = .ac ℓ)
    (hb : T ≤ b) (hf : T ≤ evtTime r k)
    (hrs : ∀ j ≤ k, RestartAt r y j → evtTime r j ≤ 4 * r.1.ΔAC * a.slot) :
    let H := (Reads.atCut r y k).node.ac.heads
    (∃ u < T, (a, u) ∈ H) ∨
      ∃ a₁ a₂ : HeadVote (Fintype.card V), a₁ ≠ a₂ ∧ a₁ ≠ a ∧ a₂ ≠ a ∧
        a₁.signer = a.signer ∧ a₂.signer = a.signer ∧ a₁.slot = a.slot ∧ a₂.slot = a.slot ∧
        (∃ u < T, (a₁, u) ∈ H) ∧
        ∃ u < T, (a₂, u) ∈ H := by
  have hkl : k < r.2.events.length := by
    obtain ⟨q, e, -, he, -⟩ := hc
    by_contra! hi
    simp [eventLog, List.getElem?_eq_none hi] at he
  -- Restrict the row to this ballot: the relay deadline, not the event, is bounded by `b`.
  have hdk := (deadline_le (r := r) (y := y) (k := k) (τ := max (evtTime r i) g)
    (δ := r.1.ΔAC) hrs).trans hT
  obtain ⟨j, hj, hcase, ht⟩ := hrow x i a hx hs hi0 y k hy hc (hdk.trans hb) (hdk.trans hf)
  exact head_held_of_relayAt hv hT hT8
    ⟨j, hj, hcase.imp id (fun h => ⟨j + 1, le_rfl, h⟩), ht⟩ hkl hf hrs

/-- **The proposer's held names are backed at a deadline cast.** Let the proposer of slot
`s + 1`, honest through a voter's cast at the deadline `ts(s+1) + Δ`, have admitted each held
name of its proposal tally `p` (all of slot `s`) by its proposal event. Then each is
pooled at the voter's cut before the cast, or capped by two other ballots of its signer
(`head_held_of_row`), so it counts in any cast input `A` holding that pool. -/
theorem transport_backed_of_relayAt (hv : (epbsSystem ep V).Valid r) {g : Time}
    {s i j : Nat} {Q : Beacon (Fintype.card V)} (hQ : Proposed ep r i Q) (hs : Q.slot = s + 1)
    {p : Tally (Fintype.card V)}
    (hrecv : ∀ v ∈ p.heads.held, v.slot = s ∧
      ∃ k ≤ i, SendOrAdmitAt r (r.2.key Q.proposer) k (.head v))
    {y : V} {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r y j)
    {h : HeadVote (Fintype.card V)} (hh : q.emittedHead = some h) (hhs : h.slot = s + 1)
    (hhon : r.2.point.HonestAt (r.2.key Q.proposer) q.time)
    (hdl : q.time = 4 * r.1.ΔAC * (s + 1 : Nat) + r.1.ΔAC)
    (hrow : HeadRelayAt r g y j)
    (hg : g ≤ 4 * r.1.ΔAC * s)
    {A : State (Fintype.card V)} (hA : (Reads.atCut r y j).node.ac.heads ⊆ A.heads) :
    ∀ v ∈ p.heads.held, A.heads.counts v := by
  intro v hv'
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hl := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  obtain ⟨hvs, k, hki, hsend⟩ := hrecv v hv'
  obtain ⟨hsa, hjt, -, -⟩ := head_cast_sends hv hq hh
  have hil : i < r.2.events.length := by
    have := hQ.1
    exact (List.getElem?_eq_some_iff.mp this).1
  have hki' : evtTime r k ≤ evtTime r i := Family.evtTime_le_evtTime hv hki hil
  have hit : evtTime r i = 4 * r.1.ΔAC * Q.slot := by
    simp only [evtTime, Model.Run.cutTime, hQ.1]
    rfl
  rw [hit, hs] at hki'
  have hk0 : 0 ≤ evtTime r k :=
    hl.cutTime_mono 0 (k + 1) (Nat.zero_le _) (Nat.succ_le_of_lt (hki.trans_lt hil))
  have hkq : evtTime r k ≤ q.time := by rw [hdl]; push_cast at hki' ⊢; linarith
  have hx : r.2.point.HonestAt (r.2.key Q.proposer) (evtTime r k) :=
    fun hf => hhon (r.2.point.faultyAt_mono hkq hf)
  have hrs := head_cast_restarts hv hq hh
  rw [hhs, Nat.add_sub_cancel, ← hvs] at hrs
  have hTq : (4 * r.1.ΔAC * v.slot + 5 * r.1.ΔAC : Time) = q.time := by
    rw [hdl, hvs]; push_cast; ring
  have hT : max (max (evtTime r k) g) (4 * r.1.ΔAC * v.slot) + r.1.ΔAC ≤ q.time := by
    rw [← hTq, hvs]; push_cast at hki' ⊢
    have : max (max (evtTime r k) g) (4 * r.1.ΔAC * (s : Time)) ≤
        4 * r.1.ΔAC * s + 4 * r.1.ΔAC :=
      max_le (max_le (by linarith) (by linarith)) (by linarith)
    linarith
  have hdk := deadline_le (r := r) (y := y) (k := j) (τ := max (evtTime r k) g)
    (δ := r.1.ΔAC) hrs
  have hheld := head_held_of_relayAt hv hT (by rw [← hTq]; linarith)
    (hrow _ _ _ hx hsend hk0 (hdk.trans (hT.trans hjt.ge))) hsa.2.1 hjt.ge hrs
  rcases hheld with ⟨u, -, hu⟩ | ⟨a₁, a₂, h12, -, -, h1s, h2s, h1l, h2l, ⟨u₁, -, hu₁⟩, u₂, -, hu₂⟩
  · exact Or.inl (List.mem_map.mpr ⟨(v, u), hA hu, rfl⟩)
  · exact Or.inr ⟨a₁, List.mem_map.mpr ⟨(a₁, u₁), hA hu₁, rfl⟩, a₂,
      List.mem_map.mpr ⟨(a₂, u₂), hA hu₂, rfl⟩, h12, h1l, h2l, h1s, h2s⟩

theorem transport_backed (hv : (epbsSystem ep V).Valid r) {b g : Time}
    (hrow : HeadRelayRow r b g)
    {s i j : Nat} {Q : Beacon (Fintype.card V)} (hQ : Proposed ep r i Q) (hs : Q.slot = s + 1)
    {p : Tally (Fintype.card V)}
    (hrecv : ∀ v ∈ p.heads.held, v.slot = s ∧
      ∃ k ≤ i, SendOrAdmitAt r (r.2.key Q.proposer) k (.head v))
    {y : V} {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r y j)
    {h : HeadVote (Fintype.card V)} (hh : q.emittedHead = some h) (hhs : h.slot = s + 1)
    (hy : r.2.point.HonestAt y q.time)
    (hhon : r.2.point.HonestAt (r.2.key Q.proposer) q.time)
    (hdl : q.time = 4 * r.1.ΔAC * (s + 1 : Nat) + r.1.ΔAC) (hb : q.time ≤ b)
    (hg : g ≤ 4 * r.1.ΔAC * s)
    {A : State (Fintype.card V)} (hA : (Reads.atCut r y j).node.ac.heads ⊆ A.heads) :
    ∀ v ∈ p.heads.held, A.heads.counts v := by
  obtain ⟨⟨-, -, e, he, ℓ, hℓ, -⟩, hjt, -, -⟩ := head_cast_sends hv hq hh
  obtain ⟨idx, hidx⟩ := List.mem_iff_getElem?.mp he
  exact transport_backed_of_relayAt hv hQ hs hrecv hq hh hhs hhon hdl
    (headRelayAt_of_row hrow (hjt ▸ hy) ⟨idx, e, ℓ, hidx, hℓ⟩ (hjt ▸ hb)) hg hA

/-- **Earlier HEAD transport at a deadline cast.** For a voter's deadline cast in slot `s + 1`
and any cast input `A` holding the voter's pool before the cast: the proposer's held names are
backed (`transport_backed`); the resolution of the proposal's support at the cast and of the
frozen view's names at the proposal are explicit premises (actual target membership and
stamps). -/
theorem earlierHeadTransport_of_deadline (hv : (epbsSystem ep V).Valid r) {b g : Time}
    (hrow : HeadRelayRow r b g)
    {s i j : Nat} (hg : g ≤ 4 * r.1.ΔAC * s) {Q : Beacon (Fintype.card V)}
    (hQ : Proposed ep r i Q) (hs : Q.slot = s + 1)
    {p : Tally (Fintype.card V)}
    (hrecv : ∀ v ∈ p.heads.held, v.slot = s ∧
      ∃ k < i, SendOrAdmitAt r (r.2.key Q.proposer) k (.head v))
    {y : V} {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r y j)
    {h : HeadVote (Fintype.card V)} (hh : q.emittedHead = some h) (hhs : h.slot = s + 1)
    (hy : r.2.point.HonestAt y q.time)
    (hhon : r.2.point.HonestAt (r.2.key Q.proposer) q.time)
    (hdl : q.time = 4 * r.1.ΔAC * (s + 1 : Nat) + r.1.ΔAC) (hb : q.time ≤ b)
    {A : State (Fintype.card V)} (hA : (Reads.atCut r y j).node.ac.heads ⊆ A.heads)
    {freeze : Goldilocks.AC.ETime}
    (hcast : ∀ v ∈ p.heads.support, A.headStamp q.frame v < ⊤)
    (hprop : ∀ v ∈ (A.headView q.frame s freeze).support, v ∈ p.heads.held →
      v ∈ p.heads.support) :
    EarlierHeadTransport p q A s freeze := by
  refine ⟨transport_backed hv hrow hQ hs ?_ hq hh hhs hy hhon hdl hb hg hA, hcast, hprop⟩
  intro v hv'
  obtain ⟨hvs, k, hk, ha⟩ := hrecv v hv'
  exact ⟨hvs, k, hk.le, ha⟩

/-! ### Envelope relay -/

private theorem receive_envelope_holds {sp : Goldilocks.AC.ACParams} (A : State sp.n) (t : Time)
    (P : Envelope sp.n) (hg : P.root ≠ sp.genesisRoot) :
    (AC.receive sp A t (.envelope P)).holds P := by
  classical
  simp only [AC.receive]
  split
  · rename_i h; exact h.resolve_right hg
  · exact ⟨t, List.mem_cons_self⟩

/-- Envelope receipts persist from cut to cut. -/
theorem envelopes_persist (hv : (epbsSystem ep V).Valid r) (y : V) {i j : Nat} (hij : i ≤ j)
    (hj : j ≤ r.2.events.length) :
    ∀ x ∈ (Reads.atCut r y i).node.ac.envelopes, x ∈ (Reads.atCut r y j).node.ac.envelopes := by
  induction j, hij using Nat.le_induction with
  | base => exact fun _ h => h
  | succ j hij ih =>
    intro x hx
    exact (envelope_step r.2 hv y j (by omega)).1 (ih (by omega) x hx)

/-- **An envelope sent or admitted by an honest node is held at a later honest AC call** whose
relay deadline for it is not after the call nor after `b` (`ACServiceBefore`'s message row;
envelopes survive restarts). -/
theorem envelope_held_of_service (hv : (epbsSystem ep V).Valid r) {b : Time}
    (hsvc : ACServiceBefore r b) {x : V} {i : Nat} {P : Envelope (Fintype.card V)}
    (hx : r.2.point.HonestAt x (evtTime r i)) (hs : SendOrAdmitAt r x i (.envelope P))
    (hi0 : 0 ≤ evtTime r i) {y : V} {j : Nat} (hy : r.2.point.HonestAt y (evtTime r j))
    (hc : ∃ (q : Nat) (e : LogEntry (Family.params (Reads.atCut r y j)))
        (ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y j)))),
        (eventLog r y j)[q]? = some e ∧ e.cut = .ac ℓ)
    (hdb : deadline r y j (evtTime r i) r.1.ΔAC ≤ b)
    (hdj : deadline r y j (evtTime r i) r.1.ΔAC ≤ evtTime r j) :
    (Reads.atCut r y j).node.ac.holds P := by
  obtain ⟨q, e, ℓ, he, hℓ⟩ := hc
  have hjl : j < r.2.events.length := by
    by_contra! hi
    simp [eventLog, List.getElem?_eq_none hi] at he
  obtain ⟨use, -, k, p, e', hearl, he', hcase, hlt, -⟩ :=
    hsvc.message x i (.envelope P) hx hs hi0 y j q e ℓ hy he hℓ hdb hdj
  have hkj : k ≤ j := by rcases hearl with h | ⟨h, -⟩ <;> omega
  have hkl : k < r.2.events.length := by
    by_contra! hi
    simp [eventLog, List.getElem?_eq_none hi] at he'
  -- the serving event is before the call
  have hkj' : k < j := by
    rcases Nat.lt_or_eq_of_le hkj with h | rfl
    · exact h
    · exact absurd (lt_of_lt_of_le hlt hdj) (lt_irrefl _)
  have hmem := List.mem_of_getElem? he'
  have hpost : e'.acPost.holds P := by
    rcases hcase with ⟨-, ℓ', hℓ', hcall⟩ | hhold | ⟨hm, -⟩
    · obtain ⟨self, hstep⟩ := eventLog_ac_step r hv hmem hℓ'
      rw [hcall] at hstep
      have h1 := congrArg Prod.fst hstep
      change (AC.tryHead _ (AC.optimistic _ (AC.receive _ (eraseState e'.acPre) _ (.envelope P))
        (eraseFrame ℓ'.frame) _) (eraseFrame ℓ'.frame) _ self).1 = e'.acPost at h1
      obtain ⟨u, hu⟩ := receive_envelope_holds (eraseState e'.acPre) (evtTime r k) P
        (envelope_root_ne_of_sendOrAdmit hv hs)
      refine ⟨u, ?_⟩
      rw [← h1, tryHead_envelopes, optimistic_envelopes]
      exact hu
    · exact hhold
    · exact hm.elim
  obtain ⟨u, hu⟩ := hpost
  exact ⟨u, envelopes_persist hv y (Nat.succ_le_of_lt hkj') hjl.le _
    (entry_envelopes_cut hv y hmem _ hu)⟩

theorem envelopeRelayAt_of_service (hv : (epbsSystem ep V).Valid r) {b : Time}
    (hsvc : ACServiceBefore r b) {y : V} {j : Nat} (hy : r.2.point.HonestAt y (evtTime r j))
    (hc : ∃ (q : Nat) (e : LogEntry (Family.params (Reads.atCut r y j)))
        (ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y j)))),
        (eventLog r y j)[q]? = some e ∧ e.cut = .ac ℓ)
    (hb : evtTime r j ≤ b) : EnvelopeRelayAt r 0 y j := by
  intro x i P hx hs h0 hd
  rw [max_eq_left h0] at hd
  exact envelope_held_of_service hv hsvc hx hs h0 hy hc (hd.trans hb) hd

/-- **The proposer's envelopes reach a deadline cast.** Let the proposer of slot `s + 1`, honest
through a voter's deadline cast, have admitted each of a list of envelopes at an event up to its
proposal. Then the voter holds each in any cast input holding its pre-cast receipts. -/
theorem transport_envelopes_of_relayAt (hv : (epbsSystem ep V).Valid r) {g : Time}
    {s i j : Nat} {Q : Beacon (Fintype.card V)}
    (hQ : Proposed ep r i Q) (hs : Q.slot = s + 1) {P : Envelope (Fintype.card V)}
    (hrecv : ∃ k ≤ i, SendOrAdmitAt r (r.2.key Q.proposer) k (.envelope P))
    {y : V} {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r y j)
    {h : HeadVote (Fintype.card V)} (hh : q.emittedHead = some h) (hhs : h.slot = s + 1)
    (hhon : r.2.point.HonestAt (r.2.key Q.proposer) q.time)
    (hdl : q.time = 4 * r.1.ΔAC * (s + 1 : Nat) + r.1.ΔAC)
    (hrelay : EnvelopeRelayAt r g y j) (hg : g ≤ 4 * r.1.ΔAC * s)
    {A : State (Fintype.card V)}
    (hA : ∀ x ∈ (Reads.atCut r y j).node.ac.envelopes, x ∈ A.envelopes) : A.holds P := by
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hl := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  obtain ⟨k, hki, hsend⟩ := hrecv
  obtain ⟨-, hjt, -, -⟩ := head_cast_sends hv hq hh
  have hil : i < r.2.events.length := (List.getElem?_eq_some_iff.mp hQ.1).1
  have hki' : evtTime r k ≤ evtTime r i := Family.evtTime_le_evtTime hv hki hil
  have hit : evtTime r i = 4 * r.1.ΔAC * Q.slot := by
    simp only [evtTime, Model.Run.cutTime, hQ.1]
    rfl
  rw [hit, hs] at hki'
  have hk0 : 0 ≤ evtTime r k :=
    hl.cutTime_mono 0 (k + 1) (Nat.zero_le _) (Nat.succ_le_of_lt (lt_of_le_of_lt hki hil))
  have hkq : evtTime r k ≤ q.time := by rw [hdl]; push_cast at hki' ⊢; linarith
  have hx : r.2.point.HonestAt (r.2.key Q.proposer) (evtTime r k) :=
    fun hf => hhon (r.2.point.faultyAt_mono hkq hf)
  have hrs := head_cast_restarts hv hq hh
  rw [hhs, Nat.add_sub_cancel] at hrs
  have hdk := deadline_le (r := r) (y := y) (k := j) (τ := max (evtTime r k) g)
    (δ := r.1.ΔAC) hrs
  have hd : deadline r y j (max (evtTime r k) g) r.1.ΔAC ≤ q.time := by
    refine hdk.trans ?_
    have : max (max (evtTime r k) g) (4 * r.1.ΔAC * (s : Time)) ≤
        4 * r.1.ΔAC * s + 4 * r.1.ΔAC :=
      max_le (max_le (by push_cast at hki'; linarith) (by linarith)) (by linarith)
    rw [hdl]; push_cast; linarith
  obtain ⟨u, hu⟩ := hrelay _ _ _ hx hsend hk0 (hjt ▸ hd)
  exact ⟨u, hA _ hu⟩

theorem transport_envelopes (hv : (epbsSystem ep V).Valid r) {b : Time}
    (hsvc : ACServiceBefore r b) {s i j : Nat} {Q : Beacon (Fintype.card V)}
    (hQ : Proposed ep r i Q) (hs : Q.slot = s + 1) {P : Envelope (Fintype.card V)}
    (hrecv : ∃ k ≤ i, SendOrAdmitAt r (r.2.key Q.proposer) k (.envelope P))
    {y : V} {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r y j)
    {h : HeadVote (Fintype.card V)} (hh : q.emittedHead = some h) (hhs : h.slot = s + 1)
    (hy : r.2.point.HonestAt y q.time)
    (hhon : r.2.point.HonestAt (r.2.key Q.proposer) q.time)
    (hdl : q.time = 4 * r.1.ΔAC * (s + 1 : Nat) + r.1.ΔAC) (hb : q.time ≤ b)
    {A : State (Fintype.card V)}
    (hA : ∀ x ∈ (Reads.atCut r y j).node.ac.envelopes, x ∈ A.envelopes) : A.holds P := by
  obtain ⟨⟨-, -, e, he, ℓ, hℓ, -⟩, hjt, -, -⟩ := head_cast_sends hv hq hh
  obtain ⟨idx, hidx⟩ := List.mem_iff_getElem?.mp he
  exact transport_envelopes_of_relayAt hv hQ hs hrecv hq hh hhs hhon hdl
    (envelopeRelayAt_of_service hv hsvc (hjt ▸ hy) ⟨idx, e, ℓ, hidx, hℓ⟩ (hjt ▸ hb))
    (mul_nonneg (mul_nonneg (by decide) r.1.ΔAC_pos.le) (by positivity)) hA

/-! ### The resolution fields from a shared earlier tree -/

section Resolve

variable {n : Nat}

private theorem read_held_iff {α : Type} {pool : Pool n α} {s : Nat}
    {cut : Goldilocks.AC.ETime} {stamp : Ballot n α → Goldilocks.AC.ETime} {v : Ballot n α} :
    v ∈ (pool.read s cut stamp).held ↔ ∃ u, (v,u) ∈ pool ∧ v.slot = s ∧
      Goldilocks.AC.ETime.of u < cut := by
  classical
  unfold Pool.read
  simp only [List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨b,u⟩,⟨hm,hs,hu⟩,rfl⟩
    exact ⟨u,hm,hs,hu⟩
  · rintro ⟨u,hm,hs,hu⟩
    exact ⟨(v,u),⟨hm,hs,hu⟩,rfl⟩

private theorem read_support_iff {α : Type} {pool : Pool n α} {s : Nat}
    {cut : Goldilocks.AC.ETime} {stamp : Ballot n α → Goldilocks.AC.ETime} {v : Ballot n α} :
    v ∈ (pool.read s cut stamp).support ↔ v ∈ (pool.read s cut stamp).held ∧ stamp v < cut := by
  classical
  exact Finset.mem_filter

/-- A stamp is below a cut iff some matching entry is. -/
theorem stamp_lt_iff_entry {α : Type} {entries : List (α × Time)} {ok : α → Prop}
    {cut : Goldilocks.AC.ETime} :
    State.stamp entries ok < cut ↔ ∃ e ∈ entries, ok e.1 ∧ Goldilocks.AC.ETime.of e.2 < cut := by
  classical
  have fold (u : Goldilocks.AC.ETime) :
      entries.foldl (fun u e => if ok e.1 then min u (Goldilocks.AC.ETime.of e.2) else u) u < cut ↔
        u < cut ∨ ∃ e ∈ entries, ok e.1 ∧ Goldilocks.AC.ETime.of e.2 < cut := by
    induction entries generalizing u with
    | nil => simp
    | cons e es ih =>
      simp only [List.foldl_cons, ih, List.mem_cons, exists_eq_or_imp]
      by_cases h : ok e.1
      · simp [h, min_lt_iff, or_assoc]
      · simp [h]
  simpa only [State.stamp, not_top_lt, false_or] using fold ⊤

/-- A HEAD stamp is below a cut iff its target is in the frame (with the slot shape), a block
of its root is stamped below the cut, and for a FULL target a binding envelope is too. -/
theorem headStamp_lt_iff_parts {A : State n} {Φ : Frame n} {v : HeadVote n}
    {cut : Goldilocks.AC.ETime} : A.headStamp Φ v < cut ↔
    (∃ B ∈ Φ.tree, B.root = v.target.root ∧ B.slot ≤ v.slot ∧
      (B.slot = v.slot → v.target.status = .pending)) ∧
    (∃ B u, (B,u) ∈ A.blocks ∧ B.root = v.target.root ∧ Goldilocks.AC.ETime.of u < cut) ∧
    (v.target.status = .full → ∃ E u, (E,u) ∈ A.envelopes ∧ Goldilocks.AC.ETime.of u < cut ∧
      ∃ B w, (B,w) ∈ A.blocks ∧ B.root = v.target.root ∧ E.Binds B id) := by
  classical
  unfold State.headStamp State.targetStamp
  split
  · rename_i h
    rw [and_iff_right h]
    split_ifs with hs
    · simp only [hs, max_lt_iff, stamp_lt_iff_entry, true_implies, Prod.exists]
      constructor
      · rintro ⟨hb,E,u,he,hBind,hcut⟩
        exact ⟨hb,E,u,he,hcut,hBind⟩
      · rintro ⟨hb,E,u,he,hcut,hBind⟩
        exact ⟨hb,E,u,he,hBind,hcut⟩
    · simp only [hs, stamp_lt_iff_entry, false_implies, and_true, Prod.exists]
  · rename_i h
    simp only [not_top_lt, h, false_and]

/-- **A resolved HEAD stays resolved in another state and frame**, once the target's block of the
first frame is in the second, the state holds the second frame's blocks and, for a FULL target,
the binding envelope. -/
theorem headStamp_transport_of_mem {A U : State n} {Φ Ψ : Frame n} {s : Nat}
    {v : HeadVote n} {cut : Goldilocks.AC.ETime} (hvs : v.slot = s) (h : A.headStamp Φ v < cut)
    (hmem : ∀ B ∈ Φ.tree, B.root = v.target.root → B.slot ≤ s → B ∈ Ψ.tree)
    (hroot : ∀ B u, (B, u) ∈ A.blocks → B.root = v.target.root →
      ∀ C ∈ Φ.tree, C.root = v.target.root → C = B)
    (hBlocks : ∀ B ∈ Ψ.tree, ∃ t, (B, t) ∈ U.blocks)
    (hEnvelope : v.target.status = .full → ∀ E u, (E, u) ∈ A.envelopes →
      Goldilocks.AC.ETime.of u < cut → U.holds E) : U.headStamp Ψ v < ⊤ := by
  obtain ⟨⟨B,hB,hr,hs,hShape⟩,_,hFull⟩ := headStamp_lt_iff_parts.mp h
  have hBΨ : B ∈ Ψ.tree := hmem B hB hr (hs.trans_eq hvs)
  obtain ⟨t,ht⟩ := hBlocks B hBΨ
  have finite (u : Time) : Goldilocks.AC.ETime.of u < ⊤ :=
    WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top _)
  refine headStamp_lt_iff_parts.mpr ⟨⟨B,hBΨ,hr,hs,hShape⟩,⟨B,t,ht,hr,finite t⟩,?_⟩
  intro hf
  obtain ⟨E,u,he,hcut,C,w,hC,hCr,hBind⟩ := hFull hf
  obtain ⟨z,hz⟩ := hEnvelope hf E u he hcut
  have heq := hroot C w hC hCr B hB hr
  exact ⟨E,z,hz,finite z,B,t,ht,hr,heq.symm ▸ hBind⟩

/-- A block of a shared earlier tree is in the other frame. -/
theorem mem_of_earlier_tree_eq {Φ Ψ : Frame n} {s : Nat}
    (hTree : {B ∈ Φ.tree | B.slot ≤ s} = {B ∈ Ψ.tree | B.slot ≤ s}) {B : Beacon n}
    (hB : B ∈ Φ.tree) (hs : B.slot ≤ s) : B ∈ Ψ.tree := by
  have hm : B ∈ {B ∈ Φ.tree | B.slot ≤ s} := ⟨hB, hs⟩
  rw [hTree] at hm
  exact hm.1

/-- **A resolved HEAD stays resolved in another state over a shared earlier tree**
(`headStamp_transport_of_mem`). -/
theorem headStamp_transport {A U : State n} {Φ Ψ : Frame n} {s : Nat} {v : HeadVote n}
    {cut : Goldilocks.AC.ETime} (hvs : v.slot = s) (h : A.headStamp Φ v < cut)
    (hTree : {B ∈ Φ.tree | B.slot ≤ s} = {B ∈ Ψ.tree | B.slot ≤ s})
    (hroot : ∀ B u, (B, u) ∈ A.blocks → B.root = v.target.root →
      ∀ C ∈ Φ.tree, C.root = v.target.root → C = B)
    (hBlocks : ∀ B ∈ Ψ.tree, ∃ t, (B, t) ∈ U.blocks)
    (hEnvelope : v.target.status = .full → ∀ E u, (E, u) ∈ A.envelopes →
      Goldilocks.AC.ETime.of u < cut → U.holds E) : U.headStamp Ψ v < ⊤ :=
  headStamp_transport_of_mem hvs h (fun _ hB _ hs => mem_of_earlier_tree_eq hTree hB hs) hroot
    hBlocks hEnvelope

/-- **`resolvedAtCast` from the supported targets' blocks.** The proposer's declaration is its
unbounded slot-`s` view; each supported name whose target block is in the cast frame stays
resolved at the cast input. -/
theorem resolvedAtCast_of_shared {P U : State n} {Φ Ψ : Frame n} {s : Nat}
    {d : Declaration n Node} (hd : d = P.headView Φ s ⊤) {v : HeadVote n} (hv : v ∈ d.support)
    (hmem : ∀ B ∈ Φ.tree, B.root = v.target.root → B.slot ≤ s → B ∈ Ψ.tree)
    (hroot : ∀ v ∈ d.support, ∀ B u, (B, u) ∈ P.blocks → B.root = v.target.root →
      ∀ C ∈ Φ.tree, C.root = v.target.root → C = B)
    (hBlocks : ∀ B ∈ Ψ.tree, ∃ t, (B, t) ∈ U.blocks)
    (hEnvelope : ∀ v ∈ d.support, v.target.status = .full → ∀ E u, (E, u) ∈ P.envelopes →
      U.holds E) : U.headStamp Ψ v < ⊤ := by
  have hv' := hv
  rw [hd] at hv'
  obtain ⟨hheld, hst⟩ := read_support_iff.mp hv'
  obtain ⟨-, -, hvs, -⟩ := read_held_iff.mp hheld
  exact headStamp_transport_of_mem hvs hst hmem (hroot v hv) hBlocks
    (fun hf E u he _ => hEnvelope v hv hf E u he)

/-- **`resolvedAtProposal` from the frozen targets' blocks.** A name in the cast input's frozen
slot-`s` support that the proposer holds, with its target block in the proposer's frame, is
supported in the proposer's unbounded view, once the proposer holds its frame's blocks and, for a
FULL target, the envelope stamped before the freeze. -/
theorem resolvedAtProposal_of_shared {P U : State n} {Φ Ψ : Frame n} {s : Nat}
    {d : Declaration n Node} {freeze : Goldilocks.AC.ETime} (hd : d = P.headView Φ s ⊤)
    {v : HeadVote n} (hv : v ∈ (U.headView Ψ s freeze).support) (hheld : v ∈ d.held)
    (hmem : ∀ B ∈ Ψ.tree, B.root = v.target.root → B.slot ≤ s → B ∈ Φ.tree)
    (hroot : ∀ v ∈ (U.headView Ψ s freeze).support, ∀ B u, (B, u) ∈ U.blocks →
      B.root = v.target.root → ∀ C ∈ Ψ.tree, C.root = v.target.root → C = B)
    (hBlocks : ∀ B ∈ Φ.tree, ∃ t, (B, t) ∈ P.blocks)
    (hEnvelope : ∀ v ∈ (U.headView Ψ s freeze).support, v.target.status = .full →
      ∀ E u, (E, u) ∈ U.envelopes → Goldilocks.AC.ETime.of u < freeze → P.holds E) :
    v ∈ d.support := by
  obtain ⟨hUheld, hst⟩ := read_support_iff.mp hv
  obtain ⟨-, -, hvs, -⟩ := read_held_iff.mp hUheld
  rw [hd] at hheld ⊢
  exact read_support_iff.mpr ⟨hheld, headStamp_transport_of_mem hvs hst hmem (hroot v hv)
    hBlocks (hEnvelope v hv)⟩

end Resolve

/-- **A held envelope receipt was sent or admitted by the node at an event no later than its
stamp**: a new receipt carries its event's time (`envelope_step`). -/
theorem envelope_admitted_stamped (hv : (epbsSystem ep V).Valid r) (y : V) {m : Nat}
    {P : Envelope (Fintype.card V)} {u : Time}
    (h : (P, u) ∈ (Reads.atCut r y m).node.ac.envelopes) :
    ∃ i < m, SendOrAdmitAt r y i (.envelope P) ∧ evtTime r i ≤ u := by
  induction m with
  | zero => cases h
  | succ m ih =>
    by_cases hm : (P, u) ∈ (Reads.atCut r y m).node.ac.envelopes
    · obtain ⟨i, hi, hs, hle⟩ := ih hm
      exact ⟨i, by omega, hs, hle⟩
    obtain ⟨i, hi, hs⟩ := envelope_admitted hv y (m := m + 1) ⟨u, h⟩
    refine ⟨i, hi, hs, ?_⟩
    cases hev : r.2.events[m]? with
    | none =>
      obtain ⟨h1, -⟩ := atCut_succ_other (r := r) y (i := m) (fun ev h => by simp [hev] at h)
      rw [h1] at h; exact absurd h hm
    | some ev =>
      have hml : m < r.2.events.length := (List.getElem?_eq_some_iff.mp hev).1
      rcases (envelope_step r.2 hv y m hml).2 _ h with h' | h'
      · exact absurd h' hm
      · have hu : u = evtTime r m := h'
        rw [hu]
        exact evtTime_le_evtTime hv (by omega) hml

/-- **`resolvedAtProposal` at a deadline cast, from the AC service.** A FULL name the cast
input's frozen view supports has its binding envelope stamped before the freeze; the voter
admitted it by then (`envelope_admitted_stamped`), so it reached the proposer, ready at its
proposal, before the proposal (`envelope_held_of_service`), and the proposal's read state
keeps it (`proposalRead_receipts`). The rest is the shared earlier tree
(`resolvedAtProposal_of_shared`). -/
theorem resolvedAtProposal_of_relayAt (hv : (epbsSystem ep V).Valid r) {g : Time}
    {s i j : Nat} {Q : Beacon (Fintype.card V)}
    (hQ : Proposed ep r i Q) (hs : Q.slot = s + 1)
    (hready : ReadyRead ep r (r.2.key Q.proposer) (evtTime r i))
    (hrelay : EnvelopeRelayAt r g (r.2.key Q.proposer) i) (hg : g ≤ 4 * r.1.ΔAC * s)
    {p : Tally (Fintype.card V)}
    {y : V} {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r y j)
    {h : HeadVote (Fintype.card V)} (hh : q.emittedHead = some h)
    (hy : r.2.point.HonestAt y q.time)
    {A : State (Fintype.card V)}
    (hAenv : ∀ x ∈ A.envelopes, x ∈ (Reads.atCut r y (j + 1)).node.ac.envelopes)
    (hroot : ∀ B t, (B, t) ∈ A.blocks → ∀ D ∈ q.frame.tree, D.root = B.root → D = B)
    {Φ : Frame (Fintype.card V)}
    (hd : p.heads = (eraseState (proposalRead ep r i (r.2.key Q.proposer)
      (4 * r.1.ΔAC * (s + 1 : Nat))).node.ac).headView Φ s ⊤)
    {F : Time} {v : HeadVote (Fintype.card V)}
    (hv' : v ∈ (A.headView q.frame s (Goldilocks.AC.ETime.of F)).support)
    (hheld : v ∈ p.heads.held)
    (hmem : ∀ B ∈ q.frame.tree, B.root = v.target.root → B.slot ≤ s → B ∈ Φ.tree)
    (hBlocks : ∀ B ∈ Φ.tree, ∃ t, (B, t) ∈ (eraseState (proposalRead ep r i (r.2.key Q.proposer)
      (4 * r.1.ΔAC * (s + 1 : Nat))).node.ac).blocks)
    (hF : F ≤ 4 * r.1.ΔAC * s + 3 * r.1.ΔAC) : v ∈ p.heads.support := by
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hl := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  have hil : i < r.2.events.length := (List.getElem?_eq_some_iff.mp hQ.1).1
  have hit : evtTime r i = 4 * r.1.ΔAC * Q.slot := by
    simp only [evtTime, Model.Run.cutTime, hQ.1]
    rfl
  rw [hs] at hit
  obtain ⟨-, hjt, -, -⟩ := head_cast_sends hv hq hh
  obtain ⟨e0, he0, -⟩ := cast_event r hv hq hh
  have hjl : j < r.2.events.length := (List.getElem?_eq_some_iff.mp he0).1
  -- the proposer's restarts are before its awake window
  have hrs : ∀ k ≤ i, RestartAt r (r.2.key Q.proposer) k →
      evtTime r k ≤ max 0 (evtTime r i - 19 * r.1.ΔAC) := fun k hk hR =>
    ready_restart_le hv hready hR (evtTime_le_evtTime hv hk hil)
  have hP0 : (0 : Time) ≤ 4 * r.1.ΔAC * (s + 1 : Nat) := by positivity
  refine resolvedAtProposal_of_shared hd hv' hheld hmem
    (fun v _ B u hB hBr C hC hCr => hroot B u hB C hC (hCr.trans hBr.symm)) hBlocks ?_
  intro _ _ _ E u hEu hu
  have hu' : u < F := by
    simpa [Goldilocks.AC.ETime.of] using hu
  obtain ⟨k, hk, hsend, hku⟩ := envelope_admitted_stamped hv y (hAenv _ hEu)
  have hkj : evtTime r k ≤ q.time := by
    rw [← hjt]; exact evtTime_le_evtTime hv (by omega) hjl
  have hyk : r.2.point.HonestAt y (evtTime r k) :=
    fun hf => hy (r.2.point.faultyAt_mono hkj hf)
  have hk0 : 0 ≤ evtTime r k :=
    hl.cutTime_mono 0 (k + 1) (Nat.zero_le _)
      (Nat.succ_le_of_lt (lt_of_lt_of_le hk (Nat.succ_le_of_lt hjl)))
  have hit' : evtTime r i = 4 * r.1.ΔAC * s + 4 * r.1.ΔAC := by rw [hit]; push_cast; ring
  have hdk := deadline_le (r := r) (y := r.2.key Q.proposer) (k := i) (τ := max (evtTime r k) g)
    (δ := r.1.ΔAC) hrs
  have hdi : deadline r (r.2.key Q.proposer) i (max (evtTime r k) g) r.1.ΔAC ≤ evtTime r i := by
    refine hdk.trans ?_
    have : max (max (evtTime r k) g) (max 0 (evtTime r i - 19 * r.1.ΔAC)) ≤ 4 * r.1.ΔAC * s +
        3 * r.1.ΔAC := by
      exact max_le (max_le (by linarith) (by linarith)) (max_le (by positivity) (by linarith))
    linarith
  obtain ⟨w, hw⟩ := hrelay _ _ _ hyk hsend hk0 hdi
  exact ⟨w, (proposalRead_receipts hv _ i hP0).2 _ hw⟩

theorem resolvedAtProposal_of_service (hv : (epbsSystem ep V).Valid r) {b : Time}
    (hsvc : ACServiceBefore r b) {s i j : Nat} {Q : Beacon (Fintype.card V)}
    (hQ : Proposed ep r i Q) (hs : Q.slot = s + 1)
    (hready : ReadyRead ep r (r.2.key Q.proposer) (evtTime r i)) (hb : evtTime r i ≤ b)
    {p : Tally (Fintype.card V)} (hp : p ∈ Reads.talliesAt r (r.2.key Q.proposer) i)
    {y : V} {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r y j)
    {h : HeadVote (Fintype.card V)} (hh : q.emittedHead = some h)
    (hy : r.2.point.HonestAt y q.time)
    {A : State (Fintype.card V)}
    (hAenv : ∀ x ∈ A.envelopes, x ∈ (Reads.atCut r y (j + 1)).node.ac.envelopes)
    (hroot : ∀ B t, (B, t) ∈ A.blocks → ∀ D ∈ q.frame.tree, D.root = B.root → D = B)
    {Φ : Frame (Fintype.card V)}
    (hd : p.heads = (eraseState (proposalRead ep r i (r.2.key Q.proposer)
      (4 * r.1.ΔAC * (s + 1 : Nat))).node.ac).headView Φ s ⊤)
    {F : Time} {v : HeadVote (Fintype.card V)}
    (hv' : v ∈ (A.headView q.frame s (Goldilocks.AC.ETime.of F)).support)
    (hheld : v ∈ p.heads.held)
    (hmem : ∀ B ∈ q.frame.tree, B.root = v.target.root → B.slot ≤ s → B ∈ Φ.tree)
    (hBlocks : ∀ B ∈ Φ.tree, ∃ t, (B, t) ∈ (eraseState (proposalRead ep r i (r.2.key Q.proposer)
      (4 * r.1.ΔAC * (s + 1 : Nat))).node.ac).blocks)
    (hF : F ≤ 4 * r.1.ΔAC * s + 3 * r.1.ΔAC) : v ∈ p.heads.support := by
  obtain ⟨idx, e, he, hqe⟩ := (mem_talliesAt_iff hv).mp hp
  obtain ⟨ℓ, hℓ⟩ := tallyDelta_ac he hqe
  exact resolvedAtProposal_of_relayAt hv hQ hs hready
    (envelopeRelayAt_of_service hv hsvc hready.2.2.1 ⟨idx, e, ℓ, he, hℓ⟩ hb)
    (mul_nonneg (mul_nonneg (by decide) r.1.ΔAC_pos.le) (by positivity))
    hq hh hy hAenv hroot hd hv' hheld hmem hBlocks hF

/-- **Earlier HEAD transport at a deadline cast, from the AC service.** `backed` from the HEAD
relay row (`headRelayRow_of_service`); `resolvedAtCast` over the shared earlier tree, with the
proposer's envelopes, admitted by its proposal, relayed to the cast (`transport_envelopes`);
`resolvedAtProposal` stays an explicit premise (`resolvedAtProposal_of_shared` reduces it). -/
theorem earlierHeadTransport_of_service (hv : (epbsSystem ep V).Valid r) {b : Time}
    (hsvc : ACServiceBefore r b)
    {s i j : Nat} {Q : Beacon (Fintype.card V)} (hQ : Proposed ep r i Q) (hs : Q.slot = s + 1)
    {p : Tally (Fintype.card V)}
    (hrecv : ∀ v ∈ p.heads.held, v.slot = s ∧
      ∃ k < i, SendOrAdmitAt r (r.2.key Q.proposer) k (.head v))
    {y : V} {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r y j)
    {h : HeadVote (Fintype.card V)} (hh : q.emittedHead = some h) (hhs : h.slot = s + 1)
    (hy : r.2.point.HonestAt y q.time)
    (hhon : r.2.point.HonestAt (r.2.key Q.proposer) q.time)
    (hdl : q.time = 4 * r.1.ΔAC * (s + 1 : Nat) + r.1.ΔAC) (hb : q.time ≤ b)
    {A : State (Fintype.card V)} (hA : (Reads.atCut r y j).node.ac.heads ⊆ A.heads)
    (hAenv : ∀ x ∈ (Reads.atCut r y j).node.ac.envelopes, x ∈ A.envelopes)
    (hAblocks : ∀ B ∈ q.frame.tree, ∃ t, (B, t) ∈ A.blocks)
    {P : State (Fintype.card V)} {Φ : Frame (Fintype.card V)} (hd : p.heads = P.headView Φ s ⊤)
    (hTree : {B ∈ Φ.tree | B.slot ≤ s} = {B ∈ q.frame.tree | B.slot ≤ s})
    (hroot : ∀ v ∈ p.heads.support, ∀ B u, (B, u) ∈ P.blocks → B.root = v.target.root →
      ∀ C ∈ Φ.tree, C.root = v.target.root → C = B)
    (hPenv : ∀ E u, (E, u) ∈ P.envelopes →
      ∃ k ≤ i, SendOrAdmitAt r (r.2.key Q.proposer) k (.envelope E))
    {freeze : Goldilocks.AC.ETime}
    (hprop : ∀ v ∈ (A.headView q.frame s freeze).support, v ∈ p.heads.held →
      v ∈ p.heads.support) :
    EarlierHeadTransport p q A s freeze :=
  earlierHeadTransport_of_deadline hv (headRelayRow_of_service hv hsvc)
    (by have := r.1.ΔAC_pos; positivity) hQ hs
    hrecv hq hh hhs hy hhon hdl hb hA
    (fun _ hvs => resolvedAtCast_of_shared hd hvs
      (fun _ hB _ hs => mem_of_earlier_tree_eq hTree hB hs) hroot hAblocks fun _ _ _ E u hE =>
      transport_envelopes hv hsvc hQ hs (hPenv E u hE) hq hh hhs hy hhon hdl hb hAenv)
    hprop

/-- **Earlier HEAD transport at a deadline cast, all three fields from the AC service**: the
proposer's tally reads the proposal's read state over a tree shared with the cast frame below
the slot; `resolvedAtProposal` from `resolvedAtProposal_of_service`; the proposer's envelopes
were admitted by its proposal (`proposalRead_envelope_admitted`). -/
theorem earlierHeadTransport_of_service_read (hv : (epbsSystem ep V).Valid r) {b : Time}
    (hsvc : ACServiceBefore r b)
    {s i j : Nat} {Q : Beacon (Fintype.card V)} (hQ : Proposed ep r i Q) (hs : Q.slot = s + 1)
    (hready : ReadyRead ep r (r.2.key Q.proposer) (evtTime r i))
    {p : Tally (Fintype.card V)} (hp : p ∈ Reads.talliesAt r (r.2.key Q.proposer) i)
    (hrecv : ∀ v ∈ p.heads.held, v.slot = s ∧
      ∃ k < i, SendOrAdmitAt r (r.2.key Q.proposer) k (.head v))
    {y : V} {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r y j)
    {h : HeadVote (Fintype.card V)} (hh : q.emittedHead = some h) (hhs : h.slot = s + 1)
    (hy : r.2.point.HonestAt y q.time)
    (hhon : r.2.point.HonestAt (r.2.key Q.proposer) q.time)
    (hdl : q.time = 4 * r.1.ΔAC * (s + 1 : Nat) + r.1.ΔAC) (hb : q.time ≤ b)
    {A : State (Fintype.card V)} (hA : (Reads.atCut r y j).node.ac.heads ⊆ A.heads)
    (hAenv : ∀ x ∈ (Reads.atCut r y j).node.ac.envelopes, x ∈ A.envelopes)
    (hAenv' : ∀ x ∈ A.envelopes, x ∈ (Reads.atCut r y (j + 1)).node.ac.envelopes)
    (hAblocks : ∀ B ∈ q.frame.tree, ∃ t, (B, t) ∈ A.blocks)
    (hAroot : ∀ B t, (B, t) ∈ A.blocks → ∀ D ∈ q.frame.tree, D.root = B.root → D = B)
    {Φ : Frame (Fintype.card V)}
    (hd : p.heads = (eraseState (proposalRead ep r i (r.2.key Q.proposer)
      (4 * r.1.ΔAC * (s + 1 : Nat))).node.ac).headView Φ s ⊤)
    (hTree : {B ∈ Φ.tree | B.slot ≤ s} = {B ∈ q.frame.tree | B.slot ≤ s})
    (hroot : ∀ v ∈ p.heads.support, ∀ B u, (B, u) ∈ (eraseState (proposalRead ep r i
      (r.2.key Q.proposer) (4 * r.1.ΔAC * (s + 1 : Nat))).node.ac).blocks →
      B.root = v.target.root → ∀ C ∈ Φ.tree, C.root = v.target.root → C = B)
    (hPblocks : ∀ B ∈ Φ.tree, ∃ t, (B, t) ∈ (eraseState (proposalRead ep r i
      (r.2.key Q.proposer) (4 * r.1.ΔAC * (s + 1 : Nat))).node.ac).blocks)
    {F : Time} (hF : F ≤ 4 * r.1.ΔAC * s + 3 * r.1.ΔAC) :
    EarlierHeadTransport p q A s (Goldilocks.AC.ETime.of F) := by
  have hPenv : ∀ E u, (E, u) ∈ (eraseState (proposalRead ep r i (r.2.key Q.proposer)
      (4 * r.1.ΔAC * (s + 1 : Nat))).node.ac).envelopes →
      ∃ k ≤ i, SendOrAdmitAt r (r.2.key Q.proposer) k (.envelope E) := by
    intro E u hE
    have he : r.2.events[i]? = some (.tick (r.2.key Q.proposer) (4 * r.1.ΔAC * (s + 1 : Nat))) := by
      rw [← hs]; exact hQ.1
    exact proposalRead_envelope_admitted hv he hE
  have hbi : evtTime r i ≤ b := by
    have hit : evtTime r i = 4 * r.1.ΔAC * Q.slot := by
      simp only [evtTime, Model.Run.cutTime, hQ.1]
      rfl
    have hΔ := r.1.ΔAC_pos
    rw [hit, hs]; rw [hdl] at hb; push_cast at hb ⊢; linarith
  exact earlierHeadTransport_of_service hv hsvc hQ hs hrecv hq hh hhs hy hhon hdl hb hA hAenv
    hAblocks hd hTree hroot hPenv
    (fun v hv' hheld => resolvedAtProposal_of_service hv hsvc hQ hs hready hbi hp hq hh hy hAenv'
      hAroot hd hv' hheld (fun _ hB _ hs => mem_of_earlier_tree_eq hTree.symm hB hs) hPblocks hF)

end Consensus.EpbsGoldilocks

end
