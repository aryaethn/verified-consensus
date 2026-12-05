module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.SplitDomain
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.NetService
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Protocol
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.PayloadReady
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The proposer's readiness of a rival FULL edge

The rival-FULL premise `hSplitF` of `walk_eq_pending_of_proposer_comparisons` (a cast-domain
FULL rival `⟨B, FULL⟩` that passes the replay's gate is in the proposer's domain) from
`splitF_of_frames_gated` and the proposer's readiness of `B` at its read at `ts(k+1)`.

Readiness comes from a *payload sample* of `B` by `T₀ = ts(k) + 2Δ` (`PayloadSample`): an
envelope binding `B` sent or admitted by an honest node by `T₀`, with `B`'s payload available by
`T₀`. The relay and sampling deadline `max (ts k) (T₀ + Δ) + Δ` is then exactly the proposer's
slot start `ts(k+1)`, which `proposalRead_payload_ready` allows (a non-strict bound). -/

public section

namespace Consensus.EpbsGoldilocks

open Family

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- A sample of `b`'s payload by `T₀`: an honest node sends or admits an envelope binding `b` at
an event by `T₀`, and `b`'s payload is available by `T₀`. -/
def PayloadSample (r : (epbsSystem ep V).Run) (avail : PayloadId → Time → Prop)
    (b : Beacon (Fintype.card V)) (T₀ : Time) : Prop :=
  ∃ (P : Envelope (Fintype.card V)) (x : V) (j : Nat) (u : Time), P.Binds b id ∧
    SendOrAdmitAt r x j (.envelope P) ∧ r.2.point.HonestAt x (evtTime r j) ∧
    evtTime r j ≤ T₀ ∧ avail (payloadId b) u ∧ u ≤ T₀

theorem payloadSample_iff {avail : PayloadId → Time → Prop} {b : Beacon (Fintype.card V)}
    {T₀ : Time} : PayloadSample r avail b T₀ ↔
      ∃ (P : Envelope (Fintype.card V)) (x : V) (j : Nat) (u : Time), P.Binds b id ∧
        SendOrAdmitAt r x j (.envelope P) ∧ r.2.point.HonestAt x (evtTime r j) ∧
        evtTime r j ≤ T₀ ∧ avail (payloadId b) u ∧ u ≤ T₀ := Iff.rfl

/-- **A payload sampled by `ts(k) + 2Δ` is ready at the slot-`k+1` proposal's read.** The
proposer is honest at its tick (within the service horizon `z`), awake on `[ts k, ts(k+1)]`,
and restarts only by `ts(k) + 2Δ`; the GST is at most `ts(k) + 2Δ`. -/
theorem proposalRead_ready_of_sample (hv : (epbsSystem ep V).Valid r)
    {avail : PayloadId → Time → Prop} (hS : ServiceR r avail) {g z : Time}
    (hnet : NetService r g z) {i k : Nat} {C : Beacon (Fintype.card V)}
    (hC : Proposed ep r i C) (hCs : C.slot = k + 1)
    (hy : r.2.point.HonestAt (r.2.key C.proposer) (evtTime r i)) (hz : evtTime r i ≤ z)
    (hg : g ≤ 4 * r.1.ΔAC * k + 2 * r.1.ΔAC)
    (hrs : ∀ k' ≤ i, RestartAt r (r.2.key C.proposer) k' →
      evtTime r k' ≤ 4 * r.1.ΔAC * k + 2 * r.1.ΔAC)
    (hAwake : r.2.point.AwakeOnClosed (r.2.key C.proposer) (4 * r.1.ΔAC * k)
      (4 * r.1.ΔAC * (k + 1 : Nat)))
    {b : Beacon (Fintype.card V)} (hb : PayloadSample r avail b (4 * r.1.ΔAC * k + 2 * r.1.ΔAC)) :
    let L := proposalRead ep r i (r.2.key C.proposer) (4 * r.1.ΔAC * (k + 1 : Nat))
    ReadyPayload b L.node.ac.holds L.node.ac.sampled id := by
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  obtain ⟨P, x, j, u, hP, hs, hx, hjT, hav, hu⟩ := hb
  have hpos : 0 < C.slot := by omega
  have hti : evtTime r i = 4 * r.1.ΔAC * C.slot := evtTime_of hC.1
  have hil : i < r.2.events.length := (List.getElem?_eq_some_iff.mp hC.1).1
  have hiH : evtTime r i ≤ r.2.horizon := by
    rw [evtTime_of hC.1]
    exact (hv.in_horizon _ (List.mem_of_getElem? hC.1)).2
  have hk0 : (0 : Time) ≤ 4 * r.1.ΔAC * k :=
    Int.mul_nonneg (Int.mul_nonneg (by decide) hΔ.le) (Int.natCast_nonneg _)
  have hcast : (4 * r.1.ΔAC * C.slot : Time) = 4 * r.1.ΔAC * k + 4 * r.1.ΔAC := by
    rw [hCs]; push_cast; ring
  have hcast' : (4 * r.1.ΔAC * (k + 1 : Nat) : Time) = 4 * r.1.ΔAC * C.slot := by rw [hCs]
  have hd : max (4 * r.1.ΔAC * k) (4 * r.1.ΔAC * k + 2 * r.1.ΔAC + r.1.ΔAC) + r.1.ΔAC =
      4 * r.1.ΔAC * C.slot := by
    rw [max_eq_right (by linarith), hcast]; ring
  have h := proposalRead_payload_ready hv hS hnet hC hpos hy (Family.tick_isCall hv hC.1) hz hP hs
    hx hjT hav hu hg hrs hk0 hd.le (hd ▸ hti ▸ hiH) (hd ▸ hti ▸ hy)
    (by rw [hd, ← hcast']; exact hAwake)
  change ReadyPayload b
    (proposalRead ep r i (r.2.key C.proposer) (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac.holds
    (proposalRead ep r i (r.2.key C.proposer) (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac.sampled id
  rw [hcast']
  exact h

/-- **The rival-FULL premise from payload samples.** For the replay's walk inputs (`hP`, `hA`,
their domains, and the frame facts of `splitF_of_frames_gated`), with the proposer's recorded
state `P` its read at its slot-`k+1` proposal `C` and the run-level facts of
`proposalRead_ready_of_sample`: every cast-domain FULL rival `⟨B, FULL⟩` on `Q`'s ancestry that
passes a gate `G` whose beacons have a payload sample by `ts(k) + 2Δ` is in the proposer's
domain. With `G B` the replay's direct-majority-or-older-FULL premise this is `hSplitF`
verbatim. -/
theorem splitF_of_samples (hv : (epbsSystem ep V).Valid r)
    {avail : PayloadId → Time → Prop} (hS : ServiceR r avail) {g z : Time}
    (hnet : NetService r g z) {i k : Nat} {C : Beacon (Fintype.card V)}
    (hC : Proposed ep r i C) (hCs : C.slot = k + 1)
    (hy : r.2.point.HonestAt (r.2.key C.proposer) (evtTime r i)) (hz : evtTime r i ≤ z)
    (hg : g ≤ 4 * r.1.ΔAC * k + 2 * r.1.ΔAC)
    (hrs : ∀ k' ≤ i, RestartAt r (r.2.key C.proposer) k' →
      evtTime r k' ≤ 4 * r.1.ΔAC * k + 2 * r.1.ΔAC)
    (hAwake : r.2.point.AwakeOnClosed (r.2.key C.proposer) (4 * r.1.ΔAC * k)
      (4 * r.1.ΔAC * (k + 1 : Nat)))
    {L : Family.Local ep (Model.pubOf r.1)} {p q : Tally (Family.params L).n}
    {P A : State (Family.params L).n}
    (hPread : P = eraseState (proposalRead ep r i (r.2.key C.proposer)
      (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac)
    (hP : WalkInput (Family.params L) p true P) (hA : WalkInput (Family.params L) q false A)
    {ap aq : Node} {dp dq : Node → Prop} (hp : p.walkDomain = some (ap, dp))
    (hq : q.walkDomain = some (aq, dq)) {Q : Beacon (Family.params L).n} (hQ : Q ∈ q.frame.tree)
    (hRoot : Set.InjOn (fun B : Beacon (Family.params L).n => B.root) q.frame.tree)
    (hCastBound : BoundTree q.frame.tree)
    (hRooted : ∀ X ∈ p.frame.tree, p.frame.Anc p.frame.F X)
    (hTree : {X ∈ p.frame.tree | X.slot ≤ k} = {X ∈ q.frame.tree | X.slot ≤ k})
    (hViable : ∀ X ∈ q.frame.tree, X.slot ≤ k → (X ∈ q.frame.viableHeads ↔ X ∈ p.frame.viableHeads))
    (hSlots : ∀ X ∈ q.frame.tree, X.slot ≤ k + 1)
    (hUnique : ∀ X ∈ q.frame.tree, X.slot = k + 1 → X = Q) (G : Beacon (Family.params L).n → Prop)
    (hSample : ∀ B ∈ q.frame.tree, G B →
      PayloadSample r avail B (4 * r.1.ΔAC * k + 2 * r.1.ΔAC)) :
    ∀ B C, B ∈ q.frame.tree → C ∈ q.frame.tree → ChildBinds B C .empty →
      Extends q.frame ap ⟨B.root, .empty⟩ → Extends q.frame ⟨C.root, .pending⟩ ⟨Q.root, .pending⟩ →
      dq ⟨B.root, .full⟩ → G B → dp ⟨B.root, .full⟩ := by
  refine splitF_of_frames_gated hP hA hp hq hQ hRoot hCastBound hRooted hTree hViable hSlots
    hUnique G fun B _ hB _ _ _ _ hG => ?_
  have h := proposalRead_ready_of_sample hv hS hnet hC hCs hy hz hg hrs hAwake (hSample B hB hG)
  subst hPread
  exact h

section Count

variable {n : Nat}

/-- **A PTC count with a direct majority has an honest YES seat.** If every seat of `H` takes part
in the count, every participant is a committee seat of `Cm`, and the committee seats outside
`H` are at most as many as `H`, then a direct majority (more than half the participants YES) has a
YES seat in `H`. -/
theorem honest_yes_seat (pool : PtcPool n) (slot : Nat) (yes : Sample) (cut : Time) (fb : Bool)
    (H Cm : Finset (Fin n)) (hpart : ∀ k ∈ H, (ptcSeat pool slot yes k cut false fb).isSome)
    (hin : ∀ k, (ptcSeat pool slot yes k cut false fb).isSome → k ∈ Cm)
    (hmaj : (Cm \ H).card ≤ H.card)
    (hdm : (ptcCount pool slot yes cut false fb).participants.card <
      2 * (ptcCount pool slot yes cut false fb).yes) :
    ∃ k ∈ H, ptcSeat pool slot yes k cut false fb = some true := by
  classical
  by_contra hno
  simp only [not_exists, not_and] at hno
  let seat := fun k => ptcSeat pool slot yes k cut false fb
  let Pt := Finset.univ.filter fun k => (seat k).isSome
  let Y := Finset.univ.filter fun k => seat k = some true
  change Pt.card < 2 * Y.card at hdm
  have hY : Y ⊆ Cm \ H := fun k hk => by
    have hk' : seat k = some true := (Finset.mem_filter.mp hk).2
    refine Finset.mem_sdiff.mpr ⟨hin k (Option.isSome_iff_exists.mpr ⟨true, hk'⟩),
      fun hkH => hno k hkH hk'⟩
  have hdisj : Disjoint H Y := Finset.disjoint_left.mpr fun k hkH hkY =>
    hno k hkH (Finset.mem_filter.mp hkY).2
  have hsub : H ∪ Y ⊆ Pt := fun k hk => by
    rcases Finset.mem_union.mp hk with hk | hk
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpart k hk⟩
    · have hk' : seat k = some true := (Finset.mem_filter.mp hk).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Option.isSome_iff_exists.mpr ⟨true, hk'⟩⟩
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj] at h1
  have h2 := Finset.card_le_card hY
  omega

/-- **A YES seat of a signer with one ballot of the slot holds a YES ballot.** -/
theorem yes_entry_of_seat {pool : PtcPool n} {slot : Nat} {yes : Sample} {k : Fin n} {cut : Time}
    {fb : Bool} (huniq : ∀ a ∈ pool, ∀ b ∈ pool, a.1.slot = slot → b.1.slot = slot →
      a.1.signer = k → b.1.signer = k → a.1 = b.1)
    (h : ptcSeat pool slot yes k cut false fb = some true) :
    ∃ e ∈ pool, e.1.slot = slot ∧ e.1.signer = k ∧ e.1.target = yes := by
  classical
  let own := pool.filter fun e => e.1.slot == slot && e.1.signer == k
  have hown : ∀ e ∈ own, e ∈ pool ∧ e.1.slot = slot ∧ e.1.signer = k := fun e he => by
    obtain ⟨hp, hc⟩ := List.mem_filter.mp he
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    exact ⟨hp, hc⟩
  have hpair : ¬ (own.map Prod.fst).eraseDups.length > 1 := by
    have hsub : ∀ x ∈ own.map Prod.fst, ∀ y ∈ own.map Prod.fst, x = y := by
      intro x hx y hy
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
      obtain ⟨ha1, ha2, ha3⟩ := hown a ha
      obtain ⟨hb1, hb2, hb3⟩ := hown b hb
      exact huniq a ha1 b hb1 ha2 hb2 ha3 hb3
    generalize own.map Prod.fst = l at hsub
    cases l with
    | nil => simp
    | cons a as =>
      rw [List.eraseDups_cons]
      have : as.filter (fun b => !b == a) = [] := List.filter_eq_nil_iff.mpr fun b hb => by
        simp [hsub b (List.mem_cons_of_mem _ hb) a List.mem_cons_self]
      rw [this]
      simp
  unfold ptcSeat at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  split at h
  · split at h
    · rename_i hc
      rcases hc with hc | hc
      · obtain ⟨e, he, hy⟩ := List.any_eq_true.mp hc
        obtain ⟨hp, hs, hk⟩ := hown e he
        exact ⟨e, hp, hs, hk, beq_iff_eq.mp hy⟩
      · exact (hpair (by simpa using hc)).elim
    · split at h <;> simp at h
  · split at h
    · simp at h
    · split at h
      · rename_i hc hcut
        obtain ⟨e, he, -⟩ := List.any_eq_true.mp hcut
        obtain ⟨hp, hs, hk⟩ := hown e he
        refine ⟨e, hp, hs, hk, ?_⟩
        by_contra hne
        exact hc (Or.inl (List.any_eq_true.mpr ⟨e, he, by simpa using hne⟩))
      · simp at h

/-- **A participating seat has a pooled ballot of the slot.** -/
theorem own_of_seat_isSome {pool : PtcPool n} {slot : Nat} {yes : Sample} {k : Fin n}
    {cut : Time} {fb : Bool} (h : (ptcSeat pool slot yes k cut false fb).isSome) :
    ∃ e ∈ pool, e.1.slot = slot ∧ e.1.signer = k := by
  classical
  have hne : (pool.filter fun e => e.1.slot == slot && e.1.signer == k) ≠ [] := by
    intro he
    unfold ptcSeat at h
    simp only [he, List.any_nil, List.map_nil, List.eraseDups_nil, List.length_nil,
      Bool.false_eq_true, ↓reduceIte] at h
    revert h
    split <;> simp
  obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ hne
  obtain ⟨hp, hc⟩ := List.mem_filter.mp he
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  exact ⟨e, hp, hc⟩

/-- **A direct majority at a split has an honest YES ballot.** For the caster's split count of
`B` at slot `s` (`AC.splitCount`, cut at the freeze of `s`): if every seat of `H` takes part,
every participant is in `Cm`, `Cm \ H` is at most `H`, and each seat of `H` has at most one
ballot of `B`'s slot in the pool, then a direct majority for `B`'s FULL sample has a seat of `H`
with a pooled ballot of `B`'s slot naming that sample. -/
theorem honest_yes_of_directMajority {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {s : Nat} {B : Beacon sp.n} (H Cm : Finset (Fin sp.n))
    (hpart : ∀ k ∈ H, ∀ fb, (ptcSeat A.ptc B.slot ⟨B.root, B.acPayload.bid.digest, true⟩ k
      (Goldilocks.AC.freeze sp s) false fb).isSome)
    (hin : ∀ k fb, (ptcSeat A.ptc B.slot ⟨B.root, B.acPayload.bid.digest, true⟩ k
      (Goldilocks.AC.freeze sp s) false fb).isSome → k ∈ Cm)
    (hmaj : (Cm \ H).card ≤ H.card)
    (huniq : ∀ k ∈ H, ∀ a ∈ A.ptc, ∀ b ∈ A.ptc, a.1.slot = B.slot → b.1.slot = B.slot →
      a.1.signer = k → b.1.signer = k → a.1 = b.1)
    (hdm : directMajority B (AC.splitCount sp A Φ s false B)) :
    ∃ k ∈ H, ∃ e ∈ A.ptc, e.1.slot = B.slot ∧ e.1.signer = k ∧
      e.1.target = ⟨B.root, B.acPayload.bid.digest, true⟩ := by
  classical
  unfold directMajority AC.splitCount PtcCount.score at hdm
  split at hdm
  swap
  · exact absurd rfl ‹_›
  obtain ⟨k, hk, hs⟩ := honest_yes_seat _ _ _ _ _ H Cm (fun k hk => hpart k hk _)
    (fun k hk => hin k _ hk) hmaj hdm
  exact ⟨k, hk, yes_entry_of_seat (huniq k hk) hs⟩

end Count

end Consensus.EpbsGoldilocks

end
