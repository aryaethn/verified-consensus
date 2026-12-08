module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Relayed
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.SplitDomain
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.NetService
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Protocol
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.PayloadReady
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.PtcRelayRun
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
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
    {avail : PayloadId → Time → Prop} (hS : SampleService r avail) {g z : Time}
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
    {avail : PayloadId → Time → Prop} (hS : SampleService r avail) {g z : Time}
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

section Fresh

/-- **A cast-domain node passes the voter's fresh-FULL gate, or the EMPTY-not-viable exception.**
For the HEAD cast walk (a voter, not at the PTC tick), every node of its domain satisfies
`freshFullReady` at the cast's slot, or is a FULL node whose EMPTY sibling is outside the domain
over the walk's selected tree (`d.dom`). -/
theorem freshFullReady_of_walkInput {sp : Goldilocks.AC.ACParams} {q : Tally sp.n}
    {A : State sp.n} (hA : WalkInput sp q false A) {a : Node} {d : Node → Prop}
    (hq : q.walkDomain = some (a, d)) {x : Node} (hx : d x) :
    AC.freshFullReady sp A q.frame (sp.slot q.time) x ∨ (x.status = .full ∧
      ¬ AC.domain sp A q.frame (AC.walk sp A q.frame q.time false).2.2.dom ⟨x.root, .empty⟩) := by
  have h1 : (AC.walk sp A q.frame q.time false).1.tallies.head?.bind Tally.walkDomain =
      some (a, d) := by rw [show _ = _ from hA]; exact hq
  simp only [AC.walk, List.head?_cons, Option.bind_some, Option.some.injEq,
    Prod.mk.injEq] at h1
  obtain ⟨-, rfl⟩ := h1
  obtain ⟨-, h⟩ := hx
  simp only [Bool.false_eq_true, false_or] at h
  rcases h with h | ⟨-, hf, hn⟩
  · exact Or.inl h
  · exact Or.inr ⟨hf, by simpa [AC.walk] using hn⟩

/-- **An EMPTY binding by a viable current-slot child is in the voter walk's selected domain.**
The selected tree contains every ancestor of a current-slot block, so `⟨B, EMPTY⟩` is in the
domain over it when its binding child `C` is a viable head of the cast's slot. -/
theorem empty_domain_of_viable_child {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} {B C : Beacon sp.n} (hB : B ∈ Φ.tree) (hC : C ∈ Φ.tree)
    (hBC : ChildBinds B C .empty) (hCs : C.slot = sp.slot t) (hCv : C ∈ Φ.viableHeads)
    (hFB : Φ.Anc Φ.F B) :
    AC.domain sp A Φ (AC.walk sp A Φ t false).2.2.dom ⟨B.root, .empty⟩ := by
  classical
  have hBCa : Φ.Anc B C := Relation.ReflTransGen.single ⟨hB, hC, hBC.1⟩
  have generic : ∀ S : Set (Beacon sp.n), B ∈ S → C ∈ S → AC.domain sp A Φ S ⟨B.root, .empty⟩ := by
    intro S hBS hCS
    have hBv : B ∈ Φ.viableTree S := ⟨hBS, hFB, C, hCS, hCv, hBCa⟩
    have hCv' : C ∈ Φ.viableTree S := ⟨hCS, hFB.trans hBCa, C, hCS, hCv, .refl⟩
    exact ⟨B, hBv, rfl, Or.inr ⟨fun h => (by cases h), Or.inr ⟨C, hCv', hBC⟩⟩⟩
  simp only [AC.walk]
  split
  · exact generic _ hB hC
  · exact generic _ ⟨hB, Or.inr ⟨C, hC, hCs, hBCa⟩⟩ ⟨hC, Or.inr ⟨C, hC, hCs, .refl⟩⟩

/-- **No proposal binds a fresh rival FULL.** With `Q` the only beacon of slot `k + 1` in the
frame and `B` of slot `k` bound EMPTY by a child `C`, no unique slot-`k+1` proposal binds `B`
FULL: that proposal and `C` are both `Q`. -/
theorem not_fullBound_of_empty_child {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {k : Nat} {Q B C : Beacon sp.n} (hBs : B.slot = k) (hC : C ∈ Φ.tree)
    (hBC : ChildBinds B C .empty) (hSlots : ∀ X ∈ Φ.tree, X.slot ≤ k + 1)
    (hUnique : ∀ X ∈ Φ.tree, X.slot = k + 1 → X = Q) : ¬ AC.fullBound sp A Φ (k + 1) B := by
  rintro ⟨C', ⟨hC', hC's, -⟩, hfull⟩
  have hCs : C.slot = k + 1 := le_antisymm (hSlots C hC) (by have := hBC.2.1; omega)
  obtain rfl := hUnique C' hC' hC's
  obtain rfl := hUnique C hC hCs
  have h1 := hBC.2.2
  have h2 := hfull.2.2
  simp only at h1 h2
  rw [h1] at h2
  cases h2

end Fresh

section Stamp

variable {sp : Goldilocks.AC.ACParams}

/-- A non-restart AC call adds only envelope receipts stamped at the call. -/
private theorem env_step_stamp (A : State sp.n) (Φ : Frame sp.n) (t : Time) (i : Fin sp.n)
    (call : (epbsAC sp).Call) (hc : call ≠ .restart) :
    ∀ x ∈ ((epbsAC sp).step i A Φ t call).1.envelopes, x ∈ A.envelopes ∨ x.2 = t := by
  classical
  have hE : (eraseState A).envelopes = A.envelopes := rfl
  cases call with
  | tick =>
    intro x hx
    change x ∈ (AC.tick sp (eraseState A) (eraseFrame Φ) t i).1.envelopes at hx
    rw [tick_envelopes] at hx
    exact Or.inl hx
  | proposal =>
    intro x hx
    change x ∈ (AC.proposal sp (eraseState A) (eraseFrame Φ) t).1.envelopes at hx
    unfold AC.proposal at hx
    dsimp only at hx
    split at hx <;> exact Or.inl hx
  | toFG => exact fun x hx => Or.inl hx
  | message m =>
    intro x hx
    change x ∈ (AC.tryHead sp (AC.optimistic sp (AC.receive sp (eraseState A) t m)
      (eraseFrame Φ) t) (eraseFrame Φ) t i).1.envelopes at hx
    rw [tryHead_envelopes, optimistic_envelopes] at hx
    cases m with
    | envelope P =>
      simp only [AC.receive] at hx
      split at hx
      · exact Or.inl hx
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact Or.inr rfl
        · exact Or.inl hx
    | head _ => exact Or.inl hx
    | ptc _ => exact Or.inl hx
    | bid _ => simp only [AC.receive] at hx; split at hx <;> exact Or.inl hx
    | observation _ => simp only [AC.receive] at hx; split at hx <;> exact Or.inl hx
  | block B =>
    intro x hx
    change x ∈ (AC.tryHead sp (AC.optimistic sp _ (eraseFrame Φ) t) (eraseFrame Φ) t i).1.envelopes
      at hx
    rw [tryHead_envelopes, optimistic_envelopes] at hx
    split at hx <;> exact Or.inl hx
  | restart => exact absurd rfl hc

end Stamp

section EnvRun

/-- `P0`'s envelopes are kept, and every other receipt is stamped `T`. -/
private def EnvKept {p : Model.Public} (P0 : Family.Local ep p) (T : Time)
    (L : Family.Local ep p) : Prop :=
  (∀ x ∈ P0.node.ac.envelopes, x ∈ L.node.ac.envelopes) ∧
    ∀ x ∈ L.node.ac.envelopes, x ∈ P0.node.ac.envelopes ∨ x.2 = T

private theorem envKept_step {p : Model.Public} (P0 : Family.Local ep p) (T : Time)
    (ok : Wire.Object p.n → Prop) : NodeStepOn ok (fun τ => τ = T) (EnvKept P0 T) := by
  have acStep : ∀ (L : Family.Local ep p) (nd : Goldilocks.NodeState (epbsAC (params L)))
      (τ : Time) (c : (epbsAC (params L)).Call), c ≠ .restart → τ = T →
      EnvKept P0 T {L with node := nd} →
      EnvKept P0 T {L with node := (Goldilocks.Node.acCall L.key nd τ c).1} := by
    intro L nd τ c hc hτ hq
    have hg := (AC.envelopes_step (sp := params L) nd.ac (Goldilocks.Node.frame nd) τ L.key c hc).1
    have hn := env_step_stamp (sp := params L) nd.ac (Goldilocks.Node.frame nd) τ L.key c hc
    refine ⟨fun x hx => hg x (hq.1 x hx), fun x hx => ?_⟩
    rcases hn x hx with hx' | hx'
    · exact hq.2 x hx'
    · exact Or.inr (hx'.trans hτ)
  refine ⟨fun L U _ _ hq _ hn => ?_, fun L U _ _ hq _ _ hac => ?_,
    fun L m _ _ hq hG _ => acStep L L.node L.time (.message m) nofun hG hq,
    fun L B _ _ hq hG _ => ?_,
    fun L a _ _ hq _ => hq,
    fun L t _ _ hq hG => acStep L L.node t .tick nofun hG hq⟩
  · unfold EnvKept; rw [hn]; exact hq
  · obtain ⟨tal, dec, rcp, inp, blk, ha⟩ := hac
    unfold EnvKept; rw [ha]; exact hq
  · unfold Goldilocks.Node.onBlock
    split
    · exact hq
    split
    · exact hq
    rename_i fg' _
    exact acStep L {L.node with fg := fg'} L.time (.block B) nofun hG hq

/-- **A held envelope receipt was sent or admitted by the node at an event no later than its
stamp.** -/
theorem envelope_admitted_stamp (hv : (epbsSystem ep V).Valid r) (y : V) {m : Nat}
    {P : Envelope (Fintype.card V)} {u : Time}
    (h : (P, u) ∈ (Reads.atCut r y m).node.ac.envelopes) :
    ∃ i < m, SendOrAdmitAt r y i (.envelope P) ∧ evtTime r i ≤ u := by
  induction m with
  | zero => cases h
  | succ m ih =>
    by_cases hm : (P, u) ∈ (Reads.atCut r y m).node.ac.envelopes
    · obtain ⟨i, hi, hs⟩ := ih hm
      exact ⟨i, by omega, hs⟩
    obtain ⟨i, hi, hs⟩ := envelope_admitted hv y (m := m + 1) ⟨u, h⟩
    refine ⟨i, hi, hs, ?_⟩
    cases hev : r.2.events[m]? with
    | none =>
      obtain ⟨h1, -⟩ := atCut_succ_other (r := r) y (i := m) (fun ev h => by simp [hev] at h)
      rw [h1] at h; exact absurd h hm
    | some ev =>
      have hml : m < r.2.events.length := (List.getElem?_eq_some_iff.mp hev).1
      have hle : evtTime r i ≤ evtTime r m := evtTime_le_evtTime hv (by omega) hml
      by_cases hn : ev.node = y
      · cases ev with
        | restart w t =>
          have hn' : w = y := hn
          rw [hn'] at hev
          have he : (Reads.atCut r y (m + 1)).node.ac.envelopes =
              (Reads.atCut r y m).node.ac.envelopes := by
            unfold Reads.atCut
            rw [r.2.stateBefore_succ hev]
            simp only [Model.Run.step]
            rw [Function.update_self]
            rfl
          rw [he] at h; exact absurd h hm
        | tick w t =>
          have hk := Family.nodeStepOn_succ_exact r hv
            (envKept_step (Reads.atCut r y m) (evtTime r m) _) y m
            (fun e he _ => (evtTime_of he).symm) (fun t' h' => by rw [hev] at h'; cases h')
            ⟨fun _ h => h, fun _ h => Or.inl h⟩
          rcases hk.2 _ h with h' | h'
          · exact absurd h' hm
          · exact hle.trans h'.symm.le
        | deliver w o t =>
          have hk := Family.nodeStepOn_succ_exact r hv
            (envKept_step (Reads.atCut r y m) (evtTime r m) _) y m
            (fun e he _ => (evtTime_of he).symm) (fun t' h' => by rw [hev] at h'; cases h')
            ⟨fun _ h => h, fun _ h => Or.inl h⟩
          rcases hk.2 _ h with h' | h'
          · exact absurd h' hm
          · exact hle.trans h'.symm.le
      · obtain ⟨h1, -⟩ := atCut_succ_other (r := r) y (i := m)
          (fun ev' h => by rw [hev] at h; cases h; exact hn)
        rw [h1] at h; exact absurd h hm

/-- **The caster's own receipts are a payload sample.** An honest node `y` whose AC state at the
cut after its event `j` holds an envelope binding `b` stamped before `T₀` and a sample of `b`'s
payload stamped before `T₀` gives a payload sample of `b` by `T₀` (`SampleSound`). -/
theorem payloadSample_of_receipts (hv : (epbsSystem ep V).Valid r)
    {avail : PayloadId → Time → Prop} (hSS : SampleSound r avail) {y : V} {j : Nat}
    (hjl : j < r.2.events.length) (hy : r.2.point.HonestAt y (evtTime r j))
    {b : Beacon (Fintype.card V)} {T₀ : Time}
    (henv : ∃ e ∈ (Reads.atCut r y (j + 1)).node.ac.envelopes, e.1.Binds b id ∧ e.2 < T₀)
    (hobs : ∃ o ∈ (Reads.atCut r y (j + 1)).node.ac.observations, o.1 = payloadId b ∧ o.2 < T₀) :
    PayloadSample r avail b T₀ := by
  obtain ⟨⟨E, ec⟩, he, hb, hec⟩ := henv
  obtain ⟨⟨o, τ⟩, ho, hoid, hτ⟩ := hobs
  simp only at hoid hτ hb hec
  subst hoid
  obtain ⟨i, hi, hs, hit⟩ := envelope_admitted_stamp hv y he
  have hij : evtTime r i ≤ evtTime r j := evtTime_le_evtTime hv (by omega) hjl
  have hcut : r.2.cutTime (j + 1) = evtTime r j := by
    simp only [Model.Run.cutTime, evtTime, List.getElem?_eq_getElem hjl]
  have hav := hSS y (j + 1) (by omega) (hcut ▸ hy) _ τ ho
  exact ⟨E, y, i, τ, hb, hs, fun hf => hy (r.2.point.faultyAt_mono hij hf), (hit.trans hec.le),
    hav, hτ.le⟩

/-- **A payload sample by `T₀` with `T₀ + Δ` at most the slot start is ready at the proposal's
read.** The sharp form of `proposalRead_ready_of_sample`: the relayed envelope's first receipt
at the proposer is before `T₀ + Δ`, so the service's sampling deadline is `T₀ + Δ`
(`ServiceR`'s sampling clause). The proposer is honest at its tick, awake on
`[w, T₀ + Δ]` with `0 ≤ w ≤ T₀`, and restarts only by `T₀`; the GST is at most `T₀`. -/
theorem proposalRead_ready_sharp (hv : (epbsSystem ep V).Valid r)
    {avail : PayloadId → Time → Prop} (hS : SampleService r avail) {g z : Time}
    (hnet : NetService r g z) {i k : Nat} {C : Beacon (Fintype.card V)}
    (hC : Proposed ep r i C) (hCs : C.slot = k + 1)
    (hy : r.2.point.HonestAt (r.2.key C.proposer) (evtTime r i)) (hz : evtTime r i ≤ z)
    {T₀ w : Time} (hw : 0 ≤ w) (hwT : w ≤ T₀)
    (hT : T₀ + r.1.ΔAC ≤ 4 * r.1.ΔAC * (k + 1 : Nat)) (hg : g ≤ T₀)
    (hrs : ∀ k' ≤ i, RestartAt r (r.2.key C.proposer) k' → evtTime r k' ≤ T₀)
    (hAwake : r.2.point.AwakeOnClosed (r.2.key C.proposer) w (T₀ + r.1.ΔAC))
    {b : Beacon (Fintype.card V)} (hb : PayloadSample r avail b T₀) :
    let L := proposalRead ep r i (r.2.key C.proposer) (4 * r.1.ΔAC * (k + 1 : Nat))
    ReadyPayload b L.node.ac.holds L.node.ac.sampled id := by
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  obtain ⟨P, x, j, u, hP, hs, hx, hjT, hav, hu⟩ := hb
  have hpos : 0 < C.slot := by omega
  have hcast' : (4 * r.1.ΔAC * (k + 1 : Nat) : Time) = 4 * r.1.ΔAC * C.slot := by rw [hCs]
  have hti : evtTime r i = 4 * r.1.ΔAC * (k + 1 : Nat) := by rw [hcast']; exact evtTime_of hC.1
  have hil : i < r.2.events.length := (List.getElem?_eq_some_iff.mp hC.1).1
  have hiH : evtTime r i ≤ r.2.horizon := by
    rw [evtTime_of hC.1]
    exact (hv.in_horizon _ (List.mem_of_getElem? hC.1)).2
  have hcall := Family.tick_isCall hv hC.1
  have hd : deadline r (r.2.key C.proposer) i (max (evtTime r j) g) r.1.ΔAC ≤ T₀ + r.1.ΔAC := by
    have h1 := deadline_le (r := r) (y := r.2.key C.proposer) (k := i)
      (τ := max (evtTime r j) g) (δ := r.1.ΔAC) hrs
    have h2 : max (max (evtTime r j) g) T₀ ≤ T₀ := max_le (max_le hjT hg) le_rfl
    linarith
  obtain ⟨u', hu'T, hu'⟩ := envelope_held_before_of_max hv hnet hx hs hy hcall hz hd
    (hti ▸ hT)
  have hfin := envelope_mono r.2 hv (r.2.key C.proposer) hil.le le_rfl hu'
  have hTH : T₀ ≤ r.2.horizon := by rw [hti] at hiH; linarith
  have havT : avail (payloadId b) T₀ := hS.1 _ u T₀ hav hu hTH
  have hmax : max T₀ w = T₀ := max_eq_left hwT
  -- the first receipt `e₀` of `P` at the proposer's final cut
  let Lf := (Reads.atCut r (r.2.key C.proposer) r.2.events.length).node.ac.envelopes
  let Fs := Lf.toFinset.filter (fun q : Envelope (Fintype.card V) × Time => q.1 = P)
  obtain ⟨q, hq, hmin⟩ := Fs.exists_min_image Prod.snd
    ⟨(P, u'), Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hfin, rfl⟩⟩
  obtain ⟨hqL, hqP⟩ := Finset.mem_filter.mp hq
  obtain ⟨P', e₀⟩ := q
  simp only at hqP
  subst hqP
  have hheld : (P', e₀) ∈ Lf := List.mem_toFinset.mp hqL
  have hfirst : ∀ τ, (P', τ) ∈ Lf → e₀ ≤ τ := fun τ hτ =>
    hmin (P', τ) (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hτ, rfl⟩)
  have he₀ : e₀ < T₀ + r.1.ΔAC := lt_of_le_of_lt (hfirst u' hfin) hu'T
  have hdd : (if e₀ < max T₀ w + r.1.ΔAC then max T₀ w + r.1.ΔAC else e₀ + r.1.ΔAC) =
      T₀ + r.1.ΔAC := by rw [hmax, ite_eq_left he₀]
  have hdH : T₀ + r.1.ΔAC ≤ r.2.horizon := by rw [hti] at hiH; linarith
  obtain ⟨c, hc, -, hct, hcP, rc, -, hsam⟩ := hS.2 b P' e₀ T₀ (r.2.key C.proposer) w hP havT
    hw hheld hfirst (hdd ▸ hdH)
    (hdd ▸ fun hf => hy (r.2.point.faultyAt_mono (by linarith) hf)) (hdd ▸ hAwake)
  rw [hdd] at hct
  have hR : ReadyPayload b (Reads.atCut r (r.2.key C.proposer) c).node.ac.holds
      (Reads.atCut r (r.2.key C.proposer) c).node.ac.sampled id := by
    refine ⟨P', ⟨e₀, hcP⟩, hP, rc, ?_⟩
    obtain ⟨-, h1, h2, h3⟩ := hP
    have hid : (⟨P'.slot, P'.root, P'.payload⟩ : PayloadId) = payloadId b := by
      simp only [payloadId, h1, h2, ← h3, id]
    rw [hid]
    exact hsam
  have hci : c ≤ i := by
    by_contra hn
    have hmono := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
      (i + 1) c (by omega) hc
    change r.2.cutTime (i + 1) ≤ r.2.cutTime c at hmono
    have : r.2.cutTime (i + 1) = evtTime r i := by
      simp only [Model.Run.cutTime, evtTime, List.getElem?_eq_getElem hil]
    linarith
  have h := proposalRead_readyPayload hC hpos (readyPayload_persist hv hci hil.le hR)
  change ReadyPayload b
    (proposalRead ep r i (r.2.key C.proposer) (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac.holds
    (proposalRead ep r i (r.2.key C.proposer) (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac.sampled id
  rw [hcast']
  exact h

/-- Fresh FULL readiness from the recorded cast receipts, independent of how its walk
domain is reflected into the proposer frame. -/
theorem freshFull_proposalReady (hv : (epbsSystem ep V).Valid r)
    {avail : PayloadId → Time → Prop} (hS : SampleService r avail) (hSS : SampleSound r avail)
    {g z : Time} (hnet : NetService r g z) {i k : Nat} {Cp : Beacon (Fintype.card V)}
    (hC : Proposed ep r i Cp) (hCs : Cp.slot = k + 1)
    (hy : r.2.point.HonestAt (r.2.key Cp.proposer) (evtTime r i)) (hz : evtTime r i ≤ z)
    (hg : g ≤ 4 * r.1.ΔAC * k + 3 * r.1.ΔAC)
    (hrs : ∀ l ≤ i, RestartAt r (r.2.key Cp.proposer) l →
      evtTime r l ≤ 4 * r.1.ΔAC * k + 3 * r.1.ΔAC)
    (hAwake : r.2.point.AwakeOnClosed (r.2.key Cp.proposer) (4 * r.1.ΔAC * k)
      (4 * r.1.ΔAC * (k + 1 : Nat)))
    {y : V} {j : Nat} (hjl : j < r.2.events.length) (hyj : r.2.point.HonestAt y (evtTime r j))
    {q : Tally (Family.params (Reads.atCut r y j)).n}
    {A : State (Family.params (Reads.atCut r y j)).n}
    (hAE : A.envelopes ⊆ (Reads.atCut r y (j + 1)).node.ac.envelopes)
    (hAO : A.observations ⊆ (Reads.atCut r y (j + 1)).node.ac.observations)
    (hqs : (Family.params (Reads.atCut r y j)).slot q.time = k + 1)
    (hA : WalkInput (Family.params (Reads.atCut r y j)) q false A)
    {aq dq} (hq : q.walkDomain = some (aq, dq)) {Q B C : Beacon (Fintype.card V)}
    (hSlots : ∀ X ∈ q.frame.tree, X.slot ≤ k + 1)
    (hUnique : ∀ X ∈ q.frame.tree, X.slot = k + 1 → X = Q)
    (hB : B ∈ q.frame.tree) (hBc : B.slot = k) (hCt : C ∈ q.frame.tree)
    (hBC : ChildBinds B C .empty) (hd : dq ⟨B.root, .full⟩)
    (hQv : Q ∈ q.frame.viableHeads) (hFB : q.frame.Anc q.frame.F B) :
    let P := eraseState (proposalRead ep r i (r.2.key Cp.proposer)
      (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac
    ReadyPayload B P.holds P.sampled id := by
  have hCk : C.slot = k + 1 := le_antisymm (hSlots C hCt) (by have := hBC.2.1; omega)
  have hCQ : C = Q := hUnique C hCt hCk
  rcases freshFullReady_of_walkInput hA hq hd with hfr | ⟨-, hnE⟩
  swap
  · exact (hnE (empty_domain_of_viable_child hB hCt hBC (hCk.trans hqs.symm) (hCQ ▸ hQv)
      hFB)).elim
  have hfr := hfr B hB (by rw [hqs, hBc]) rfl
  rw [hqs] at hfr
  rcases hfr with hfb | ⟨-, E, hE, hEb, hEt, o, ho, hoid, hot⟩
  · exact absurd hfb (not_fullBound_of_empty_child hBc hCt hBC hSlots hUnique)
  have hfz := Family.freeze_succ (Reads.atCut r y j) k
  rw [hfz] at hEt hot
  have hsam := payloadSample_of_receipts hv hSS hjl hyj ⟨E, hAE hE, hEb, hEt⟩
    ⟨o, hAO ho, hoid, hot⟩
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hk0 : (0 : Time) ≤ 4 * r.1.ΔAC * k :=
    Int.mul_nonneg (Int.mul_nonneg (by decide) hΔ.le) (Int.natCast_nonneg _)
  have hT : 4 * r.1.ΔAC * k + 3 * r.1.ΔAC + r.1.ΔAC = 4 * r.1.ΔAC * (k + 1 : Nat) := by
    push_cast; ring
  exact proposalRead_ready_sharp hv hS hnet hC hCs hy hz hk0 (by linarith) hT.le hg hrs
    (by rw [hT]; exact hAwake) hsam

/-- **`hSplitF`, fresh case, with no PTC premise.** A cast-domain FULL rival `⟨B, FULL⟩` of slot
`k` (on `Q`'s line, bound EMPTY by `C`) passes the voter's fresh-FULL gate
(`freshFullReady_of_walkInput`); no proposal binds it FULL (`not_fullBound_of_empty_child`), so
the caster holds an envelope binding `B` and a sample of its payload before the freeze
`ts(k) + 3Δ`. Kept into the cut after the cast event `j`, they are a payload sample by the freeze
(`payloadSample_of_receipts`), which is ready at the proposer's read
(`proposalRead_ready_sharp`). So for any gate `G` that forces `B.slot = k` (such as the replay's
direct-majority disjunct), a cast-domain FULL rival passing `G` is in the proposer's domain.
A gate disjunct that does not force `B.slot = k` (the replay's older-FULL disjunct) instead
supplies its own payload sample by the freeze, a named premise.

Run-level premises: `ServiceR`, `SampleSound`, `NetService r g z`; the proposer honest at its
tick, awake on `[ts k, ts(k+1)]`, restarting only by `ts(k) + 3Δ`; the GST at most
`ts(k) + 3Δ`; the caster honest at its cast event `j`, with the pre-cast state's envelopes and
observations kept into the cut after `j` (`walkInput_of_head_cast_*`). -/
theorem splitF_fresh (hv : (epbsSystem ep V).Valid r)
    {avail : PayloadId → Time → Prop} (hS : SampleService r avail) (hSS : SampleSound r avail)
    {g z : Time} (hnet : NetService r g z) {i k : Nat} {Cp : Beacon (Fintype.card V)}
    (hC : Proposed ep r i Cp) (hCs : Cp.slot = k + 1)
    (hy : r.2.point.HonestAt (r.2.key Cp.proposer) (evtTime r i)) (hz : evtTime r i ≤ z)
    (hg : g ≤ 4 * r.1.ΔAC * k + 3 * r.1.ΔAC)
    (hrs : ∀ k' ≤ i, RestartAt r (r.2.key Cp.proposer) k' →
      evtTime r k' ≤ 4 * r.1.ΔAC * k + 3 * r.1.ΔAC)
    (hAwake : r.2.point.AwakeOnClosed (r.2.key Cp.proposer) (4 * r.1.ΔAC * k)
      (4 * r.1.ΔAC * (k + 1 : Nat)))
    {y : V} {j : Nat} (hjl : j < r.2.events.length) (hyj : r.2.point.HonestAt y (evtTime r j))
    {p q : Tally (Family.params (Reads.atCut r y j)).n}
    {P A : State (Family.params (Reads.atCut r y j)).n}
    (hPread : P = eraseState (proposalRead ep r i (r.2.key Cp.proposer)
      (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac)
    (hAE : A.envelopes ⊆ (Reads.atCut r y (j + 1)).node.ac.envelopes)
    (hAO : A.observations ⊆ (Reads.atCut r y (j + 1)).node.ac.observations)
    (hqs : (Family.params (Reads.atCut r y j)).slot q.time = k + 1)
    (hP : WalkInput (Family.params (Reads.atCut r y j)) p true P)
    (hA : WalkInput (Family.params (Reads.atCut r y j)) q false A)
    {ap aq : Node} {dp dq : Node → Prop} (hp : p.walkDomain = some (ap, dp))
    (hq : q.walkDomain = some (aq, dq)) {Q : Beacon (Fintype.card V)} (hQ : Q ∈ q.frame.tree)
    (hRoot : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) q.frame.tree)
    (hCastBound : BoundTree q.frame.tree)
    (hRooted : ∀ X ∈ p.frame.tree, p.frame.Anc p.frame.F X)
    (hTree : {X ∈ p.frame.tree | X.slot ≤ k} = {X ∈ q.frame.tree | X.slot ≤ k})
    (hViable : ∀ X ∈ q.frame.tree, X.slot ≤ k → (X ∈ q.frame.viableHeads ↔ X ∈ p.frame.viableHeads))
    (hSlots : ∀ X ∈ q.frame.tree, X.slot ≤ k + 1)
    (hUnique : ∀ X ∈ q.frame.tree, X.slot = k + 1 → X = Q)
    (G : Beacon (Fintype.card V) → Prop)
    (hG : ∀ B ∈ q.frame.tree, G B →
      B.slot = k ∨ PayloadSample r avail B (4 * r.1.ΔAC * k + 3 * r.1.ΔAC))
    (hRootedQ : ∀ X ∈ q.frame.tree, q.frame.Anc q.frame.F X) (hQv : Q ∈ q.frame.viableHeads) :
    ∀ B C, B ∈ q.frame.tree → C ∈ q.frame.tree → ChildBinds B C .empty →
      Extends q.frame ap ⟨B.root, .empty⟩ → Extends q.frame ⟨C.root, .pending⟩ ⟨Q.root, .pending⟩ →
      dq ⟨B.root, .full⟩ → G B → dp ⟨B.root, .full⟩ := by
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  refine splitF_of_frames_gated hP hA hp hq hQ hRoot hCastBound hRooted hTree hViable hSlots
    hUnique G fun B Cc hB hCc hBC _ hd hGB => ?_
  rcases hG B hB hGB with hBs | hsam
  · subst P
    exact freshFull_proposalReady hv hS hSS hnet hC hCs hy hz hg hrs hAwake hjl hyj hAE hAO hqs
      hA hq hSlots hUnique hB hBs hCc hBC hd hQv (hRootedQ B hB)
  have hk0 : (0 : Time) ≤ 4 * r.1.ΔAC * k :=
    Int.mul_nonneg (Int.mul_nonneg (by decide) hΔ.le) (Int.natCast_nonneg _)
  have hT : 4 * r.1.ΔAC * k + 3 * r.1.ΔAC + r.1.ΔAC = 4 * r.1.ΔAC * (k + 1 : Nat) := by
    push_cast; ring
  have h := proposalRead_ready_sharp hv hS hnet hC hCs hy hz hk0 (by linarith) hT.le hg hrs
    (by rw [hT]; exact hAwake) hsam
  subst hPread
  exact h

private theorem proposalRead_eq_tickPre' (v : V) (i : Nat) (t : Time) :
    proposalRead ep r i v t = (Family.tickPre r v i t [.tick t]).1.st := by
  rw [Family.tickPre_eq]
  rw (config := {transparency := .default}) [r.2.runDuties_cons]
  rfl

/-- **The proposer's read keeps no envelope receipt that the rest of its tick drops**: the read
state's envelopes are in the cut after the tick. -/
theorem proposalRead_sub_envelopes (hv : (epbsSystem ep V).Valid r) {v : V} {i : Nat} {t : Time}
    (he : r.2.events[i]? = some (.tick v t)) :
    ∀ x ∈ (proposalRead ep r i v t).node.ac.envelopes,
      x ∈ (Reads.atCut r v (i + 1)).node.ac.envelopes := by
  have hw := hv.tick_awake v t (List.mem_of_getElem? he)
  obtain ⟨post, hds⟩ : ∃ post, (Model.protoOf (epbsFamily ep) r.1).duties t =
      [.tick t] ++ post := ⟨_, rfl⟩
  rw [proposalRead_eq_tickPre']
  exact (Family.nodeStepOn_tickPost r
    (envKept_step (Family.tickPre r v i t [.tick t]).1.st t _) v he hw rfl hds
    ⟨fun _ h => h, fun _ h => Or.inl h⟩).1

/-- **Every envelope receipt of the proposal's read state was admitted by the proposer** at an
event up to its proposal tick `i`. -/
theorem proposalRead_envelope_admitted (hv : (epbsSystem ep V).Valid r) {v : V} {i : Nat}
    {t : Time} (he : r.2.events[i]? = some (.tick v t)) {E : Envelope (Fintype.card V)} {u : Time}
    (hE : (E, u) ∈ (eraseState (proposalRead ep r i v t).node.ac).envelopes) :
    ∃ k ≤ i, SendOrAdmitAt r v k (.envelope E) := by
  obtain ⟨k, hk, hs⟩ :=
    envelope_admitted hv v (m := i + 1) ⟨u, proposalRead_sub_envelopes hv he _ hE⟩
  exact ⟨k, by omega, hs⟩

end EnvRun

end Consensus.EpbsGoldilocks

end
