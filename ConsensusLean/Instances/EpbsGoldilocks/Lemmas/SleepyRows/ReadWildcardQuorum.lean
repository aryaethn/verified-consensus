module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReadWildcardCover
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Sleepy
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LockLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PoolSeats
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.OwnHeadProvenance
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.EmitOnce
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Invariant
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReadMajority
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.StatusSelection
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # The score margin for a same-slot FULL read -/

public section

namespace Consensus.EpbsGoldilocks

open Classical in
/-- A carried optimistic quorum gives the wildcard cover when the read scores that batch.
Only equivocators in the carried quorum have to be charged to the rival side. -/
private theorem readWildcardCover_of_carried_quorum {ep : EpbsParams} {V : Type}
    [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run} {y : V} {k : Nat} {x : Node}
    (K S : Finset (Fin (Fintype.card V))) (hOpt : 3 * K.card ≤ 4 * S.card) :
    let L := Reads.atCut r y k
    let sp := Family.params L
    let Φ := Goldilocks.Node.frame L.node
    let s := sp.slot L.time
    let W := if sp.ts s + 2 * sp.Δ ≤ L.time then L.node.ac.headView Φ s ⊤
      else AC.views sp L.node.ac Φ L.time true
    W.participants ⊆ K →
    2 * (S.filter fun v => 1 < (W.held.filter fun c => c.signer = v).card).card < K.card →
    (∀ v ∈ S, ∃ c ∈ W.held, c.signer = v ∧ c ∈ W.support ∧ Extends Φ x c.target) →
    ReadWildcardCover r y k x := by
  intro L sp Φ s W hSeats hFault hCarry
  let E := S.filter fun v => 1 < (W.held.filter fun c => c.signer = v).card
  have hMargin := optimistic_cover_margin S K E hOpt hFault
  have hPart := Finset.card_le_card hSeats
  rw [readWildcardCover_iff]
  refine ⟨S, E, (Nat.add_le_add_right hPart E.card).trans_lt hMargin, ?_, ?_⟩
  · intro v hv
    obtain ⟨c, hc, hcv, hsup, hext⟩ := hCarry v hv
    exact ⟨Finset.mem_image.mpr ⟨c, hc, hcv⟩, Or.inr ⟨c, hc, hcv, hsup, hext⟩⟩
  · intro v hv he
    exact Finset.mem_filter.mpr ⟨hv, he⟩

open Classical in
/-- The retained signers of an optimistic quorum give wildcard cover whenever the read
scores that batch. The run supplies committee membership and bounds equivocators by the
faulty seats at the read cut. -/
private theorem readWildcardCover_of_top_batch {ep : EpbsParams} {V : Type}
    [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}
    (hv : (epbsSystem ep V).Valid r) {y : V} {k s : Nat}
    (hk : k ≤ r.2.events.length) {x : Node} (S : Finset (Fin (Fintype.card V)))
    (hOpt : 3 * (r.2.sel (.c1 s)).card ≤ 4 * S.card)
    (hFault : 2 * ((r.2.sel (.c1 s)).filter fun v =>
      ¬ r.2.point.HonestAt (r.2.key v) (r.2.cutTime k)).card < (r.2.sel (.c1 s)).card) :
    let L := Reads.atCut r y k
    let sp := Family.params L
    let Φ := Goldilocks.Node.frame L.node
    let W := if sp.ts (sp.slot L.time) + 2 * sp.Δ ≤ L.time then
        L.node.ac.headView Φ (sp.slot L.time) ⊤ else AC.views sp L.node.ac Φ L.time true
    W = L.node.ac.headView Φ s ⊤ →
    (∀ v ∈ S, ∃ c ∈ W.held, c.signer = v ∧ c ∈ W.support ∧ Extends Φ x c.target) →
    ReadWildcardCover r y k x := by
  intro L sp Φ W hW hCarry
  refine readWildcardCover_of_carried_quorum (r.2.sel (.c1 s)) S hOpt ?_ ?_ hCarry
  · change W.participants ⊆ _
    rw [hW]
    intro v hvp
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hvp
    obtain ⟨t, ht, hs⟩ := AC.mem_headView_held ha
    exact hs ▸ (Compat.seated_iff.mp (Compat.seated_atCut hv y k)).2 (a, t) ht
  · change 2 * (S.filter fun v => 1 < (W.held.filter fun c => c.signer = v).card).card < _
    rw [hW]
    refine (Nat.mul_le_mul_left 2 (Finset.card_le_card ?_)).trans_lt hFault
    intro v hvE
    obtain ⟨hvS, hvE⟩ := Finset.mem_filter.mp hvE
    obtain ⟨a, ha, hav, -, -⟩ := hCarry v hvS
    rw [hW] at ha
    obtain ⟨t, ht, hs⟩ := AC.mem_headView_held ha
    have hseat := (Compat.seated_iff.mp (Compat.seated_atCut hv y k)).2 (a, t) ht
    refine Finset.mem_filter.mpr ⟨hav ▸ hs ▸ hseat, ?_⟩
    intro hh
    obtain ⟨j, -, hj⟩ := pool_ballot_emitted hv hk ht (hav ▸ hh)
    suffices h : (L.node.ac.headView Φ s ⊤).held.filter (fun c => c.signer = v) ⊆ {a} by
      have hCard := Finset.card_le_card h
      rw [Finset.card_singleton] at hCard
      omega
    intro b hb
    obtain ⟨hb, hbv⟩ := Finset.mem_filter.mp hb
    obtain ⟨u, hu, hbs⟩ := AC.mem_headView_held hb
    obtain ⟨j', -, hj'⟩ := pool_ballot_emitted hv hk hu (hbv ▸ hh)
    exact Finset.mem_singleton.mpr ((honestEmitsOnce_iff.mp (honestEmitsOnce_of_run hv))
      b a j' j hj' hj (hbv.trans hav.symm) (hbs.trans hs.symm))

open Classical in
/-- From the scoring cutoff of slot `m + 1` until the next cutoff, a carried quorum
of slot `m + 1` suffices for wildcard cover. The Sleepy fault bound applies through
the read because the next cutoff is also the slot's committee look-ahead. -/
theorem readWildcardCover_of_sleepy_quorum {ep : EpbsParams} {V : Type}
    [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run} (sleepy : SleepyRun r)
    {y : V} {k m : Nat} (hk : k ≤ r.2.events.length) {x : Node}
    (hne : (r.2.sel (.c1 (m + 1))).Nonempty)
    (hlo : 4 * r.1.ΔAC * (m + 1 : Nat) + 2 * r.1.ΔAC ≤ (Reads.atCut r y k).time)
    (hhi : r.2.cutTime k < 4 * r.1.ΔAC * (m + 1 : Nat) + 6 * r.1.ΔAC)
    (S : Finset (Fin (Fintype.card V)))
    (hOpt : 3 * (r.2.sel (.c1 (m + 1))).card ≤ 4 * S.card)
    (hCarry : let L := Reads.atCut r y k
      let Φ := Goldilocks.Node.frame L.node
      let W := L.node.ac.headView Φ (m + 1) ⊤
      ∀ v ∈ S, ∃ c ∈ W.held, c.signer = v ∧ c ∈ W.support ∧ Extends Φ x c.target) :
    ReadWildcardCover r y k x := by
  let L := Reads.atCut r y k
  have hv := sleepy.1.1
  have laws := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  have hclock : L.time ≤ r.2.cutTime k := by
    obtain ⟨-, -, ht, -, -⟩ := Family.key_time_queuedHeads r hv y hk
    cases k <;> exact ht
  have hth : 4 * r.1.ΔAC * (m + 1 : Nat) + r.1.ΔAC ≤ r.2.horizon := by
    have hh : r.2.cutTime k ≤ r.2.horizon := laws.cutTime_le_horizon k hk
    have := (hlo.trans hclock).trans hh
    linarith [r.1.ΔAC_pos]
  have hb := sleepy_committee_faults sleepy (m + 1) hth hne
  have hsel := (show r.2.ExecutionValid from hv).selValid (.c1 (m + 1))
  change (r.2.sel (.c1 (m + 1))).card = min ep.headSeats (Fintype.card V) at hsel
  have hFault : 2 * ((r.2.sel (.c1 (m + 1))).filter fun v =>
      ¬ r.2.point.HonestAt (r.2.key v) (r.2.cutTime k)).card <
        (r.2.sel (.c1 (m + 1))).card := by
    rw [hsel, min_comm]
    refine (Nat.mul_le_mul_left 2 (Finset.card_le_card ?_)).trans_lt hb
    intro v hv'
    obtain ⟨hv', hf⟩ := Finset.mem_filter.mp hv'
    refine Finset.mem_filter.mpr ⟨hv', fun h => hf ?_⟩
    exact fun hbad => h (r.2.faultyAt_mono
      (le_min hhi.le (laws.cutTime_le_horizon k hk)) hbad)
  have ht : L.time < (Family.params L).ts ((m + 2 : Nat) : Int) + 2 * (Family.params L).Δ := by
    change L.time < 4 * r.1.ΔAC * (m + 2 : Nat) + 2 * r.1.ΔAC
    have := hclock.trans_lt hhi
    push_cast at this ⊢
    linarith
  have hw := (scoreView_eq (sp := Family.params L) L.node.ac (Goldilocks.Node.frame L.node)
    (m := m) hlo ht).1
  refine readWildcardCover_of_top_batch hv hk S hOpt hFault hw ?_
  rw [hw]
  exact hCarry

end Consensus.EpbsGoldilocks

end
