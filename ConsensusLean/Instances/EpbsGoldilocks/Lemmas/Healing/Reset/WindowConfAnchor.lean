module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.WindowFastVotes
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastOwnBallot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SuccessorCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlotRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.WriteRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusNoSplit
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RefinedCounted
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.EmitOnce
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.NextSlotWalk
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.StartPrefix
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockChain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Lemmas.Model.Laws

/-! # The walk anchor against a written lock's PENDING node, at earlier events

`ConfAnchorPendingNode` for the written-lock family (`WrittenAny r σ z`, fast and slow locks of
slot at least `σ`), against `⟨l.target.root, PENDING⟩`. The recorded anchor is the finalized
root, or a domain-truncated live target below an unexpired lock of the cast's walk input
(`anchor_cases`, `mem_live`, `unlock_target`), and is then comparable when that lock is. A
walk-input lock lies below a lock of the caster at the event's cut, or below the confirmation of a
read of the same event (`walkInput_of_head_cast_locks_own`). An anchor from a cut lock of slot
below `σ` is the named input `PreFloorCasterLocks`. A cut lock of the family is comparable through
counted ballots: below the lock's own counted ballot when older (the node-level carry), at the
same slot by `writtenAny_sameSlot_nodes`, and when younger both below the younger lock's counted
ballot, which is above the lock's root (the earlier-ballot premise). A read of the cast event is
optimistic (a regular read's clock is off the cast's), of the cast's slot; an honest supporter
other than the caster's own ballot is an earlier ballot above the lock's root. -/

public section

namespace Consensus.EpbsGoldilocks

open Family

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **Named input: a recorded anchor from a caster lock below the floor is comparable with the
lock's PENDING node**, under the hypotheses of `ConfAnchorPendingNode`: at a cast of a later slot,
a recorded walk anchor below (in the run) a lock of the caster at the event's cut of slot below `σ`
and unexpired at the cast's slot is comparable in the cast frame with `⟨l.target.root, PENDING⟩`. -/
def PreFloorCasterLocks (r : (epbsSystem ep V).Run) (σ : Nat) (z : Time)
    (Q : Lock → Nat → Prop) : Prop :=
  ∀ l n, Q l n → ∀ P ∈ HonestBlocks r, P.root = l.target.root →
    ∀ a j, EmittedAt r a j → r.2.cutTime (j + 1) ≤ z → l.slot < a.slot →
      (∀ l' n', n' ≤ j → Q l' n' → RootsComparable r l'.target.root P.root) →
      (∀ b j', j' < j → EmittedAt r b j' → l.slot < b.slot → BallotAbove r l.target.root b) →
      (∀ l' n', n' ≤ j → Q l' n' → ∀ b j', j' < j → EmittedAt r b j' → l'.slot < b.slot →
        RunExtends r l'.target b.target) →
      ∀ q ∈ Reads.talliesAt r (r.2.key a.signer) j, q.emittedHead = some a →
        Extends q.frame ⟨q.frame.F.root, .pending⟩ ⟨l.target.root, .pending⟩ →
        ∀ aq dq, q.walkDomain = some (aq, dq) →
        ∀ L ∈ (Reads.atCut r (r.2.key a.signer) j).node.ac.locks, L.slot < σ →
          a.slot ≤ L.expiry → RunExtends r aq L.target →
          Extends q.frame aq ⟨l.target.root, .pending⟩ ∨
            Extends q.frame ⟨l.target.root, .pending⟩ aq

theorem preFloorCasterLocks_iff {σ : Nat} {z : Time} {Q : Lock → Nat → Prop} :
    PreFloorCasterLocks r σ z Q ↔ ∀ l n, Q l n → ∀ P ∈ HonestBlocks r,
      P.root = l.target.root → ∀ a j, EmittedAt r a j → r.2.cutTime (j + 1) ≤ z →
      l.slot < a.slot →
      (∀ l' n', n' ≤ j → Q l' n' → RootsComparable r l'.target.root P.root) →
      (∀ b j', j' < j → EmittedAt r b j' → l.slot < b.slot → BallotAbove r l.target.root b) →
      (∀ l' n', n' ≤ j → Q l' n' → ∀ b j', j' < j → EmittedAt r b j' → l'.slot < b.slot →
        RunExtends r l'.target b.target) →
      ∀ q ∈ Reads.talliesAt r (r.2.key a.signer) j, q.emittedHead = some a →
        Extends q.frame ⟨q.frame.F.root, .pending⟩ ⟨l.target.root, .pending⟩ →
        ∀ aq dq, q.walkDomain = some (aq, dq) →
        ∀ L ∈ (Reads.atCut r (r.2.key a.signer) j).node.ac.locks, L.slot < σ →
          a.slot ≤ L.expiry → RunExtends r aq L.target →
          Extends q.frame aq ⟨l.target.root, .pending⟩ ∨
            Extends q.frame ⟨l.target.root, .pending⟩ aq := Iff.rfl

/-- The far end of a frame path from a node rooted in the frame is rooted in the frame. -/
private theorem root_of_extends_right' {n : Nat} {Φ : Frame n} {a b : Node}
    (ha : ∃ A ∈ Φ.tree, A.root = a.root) (h : Extends Φ a b) :
    ∃ B ∈ Φ.tree, B.root = b.root := by
  induction h with
  | refl => exact ha
  | tail _ he _ =>
    obtain ⟨D, hD, -, ⟨-, hbr, -⟩ | ⟨-, C, hC, hCr, -⟩⟩ := he
    · exact ⟨D, hD, hbr.symm⟩
    · exact ⟨C, hC, hCr⟩

open Classical in
/-- **An earlier honest supporter of an optimistic read in a cast event**: three quarters of the
slot's committee support the confirmed node, fewer than half of its seats are faulty, and the
supporters are in the walk input's pool, which lacks the caster's own ballot; so an honest
supporter was emitted at an earlier event. -/
private theorem cast_optimistic_supporter (hv : (epbsSystem ep V).Valid r) {s : Nat}
    (hHalf : 2 * ((r.2.sel (.c1 s)).filter fun k =>
      ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon).card < min (Fintype.card V) ep.headSeats)
    {y : V} {j : Nat} {q' : Tally (Fintype.card V)} {x : Node} {a : HeadVote (Fintype.card V)}
    {A : State (Fintype.card V)} (hq' : q' ∈ Reads.talliesAt r y j)
    (hjl : j < r.2.events.length) (hk : q'.kind = .optimistic) (hqs : q'.slot = s)
    (hc : Compat.Confirms (Family.params (Reads.atCut r y j)) q' x)
    (hpool : ∀ c ∈ q'.heads.held ∪ q'.heads.support, c.slot = q'.slot ∧ ∃ u, (c, u) ∈ A.heads)
    (hAH : A.heads ⊆ (Reads.atCut r y (j + 1)).node.ac.heads) (hnotA : ∀ u, (a, u) ∉ A.heads)
    (ha : EmittedAt r a j) (has : a.slot = s) :
    ∃ c jc, jc < j ∧ EmittedAt r c jc ∧ c.slot = s ∧ Extends q'.frame x c.target := by
  set seats := r.2.sel (.c1 s)
  set F := seats.filter fun k => ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon
  set S := (optimisticSupporters q' x).image Ballot.signer
  obtain ⟨hQq, hQs⟩ := optimistic_quorum hk hc
  have hp : ReadPooled r y j q' := readPooled_iff.mpr fun c hc' => by
    obtain ⟨h1, u, hu⟩ := hpool c hc'
    exact ⟨h1, u, hAH hu⟩
  have hSseats : S ⊆ seats := by
    intro k hk'
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hk'
    have := hp.seated hv b (Finset.mem_union_right _ (hQs b hb).1)
    rw [hqs] at this
    exact this
  have hQ' : 3 * min (Fintype.card V) ep.headSeats ≤ 4 * S.card := hQq
  obtain ⟨k, hkS, hkF⟩ : ∃ k ∈ S, k ∉ F := by
    by_contra hall
    push Not at hall
    have := Finset.card_le_card (show S ⊆ F from hall)
    omega
  have hkh : r.2.point.HonestAt (r.2.key k) r.2.horizon := by
    by_contra h
    exact hkF (Finset.mem_filter.mpr ⟨hSseats hkS, h⟩)
  obtain ⟨c, hcS, rfl⟩ := Finset.mem_image.mp hkS
  obtain ⟨hcsl, u, hu⟩ := hpool c (Finset.mem_union_right _ (hQs c hcS).1)
  have hτ : r.2.cutTime (j + 1) ≤ r.2.horizon := by
    have hv' : r.2.ExecutionValid := hv
    simp only [Model.Run.cutTime, List.getElem?_eq_getElem hjl]
    exact (hv'.in_horizon _ (List.getElem_mem hjl)).2
  obtain ⟨jc, hjc, he⟩ := pool_ballot_emitted hv (Nat.succ_le_of_lt hjl) (hAH hu)
    (fun hf => hkh (r.2.point.faultyAt_mono hτ hf))
  have hne : jc ≠ j := by
    rintro rfl
    obtain ⟨qc, hqc, -, -⟩ := emittedAt_iff.mp he
    obtain ⟨qa, hqa, -, -⟩ := emittedAt_iff.mp ha
    have hev : r.2.events[jc]? = some r.2.events[jc] := List.getElem?_eq_getElem hjl
    have hsig : c.signer = a.signer :=
      r.2.key.injective ((talliesAt_node hqc _ hev).symm.trans (talliesAt_node hqa _ hev))
    have hca := honestEmitsOnce_iff.mp (honestEmitsOnce_of_run hv) c a jc jc he ha hsig
      (hcsl.trans (hqs.trans has.symm))
    exact hnotA u (hca ▸ hu)
  exact ⟨c, jc, by omega, he, hcsl.trans hqs, (mem_optimisticSupporters.mp hcS).2.1⟩

open Goldilocks in
/-- **The walk anchor against a written lock's PENDING node, at earlier events**
(`ConfAnchorPendingNode r z (WrittenAny r σ z)`), in a healthy run with network service and
committees honest at half from slot `σ ≥ 1`, stabilised by `ts(σ - 1)`, given the caster's locks
below the floor (`PreFloorCasterLocks`). -/
theorem confAnchorPendingNode_writtenAny {g z : Time} {σ : Nat} (hh : HealthyRun r g)
    (hnet : NetService r g z) (hzH : z ≤ r.2.horizon) (hCH : CommitteeHonestHalf r σ)
    (hσ1 : 1 ≤ σ) (hgσ : g ≤ 4 * r.1.ΔAC * (σ - 1 : Nat))
    (hpre : PreFloorCasterLocks r σ z (WrittenAny r σ z)) :
    ConfAnchorPendingNode r z (WrittenAny r σ z) := by
  rw [confAnchorPendingNode_iff]
  intro l n hl P hP hPr a j ha hjz hlt hroots hprior hnode q hq hqa aq dq hd hFR
  have hv := hh.1.1
  have hnc := hh.1.2
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hgσ' : g ≤ 4 * r.1.ΔAC * σ := hgσ.trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le σ 1) (by linarith only [hΔ]))
  have hmono := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
  -- the cast
  obtain ⟨⟨-, hjl, -⟩, hjq, hjlo, -⟩ := head_cast_sends hv hq hqa
  obtain ⟨q₀, hq₀, hq₀a, hq₀h⟩ := emittedAt_iff.mp ha
  have hon : r.2.point.HonestAt (r.2.key a.signer) (r.2.cutTime (j + 1)) := by
    change r.2.point.HonestAt _ (evtTime r j)
    rw [(head_cast_sends hv hq₀ hq₀a).2.1]; exact hq₀h
  have hjz' : evtTime r j ≤ z := hjz
  have hj1 : j + 1 ≤ r.2.events.length := hjl
  have hsl : (l.slot : Time) + 1 ≤ a.slot := by exact_mod_cast hlt
  have hsl4 := mul_le_mul_of_nonneg_left hsl (by linarith only [hΔ] : (0 : Time) ≤ 4 * r.1.ΔAC)
  rw [mul_add, mul_one] at hsl4
  have hσl : σ ≤ l.slot := hl.2.1
  obtain ⟨A, hnotA, -, -, hslotA, -, -, hRootq, hWalk, hAH, -, -, -, -, -, -, -, -, -, hOrig, -⟩ :=
    walkInput_of_head_cast_locks_own hv hq hqa hon
  obtain ⟨-, -, -, -, -, -, hFmem, -⟩ := castFrame_facts hv hq hqa
  have hbroot := root_of_extends_right' ⟨q.frame.F, hFmem, rfl⟩ hFR
  -- the lock's counted ballot, emitted before the cast
  obtain ⟨-, c, ic, -, hc, hcs, hlc, -, -⟩ :=
    writtenAny_counted hv hnc hnet hzH hh.2.2 hCH hσ1 hgσ hl
  have hicj : ic < j := by
    by_contra! h
    have h1 := hmono (j + 1) (ic + 1) (by omega) (emittedAt_lt_length hv hc)
    have h2 := (emittedAt_time hv hc).2
    rw [hcs] at h2
    change evtTime r j ≤ r.2.cutTime (ic + 1) at h1
    linarith only [h1, h2, hjlo, hsl4, hΔ]
  -- `⟨l.target.root, PENDING⟩` is below the lock's target, hence below its counted ballot
  have hRT : RunExtends r ⟨l.target.root, .pending⟩ l.target := by
    by_cases hst : l.target.status = .pending
    · have h : (⟨l.target.root, .pending⟩ : Node) = l.target := by rw [← hst]
      rw [h]; exact runExtends_iff.mpr ⟨P, hP, .refl⟩
    · exact runExtends_iff.mpr ⟨P, hP, .single ⟨P, hP, hPr, Or.inl ⟨rfl, hPr.symm, hst⟩⟩⟩
  -- an earlier ballot of a later slot is above `⟨l.target.root, PENDING⟩`
  have above : ∀ b jb, jb < j → EmittedAt r b jb → l.slot < b.slot →
      RunExtends r ⟨l.target.root, .pending⟩ b.target := by
    intro b jb hjb hb hbs
    obtain ⟨R, hR, hRr, T, hT, hTr, hRT'⟩ := ballotAbove_iff.mp (hprior b jb hjb hb hbs)
    have h := runExtends_pending_of_anc (honestChildBinds hv hnc) hR hRT' b.target.status
    rw [hTr, hRr] at h
    exact h
  have common : ∀ {x d : Node}, RunExtends r x d → RunExtends r ⟨l.target.root, .pending⟩ d →
      NodesComparable r ⟨l.target.root, .pending⟩ x :=
    fun hx hb => nodesComparable_of_common hv hnc hb hx
  have hsubj := store_subset_honestBlocks hv hj1 hon
  -- the lock comparisons in the run
  have key : ∀ L ∈ A.locks, a.slot ≤ L.expiry →
      NodesComparable r ⟨l.target.root, .pending⟩ L.target ∨
        ∃ L₀ ∈ (Reads.atCut r (r.2.key a.signer) j).node.ac.locks, L₀.slot < σ ∧
          a.slot ≤ L₀.expiry ∧ RunExtends r L.target L₀.target := by
    intro L hL hexp
    rcases hOrig L hL with ⟨l₀, hl₀, hs₀, -, he₀, hloc⟩ | ⟨q', hq', hqs', -, ⟨x, hcx, hlocx⟩, -,
      hpool⟩
    · have hL0 : RunExtends r L.target l₀.target := runExtends_of_local hsubj hP hloc
      by_cases hσ₀ : l₀.slot < σ
      · exact Or.inr ⟨l₀, hl₀, hσ₀, he₀ ▸ hexp, hL0⟩
      refine Or.inl ?_
      suffices h₀ : NodesComparable r ⟨l.target.root, .pending⟩ l₀.target by
        rcases nodesComparable_iff.mp h₀ with h | h
        · exact common hL0 h
        · exact nodesComparable_iff.mpr (Or.inr (runExtends_trans hL0 h))
      have honj : r.2.point.HonestAt (r.2.key a.signer) (r.2.cutTime j) := fun hf =>
        hon (r.2.point.faultyAt_mono (hmono j (j + 1) (Nat.le_succ j) hj1) hf)
      obtain ⟨v₀, k₀, q₀', x₀, hW₀, hko₀, hfw₀⟩ := lock_writer_atCut_fast hv hjl.le honj hl₀
      have hl₀W : WrittenAny r σ z l₀ j := ⟨⟨v₀, k₀, q₀', x₀, hW₀, hko₀, hfw₀⟩, by omega, hjl.le,
        (hmono j (j + 1) (Nat.le_succ j) hj1).trans hjz⟩
      rcases lt_trichotomy l₀.slot l.slot with hlt₀ | heq₀ | hgt₀
      · exact common (hnode l₀ j le_rfl hl₀W c ic hicj hc (by omega))
          (runExtends_trans hRT hlc)
      · have hsz : 4 * r.1.ΔAC * l.slot + 3 * r.1.ΔAC ≤ z := by
          have := hjlo.trans hjz'
          linarith only [this, hsl4, hΔ]
        rcases nodesComparable_iff.mp
            (writtenAny_sameSlot_nodes hv hnc hnet hzH hCH hgσ' l n l₀ j hl hl₀W heq₀.symm hsz)
          with h | h
        · exact nodesComparable_iff.mpr (Or.inl (runExtends_trans hRT h))
        · exact common h hRT
      · obtain ⟨-, c₀, ic₀, hic₀, hc₀, hc₀s, hlc₀, -, -⟩ :=
          writtenAny_counted hv hnc hnet hzH hh.2.2 hCH hσ1 hgσ hl₀W
        exact common hlc₀ (above c₀ ic₀ hic₀ hc₀ (by omega))
    · -- a read of the cast event: optimistic, of the cast's slot
      refine Or.inl ?_
      have hqt := (tally_frame_retained r.2 (show r.2.ExecutionValid from hv) _ j hjl q' hq').1
      have hqt₀ := (tally_frame_retained r.2 (show r.2.ExecutionValid from hv) _ j hjl q hq).1
      rcases Compat.confirms_iff.mp hcx with ⟨hr, -⟩ | ⟨ho, -⟩
      · exfalso
        obtain ⟨_, _, _, -, A', hA', _⟩ := Family.regular_event hv _ hq' hr
        have hclock : q'.time = 4 * r.1.ΔAC * ((q'.slot + 1 : Nat) : Int) + 2 * r.1.ΔAC :=
          (AC.regTally_iff.mp hA').1
        have ht : q'.time = evtTime r j := hqt
        have hjhi := (head_cast_sends hv hq hqa).2.2.2
        rcases Nat.lt_or_ge (q'.slot + 1) a.slot with h | h
        · have h' : ((q'.slot + 1 : Nat) : Time) + 1 ≤ a.slot := by exact_mod_cast h
          have h4 := mul_le_mul_of_nonneg_left h' (by linarith only [hΔ] : (0 : Time) ≤ 4 * r.1.ΔAC)
          rw [mul_add, mul_one] at h4
          linarith only [h4, hclock, ht, hjlo, hΔ]
        · have h' : (a.slot : Time) ≤ ((q'.slot + 1 : Nat) : Time) := by exact_mod_cast h
          have h4 := mul_le_mul_of_nonneg_left h' (by linarith only [hΔ] : (0 : Time) ≤ 4 * r.1.ΔAC)
          linarith only [h4, hclock, ht, hjhi, hΔ]
      · have hqs'' := (AC.optTally_iff.mp (Family.optimistic_event hv _ hq' ho)).1
        have hqa' : q'.slot = a.slot := by
          rw [hqs'', hslotA, hqt, hqt₀]
        have hHalf := committeeHonestHalf_iff.mp hCH a.slot (by omega)
          (hjlo.trans (hjz'.trans hzH))
        obtain ⟨c', jc, hjc, hc', hc's, hxc⟩ := cast_optimistic_supporter hv hHalf hq' hjl ho
          hqa' hcx hpool hAH hnotA ha rfl
        have hLx : RunExtends r L.target x := runExtends_of_local hsubj hP hlocx
        exact common (runExtends_trans hLx (runExtends_of_tally hv hjl hon hq' hxc))
          (above c' jc hjc hc' (by omega))
  -- split on the recorded anchor's source
  have hd' := hd
  rw [walkInput_anchor hWalk hd] at hd' ⊢
  rcases AC.anchor_cases (sp := Family.params (Reads.atCut r (r.2.key a.signer) j))
      (A := AC.unlock _ A q.frame q.time (AC.views _ A q.frame q.time false)
        ((Family.params (Reads.atCut r (r.2.key a.signer) j)).slot q.time - 1))
      (Φ := q.frame) (t := q.time) with hF | ⟨l', hl', hl'e⟩
  · rw [hF]; exact Or.inl hFR
  rw [← hl'e] at hd' ⊢
  obtain ⟨l₀', h₀', -, -, -, -, -, -, hx₀⟩ := AC.mem_live hl'
  obtain ⟨l₁, h₁, hl₁⟩ := AC.unlock_target h₀'
  rcases hl₁ with hFp | h01
  · rw [hFp] at hx₀; exact Or.inl (hx₀.trans hFR)
  obtain ⟨L, hL, hexp, hLroot, -, -, -, -, h1L⟩ := AC.mem_live h₁
  have haL : Extends q.frame l'.target L.target := hx₀.trans (h01.trans h1L)
  rcases key L hL (hslotA ▸ hexp) with hc | ⟨L₀, hL₀, hσ₀, hexp₀, hLL₀⟩
  · have hcf : Extends q.frame ⟨l.target.root, .pending⟩ L.target ∨
        Extends q.frame L.target ⟨l.target.root, .pending⟩ := by
      rcases nodesComparable_iff.mp hc with h | h
      · exact Or.inl (runExtends_in_cast hv hnc hq hqa hj1 hon h hbroot hLroot)
      · exact Or.inr (runExtends_in_cast hv hnc hq hqa hj1 hon h hLroot hbroot)
    exact (comparable_of_extends hRootq hcf haL).symm
  · exact hpre l n hl P hP hPr a j ha hjz hlt hroots hprior hnode q hq hqa hFR _ dq hd' L₀ hL₀
      hσ₀ hexp₀ (runExtends_trans (runExtends_of_tally hv hjl hon hq haL) hLL₀)

end Consensus.EpbsGoldilocks

end
