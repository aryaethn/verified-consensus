module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastVoterCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PoolSeats
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.EmitOnce
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # The older viable-head FULL rival at run level

Run-level inputs of `OlderHead.splitF_head_of_honest`.

`PostResetCoherent` (adversarial checks §19): above the reset height, every FG height step of a
block in an honest store, by justification or by timeout, needs a quorum of rows naming the
entry it leaves, hence an honest post-reset row, whose source lies under an honest post-reset high
fast lock. So the entry a high block `W` left lies under such a lock. The older-edge replay uses
it with `W` a witness of `hmax = h(P) + 2` and the entry `B`, the older viable head whose parent
`P` is not viable. -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

/-- **Named hypothesis: post-reset height steps are covered by honest high fast locks.** At every
cut `i` from the start of slot `u + 1` up to `z` of a node honest there, every block `W` of its FG
store at height at least `resetHeight + 2`, and every self-entry `X` (`σ[X].Th = X`) below `W`
one height lower (the entry `W`'s chain left, `entry_at_height`), there is an honest post-reset
high fast lock (`HighLock` from slot `slot(g) + 3`, above the reset height), held by cut `i`, of
slot at most the cut's, whose target beacon descends from `X` among the honest blocks. (A block's
slot does not bound its rows' release: a faulty proposer can backdate `W`.) -/
def PostResetCoherent (r : (epbsSystem ep V).Run) (g z : Time) (u : Nat) : Prop :=
  ∀ y i, i ≤ r.2.events.length → 4 * r.1.ΔAC * ((u + 1 : Nat) : Int) ≤ r.2.cutTime i →
    r.2.cutTime i ≤ z → r.2.point.HonestAt y (r.2.cutTime i) →
    let st := (Reads.atCut r y i).node.fg
    ∀ W ∈ st.tree, resetHeight r g + 2 ≤ (st.σ W.root).h →
    ∀ X ∈ st.tree, st.Anc X W → (st.σ X.root).h + 1 = (st.σ W.root).h →
      (st.σ X.root).Th = X.root →
      ∃ l n, n ≤ i ∧ HighLock r ((g / (4 * r.1.ΔAC)).toNat + 3) (resetHeight r g) l n ∧
        l.slot ≤ (r.2.cutTime i / (4 * r.1.ΔAC)).toNat ∧
          ∃ Xh ∈ HonestBlocks r, Xh.root = X.root ∧ ∃ L ∈ HonestBlocks r,
            L.root = l.target.root ∧ Goldilocks.Anc (HonestBlocks r) Xh L

theorem postResetCoherent_iff {r : (epbsSystem ep V).Run} {g z : Time} {u : Nat} :
    PostResetCoherent r g z u ↔
      ∀ y i, i ≤ r.2.events.length → 4 * r.1.ΔAC * ((u + 1 : Nat) : Int) ≤ r.2.cutTime i →
        r.2.cutTime i ≤ z → r.2.point.HonestAt y (r.2.cutTime i) →
        let st := (Reads.atCut r y i).node.fg
        ∀ W ∈ st.tree, resetHeight r g + 2 ≤ (st.σ W.root).h →
        ∀ X ∈ st.tree, st.Anc X W → (st.σ X.root).h + 1 = (st.σ W.root).h →
          (st.σ X.root).Th = X.root →
          ∃ l n, n ≤ i ∧ HighLock r ((g / (4 * r.1.ΔAC)).toNat + 3) (resetHeight r g) l n ∧
            l.slot ≤ (r.2.cutTime i / (4 * r.1.ΔAC)).toNat ∧
              ∃ Xh ∈ HonestBlocks r, Xh.root = X.root ∧ ∃ L ∈ HonestBlocks r,
                L.root = l.target.root ∧
                Goldilocks.Anc (HonestBlocks r) Xh L :=
  Iff.rfl

/-- The participants of an honest cast's views are seats of the previous slot's committee. -/
private theorem castViews_seated {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {a : HeadVote (Fintype.card V)} {j : Nat} {q : Tally (Fintype.card V)}
    {A : State (Fintype.card V)} (hA : CastState r (r.2.key a.signer) j q a A) :
    (AC.views (Family.params (Reads.atCut r (r.2.key a.signer) j)) A q.frame q.time
      false).participants ⊆ r.2.sel (.c1 (a.slot - 1)) := by
  classical
  intro k hk
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hk
  obtain ⟨-, -, has, -, -, -, -, hAH, -⟩ := castState_iff.mp hA
  obtain ⟨hs, hsrc⟩ := views_held_slot hc
  have seat := fun x u (hu : (x, u) ∈ A.heads) =>
    (Compat.seated_iff.mp (Compat.seated_atCut hv (r.2.key a.signer) (j + 1))).2 _ (hAH hu)
  rw [← has] at hs
  rcases hsrc with ⟨u, hu⟩ | hcnt | ⟨x, hx, y, hy, -, hxs, -, hxk, -⟩
  · rw [← hs]; exact seat c u hu
  · obtain ⟨⟨c', u⟩, hu, rfl⟩ := List.mem_map.mp hcnt
    rw [← hs]; exact seat _ u hu
  · obtain ⟨⟨x', ux⟩, hux, rfl⟩ := List.mem_map.mp hx
    rw [← hs, ← hxs, ← hxk]; exact seat x' ux hux

open Classical in
/-- **The cast's participants have an honest majority, each honest one with one ballot**
(`hMaj` and `hSingle` of `OlderHead.splitF_head_of_honest`, honesty at the horizon). In a drained
run with the committee bound from `σ`, at an honest HEAD `a` cast by `z` (slot at least `σ + 2`)
at its cast state `A`, with the previous slot's honest ballots relayed (`RelayedHeads`): every
horizon-honest seat of committee `a.slot - 1` casts (`honest_seat_casts`) and its ballot is pooled
before the freeze, so it participates; the other participants are faulty seats, fewer than half
of the committee; and an honest participant holds one ballot (`views_honest_unique`). -/
theorem castHonestMajority {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {g aR : Time} {u : Nat} {z : Time} (hD : DrainedAt ep r g aR u z) {σ : Nat}
    (hCH : CommitteeHonestHalf r σ) (hgσ : g ≤ 4 * r.1.ΔAC * σ)
    {a : HeadVote (Fintype.card V)} {j : Nat} (ha : EmittedAt r a j)
    (hjz : r.2.cutTime (j + 1) ≤ z) (hσa : σ + 2 ≤ a.slot)
    (hRH : RelayedHeads r (a.slot - 1) (r.2.key a.signer) j)
    {q : Tally (Fintype.card V)} {A : State (Fintype.card V)}
    (hA : CastState r (r.2.key a.signer) j q a A) :
    let D := AC.views (Family.params (Reads.atCut r (r.2.key a.signer) j)) A q.frame q.time false
    (D.participants.filter fun k => ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon).card <
        (D.participants.filter fun k => r.2.point.HonestAt (r.2.key k) r.2.horizon).card ∧
      ∀ k ∈ D.participants, r.2.point.HonestAt (r.2.key k) r.2.horizon →
        (D.held.filter fun v => v.signer = k).card ≤ 1 := by
  intro D
  have hH := hD.2.2.1
  have hzH : z ≤ r.2.horizon := hD.2.2.2.2.2
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hawake : ∀ v t, max g 0 ≤ t → t ≤ r.2.horizon → r.2.point.HonestAt v t →
      r.1.awake v t = true := hH.2.1.2
  have hta := (emittedAt_time hv ha).1
  have hjl : j < r.2.events.length := emittedAt_lt_length hv ha
  obtain ⟨⟨hLH, -, -, -⟩, -, has, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := castState_iff.mp hA
  have hcast : (4 * r.1.ΔAC * (a.slot - 1 : Nat) + 3 * r.1.ΔAC : Time) ≤ z := by
    have h1 : ((a.slot - 1 : Nat) : Int) = (a.slot : Int) - 1 := by omega
    rw [h1]
    linarith
  have hgs : g ≤ 4 * r.1.ΔAC * ((a.slot - 1 : Nat) - 1 : Nat) := by
    refine hgσ.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
    exact_mod_cast (show σ ≤ a.slot - 1 - 1 by omega)
  have hjz' : r.2.cutTime j ≤ r.2.horizon :=
    (cutTime_le hv (Nat.le_succ j) (by omega : j + 1 ≤ r.2.events.length)).trans
      (hjz.trans hzH)
  have hs0 : (Family.params (Reads.atCut r (r.2.key a.signer) j)).slot q.time ≠ 0 := by
    rw [← has]; omega
  have hF : Goldilocks.AC.freeze (Family.params (Reads.atCut r (r.2.key a.signer) j))
      ((Family.params (Reads.atCut r (r.2.key a.signer) j)).slot q.time) =
      4 * r.1.ΔAC * (a.slot - 1 : Nat) + 3 * r.1.ΔAC := by
    rw [← has]
    unfold Goldilocks.AC.freeze
    rw [show ((a.slot : Nat) : Int) - 1 = ((a.slot - 1 : Nat) : Int) by omega]
    rfl
  set S := (r.2.sel (.c1 (a.slot - 1))).filter
    (fun k => r.2.point.HonestAt (r.2.key k) r.2.horizon) with hSdef
  -- each horizon-honest seat participates
  have hS : S ⊆ D.participants.filter fun k => r.2.point.HonestAt (r.2.key k) r.2.horizon := by
    intro k hk
    obtain ⟨hkS, hkh⟩ := Finset.mem_filter.mp hk
    obtain ⟨c, jc, hc, hck, hcs⟩ := honest_seat_casts hv hzH hawake (a.slot - 1) (by omega)
      hgs hcast k hkS hkh
    have hcj : r.2.point.HonestAt (r.2.key c.signer) (r.2.cutTime j) :=
      fun hf => (hck ▸ hkh) (r.2.point.faultyAt_mono hjz' hf)
    have hpool : ∃ u, u < 4 * r.1.ΔAC * (a.slot - 1 : Nat) + 3 * r.1.ΔAC ∧
        (c, u) ∈ (Reads.atCut r (r.2.key a.signer) j).node.ac.heads := by
      rcases relayedHeads_iff.mp hRH c jc hc hcs with h |
          ⟨c₁, c₂, -, h1, -, hk1, -, hs1, -, ⟨u₁, -, hm1⟩, -⟩
      · exact h
      · obtain ⟨j₁, -, he₁⟩ := pool_ballot_emitted hv (i := j) hjl.le hm1 (by rw [hk1]; exact hcj)
        exact absurd (honestEmitsOnce_iff.mp (honestEmitsOnce_of_run hv) c₁ c j₁ jc he₁ hc hk1
          (hs1.trans hcs.symm)) h1
    obtain ⟨u', hu', hm⟩ := hpool
    have hheld := views_held_of_frozen (Φ := q.frame) hs0 (by rw [← has]; exact hcs)
      ⟨u', by rw [hF]; exact hu', hLH hm⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨c, hheld, hck⟩, hkh⟩
  -- the other participants are faulty seats
  have hO : (D.participants.filter fun k => ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon) ⊆
      (r.2.sel (.c1 (a.slot - 1))).filter
        fun k => ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon := by
    intro k hk
    obtain ⟨hkp, hkh⟩ := Finset.mem_filter.mp hk
    exact Finset.mem_filter.mpr ⟨castViews_seated hv hA hkp, hkh⟩
  have hcard : (r.2.sel (.c1 (a.slot - 1))).card = min (Fintype.card V) ep.headSeats := by
    have h := (show r.2.ExecutionValid from hv).selValid (.c1 (a.slot - 1))
    change (r.2.sel (.c1 (a.slot - 1))).card = min ep.headSeats (Fintype.card V) at h
    rw [h, min_comm]
  have hhalf := committeeHonestHalf_iff.mp hCH (a.slot - 1) (by omega) (by
    have h1 : ((a.slot - 1 : Nat) : Int) = (a.slot : Int) - 1 := by omega
    rw [h1]; linarith)
  have hhalf' : 2 * ((r.2.sel (.c1 (a.slot - 1))).filter fun k =>
      ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon).card <
      min (Fintype.card V) ep.headSeats := by
    convert hhalf
  have hsplit : S.card + ((r.2.sel (.c1 (a.slot - 1))).filter fun k =>
      ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon).card =
      (r.2.sel (.c1 (a.slot - 1))).card := by
    rw [hSdef]
    convert Finset.card_filter_add_card_filter_not (s := r.2.sel (.c1 (a.slot - 1)))
      (fun k => r.2.point.HonestAt (r.2.key k) r.2.horizon)
  have h1 := Finset.card_le_card hS
  have h2 := Finset.card_le_card hO
  refine ⟨by omega, fun k hk hkh => Finset.card_le_one.mpr fun x hx y hy => ?_⟩
  obtain ⟨hx, hxk⟩ := Finset.mem_filter.mp hx
  obtain ⟨hy, hyk⟩ := Finset.mem_filter.mp hy
  exact (views_honest_unique hv ha hA hx hy (hyk.trans hxk.symm) (hxk ▸ hkh)).symm

end Consensus.EpbsGoldilocks

end
