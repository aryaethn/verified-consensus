module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastVoterCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PoolSeats
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.EmitOnce
import ConsensusLean.Lemmas.Tactic.Linarith
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.SplitReady
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.FullParentReady
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Head
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Service
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.PostReset
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.OlderHead
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.StartPrefix
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ChildBinds
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.SampleTiming
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes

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

/-- **`PostResetCoherent` holds in a drained run** under the committee bound from `slot(g) + 3`
(`postReset_entry_lock_cut`). -/
theorem postResetCoherent_of_drained {r : (epbsSystem ep V).Run}
    (hv : (epbsSystem ep V).Valid r) (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR : Time} {u : Nat}
    {z : Time} (hD : DrainedAt ep r g aR u z)
    (hF : CommitteeHonestHalf r ((g / (4 * r.1.ΔAC)).toNat + 3)) : PostResetCoherent r g z u :=
  postResetCoherent_iff.mpr (postReset_entry_lock_cut hv hnc hD hF)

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
(`hMaj` and `hSingle` of `OlderHead.splitF_head_of_honest`, honesty at the horizon). In a healthy
run (service horizon `z`) with the committee bound from `σ`, at an honest HEAD `a` cast by `z`
(slot at least `σ + 2`)
at its cast state `A`, with the previous slot's honest ballots relayed (`RelayedHeads`): every
horizon-honest seat of committee `a.slot - 1` casts (`honest_seat_casts`) and its ballot is pooled
before the freeze, so it participates; the other participants are faulty seats, fewer than half
of the committee; and an honest participant holds one ballot (`views_honest_unique`). -/
theorem castHonestMajority {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {g : Time} {z : Time}
    (hH : (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r)
    (hzH : z ≤ r.2.horizon) {σ : Nat}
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

/-! ### `hFullReady`: an honest FULL voter's sample reaches the proposer -/

/-- A path from a FULL node leaves it, if at all, through a FULL-binding child. -/
private theorem full_child_of_extends {n : Nat} {Φ : Frame n}
    (hRoot : Set.InjOn (fun B : Beacon n => B.root) Φ.tree) {B : Beacon n} (hB : B ∈ Φ.tree)
    {y : Node} (h : Extends Φ ⟨B.root, .full⟩ y) :
    y = ⟨B.root, .full⟩ ∨
      ∃ C ∈ Φ.tree, ChildBinds B C .full ∧ Extends Φ ⟨C.root, .pending⟩ y := by
  induction h with
  | refl => exact Or.inl rfl
  | @tail y' y _ he ih =>
    rcases ih with rfl | ⟨C, hC, hBC, hCy⟩
    · obtain ⟨B', hB', hB'r, hcase⟩ := he
      obtain rfl : B' = B := hRoot hB' hB hB'r
      rcases hcase with ⟨hp, -, -⟩ | ⟨hyp, C, hC, hCr, hBC⟩
      · cases hp
      · refine Or.inr ⟨C, hC, hBC, ?_⟩
        obtain ⟨yr, ys⟩ := y
        simp only at hCr hyp
        subst hCr hyp
        exact .refl
    · exact Or.inr ⟨C, hC, hBC, hCy.tail he⟩

/-- Every held ballot of the cast's views is pooled at the next cut, as itself or through a pooled
pair of its seat and slot. -/
private theorem views_held_pooled' {r : (epbsSystem ep V).Run} {a : HeadVote (Fintype.card V)}
    {j : Nat} {q : Tally (Fintype.card V)} {A : State (Fintype.card V)}
    (hA : CastState r (r.2.key a.signer) j q a A) {c : HeadVote (Fintype.card V)}
    (hc : c ∈ (AC.views (Family.params (Reads.atCut r (r.2.key a.signer) j)) A q.frame q.time
      false).held) :
    c.slot = a.slot - 1 ∧
      ∃ c₀ u, (c₀, u) ∈ (Reads.atCut r (r.2.key a.signer) (j + 1)).node.ac.heads ∧
      c₀.signer = c.signer ∧ c₀.slot = c.slot ∧ (c₀ ≠ c → ∃ c₁ u₁,
        (c₁, u₁) ∈ (Reads.atCut r (r.2.key a.signer) (j + 1)).node.ac.heads ∧ c₁ ≠ c₀ ∧
        c₁.signer = c.signer ∧ c₁.slot = c.slot) := by
  obtain ⟨-, -, has, -, -, -, -, hAH, -⟩ := castState_iff.mp hA
  obtain ⟨hs, hsrc⟩ := views_held_slot hc
  refine ⟨has ▸ hs, ?_⟩
  rcases hsrc with ⟨u, hu⟩ | hcnt | ⟨x, hx, y, hy, hxy, hxs, hys, hxk, hyk⟩
  · exact ⟨c, u, hAH hu, rfl, rfl, fun h => (h rfl).elim⟩
  · obtain ⟨⟨c', u⟩, hu, rfl⟩ := List.mem_map.mp hcnt
    exact ⟨c', u, hAH hu, rfl, rfl, fun h => (h rfl).elim⟩
  · obtain ⟨⟨x', ux⟩, hux, rfl⟩ := List.mem_map.mp hx
    obtain ⟨⟨y', uy⟩, huy, rfl⟩ := List.mem_map.mp hy
    exact ⟨x', ux, hAH hux, hxk, hxs, fun _ => ⟨y', uy, hAH huy, fun h => hxy h.symm, hyk, hys⟩⟩

/-- A held ballot of a seat honest at the horizon was emitted. -/
private theorem views_held_emitted' {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {a : HeadVote (Fintype.card V)} {j : Nat} (ha : EmittedAt r a j)
    {q : Tally (Fintype.card V)} {A : State (Fintype.card V)}
    (hA : CastState r (r.2.key a.signer) j q a A) {c : HeadVote (Fintype.card V)}
    (hc : c ∈ (AC.views (Family.params (Reads.atCut r (r.2.key a.signer) j)) A q.frame q.time
      false).held) (hck : r.2.point.HonestAt (r.2.key c.signer) r.2.horizon) :
    ∃ jc, EmittedAt r c jc := by
  have hjl : j < r.2.events.length := emittedAt_lt_length hv ha
  have hjH : r.2.cutTime (j + 1) ≤ r.2.horizon := by
    simp only [Model.Run.cutTime, List.getElem?_eq_getElem hjl]
    exact ((show r.2.ExecutionValid from hv).in_horizon _ (List.getElem_mem hjl)).2
  have honest : r.2.point.HonestAt (r.2.key c.signer) (r.2.cutTime (j + 1)) :=
    fun hf => hck (r.2.point.faultyAt_mono hjH hf)
  have once := honestEmitsOnce_iff.mp (honestEmitsOnce_of_run hv)
  obtain ⟨-, c₀, u, hu, hk₀, hs₀, hpair⟩ := views_held_pooled' hA hc
  obtain ⟨j₀, -, he₀⟩ := pool_ballot_emitted hv (i := j + 1) hjl hu (by rw [hk₀]; exact honest)
  by_cases h : c₀ = c
  · exact ⟨j₀, h ▸ he₀⟩
  · obtain ⟨c₁, u₁, hu₁, h10, hk₁, hs₁⟩ := hpair h
    obtain ⟨j₁, -, he₁⟩ := pool_ballot_emitted hv (i := j + 1) hjl hu₁ (by rw [hk₁]; exact honest)
    exact absurd (once c₁ c₀ j₁ j₀ he₁ he₀ (hk₁.trans hk₀.symm) (hs₁.trans hs₀.symm)) h10

/-- A tally frame's blocks are erasures of honest blocks held at the next cut. -/
private theorem tally_block_honest {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {y : V} {i : Nat} (hi : i < r.2.events.length)
    (hy : r.2.point.HonestAt y (r.2.cutTime (i + 1))) {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y i) {X : Beacon (Fintype.card V)} (hX : X ∈ q.frame.tree) :
    ∃ X₀ ∈ (Reads.atCut r y (i + 1)).node.fg.tree, X₀ ∈ HonestBlocks r ∧ X = eraseBlock X₀ := by
  obtain ⟨-, hsub⟩ := tally_frame_retained r.2 (show r.2.ExecutionValid from hv) y i hi q hq
  obtain ⟨X₀, hX₀, rfl⟩ := hsub hX
  exact ⟨X₀, hX₀, store_subset_honestBlocks hv (Nat.succ_le_of_lt hi) hy hX₀, rfl⟩

private theorem readyPayload_erase {n : Nat} {B : Beacon n} {s t : Envelope n → Prop} :
    ReadyPayload (eraseBlock B) s t id ↔ ReadyPayload B s t id := Iff.rfl

/-- **An honest FULL ballot's payload was sampled by its emission** (the source half of
`hFullReady`, independent of who later reads the sample). Let `c`, emitted at event `jc` by a seat
honest at the cut after it, target a node extending `⟨B, FULL⟩` among the honest blocks (`B`
itself at FULL, or a node above `B`'s FULL-binding child; any target age). Its voter was ready
for `B` at the cut after its cast: by its own walk's ready check when `c` targets `⟨B, FULL⟩`
(`tryHead_full_ready`), else by admission of the FULL-binding child of `B` on `c`'s line
(`FullParentsReady`). That readiness is a payload sample of `B` (`SampleSound`), by any `T₀` at or
after the cut. -/
theorem payloadSample_of_emittedFull_honestCut {r : (epbsSystem ep V).Run}
    (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {avail : PayloadId → Time → Prop}
    (hSS : SampleSound r avail) {c : HeadVote (Fintype.card V)} {jc : Nat}
    (hec : EmittedAt r c jc) (hxc : r.2.point.HonestAt (r.2.key c.signer) (r.2.cutTime (jc + 1)))
    {B : Beacon (Fintype.card V)} (hB : B ∈ HonestBlocks r)
    (hext : RunExtends r ⟨B.root, .full⟩ c.target) {T₀ : Time}
    (hT : r.2.cutTime (jc + 1) ≤ T₀) : PayloadSample r avail B T₀ := by
  have hcoh := heldBlocks_coherent hv hnc
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    hcoh.1.mono honestBlocks_subset_held
  set x := r.2.key c.signer with hxdef
  have hjcl : jc < r.2.events.length := emittedAt_lt_length hv hec
  obtain ⟨q', hq', hq'c, -⟩ := emittedAt_iff.mp hec
  obtain ⟨A', hA'⟩ := castState_of_tally hv hq' hq'c
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, ⟨self, e, he, hem⟩, -, hAE, hAO, -⟩ :=
    castState_iff.mp hA'
  -- the voter is ready for `B` at the cut after its cast
  have hready : ReadyPayload B (Reads.atCut r x (jc + 1)).node.ac.holds
      (Reads.atCut r x (jc + 1)).node.ac.sampled id := by
    obtain ⟨F₀, -, hrunE⟩ := runExtends_iff.mp hext
    rcases full_child_of_extends (Φ := ⟨HonestBlocks r, F₀, ∅⟩) hinj hB hrunE with
      ht | ⟨D, hD, hBD, hDc⟩
    · obtain ⟨B', hB', ht', -⟩ := tryHead_full_source _ A' q'.frame q'.time self e he hem
        (by rw [ht])
      obtain ⟨P, ⟨u, hu⟩, hPB, ⟨w, -, hw⟩⟩ :=
        tryHead_full_ready _ A' q'.frame q'.time self e he hem hB' ht'
      obtain ⟨B₀', -, hB₀', rfl⟩ := tally_block_honest hv hjcl hxc hq' hB'
      have hr : B₀'.root = B.root := by
        have h1 := congrArg Node.root (ht'.symm.trans ht)
        exact h1
      obtain rfl : B₀' = B := hinj hB₀' hB hr
      exact ⟨P, ⟨u, hAE hu⟩, hPB, ⟨w, hAO hw⟩⟩
    · obtain ⟨T, hT, hTr, hDT⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, F₀, ∅⟩) hinj hD hDc
      obtain ⟨T', hT', hT'r⟩ := emitted_target_held hv hq' hq'c
      have hT'H := store_subset_honestBlocks hv (Nat.succ_le_of_lt hjcl) hxc hT'
      obtain rfl : T' = T := hinj hT'H hT (hT'r.trans hTr.symm)
      have hBD₀ : Goldilocks.ParentIn (HonestBlocks r) B D := ⟨hB, hD, hBD.1⟩
      have hDT' : Goldilocks.Anc (HonestBlocks r) D T' := hDT
      have hBT : Goldilocks.Anc (HonestBlocks r) B T' := Relation.ReflTransGen.head hBD₀ hDT'
      have hst := store_anc_of_held_anc hcoh (hBT.mono honestBlocks_subset_held) hT'
      have hDst := store_anc_of_held_anc hcoh (hDT'.mono honestBlocks_subset_held) hT'
      have memL : ∀ {X Y : Beacon (Fintype.card V)}, (Reads.atCut r x (jc + 1)).node.fg.Anc X Y →
          Y ∈ (Reads.atCut r x (jc + 1)).node.fg.tree →
          X ∈ (Reads.atCut r x (jc + 1)).node.fg.tree := fun {X Y} h hY => by
        by_cases hXY : X = Y
        · exact hXY ▸ hY
        · exact (Goldilocks.Anc.mem h hXY).1
      exact readyPayload_erase.mpr (FullParentsReady.ready_of_binding
        (run_fullParentsReady r.2 (jc + 1) x) (memL hst hT') (memL hDst hT') hBD)
  -- a payload sample by `T₀`
  obtain ⟨P, ⟨u, hu⟩, hPB, ⟨w, hw⟩⟩ := hready
  obtain ⟨i', hi', hsend, -⟩ := envelope_admitted_stamp hv x hu
  have hcut : r.2.cutTime (jc + 1) = evtTime r jc := by
    simp only [Model.Run.cutTime, evtTime, List.getElem?_eq_getElem hjcl]
  have hi'jc : evtTime r i' ≤ evtTime r jc := Family.evtTime_le_evtTime hv (by omega) hjcl
  have hwle := sample_time_le_cut r.2 (show r.2.ExecutionValid from hv) x
    (Nat.succ_le_of_lt hjcl) hw
  have hav := hSS x (jc + 1) (Nat.succ_le_of_lt hjcl) hxc _ w hw
  have hid : (⟨P.slot, P.root, P.payload⟩ : PayloadId) = payloadId B := by
    obtain ⟨-, h1, h2, h3⟩ := hPB
    simp only [payloadId, h1, h2, ← h3, id]
  rw [hid] at hav
  refine payloadSample_iff.mpr ⟨P, x, i', w, hPB, hsend,
    fun hf => hxc (r.2.point.faultyAt_mono ?_ hf), ?_, hav, hwle.trans hT⟩
  · rw [hcut]; exact hi'jc
  · rw [← hcut] at hi'jc; exact hi'jc.trans hT

/-- `payloadSample_of_emittedFull_honestCut` for a voter honest at the horizon. -/
theorem payloadSample_of_emittedFull {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {avail : PayloadId → Time → Prop}
    (hSS : SampleSound r avail) {c : HeadVote (Fintype.card V)} {jc : Nat}
    (hec : EmittedAt r c jc) (hck : r.2.point.HonestAt (r.2.key c.signer) r.2.horizon)
    {B : Beacon (Fintype.card V)} (hB : B ∈ HonestBlocks r)
    (hext : RunExtends r ⟨B.root, .full⟩ c.target) {T₀ : Time}
    (hT : r.2.cutTime (jc + 1) ≤ T₀) : PayloadSample r avail B T₀ := by
  have hjcl : jc < r.2.events.length := emittedAt_lt_length hv hec
  have hjcH : r.2.cutTime (jc + 1) ≤ r.2.horizon := by
    simp only [Model.Run.cutTime, List.getElem?_eq_getElem hjcl]
    exact ((show r.2.ExecutionValid from hv).in_horizon _ (List.getElem_mem hjcl)).2
  exact payloadSample_of_emittedFull_honestCut hv hnc hSS hec
    (fun hf => hck (r.2.point.faultyAt_mono hjcH hf)) hB hext hT

open Classical in
/-- **A relayed envelope with an available payload is ready at a later honest cast's input**
(the cast consumer of a payload sample). At an honest HEAD cast `a` (tally `q`, event `j`) with
walk input `A` holding the pre-cast cut's envelopes and observations: let the caster hold an
envelope `P` binding `B`, first received by `e`, with `B`'s payload available at `t`, the caster
honest and awake on `[w, max (max t w) e + Δ]`, and that service deadline at most the cast time.
Then `B`'s payload is ready in `tryHead`'s input form, its sample stamped before the cast slot's
`ts + Δ` (ServiceR's sampling clause, `sample_before_max`). -/
theorem castInput_ready_of_envelope {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {avail : PayloadId → Time → Prop} (hS : ServiceR r avail) {v : V} {j : Nat}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {a : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a) {A : State (Fintype.card V)}
    (hEnv : ∀ x ∈ (Reads.atCut r v j).node.ac.envelopes, x ∈ A.envelopes)
    (hObs : ∀ x ∈ (Reads.atCut r v j).node.ac.observations, x ∈ A.observations)
    {B : Beacon (Fintype.card V)} {P : Envelope (Fintype.card V)} (hP : P.Binds B id)
    {t w e : Time} (ht : avail (payloadId B) t) (hw : 0 ≤ w)
    (hheld : (P, e) ∈ (Reads.atCut r v r.2.events.length).node.ac.envelopes)
    (hdl : max (max t w) e + r.1.ΔAC ≤ q.time) (hH : max (max t w) e + r.1.ΔAC ≤ r.2.horizon)
    (hHon : r.2.point.HonestAt v (max (max t w) e + r.1.ΔAC))
    (hAwake : r.2.point.AwakeOnClosed v w (max (max t w) e + r.1.ΔAC)) :
    let sp := Family.params (Reads.atCut r v j)
    ReadyPayload B A.holds (fun P => ∃ τ < sp.ts (sp.slot q.time) + sp.Δ,
      (⟨P.slot, P.root, P.payload⟩, τ) ∈ A.observations) id := by
  intro sp
  have hΔ := r.1.ΔAC_pos
  -- the first receipt of `P`
  let Lf := (Reads.atCut r v r.2.events.length).node.ac.envelopes
  let Fs := Lf.toFinset.filter (fun x : Envelope (Fintype.card V) × Time => x.1 = P)
  obtain ⟨x, hx, hmin⟩ := Fs.exists_min_image Prod.snd
    ⟨(P, e), Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hheld, rfl⟩⟩
  obtain ⟨hxL, hxP⟩ := Finset.mem_filter.mp hx
  obtain ⟨P', e₀⟩ := x
  simp only at hxP
  subst hxP
  have hfirst : ∀ τ, (P', τ) ∈ Lf → e₀ ≤ τ := fun τ hτ =>
    hmin (P', τ) (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hτ, rfl⟩)
  have he₀ : e₀ ≤ e := hfirst e hheld
  have hle : max (max t w) e₀ + r.1.ΔAC ≤ max (max t w) e + r.1.ΔAC := by
    have := max_le_max (le_refl (max t w)) he₀
    linarith
  obtain ⟨i, hi, -, hilt, hiP, u, hu, hsam⟩ := sample_before_max hS hP ht hw
    (List.mem_toFinset.mp hxL) hfirst (hle.trans hH)
    (fun hf => hHon (r.2.point.faultyAt_mono hle hf))
    (fun τ h₁ h₂ => hAwake τ h₁ (h₂.trans hle))
  -- the sampling cut precedes the cast
  obtain ⟨-, hjl, -⟩ := (head_cast_sends hv hq ha).1
  have htj : evtTime r j = q.time := (head_cast_sends hv hq ha).2.1
  obtain ⟨A₀, -, -, -, htimeout, -⟩ := walkInput_of_head_cast_lower r hv hq ha
  have hit : r.2.cutTime i < q.time := lt_of_lt_of_le hilt (hle.trans hdl)
  have hij : i ≤ j := by
    by_contra hn
    have hmono : r.2.cutTime (j + 1) ≤ r.2.cutTime i := cutTime_le hv (by omega) hi
    have : r.2.cutTime (j + 1) = evtTime r j := by
      simp only [Model.Run.cutTime, evtTime, List.getElem?_eq_getElem hjl]
    linarith
  have hid : (⟨P'.slot, P'.root, P'.payload⟩ : PayloadId) = payloadId B := by
    obtain ⟨-, h1, h2, h3⟩ := hP
    simp only [payloadId, h1, h2, ← h3, id]
  refine ⟨P', ⟨e₀, hEnv _ (envelope_mono r.2 hv v hij hjl.le hiP)⟩, hP, u, ?_, ?_⟩
  · exact (hu.trans_lt hit).trans_le htimeout
  · rw [hid]; exact hObs _ (samples_mono r.2 v hij hsam)

/-- **An honest supported FULL voter's payload sample reaches the proposer** (`hFullReady` of
`OlderHead.splitF_head_of_honest`). At an honest cast `a` of slot `k + 1` (event `j`, cast state
`A`), let a ballot `c` held in the cast's views, of a seat honest at the horizon, extend
`⟨B, FULL⟩` in the cast frame. Its voter emitted it by `ts k + Δ` and sampled `B`'s payload by
then (`payloadSample_of_emittedFull`), which is ready at the slot-`k+1` proposal's read
(`proposalRead_ready_sharp`). -/
theorem honestFull_proposalReady {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {avail : PayloadId → Time → Prop}
    (hS : ServiceR r avail) (hSS : SampleSound r avail) {g z : Time} (hnet : NetService r g z)
    {a : HeadVote (Fintype.card V)} {j : Nat} (ha : EmittedAt r a j)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key a.signer) j)
    {A : State (Fintype.card V)} (hA : CastState r (r.2.key a.signer) j q a A)
    {i k : Nat} {C : Beacon (Fintype.card V)} (hC : Proposed ep r i C) (hCs : C.slot = k + 1)
    (hak : a.slot = k + 1)
    (hy : r.2.point.HonestAt (r.2.key C.proposer) (evtTime r i)) (hz : evtTime r i ≤ z)
    (hg : g ≤ 4 * r.1.ΔAC * k + r.1.ΔAC)
    (hrs : ∀ k' ≤ i, RestartAt r (r.2.key C.proposer) k' →
      evtTime r k' ≤ 4 * r.1.ΔAC * k + r.1.ΔAC)
    (hAwake : r.2.point.AwakeOnClosed (r.2.key C.proposer) (4 * r.1.ΔAC * k)
      (4 * r.1.ΔAC * k + r.1.ΔAC + r.1.ΔAC))
    {B : Beacon (Fintype.card V)} (hB : B ∈ q.frame.tree) {c : HeadVote (Fintype.card V)}
    (hc : c ∈ (AC.views (Family.params (Reads.atCut r (r.2.key a.signer) j)) A q.frame q.time
      false).held)
    (hck : r.2.point.HonestAt (r.2.key c.signer) r.2.horizon)
    (hext : Extends q.frame ⟨B.root, .full⟩ c.target) :
    let L := proposalRead ep r i (r.2.key C.proposer) (4 * r.1.ΔAC * (k + 1 : Nat))
    ReadyPayload B L.node.ac.holds L.node.ac.sampled id := by
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hjl : j < r.2.events.length := emittedAt_lt_length hv ha
  obtain ⟨-, -, has, -, -, -, -⟩ := castState_iff.mp hA
  have hcs : c.slot = k := by have := (views_held_pooled' hA hc).1; omega
  -- the caster is honest at the cut after its cast
  obtain ⟨q₀, hq₀, hq₀a, hq₀h⟩ := emittedAt_iff.mp ha
  have hcastH : r.2.point.HonestAt (r.2.key a.signer) (r.2.cutTime (j + 1)) :=
    (tally_frame_retained r.2 (show r.2.ExecutionValid from hv) _ j hjl q₀ hq₀).1 ▸ hq₀h
  obtain ⟨jc, hec⟩ := views_held_emitted' hv ha hA hc hck
  obtain ⟨-, hcT₂⟩ := emittedAt_time hv hec
  obtain ⟨B₀, -, hB₀, rfl⟩ := tally_block_honest hv hjl hcastH hq hB
  have hsample := payloadSample_of_emittedFull hv hnc hSS hec hck hB₀
    (runExtends_of_tally hv hjl hcastH hq hext) (T₀ := 4 * r.1.ΔAC * k + r.1.ΔAC)
    (by rw [← hcs]; exact hcT₂)
  have hk0 : (0 : Time) ≤ 4 * r.1.ΔAC * k :=
    Int.mul_nonneg (Int.mul_nonneg (by decide) hΔ.le) (Int.natCast_nonneg _)
  exact readyPayload_erase.mpr (proposalRead_ready_sharp hv hS hnet hC hCs hy hz hk0
    (by linarith) (by push_cast; linarith) hg hrs hAwake hsample)

/-! ### `hReach` from next-slot ballot ancestry -/

/-- **Named input: the honest seats' ballots of slot `s` lie above the block of root `ρ`**
(the shape of `closeStoredLocks_of_window_casts`' `hNext`): every ballot of slot `s` emitted by
a seat of committee `s` honest at the horizon targets a node extending `⟨ρ, PENDING⟩` among the
honest blocks. In `report_follow`'s frame window it comes from the earlier warm proposals'
HEAD unanimity. -/
def NextBallotsAbove (r : (epbsSystem ep V).Run) (ρ s : Nat) : Prop :=
  ∀ c jc, EmittedAt r c jc → r.2.point.HonestAt (r.2.key c.signer) r.2.horizon →
    c.signer ∈ r.2.sel (.c1 s) → c.slot = s → RunExtends r ⟨ρ, .pending⟩ c.target

theorem nextBallotsAbove_iff {r : (epbsSystem ep V).Run} {ρ s : Nat} :
    NextBallotsAbove r ρ s ↔ ∀ c jc, EmittedAt r c jc →
      r.2.point.HonestAt (r.2.key c.signer) r.2.horizon →
      c.signer ∈ r.2.sel (.c1 s) → c.slot = s → RunExtends r ⟨ρ, .pending⟩ c.target := Iff.rfl

/-- `NextBallotsAbove` passes down honest ancestry. -/
theorem NextBallotsAbove.of_anc {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {X Y : Beacon (Fintype.card V)} (hX : X ∈ HonestBlocks r)
    (hXY : Goldilocks.Anc (HonestBlocks r) X Y) {s : Nat} (h : NextBallotsAbove r Y.root s) :
    NextBallotsAbove r X.root s := fun c jc hc hh hs hcs =>
  runExtends_trans (runExtends_pending_of_anc
    (honestChildBinds_iff.mpr (honestChildBinds_of_run hv hnc)) hX hXY .pending)
    (h c jc hc hh hs hcs)

private theorem present_keep {x : Node} {k : Bool} (h : (AC.present x k).status = .pending) :
    k = true := by
  unfold AC.present at h
  dsimp only at h
  cases k
  · by_cases hx : x.status = .pending <;> simp_all
  · rfl

/-- A PENDING HEAD names a block of the cast's slot: `present` exposes a PENDING tip as EMPTY
unless its beacon is of the current slot. -/
private theorem tryHead_pending_slot (sp : Goldilocks.AC.ACParams) (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) (self : Fin sp.n) (e : AC.Em sp)
    (he : e ∈ (AC.tryHead sp A Φ t self).2) {v : HeadVote sp.n} (hv : e.msg = .head v)
    (hp : v.target.status = .pending) : (AC.beacon sp Φ v.target).slot = sp.slot t := by
  classical
  have key : ∀ x : Node, AC.present x ((AC.beacon sp Φ x).slot == sp.slot t) = v.target →
      (AC.beacon sp Φ v.target).slot = sp.slot t := fun x hx => by
    have hk := present_keep (k := (AC.beacon sp Φ x).slot == sp.slot t) (by rw [hx]; exact hp)
    have hr : v.target.root = x.root := by rw [← hx]; rfl
    have hb : AC.beacon sp Φ v.target = AC.beacon sp Φ x := by
      unfold AC.beacon; simp only [hr]
    rw [hb]; exact beq_iff_eq.mp hk
  unfold AC.tryHead at he
  dsimp only at he
  split at he
  · cases he
  split at he
  · cases he
  split at he
  · cases he
  have hm := congrArg (fun z : AC.Em sp => z.msg) (List.mem_singleton.mp he)
  exact key _ (congrArg Ballot.target (Message.head.inj (hm.symm.trans hv)))

/-- A path from a PENDING node is trivial or passes one of its two resolved nodes. -/
private theorem extends_pending_head {n : Nat} {Φ : Frame n} {ρ : Nat} {y : Node}
    (h : Extends Φ ⟨ρ, .pending⟩ y) :
    y = ⟨ρ, .pending⟩ ∨ Extends Φ ⟨ρ, .empty⟩ y ∨ Extends Φ ⟨ρ, .full⟩ y := by
  rcases Relation.ReflTransGen.cases_head h with he | ⟨z, hz, hzy⟩
  · exact Or.inl he.symm
  obtain ⟨B, -, hBr, ⟨-, hzr, hzs⟩ | ⟨-, C, -, -, hBC⟩⟩ := hz
  · obtain ⟨zr, zs⟩ := z
    simp only at hzr hzs hBr
    subst hzr
    rw [hBr] at hzy
    cases zs
    · exact (hzs rfl).elim
    · exact Or.inr (Or.inr hzy)
    · exact Or.inr (Or.inl hzy)
  · exact hBC.2.2.elim

/-- **`hReach` from next-slot ballot ancestry.** At an honest cast `a` (event `j`, tally `q`,
cast state `A`) with the previous slot's honest ballots relayed and resolved (`RelayedHeads`,
`RelayedResolved`), let `B` be a cast-frame block at least two slots older than `a`. If the honest
seats' ballots of slot `a.slot - 1` lie above `B` (`NextBallotsAbove`), every horizon-honest
participant of the cast's views holds a supported ballot crossing `B`'s split (`ballot_cover`;
the target is not `⟨B, PENDING⟩`, which only names a block of the ballot's own slot). -/
theorem hReach_of_nextBallots {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {a : HeadVote (Fintype.card V)} {j : Nat}
    (ha : EmittedAt r a j) {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r (r.2.key a.signer) j) (hqa : q.emittedHead = some a)
    (hqh : r.2.point.HonestAt (r.2.key a.signer) q.time) {A : State (Fintype.card V)}
    (hA : CastState r (r.2.key a.signer) j q a A)
    (hRH : RelayedHeads r (a.slot - 1) (r.2.key a.signer) j)
    (hRR : RelayedResolved r (a.slot - 1) (r.2.key a.signer) j)
    {B : Beacon (Fintype.card V)} (hB : B ∈ q.frame.tree) (hBs : B.slot + 2 ≤ a.slot)
    (hNext : NextBallotsAbove r B.root (a.slot - 1)) :
    let D := AC.views (Family.params (Reads.atCut r (r.2.key a.signer) j)) A q.frame q.time false
    ∀ i ∈ D.participants, r.2.point.HonestAt (r.2.key i) r.2.horizon →
      ∃ c ∈ D.held, c.signer = i ∧ c ∈ D.support ∧
        (Extends q.frame ⟨B.root, .empty⟩ c.target ∨ Extends q.frame ⟨B.root, .full⟩ c.target) := by
  intro D i hi hih
  have hcoh := heldBlocks_coherent hv hnc
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    hcoh.1.mono honestBlocks_subset_held
  have hjl : j < r.2.events.length := emittedAt_lt_length hv ha
  have hcastH : r.2.point.HonestAt (r.2.key a.signer) (r.2.cutTime (j + 1)) :=
    (tally_frame_retained r.2 (show r.2.ExecutionValid from hv) _ j hjl q hq).1 ▸ hqh
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨jc, hec⟩ := views_held_emitted' hv ha hA hc hih
  have hcs : c.slot = a.slot - 1 := (views_held_pooled' hA hc).1
  have hrun := hNext c jc hec hih (castViews_seated hv hA hi) hcs
  obtain ⟨B₀, -, hB₀, rfl⟩ := tally_block_honest hv hjl hcastH hq hB
  obtain ⟨F₀, -, hrun'⟩ := runExtends_iff.mp hrun
  obtain ⟨T, hT, hTr, hBT⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, F₀, ∅⟩) hinj hB₀ hrun'
  have hBT' : Goldilocks.Anc (HonestBlocks r) B₀ T := hBT
  obtain ⟨-, -, -, -, -, -, -, -, hFjP, -⟩ := castStore_facts hv hnc hq hqa hqh hB₀ hB rfl
  -- the ballot is pooled before the freeze
  have hjH : r.2.cutTime (j + 1) ≤ r.2.horizon := by
    simp only [Model.Run.cutTime, List.getElem?_eq_getElem hjl]
    exact ((show r.2.ExecutionValid from hv).in_horizon _ (List.getElem_mem hjl)).2
  have hjj : r.2.cutTime j ≤ r.2.cutTime (j + 1) :=
    cutTime_le hv (Nat.le_succ j) (by omega : j + 1 ≤ r.2.events.length)
  have hcj : r.2.point.HonestAt (r.2.key c.signer) (r.2.cutTime j) :=
    fun hf => hih (r.2.point.faultyAt_mono (hjj.trans hjH) hf)
  have hpool : ∃ u, u < 4 * r.1.ΔAC * (a.slot - 1 : Nat) + 3 * r.1.ΔAC ∧
      (c, u) ∈ (Reads.atCut r (r.2.key a.signer) j).node.ac.heads := by
    rcases relayedHeads_iff.mp hRH c jc hec hcs with h |
        ⟨c₁, c₂, -, h1, -, hk1, -, hs1, -, ⟨u₁, -, hm1⟩, -⟩
    · exact h
    · obtain ⟨j₁, -, he₁⟩ := pool_ballot_emitted hv (i := j) hjl.le hm1 (by rw [hk1]; exact hcj)
      exact absurd (honestEmitsOnce_iff.mp (honestEmitsOnce_of_run hv) c₁ c j₁ jc he₁ hec hk1
        (hs1.trans hcs.symm)) h1
  obtain ⟨hheld, hsup, hext⟩ := ballot_cover hv hnc ha hq hqa hqh hA hB₀ hB rfl (by omega) hcs
    hpool hT hTr hBT' (emitted_target_shape hv hnc hec hT hTr)
    (relayedResolved_iff.mp hRR c jc hec hcs T hT hTr (hFjP.trans hBT'))
  refine ⟨c, hheld, rfl, hsup, ?_⟩
  rcases extends_pending_head hext with ht | h | h
  · -- a PENDING target names a block of the ballot's slot, but `B` is older
    exfalso
    obtain ⟨q', hq', hq'c, -⟩ := emittedAt_iff.mp hec
    obtain ⟨A', hA'⟩ := castState_of_tally hv hq' hq'c
    obtain ⟨-, -, hcs', -, -, -, -, -, -, -, -, ⟨self, e, he, hem⟩, -⟩ := castState_iff.mp hA'
    have hjcl : jc < r.2.events.length := emittedAt_lt_length hv hec
    have hjcH : r.2.cutTime (jc + 1) ≤ r.2.horizon := by
      simp only [Model.Run.cutTime, List.getElem?_eq_getElem hjcl]
      exact ((show r.2.ExecutionValid from hv).in_horizon _ (List.getElem_mem hjcl)).2
    have hxc : r.2.point.HonestAt (r.2.key c.signer) (r.2.cutTime (jc + 1)) :=
      fun hf => hih (r.2.point.faultyAt_mono hjcH hf)
    have hslot := tryHead_pending_slot _ A' q'.frame q'.time self e he hem (by rw [ht])
    obtain ⟨X, hX, hXr⟩ := tryHead_target_root A' q'.frame q'.time self
      (cast_frame_F_mem r hv hq' hq'c) e he c hem
    have hex : ∃ Y ∈ q'.frame.tree, Y.root = c.target.root := ⟨X, hX, hXr⟩
    have hbm : AC.beacon _ q'.frame c.target ∈ q'.frame.tree ∧
        (AC.beacon _ q'.frame c.target).root = c.target.root := by
      unfold AC.beacon
      split
      · rename_i h; exact h.choose_spec
      · contradiction
    obtain ⟨Y₀, -, hY₀, hY₀e⟩ := tally_block_honest hv hjcl hxc hq' hbm.1
    have hYr : Y₀.root = B₀.root := by
      have h1 := congrArg Goldilocks.Block.root hY₀e
      have h2 := congrArg Node.root ht
      exact (h1.symm.trans hbm.2).trans h2
    obtain rfl : B₀ = Y₀ := hinj hB₀ hY₀ hYr.symm
    have h3 : (AC.beacon _ q'.frame c.target).slot = B₀.slot := by rw [hY₀e]; rfl
    have h4 : (eraseBlock B₀).slot = B₀.slot := rfl
    have h5 : B₀.slot = (Family.params (Reads.atCut r (r.2.key c.signer) jc)).slot q'.time :=
      h3.symm.trans hslot
    omega
  · exact Or.inl h
  · exact Or.inr h

/-! ### The proposer's readiness at an older FULL win -/

/-- **An older FULL win at the cast is ready at the proposal's read.** At an honest cast `a` of
slot `k + 1` (event `j`, tally `q`, cast state `A`), in a healthy run (service horizon `z`) with
the committee bound,
the previous slot's honest ballots relayed and resolved, and the slot-`k+1` proposal `C` read
under service: for a cast-frame block `B` of slot below `k` passing the older gate
`OlderFullWins q.frame q.heads B`, when the honest seats' slot-`k` ballots lie above `B`
(`NextBallotsAbove`) in case `B`'s parent is not viable (the strict-majority arm needs no
ancestry), the proposal's read is ready for `B`'s payload. Some honest supported
ballot extends `⟨B, FULL⟩` (`honestFull_of_olderFullWins`, with `castHonestMajority` and
`hReach_of_nextBallots`), and its voter's sample reaches the proposer
(`honestFull_proposalReady`). Frame-independent: the caller transports the domain. -/
theorem olderFull_proposalReady {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {avail : PayloadId → Time → Prop}
    (hS : ServiceR r avail) (hSS : SampleSound r avail) {g z : Time}
    (hH : (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r)
    (hzH : z ≤ r.2.horizon) (hnet : NetService r g z) {σ : Nat}
    (hCH : CommitteeHonestHalf r σ) (hgσ : g ≤ 4 * r.1.ΔAC * σ)
    {a : HeadVote (Fintype.card V)} {j : Nat} (ha : EmittedAt r a j)
    (hjz : r.2.cutTime (j + 1) ≤ z) (hσa : σ + 2 ≤ a.slot)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key a.signer) j)
    (hqa : q.emittedHead = some a) (hqh : r.2.point.HonestAt (r.2.key a.signer) q.time)
    {A : State (Fintype.card V)} (hA : CastState r (r.2.key a.signer) j q a A)
    (hRH : RelayedHeads r (a.slot - 1) (r.2.key a.signer) j)
    (hRR : RelayedResolved r (a.slot - 1) (r.2.key a.signer) j)
    {i k : Nat} {C : Beacon (Fintype.card V)} (hC : Proposed ep r i C) (hCs : C.slot = k + 1)
    (hak : a.slot = k + 1)
    (hy : r.2.point.HonestAt (r.2.key C.proposer) (evtTime r i)) (hz : evtTime r i ≤ z)
    (hg : g ≤ 4 * r.1.ΔAC * k + r.1.ΔAC)
    (hrs : ∀ k' ≤ i, RestartAt r (r.2.key C.proposer) k' →
      evtTime r k' ≤ 4 * r.1.ΔAC * k + r.1.ΔAC)
    (hAwake : r.2.point.AwakeOnClosed (r.2.key C.proposer) (4 * r.1.ΔAC * k)
      (4 * r.1.ΔAC * k + r.1.ΔAC + r.1.ΔAC))
    {B : Beacon (Fintype.card V)} (hB : B ∈ q.frame.tree) (hBk : B.slot < k)
    (hG : OlderFullWins q.frame q.heads B)
    (hNext : ¬ ForkChoice.parentViable q.frame B → NextBallotsAbove r B.root k) :
    let P := eraseState (proposalRead ep r i (r.2.key C.proposer)
      (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac
    ReadyPayload B P.holds P.sampled id := by
  intro P
  obtain ⟨-, -, -, -, -, -, hW, -⟩ := castState_iff.mp hA
  obtain ⟨aq, dq, hqd⟩ := recorded_domain_exists hW
  have hheads := (walk_head_eq hW hqd).1
  obtain ⟨hMaj, hSingle⟩ := castHonestMajority hv hH hzH hCH hgσ ha hjz hσa hRH hA
  rw [hheads] at hG
  have hR := (Classical.em (ForkChoice.parentViable q.frame B)).imp_right fun hpv =>
    hReach_of_nextBallots hv hnc ha hq hqa hqh hA hRH hRR hB (by omega)
      (by rw [hak]; exact hNext hpv)
  obtain ⟨c, hc, -, hck, hext⟩ := honestFull_of_olderFullWins
    (fun k => r.2.point.HonestAt (r.2.key k) r.2.horizon) hMaj hSingle hR hG
  exact honestFull_proposalReady hv hnc hS hSS hnet ha hq hA hC hCs hak hy hz hg hrs hAwake hB hc
    hck hext

end Consensus.EpbsGoldilocks

end
