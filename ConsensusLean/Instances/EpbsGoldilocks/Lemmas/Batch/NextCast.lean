module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastStep
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.NextSlotLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastAnchor
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ReadMajority
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # An honest next-slot cast in a drained run

`castBallot_above` instantiated in a drained run (`nextCast_above`): the FG reset obligations at
the cast's store come from `castStore_lineReset` (the honest targets on `b`'s line from the high
joint locks comparable with `b`, and `b`'s state above the reset height from a seed ballot naming
`b`, `hHigh_of_drained`), the voter's finalized block is below `b` (`finalized_anc_candidate`), the
seat votes are the honest view majority of the slot-`b.slot` views (`honestViewMajority_of_drained`)
naming `⟨b, PENDING⟩`, and the recorded walk anchor is on `b`'s line (`castAnchor_comparable`).
The state readiness at the cast and the line of the pre-cast locks stay inputs. -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks Goldilocks.AC

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **An honest next-slot cast in a drained run is at or above the candidate.** Let `v`, honest
after event `j`, emit the slot-`(b.slot + 1)` HEAD `a` with the tally `q`,
with the honest block `b` in its store before the event, the voter's store after the event of
slots at most `b.slot + 1`, and a seed ballot naming `b` of slot at least `u`. Given that every
high joint lock held by cut `j + 1` is comparable with `b`, that horizon-honest slot-`b.slot`
ballots name `b`'s root, and the shape premises of the honest view majority at the cast, the
state readiness at the cast (`hReady`) and the line of the pre-cast locks of slot `b.slot` or later
(`hRun`), `a`'s target is at or above `⟨b, PENDING⟩`. -/
theorem nextCast_above (hv : (epbsSystem ep V).Valid r) (hnc : ¬ (epbsSystem ep V).Excuse r)
    {g aR : Time} {u : Nat} {z : Time} (hD : DrainedAt ep r g aR u z)
    (hF : CommitteeHonestHalf r ((g / (4 * r.1.ΔAC)).toNat + 3))
    (hK : JointCarryStep r (resetHeight r g) ((g / (4 * r.1.ΔAC)).toNat + 3) g)
    {b : Beacon (Fintype.card V)} (hbH : b ∈ HonestBlocks r) (hs1 : 1 ≤ b.slot)
    (hg : g ≤ 4 * r.1.ΔAC * (b.slot - 1 : Nat))
    (hbz : 4 * r.1.ΔAC * b.slot + 3 * r.1.ΔAC ≤ z)
    {a₀ : HeadVote (Fintype.card V)} {j₀ : Nat} (ha₀ : EmittedAt r a₀ j₀)
    (ha₀z : r.2.cutTime (j₀ + 1) ≤ z) (ha₀u : u ≤ a₀.slot) (ha₀b : a₀.target.root = b.root)
    (hRoot : ∀ c jc, EmittedAt r c jc → r.2.point.HonestAt (r.2.key c.signer) r.2.horizon →
      c.slot = b.slot → c.target.root = b.root)
    {v : V} {j : Nat} (hjl : j < r.2.events.length)
    (hvh : r.2.point.HonestAt v (r.2.cutTime (j + 1)))
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {a : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a) (has : a.slot = b.slot + 1)
    (hbj : b ∈ (Reads.atCut r v j).node.fg.tree)
    (hcut : ∀ B ∈ (Reads.atCut r v (j + 1)).node.fg.tree, B.slot ≤ b.slot + 1)
    (hlines : ∀ l n, n ≤ j + 1 →
      HighLock r ((g / (4 * r.1.ΔAC)).toNat + 3) (resetHeight r g) l n →
      RootsComparable r l.target.root b.root)
    (hS1 : ∀ c jc, EmittedAt r c jc → c.slot = b.slot → ∀ B ∈ HonestBlocks r,
      B.root = c.target.root →
      Goldilocks.Anc (HonestBlocks r) (Reads.atCut r v (j + 1)).node.fg.F B)
    (hS2 : ∀ c jc, EmittedAt r c jc → c.slot = b.slot → ∀ B ∈ HonestBlocks r,
      B.root = c.target.root → B.slot ≤ c.slot ∧ (B.slot = c.slot → c.target.status = .pending))
    (hReady : ∀ st : Goldilocks.Store (Family.params (Reads.atCut r v j)).toParams
        (Header (Fintype.card V)),
      q.frame = eraseFrame st.toFrame → (Reads.atCut r v j).node.fg.tree ⊆ st.tree →
      st.tree ⊆ (Reads.atCut r v (j + 1)).node.fg.tree → ∀ A : State (Fintype.card V),
      (Reads.atCut r v j).node.ac.heads ⊆ A.heads →
      (∀ e ∈ (Reads.atCut r v j).node.ac.blocks, e ∈ A.blocks ∨ (eraseBlock e.1, e.2) ∈ A.blocks) →
      (∀ x ∈ (Reads.atCut r v j).node.ac.envelopes, x ∈ A.envelopes) →
      (∀ x ∈ (Reads.atCut r v j).node.ac.observations, x ∈ A.observations) →
      WalkInput (Family.params (Reads.atCut r v j)) q false A →
      CastReady (Family.params (Reads.atCut r v j)) st A q.time b)
    (hRun : ∀ A : State (Fintype.card V), WalkInput (Family.params (Reads.atCut r v j)) q false A →
      ∀ l ∈ A.locks, (Family.params (Reads.atCut r v j)).slot q.time - 1 ≤ l.slot →
      (∃ B ∈ q.frame.tree, B.root = l.target.root) →
      NodesComparable r ⟨b.root, .pending⟩ l.target) :
    RunExtends r ⟨b.root, .pending⟩ a.target := by
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hj1 : j + 1 ≤ r.2.events.length := hjl
  have hcoh := heldBlocks_coherent hv hnc
  have hA := attSourcedByLock_high hv hnc (resetCut_le_horizon hD) (highSourceFloor_of hv hnc hD hF)
  have hbj1 : b ∈ (Reads.atCut r v (j + 1)).node.fg.tree :=
    Family.fg_blocks_mono hv v (Nat.le_succ j) hbj
  -- `b`'s state above the reset height, the honest targets on its line, the finalized tip below it
  have hHigh := hHigh_of_drained hv hnc hD hF hK ha₀ ha₀z ha₀u hbH ha₀b hbj1
  have hT : HonestTargetsOnLineBefore r (resetHeight r g) b (j + 1) :=
    honestTargetsOnLineBefore_of_lines hcoh hA hlines
  have hbF : (Reads.atCut r v (j + 1)).node.fg.Anc (Reads.atCut r v (j + 1)).node.fg.F b :=
    finalized_anc_candidate hv hnc hD hA hj1 hvh hbj1 hHigh hj1 hvh hlines hbj1 hcut
  -- the cast's slot and the views' slot
  obtain ⟨A, hkind, hslot, -, -, -, hWI, -, -, -, -, -, -⟩ := walkInput_of_head_cast r hv hq ha
  obtain ⟨-, -, -, -, W, hVT, -⟩ := Family.voter_event hv v hq hkind
  obtain ⟨-, hqs, -⟩ := AC.voterTally_iff.mp hVT
  have hst : (Family.params (Reads.atCut r v j)).slot q.time = b.slot + 1 := by
    rw [← has]; exact hslot.symm
  have hqb : q.slot = b.slot := by rw [hqs, hst]; rfl
  -- the honest view majority of the slot-`b.slot` views
  obtain ⟨H, hHP, hcP, hcC, hH⟩ := honestViewMajority_iff.mp
    (honestViewMajority_of_drained hv hnc hD) v j q b.slot hjl hvh hq hkind hqb hs1 hg hbz
    hS1 (fun c jc hc hcs B hB hBr => hS2 c jc hc hcs B hB hBr)
  have hvote : ∀ k ∈ H, ∃ c ∈ q.heads.held, c.signer = k ∧ c ∈ q.heads.support ∧
      c.target = ⟨b.root, .pending⟩ ∧ ∀ c' ∈ q.heads.held, c'.signer = k → c' = c := by
    intro k hk
    obtain ⟨-, hkh, c, hc, hck, hcs, hcsup, huniq, -, jc, -, hcE⟩ := hH k hk
    have hr := hRoot c jc hcE (hck ▸ hkh) hcs
    have hst := (hS2 c jc hcE hcs b hbH hr.symm).2 hcs.symm
    refine ⟨c, hc, hck, hcsup, ?_, huniq⟩
    cases hct : c.target with
    | mk tr ts =>
      rw [hct] at hr hst
      change tr = b.root at hr
      change ts = .pending at hst
      rw [hr, hst]
  -- the seat count
  have hsd := Finset.card_sdiff_add_card_eq_card hHP
  have hcs : (Family.params (Reads.atCut r v j)).committeeSize ≤ 2 * H.card := by
    have h := (show r.2.ExecutionValid from hv).selValid (.c1 b.slot)
    change (r.2.sel (.c1 b.slot)).card = min ep.headSeats (Fintype.card V) at h
    change min (Fintype.card V) ep.headSeats ≤ 2 * H.card
    rw [min_comm, ← h]
    exact hcC.le
  refine castBallot_above hv hjl hvh hq ha hbj hbF (by omega) ?_ hReady q.heads.participants H hHP
    (by omega) subset_rfl hvote ?_
  · intro st hr hB _ hsub hanc hσ hb
    exact ⟨resetHeight r g, castStore_lineReset hv hD hj1 hT hHigh hcut hr hB hsub hanc
      (hσ b hb) hb⟩
  · exact castAnchor_comparable hv hnc hjl hvh hq ha hbj hbF hWI H hcs
      (fun k hk => by
        obtain ⟨c, hc, hck, hcsup, hct, -⟩ := hvote k hk
        exact ⟨c, hcsup, hc, hck, hct⟩)
      (hRun A hWI)

end Consensus.EpbsGoldilocks

end
