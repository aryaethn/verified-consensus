module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastStep
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.NextSlotLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastAnchor
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ReadMajority
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlot
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # An honest next-slot cast in a drained run

`castBallot_above` instantiated in a drained run (`nextCast_above`): the FG reset obligations at
the cast's store come from `castStore_lineReset_before` (the honest targets on `b`'s line before
the event, from the high joint locks held by cut `j` comparable with `b`, and `b`'s state above
the reset height from a seed ballot naming `b`, `hHigh_of_drained`); the voter's finalized block
is below `b` (`finalized_anc_candidate_before`); the seat votes are the honest view majority of
the slot-`b.slot` views (`honestViewMajority_of_drained`) naming `⟨b, PENDING⟩`; and the recorded
walk anchor is on `b`'s line (`castAnchor_comparable`). The state readiness at the cast and the
line of the pre-cast locks stay inputs. -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks Goldilocks.AC

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- The voter's store after an honest HEAD cast holds no block of a later slot than the HEAD:
the cast is before the next slot, and so are all of the voter's earlier ticks and deliveries. -/
theorem castCut_slot_le (hv : (epbsSystem ep V).Valid r) {y : V} {j : Nat}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r y j)
    {h : HeadVote (Fintype.card V)} (hh : q.emittedHead = some h) :
    ∀ B ∈ (Reads.atCut r y (j + 1)).node.fg.tree, B.slot ≤ h.slot := by
  obtain ⟨e, he, ht⟩ := cast_event r hv hq hh
  obtain ⟨_, _, hs, hd, _⟩ := walkInput_of_head_cast r hv hq hh
  let sp := Family.params (Reads.atCut r y j)
  change h.slot = sp.slot q.time at hs
  change q.time ≤ sp.ts (sp.slot q.time) + sp.Δ at hd
  have hnext : q.time < 4 * r.1.ΔAC * (h.slot + 1 : Nat) := by
    rw [← hs] at hd
    change q.time ≤ 4 * r.1.ΔAC * (h.slot : Int) + r.1.ΔAC at hd
    have hΔ : (0 : Int) < r.1.ΔAC := r.1.ΔAC_pos
    push_cast
    rw [Int.mul_add, Int.mul_one]
    exact hd.trans_lt (Int.add_lt_add_left (by omega) _)
  have hj : j + 1 ≤ r.2.events.length := (List.getElem?_eq_some_iff.mp he).1
  have hjTime : r.2.cutTime (j + 1) = q.time := by simpa only [Model.Run.cutTime, he] using ht
  have hb := Family.lockSlot_atCut r hv y hj h.slot fun k hk e' he' _ _ => by
    have hkTime : r.2.cutTime (k + 1) = e'.time := by simp only [Model.Run.cutTime, he']
    have hle := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
      (k + 1) (j + 1) (by omega) hj
    change r.2.cutTime (k + 1) ≤ r.2.cutTime (j + 1) at hle
    rw [hkTime, hjTime] at hle
    exact hle.trans_lt hnext
  exact (AC.lockSlot_iff.mp hb).1

/-- **`b` below the finalized block of every store a cast can have read.** When `b` is in the
voter's store before the event and below its finalized block after it, `b` is below the finalized
block of every store between the cuts whose erased frame is the cast frame: the cast store holds
`b` in its frame (`Family.castStore_in_cut`), so any such store holds a block of `b`'s root above
its finalized block, which is `b` (roots are unique in the cut store). -/
theorem castStore_anc_of_cut (hv : (epbsSystem ep V).Valid r) {v : V} {j : Nat}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {a : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a)
    {b : Beacon (Fintype.card V)} (hbj : b ∈ (Reads.atCut r v j).node.fg.tree)
    (hbF : (Reads.atCut r v (j + 1)).node.fg.Anc (Reads.atCut r v (j + 1)).node.fg.F b) :
    ∀ st : Goldilocks.Store (Family.params (Reads.atCut r v j)).toParams (Header (Fintype.card V)),
      q.frame = eraseFrame st.toFrame → (Reads.atCut r v j).node.fg.tree ⊆ st.tree →
      st.tree ⊆ (Reads.atCut r v (j + 1)).node.fg.tree → st.Anc st.F b := by
  intro st hf _ hhi
  obtain ⟨st₀, hr₀, -, hf₀, hlo₀, -, hFF, hanc, -⟩ := Family.castStore_in_cut hq ha
  have hb₀ := hlo₀ hbj
  have hmem : eraseBlock b ∈ q.frame.tree := by
    rw [hf₀]
    exact ⟨b, ⟨hb₀, hanc _ (Goldilocks.Store.cache_invariants _ _ _ st₀ hr₀).1 _ hb₀
      (hFF.trans hbF)⟩, rfl⟩
  rw [hf] at hmem
  obtain ⟨B, ⟨hB, hFB⟩, hBe⟩ := hmem
  have hroot : B.root = b.root := by
    have := congrArg Goldilocks.Block.root hBe
    exact this
  have hR := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r v (j + 1))).1
  have hcoh := (Goldilocks.Store.accepted_tree _ _ _ _ hR).2.1
  have hbj1 : b ∈ (Reads.atCut r v (j + 1)).node.fg.tree :=
    Family.fg_blocks_mono hv v (Nat.le_succ j) hbj
  obtain rfl : B = b := hcoh.1 (hhi hB) hbj1 hroot
  exact hFB

/-- **An honest next-slot cast in a drained run is at or above the candidate.** Let `v`, honest
after event `j`, emit the slot-`(b.slot + 1)` HEAD `a` with the tally `q`, with the honest block
`b` in its store before the event, and a seed ballot naming `b` of slot at least `u`. Given that
every high joint lock held by cut `j` is comparable with `b`, that horizon-honest seated
slot-`b.slot` ballots name `b`'s root (`hRoot`) with a PENDING status (`hS2`), the state readiness
at the cast given `b` below the finalized block after it (`hReady`), and a walk input of the cast
whose locks of slot `b.slot` or later are comparable with `b` (`hRun`), `a`'s target is at or
above `⟨b, PENDING⟩`. -/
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
      c.signer ∈ r.2.sel (.c1 b.slot) → c.slot = b.slot → c.target.root = b.root)
    {v : V} {j : Nat} (hjl : j < r.2.events.length)
    (hvh : r.2.point.HonestAt v (r.2.cutTime (j + 1)))
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {a : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a) (has : a.slot = b.slot + 1)
    (hbj : b ∈ (Reads.atCut r v j).node.fg.tree)
    (hlines : ∀ l n, n ≤ j →
      HighLock r ((g / (4 * r.1.ΔAC)).toNat + 3) (resetHeight r g) l n →
      RootsComparable r l.target.root b.root)
    (hS2 : ∀ c jc, EmittedAt r c jc → c.slot = b.slot →
      r.2.point.HonestAt (r.2.key c.signer) r.2.horizon → c.target.status = .pending)
    (hReady : (Reads.atCut r v (j + 1)).node.fg.Anc (Reads.atCut r v (j + 1)).node.fg.F b →
      ∀ st : Goldilocks.Store (Family.params (Reads.atCut r v j)).toParams
        (Header (Fintype.card V)),
      q.frame = eraseFrame st.toFrame → (Reads.atCut r v j).node.fg.tree ⊆ st.tree →
      st.tree ⊆ (Reads.atCut r v (j + 1)).node.fg.tree → ∀ A : State (Fintype.card V),
      (Reads.atCut r v j).node.ac.heads ⊆ A.heads →
      (∀ e ∈ (Reads.atCut r v j).node.ac.blocks, e ∈ A.blocks ∨ (eraseBlock e.1, e.2) ∈ A.blocks) →
      (∀ x ∈ (Reads.atCut r v j).node.ac.envelopes, x ∈ A.envelopes) →
      (∀ x ∈ (Reads.atCut r v j).node.ac.observations, x ∈ A.observations) →
      WalkInput (Family.params (Reads.atCut r v j)) q false A →
      CastReady (Family.params (Reads.atCut r v j)) st A q.time b)
    (hRun : ∃ A : State (Fintype.card V), WalkInput (Family.params (Reads.atCut r v j)) q false A ∧
      ∀ l ∈ A.locks, (Family.params (Reads.atCut r v j)).slot q.time - 1 ≤ l.slot →
      (∃ B ∈ q.frame.tree, B.root = l.target.root) →
      NodesComparable r ⟨b.root, .pending⟩ l.target) :
    RunExtends r ⟨b.root, .pending⟩ a.target := by
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hj1 : j + 1 ≤ r.2.events.length := hjl
  have hcoh := heldBlocks_coherent hv hnc
  have hcut : ∀ B ∈ (Reads.atCut r v (j + 1)).node.fg.tree, B.slot ≤ b.slot + 1 :=
    has ▸ castCut_slot_le hv hq ha
  have hA := attSourcedByLock_high hv hnc (resetCut_le_horizon hD) (highSourceFloor_of hv hnc hD hF)
  have hbj1 : b ∈ (Reads.atCut r v (j + 1)).node.fg.tree :=
    Family.fg_blocks_mono hv v (Nat.le_succ j) hbj
  -- `b`'s state above the reset height, the honest targets on its line, the finalized tip below it
  have hHigh := hHigh_of_drained hv hnc hD hF hK ha₀ ha₀z ha₀u hbH ha₀b hbj1
  have hT : HonestTargetsOnLineBefore r (resetHeight r g) b j :=
    honestTargetsOnLineBefore_of_lines hcoh hA hlines
  have hbF : (Reads.atCut r v (j + 1)).node.fg.Anc (Reads.atCut r v (j + 1)).node.fg.F b :=
    finalized_anc_candidate_before hv hnc hD hA hj1 hvh hbj1 hHigh hj1 hvh hlines hbj1 hcut
  -- the cast's slot and the views' slot
  obtain ⟨-, hkind, hslot, -⟩ := walkInput_of_head_cast r hv hq ha
  obtain ⟨A, hWI, hRunA⟩ := hRun
  obtain ⟨-, -, -, -, W, hVT, -⟩ := Family.voter_event hv v hq hkind
  obtain ⟨-, hqs, -⟩ := AC.voterTally_iff.mp hVT
  have hst : (Family.params (Reads.atCut r v j)).slot q.time = b.slot + 1 := by
    rw [← has]; exact hslot.symm
  have hqb : q.slot = b.slot := by rw [hqs, hst]; rfl
  -- the honest view majority of the slot-`b.slot` views
  have hsubH := store_subset_honestBlocks hv hj1 hvh
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    hcoh.1.mono honestBlocks_subset_held
  have hBb : ∀ c jc, EmittedAt r c jc → c.slot = b.slot →
      r.2.point.HonestAt (r.2.key c.signer) r.2.horizon → ∀ B ∈ HonestBlocks r,
      B.root = c.target.root → B = b := fun c jc hc hcs hch B hB hBr =>
    hinj hB hbH (hBr.trans (hRoot c jc hc hch (hcs ▸ emittedAt_seated hv hc) hcs))
  obtain ⟨H, hHP, hcP, hcC, hH⟩ := honestViewMajorityH_iff.mp
    (honestViewMajorityH_of_drained hv hnc hD) v j q b.slot hjl hvh hq hkind hqb hs1 hg hbz
    (fun c jc hc hcs hch B hB hBr => by
      rw [hBb c jc hc hcs hch B hB hBr]; exact Goldilocks.Anc.mono hsubH hbF)
    (fun c jc hc hcs hch B hB hBr => by
      rw [hBb c jc hc hcs hch B hB hBr]; exact ⟨hcs.ge, fun _ => hS2 c jc hc hcs hch⟩)
  have hvote : ∀ k ∈ H, ∃ c ∈ q.heads.held, c.signer = k ∧ c ∈ q.heads.support ∧
      c.target = ⟨b.root, .pending⟩ ∧ ∀ c' ∈ q.heads.held, c'.signer = k → c' = c := by
    intro k hk
    obtain ⟨hks, hkh, c, hc, hck, hcs, hcsup, huniq, -, jc, -, hcE⟩ := hH k hk
    have hr := hRoot c jc hcE (hck ▸ hkh) (hck ▸ hks) hcs
    have hst := hS2 c jc hcE hcs (hck ▸ hkh)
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
  refine castBallot_above hv hjl hvh hq ha hbj hbF (by omega) ?_ (hReady hbF) q.heads.participants
    H hHP
    (by omega) subset_rfl hvote ?_
  · intro st hr hB _ hsub hanc hσ hb
    exact ⟨resetHeight r g, castStore_lineReset_before hv hD hj1 hT hHigh hcut hr hB hsub hanc
      (hσ b hb) hb⟩
  · exact castAnchor_comparable hv hnc hjl hvh hq ha hbj hbF hWI H hcs
      (fun k hk => by
        obtain ⟨c, hc, hck, hcsup, hct, -⟩ := hvote k hk
        exact ⟨c, hcsup, hc, hck, hct⟩)
      hRunA

end Consensus.EpbsGoldilocks

end
