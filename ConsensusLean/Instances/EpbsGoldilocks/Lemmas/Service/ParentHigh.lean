module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.AfterReset
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.Viability
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlotRead
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # The parent of a post-reset honest proposal descends from the seed target

An honest proposal `D` of slot `s + 1` whose proposer accepts it in a logged FG call has an honest
parent `P` that descends from the honest block `R₀` (`held_parent_of_seed_target`), when `R₀` is the
target of a lock older than slot `s` whose high carry holds, a strict majority of the slot-`s`
committee is honest at the horizon and emits a slot-`s` ballot, the proposer's store holds a
viable block above `R₀`, and the proposer's locks of slot at least `s` are counted by indexed
ballots. The status choice on the line from the proposer's anchor through `R₀` needs no separate
input: the strict majority of directional votes fixes it (`held_parent_of_drained_proposal_line`).
With `R₀` high, `R₀` is a high honest ancestor of `P`. -/

namespace Consensus.EpbsGoldilocks

open Goldilocks (Anc)
variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
  {r : (epbsSystem ep V).Run} {u : Nat} {z : Time}

/-- **The accepted proposal's parent descends from the seed target.** `R₀` is the target block
of the lock `l` older than slot `s`; `carry` is high-lock carry for `l`, `hEmit` the slot-`s`
emission of the horizon-honest seats, `viable` the proposer-store viability of `R₀`, and
`counted` the indexed ballots of the proposer's locks of slot at least `s`. -/
theorem held_parent_of_seed_target (hclean : CleanRun r)
    {g a : Time} {j p s σ : Nat} (hd : DrainedAt ep r g a u z)
    {R₀ D : Beacon (Fintype.card V)} (hD : HonestProposal r j D)
    (hs : D.slot = s + 1) (hg : g ≤ slotStart r s) (hz : slotStart r D.slot ≤ z)
    {e : LogEntry (Family.params (Reads.atCut r (r.2.key D.proposer) j))}
    (he : (eventLog r (r.2.key D.proposer) j)[p]? = some e)
    (hc : e.cut = .fg (.block D true))
    (hHalf : CommitteeHonestHalf r σ) (hσ : σ ≤ s) (hhor : slotStart r s ≤ r.2.horizon)
    {l : Lock} (hroot : R₀.root = l.target.root) (hold : l.slot < s) (hR₀D : R₀.slot < D.slot)
    (hEmit : ∀ k ∈ r.2.sel (.c1 s), r.2.point.HonestAt (r.2.key k) r.2.horizon →
      ∃ b i, EmittedAt r b i ∧ b.signer = k ∧ b.slot = s)
    (carry : ∀ b i, EmittedAt r b i → r.2.cutTime (i + 1) ≤ z → l.slot < b.slot →
      BallotAbove r l.target.root b) :
    let y := r.2.key D.proposer
    let L := proposalRead ep r j y (slotStart r D.slot)
    let raw := Goldilocks.Node.frame L.node
    let A := eraseState L.node.ac
    ∀ (_fgAtCut : L.node.fg = (Reads.atCut r y j).node.fg)
      (_viable : R₀ ∈ raw.viableTree raw.tree)
      (_counted : ∀ m ∈ A.locks, s ≤ m.slot → ∃ b i, EmittedAt r b i ∧
        r.2.cutTime (i + 1) ≤ z ∧ b.slot = m.slot ∧ RunExtends r m.target b.target),
    R₀ ∈ HonestBlocks r ∧ ∃ P ∈ HonestBlocks r, D.parent = some P.root ∧
      Anc (HonestBlocks r) R₀ P := by
  intro y L raw A hfg hR₀ counted
  classical
  have hj := (List.getElem?_eq_some_iff.mp hD.1.1).1
  have hcall : IsCall r y j := by
    refine ⟨hj, fun h => ?_⟩
    change eventLog r (r.2.key D.proposer) j = [] at h
    simp [h] at he
  have hDtime := proposed_evtTime hD.1
  have hEnd := (hclean.1.in_horizon _ (List.mem_of_getElem? hD.1.1)).2
  have hsub : L.node.fg.tree ⊆ HonestBlocks r := by
    rw [hfg]
    refine store_subset_honestBlocks hclean.1 hj.le fun hf => hD.2 ?_
    apply r.2.point.faultyAt_mono _ hf
    exact (cutTime_le hclean.1 (Nat.le_succ j) hj).trans
      (hDtime.symm ▸ le_add_of_nonneg_right r.1.ΔAC_pos.le)
  have hR₀H : R₀ ∈ HonestBlocks r := hsub hR₀.1.1
  have hstepT : slotStart r (s + 1) = slotStart r s + 4 * r.1.ΔAC := by
    simp only [slotStart, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
  have hz' : slotStart r s + r.1.ΔAC ≤ z := by
    rw [hs] at hz; linarith only [hz, hstepT, r.1.ΔAC_pos]
  obtain ⟨H, hH, hMaj, hCasts⟩ :=
    directional_cast_majority_of_seed hclean hHalf hσ hhor hz' hR₀H hroot hold hEmit carry
  -- The directional casts count at the proposer read.
  have hVotes := proposal_votes_of_emitted_casts hclean hd hD hs hg hz hcall H hfg hR₀ hCasts
  -- The proposer's anchor is comparable with `R₀`.
  let Φ := eraseFrame raw
  let sp := Family.params L
  let t := slotStart r D.slot
  have hΦ : Φ = eraseFrame (Goldilocks.Node.frame (Reads.atCut r y j).node) := by
    change eraseFrame L.node.fg.toFrame = _
    rw [hfg]
    rfl
  obtain ⟨_, hR, _, hF, _⟩ := Family.frame_wellFormed_atCut r y j
  have hfloor : Extends Φ ⟨Φ.F.root, .pending⟩ ⟨R₀.root, .pending⟩ := by
    rw [hΦ]
    exact hF _ ⟨eraseBlock R₀, hΦ ▸ ⟨R₀, hR₀.1, rfl⟩, rfl⟩
  have hclock : sp.slot t = s + 1 := by
    change (Family.params L).slot (slotStart r D.slot) = s + 1
    rw [hs]
    exact Family.slot_slotStart L s
  have hsize := hclean.1.selValid (.c1 s)
  change (r.2.sel (.c1 s)).card = min ep.headSeats (Fintype.card V) at hsize
  have hsize' : (r.2.sel (.c1 s)).card = sp.committeeSize := by
    change (r.2.sel (.c1 s)).card = min (Fintype.card V) ep.headSeats
    rwa [min_comm]
  have hroots : Set.InjOn Goldilocks.Block.root Φ.tree := by rw [hΦ]; exact hR
  have hmajority : sp.committeeSize ≤ 2 * H.card := by rw [← hsize']; exact hMaj.le
  have hreach : L.node.fg.Reachable (epbsAC (Family.params L)).genesisPayload := by
    rw [hfg]
    exact (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y j)).1
  have hRecent := live_lock_comparable_of_counted_carry hclean hreach hsub hR₀.1 hroot
    (by rw [hclock, Nat.add_sub_cancel]; exact hold) carry
    (fun m hm hms => counted m hm (by rw [hclock, Nat.add_sub_cancel] at hms; exact hms))
  have hAnchor := proposer_anchor_of_directional_votes (sp := sp) (A := A) (t := t)
    hroots hfloor H hmajority
    (fun k hk => by
      obtain ⟨b, hb, hkey, hsupp, hext, _⟩ := hVotes k hk
      exact ⟨b, hsupp, hb, hkey, hext⟩)
    (fun l hl hls => hRecent l hl hls)
  -- Walk the proposal through `R₀`.
  have hstep : (fgBeforeCall r y j p).onBlock D = some (fgBeforeCall r y j (p + 1)) :=
    fgBeforeCall_of_accepted_block he hc
  have hdiff := Finset.card_sdiff_add_card_inter (r.2.sel (.c1 s)) H
  rw [Finset.inter_eq_right.mpr hH] at hdiff
  obtain ⟨P, hP, hp, hRP, _⟩ := held_parent_of_drained_proposal_line hclean hD hs hstep
    (reachable_fgBeforeCall (r := r) y j p) (fgBeforeCall_tree_bounds (r := r) y j p).2
    (C := R₀) .refl H hH (by omega) hfg hR₀ hR₀D
    (sampled_full_prefix_of_proposal (B := R₀) hclean.1 hD.1 hfg) hAnchor hVotes
  exact ⟨hR₀H, P, hP, hp, hRP⟩

end Consensus.EpbsGoldilocks

end
