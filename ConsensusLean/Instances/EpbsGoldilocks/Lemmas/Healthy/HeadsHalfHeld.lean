module
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.NetService
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.WalkViews
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.RegularSupport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CommitteeHalf
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.TargetSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CastWindow
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.SeedAssembly
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockService
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.EmitOnce
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # Half the committee's honest ballots are supported in a next-slot cast

At an honest HEAD cast of slot `s + 1` inside a healthy, served window, every seat of the slot-`s`
committee honest at the horizon casts its slot-`s` ballot (`honest_seat_casts`); the ballot is
pooled before the vote freeze (`heads_relayed_at_cast`), and its target block, with the binding
envelope of a FULL target, is stamped before it (`cast_target_relayed_early`), so the ballot is held
and supported in the cast's views (`views_mem_of_pool`). Those seats are more than half of the
committee (`committeeHonestHalf_of_healthy_gst`).

Support needs the target block in the cast frame: the named input `PrevSlotTargetsRooted`. -/

public section

namespace Consensus.EpbsGoldilocks

open Family

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **Named input: the previous slot's honest targets are rooted in the cast frame.** Every
slot-`s` ballot emitted by a seat of the slot-`s` committee honest at the horizon names a block of
`q`'s frame tree.

Unproved at the warm-window call site. The relay lemmas give only that `q`'s finalized block
`F` is below a viable descendant `W` of each target (`emitted_target_viable_descendant`,
`floor_anc_of_frameWindow`), and below the target itself when `y`'s justified height is below the
target's height (`F_anc_of_hj_lt_of_safe`); a deadline cast whose walk head is not viable and no
higher than that justified height is not covered. A frame window fixes `h_max` and the top
justification, not `F`, so `F` advancing strictly between such a head and `W` before the
slot-`s + 1` cast has not been ruled out (unconfirmed). Route to a proof: the slot-`s` walk head
is a viable head or the parent of a viable current-slot child (the healthy walk-head viability at
slot `s`, inductively), `floor_anc_of_frameWindow` puts `F` below it or the child, and
`proposal_ne_cast_F` excludes `F` being the child. -/
def PrevSlotTargetsRooted (r : (epbsSystem ep V).Run) (s : Nat) (q : Tally (Fintype.card V)) :
    Prop :=
  ∀ (c : HeadVote (Fintype.card V)) (i : Nat), EmittedAt r c i →
    r.2.point.HonestAt (r.2.key c.signer) r.2.horizon → c.signer ∈ r.2.sel (.c1 s) →
    c.slot = s → ∃ B ∈ q.frame.tree, B.root = c.target.root

theorem prevSlotTargetsRooted_iff {s : Nat} {q : Tally (Fintype.card V)} :
    PrevSlotTargetsRooted r s q ↔
      ∀ (c : HeadVote (Fintype.card V)) (i : Nat), EmittedAt r c i →
        r.2.point.HonestAt (r.2.key c.signer) r.2.horizon → c.signer ∈ r.2.sel (.c1 s) →
        c.slot = s → ∃ B ∈ q.frame.tree, B.root = c.target.root :=
  Iff.rfl

/-- **A rooted previous-slot honest cast is held and supported in a next-slot cast's views.**
`castViews_vote` without the PENDING target: the slot bound and status come from
`HonestTargetSlot`, and a FULL target's envelope from `cast_target_relayed_early`. -/
theorem prevSlot_cast_held_supported (hclean : CleanRun r) {g z : Time}
    (hnet : NetService r g z)
    {v : V} {j : Nat} {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {a : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a)
    (hav : r.2.point.HonestAt v q.time) {s : Nat} (has : a.slot = s + 1)
    (hg : g ≤ 4 * r.1.ΔAC * s) (hz : evtTime r j ≤ z)
    {c : HeadVote (Fintype.card V)} {jc : Nat} (hcE : EmittedAt r c jc)
    (hxc : r.2.point.HonestAt (r.2.key c.signer) r.2.horizon) (hcs : c.slot = s)
    (hRoot : ∃ B ∈ q.frame.tree, B.root = c.target.root) :
    c ∈ q.heads.held ∧ c ∈ q.heads.support := by
  have hv := hclean.1
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  obtain ⟨qc, hqc, hc, -⟩ := emittedAt_iff.mp hcE
  have hcut : ∀ k < r.2.events.length, r.2.cutTime (k + 1) ≤ r.2.horizon := fun k hk => by
    simp only [Model.Run.cutTime, List.getElem?_eq_getElem hk]
    exact ((show r.2.ExecutionValid from hv).in_horizon _ (List.getElem_mem hk)).2
  obtain ⟨hsa, hta, hla, hra⟩ := head_cast_sends hv hq ha
  obtain ⟨hsc, htc, -, -⟩ := head_cast_sends hv hqc hc
  have hrs := head_cast_restarts hv hq ha
  rw [has] at hla hra hrs
  simp only [Nat.add_sub_cancel] at hrs
  obtain ⟨-, hjl, e, he, -⟩ := hsa
  obtain ⟨-, hjcl, -, -, -⟩ := hsc
  have hcall : IsCall r v j := ⟨hjl, List.ne_nil_of_mem he⟩
  have hxq : r.2.point.HonestAt (r.2.key c.signer) qc.time := by
    rw [← htc]; exact fun hf => hxc (r.2.point.faultyAt_mono (hcut jc hjcl) hf)
  have hvj : r.2.point.HonestAt v (evtTime r j) := hta ▸ hav
  -- the target is above the reader's finalized block
  have hco := honestBlocks_coherent hclean
  obtain ⟨p, -, -, -, -, -, hframe⟩ := cast_call_store hv hq ha
  obtain ⟨B, hB, hBr⟩ := hRoot
  rw [hframe] at hB
  obtain ⟨X, hX, rfl⟩ := hB
  have hsubX := fgBeforeCall_honestBlocks (p := p) hv hjl hvj
  have hF0 : fgBeforeCall r v j 0 = (Reads.atCut r v j).node.fg := by simp [fgBeforeCall]
  have hFX : Goldilocks.Anc (HonestBlocks r) (Reads.atCut r v j).node.fg.F X := by
    have h0 := (fgBeforeCall_mono (r := r) v j (Nat.zero_le p)).2
    rw [hF0] at h0
    exact (h0.mono hsubX).trans (hX.2.mono hsubX)
  have hXroot : X.root = c.target.root := hBr
  have hcaster := store_subset_honestBlocks hv (Nat.succ_le_of_lt hjcl) (htc ▸ hxq)
  have hanc : ∀ D ∈ (Reads.atCut r (r.2.key c.signer) (jc + 1)).node.fg.tree,
      D.root = c.target.root →
      Goldilocks.Anc (HonestBlocks r) (Reads.atCut r v j).node.fg.F D := by
    intro D hD hDr
    have hDX := hco.1 (hcaster hD) (hsubX hX.1) (hDr.trans hXroot.symm)
    exact hDX ▸ hFX
  -- one held ballot per honest seat
  have honly : ∀ k ≤ j + 1, ∀ p u, (p, u) ∈ (Reads.atCut r v k).node.ac.heads →
      p.signer = c.signer → p.slot = s → p = c := by
    intro k hk p u hp hps hpsl
    have hpk : r.2.point.HonestAt (r.2.key p.signer) (r.2.cutTime k) := by
      rw [hps]
      exact fun hf => hxc (r.2.point.faultyAt_mono
        ((cutTime_le hv hk (by omega)).trans (hcut j hjl)) hf)
    obtain ⟨j', -, hpE⟩ := pool_ballot_emitted hv (by omega) hp hpk
    exact honestEmitsOnce_iff.mp (honestEmitsOnce_of_run hv) p c j' jc hpE hcE hps
      (hpsl.trans hcs.symm)
  -- the pre-cast state
  obtain ⟨A, ⟨l1, l2, l3, -⟩, -, hhs, -, -, -, hWI, -, -, -, -, -, -⟩ :=
    walkInput_of_head_cast_lower r hv hq ha
  have hV : AC.views (Family.params (Reads.atCut r v j)) A q.frame q.time false = q.heads := by
    have := congrArg (fun l : List (Tally _) => l.head?.map Tally.heads) hWI
    simpa [AC.walk] using this
  have hslot : (Family.params (Reads.atCut r v j)).slot q.time = s + 1 := by rw [← hhs, has]
  have hfreeze : Goldilocks.AC.freeze (Family.params (Reads.atCut r v j)) (s + 1) =
      4 * r.1.ΔAC * (s : Nat) + 3 * r.1.ΔAC := by
    change 4 * r.1.ΔAC * (((s + 1 : Nat) : Int) - 1) + 3 * r.1.ΔAC = _
    push_cast; simp
  -- the ballot is pooled before the freeze
  have hpool := heads_relayed_at_cast hv hnet hq ha hav (by omega)
    (by rw [has]; simpa using hg) hz (r.2.key c.signer) c jc qc hqc hc hxq
    (by rw [has, hcs]; rfl)
  simp only [has, Nat.add_sub_cancel] at hpool
  have hVote : ∃ u < Goldilocks.AC.freeze (Family.params (Reads.atCut r v j))
      ((Family.params (Reads.atCut r v j)).slot q.time), (c, u) ∈ A.heads := by
    rw [hslot, hfreeze]
    rcases hpool with ⟨u, hu, hm⟩ |
      ⟨a₁, a₂, h12, -, -, hs1, hs2, hl1, hl2, ⟨u₁, -, hm₁⟩, u₂, -, hm₂⟩
    · exact ⟨u, hu, l1 hm⟩
    · exact absurd ((honly j (by omega) a₁ u₁ hm₁ hs1 hl1).trans
        (honly j (by omega) a₂ u₂ hm₂ hs2 hl2).symm) h12
  -- the target block, and a FULL target's envelope, are stamped before the freeze
  obtain ⟨D, hD, hDr, -, ⟨u, hu, hDu⟩, henv⟩ := cast_target_relayed_early hv hnet hqc hc hxq hcs
    hg (y := v) (k := j) hvj hcall hz (by push_cast at hla; linarith) hrs hanc
  have hBlock : ∃ B u, (B, u) ∈ A.blocks ∧ B.root = c.target.root ∧
      u < Goldilocks.AC.freeze (Family.params (Reads.atCut r v j))
        ((Family.params (Reads.atCut r v j)).slot q.time) := by
    rw [hslot, hfreeze]
    rcases l2 _ hDu with h | h
    · exact ⟨eraseBlock D, u, h, hDr, by linarith⟩
    · exact ⟨eraseBlock (eraseBlock D), u, h, hDr, by linarith⟩
  obtain ⟨hDs, hDst⟩ := honestTargetSlot_iff.mp (honestTargetSlot_of_run hv hclean.2) c jc hcE
    D (hcaster hD) hDr
  have hmem := AC.views_mem_of_pool (A := A) (Φ := q.frame) (t := q.time) (by omega)
    (by rw [hslot, hcs]; rfl) hVote
    ⟨eraseBlock X, by rw [hframe]; exact ⟨X, hX, rfl⟩, hXroot, ?_, ?_⟩
    hBlock ?_
  · rw [hV] at hmem
    exact hmem
  · have hDX := hco.1 (hcaster hD) (hsubX hX.1) (hDr.trans hXroot.symm)
    exact hDX ▸ hDs
  · have hDX := hco.1 (hcaster hD) (hsubX hX.1) (hDr.trans hXroot.symm)
    intro h
    exact hDst (hDX ▸ h)
  · intro hfull
    obtain ⟨E, w, hw, hE, hbind⟩ := henv hfull
    rcases l2 _ hDu with h | h
    · exact ⟨E, w, eraseBlock D, u, l3 _ hE, by rw [hslot, hfreeze]; linarith, h, hDr, hbind⟩
    · exact ⟨E, w, eraseBlock (eraseBlock D), u, l3 _ hE, by rw [hslot, hfreeze]; linarith, h,
        hDr, hbind⟩

open Classical in
/-- **Half the committee's honest slot-`s` ballots are held and supported in a slot-`s + 1`
cast** (`hPart` of `deadline_walk_start_of_later_regular_first`). In a healthy run served through
`hi`, with the start slack before slot `s`, at an honest HEAD cast of slot `s + 1` by `hi` whose
frame roots the previous slot's honest targets (`PrevSlotTargetsRooted`). -/
theorem heads_half_supported {g hi : Time} {s : Nat} (hh : HealthyRun r g)
    (hnet : NetService r g hi) (hslack : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s)
    (hhi : hi ≤ r.2.horizon) {y : V} {j : Nat} {q : Tally (Fintype.card V)}
    {a : HeadVote (Fintype.card V)} (hq : q ∈ Reads.talliesAt r y j)
    (hqa : q.emittedHead = some a) (hy : r.2.point.HonestAt y q.time) (has : a.slot = s + 1)
    (hjh : evtTime r j ≤ hi) (rooted : PrevSlotTargetsRooted r s q) :
    let sp := Family.params (Reads.atCut r y j)
    sp.committeeSize ≤ 2 * ((q.heads.held.filter fun v => v ∈ q.heads.support ∧
      r.2.point.HonestAt (r.2.key v.signer) q.time ∧ v.slot = s).image Ballot.signer).card := by
  intro sp
  have hv := hh.1.1
  have : Nonempty V := ⟨y⟩
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hs1 : 1 ≤ s := by
    by_contra h0
    have : s = 0 := by omega
    subst this
    simp [slotStart] at hslack
    linarith [le_max_right g 0]
  have hgs1 : g ≤ 4 * r.1.ΔAC * (s - 1 : Nat) := by
    have hcast : ((s - 1 : Nat) : Int) = (s : Int) - 1 := by omega
    rw [hcast]
    unfold slotStart at hslack
    linarith [le_max_left g 0]
  have hgs : g ≤ 4 * r.1.ΔAC * s := by
    unfold slotStart at hslack
    linarith [le_max_left g 0]
  obtain ⟨hsa, hta, hla, -⟩ := head_cast_sends hv hq hqa
  rw [has] at hla
  have hjt : 4 * r.1.ΔAC * s + 3 * r.1.ΔAC ≤ hi := by
    have : (4 * r.1.ΔAC * ((s + 1 : Nat) : Int) : Time) ≤ evtTime r j := by
      rw [hta]; push_cast at hla ⊢; linarith
    push_cast at this
    linarith
  have hsy : 4 * r.1.ΔAC * s ≤ r.2.horizon := by linarith
  have emits := honest_seat_casts hv hhi hh.2.2.2.1.2 s hs1 hgs1 hjt
  have half := committeeHonestHalf_of_healthy_gst hv hh.2.2 hgs
  have bad := committeeHonestHalf_iff.mp half s le_rfl hsy
  let seats := r.2.sel (.c1 s)
  let honest := fun k => r.2.point.HonestAt (r.2.key k) r.2.horizon
  let H := seats.filter honest
  have size := hv.selValid (.c1 s)
  change seats.card = min ep.headSeats (Fintype.card V) at size
  have hcard := Finset.card_filter_add_card_filter_not (s := seats) honest
  have hmaj : sp.committeeSize ≤ 2 * H.card := by
    change min (Fintype.card V) ep.headSeats ≤ 2 * H.card
    change 2 * (seats.filter fun k => ¬ honest k).card < min (Fintype.card V) ep.headSeats at bad
    rw [Nat.min_comm, ← size] at bad ⊢
    change seats.card ≤ 2 * (seats.filter honest).card
    omega
  refine hmaj.trans (Nat.mul_le_mul_left 2 (Finset.card_le_card fun k hk => ?_))
  obtain ⟨hseat, hhon⟩ := Finset.mem_filter.mp hk
  obtain ⟨c, i, hcE, hkey, hcs⟩ := emits k hseat hhon
  have hxc : r.2.point.HonestAt (r.2.key c.signer) r.2.horizon := hkey ▸ hhon
  obtain ⟨hheld, hsupp⟩ := prevSlot_cast_held_supported hh.1 hnet hq hqa hy has hgs hjh hcE hxc
    hcs (rooted c i hcE hxc (hkey ▸ hseat) hcs)
  have hqt : q.time ≤ r.2.horizon := by rw [← hta]; linarith
  refine Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨hheld, hsupp, ?_, hcs⟩, hkey⟩
  exact fun hf => hxc (r.2.point.faultyAt_mono hqt hf)

end Consensus.EpbsGoldilocks

end
