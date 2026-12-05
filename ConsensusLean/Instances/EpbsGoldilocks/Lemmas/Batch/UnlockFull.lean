module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.RegularSupport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.EmitOnce
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PoolSeats
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.WalkViews
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.TargetSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.RunFrame
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # The unlock input of conjunct 4

`unlock_of_view_full`: at a reader's voter tally of slot `b.slot + 1`, under the Healthy batch
premise (denominator 3) for `⟨b, FULL⟩` at that slot, every horizon-honest seat of the slot has
its prompt HEAD held and supported in the tally's views (`voter_view_supports_honest_cast`), above
`⟨b, FULL⟩` in the tally's frame (`runExtends_of_tally`, `frame_extends_of_runExtends`), and these
seats are at least half the committee. The frame's store holds `b` above its finalized block: a
seat's target block is above `b`, and the tally's root is the walk store's, below the reader's
finalized block after the event (`RegFrame`). The FULL analogue of `unlock_of_view`; the GST may be
as late as `ts(b.slot + 1)`. -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

open Classical in
/-- **The unlock input of a reader's voter tally of slot `b.slot + 1` for `⟨b, FULL⟩`.** -/
theorem unlock_of_view_full (hv : (epbsSystem ep V).Valid r) (hnc : ¬ (epbsSystem ep V).Excuse r)
    {g aR : Time} {u : Nat} {z : Time} (hD : DrainedAt ep r g aR u z)
    {b : Beacon (Fintype.card V)} (hbH : b ∈ HonestBlocks r)
    {full : Option (Beacon (Fintype.card V))}
    (hB : HealthyBatch ep r (b.slot + 1) 3 ⟨b.root, .full⟩ full)
    (hH : 4 * r.1.ΔAC * (b.slot + 1 : Nat) + 2 * r.1.ΔAC ≤ r.2.horizon)
    (hg : g ≤ 4 * r.1.ΔAC * (b.slot + 1 : Nat))
    (hdz : 4 * r.1.ΔAC * (b.slot + 1 : Nat) + 3 * r.1.ΔAC ≤ z)
    {v : V} {j' : Nat} (hj' : j' < r.2.events.length)
    (hvh : r.2.point.HonestAt v (r.2.cutTime (j' + 1)))
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j') (hk : q.kind = .voter)
    (hqs : q.slot = b.slot + 1)
    (hFb : Goldilocks.Anc (HonestBlocks r) (Reads.atCut r v (j' + 1)).node.fg.F b)
    {k : Nat} (hkl : k ≤ r.2.events.length) (hvk : r.2.point.HonestAt v (r.2.cutTime k))
    {st : Goldilocks.Store (Family.params (Reads.atCut r v k)).toParams (Header (Fintype.card V))}
    (hr : st.Reachable (epbsAC (Family.params (Reads.atCut r v k))).genesisPayload)
    (hf : q.frame = eraseFrame st.toFrame) (hsub : st.tree ⊆ (Reads.atCut r v k).node.fg.tree) :
    b ∈ st.tree ∧ st.Anc st.F b ∧ ∃ H : Finset (Fin (Fintype.card V)),
      (Family.params (Reads.atCut r v k)).committeeSize ≤ 2 * H.card ∧
      ∀ kk ∈ H, ∃ c ∈ q.heads.support, c ∈ q.heads.held ∧ c.signer = kk ∧
        Extends q.frame ⟨b.root, .full⟩ c.target := by
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hcoh := heldBlocks_coherent hv hnc
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    hcoh.1.mono honestBlocks_subset_held
  have hsubH : st.tree ⊆ HonestBlocks r :=
    fun X hX => store_subset_honestBlocks hv hkl hvk (hsub hX)
  -- the tally's root is below the reader's finalized block after the event, hence below `b`
  obtain ⟨-, -, -, -, W, -, -, -, -, hRF⟩ := Family.voter_event hv v hq hk
  obtain ⟨-, -, st₀, hf₀, -, hF₀⟩ := Family.regFrame_iff.mp hRF
  have hU := store_subset_honestBlocks hv (Nat.succ_le_of_lt hj') hvh
  have hrU := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r v (j' + 1))).1
  have hUF := (Goldilocks.Store.cache_invariants _ _ _ _ hrU).1
  have hF0U : st₀.F ∈ (Reads.atCut r v (j' + 1)).node.fg.tree := anc_mem_left hF₀ hUF
  have hstF : st.F ∈ st.tree := (Goldilocks.Store.cache_invariants _ _ _ _ hr).1
  have hFst : st.F = st₀.F := by
    have he := congrArg (fun Φ : Frame (Fintype.card V) => Φ.F.root) (hf.symm.trans hf₀)
    exact hinj (hsubH hstF) (hU hF0U) he
  have hFbH : Goldilocks.Anc (HonestBlocks r) st.F b := hFst ▸ (hF₀.mono hU).trans hFb
  -- each horizon-honest seat's prompt HEAD
  set seats := r.2.sel (.c1 (b.slot + 1)) with hseats
  set H := seats.filter fun k => r.2.point.HonestAt (r.2.key k) r.2.horizon with hHdef
  have seat : ∀ kk ∈ H, ∃ a ∈ q.heads.held, a ∈ q.heads.support ∧ a.signer = kk ∧
      RunExtends r ⟨b.root, .full⟩ a.target ∧ (∃ X ∈ q.frame.tree, X.root = a.target.root) ∧
      ∃ T ∈ HonestBlocks r, T.root = a.target.root ∧ Goldilocks.Anc (HonestBlocks r) b T := by
    intro kk hkk
    obtain ⟨hks, hkh⟩ := Finset.mem_filter.mp hkk
    have honT : r.2.point.HonestAt (r.2.key kk) (4 * r.1.ΔAC * (b.slot + 1 : Nat) + 2 * r.1.ΔAC) :=
      fun hf' => hkh (r.2.point.faultyAt_mono hH hf')
    obtain ⟨i, u', o, a, -, hu, -, -, -, -, hka, has, q₀, hq₀, -, hem, hqu, hext, -⟩ :=
      hB.2.2 kk hks honT
    have huH : u' ≤ r.2.horizon := by linarith
    have hax : r.2.point.HonestAt (r.2.key a.signer) q₀.time := by
      rw [hka, hqu]; exact fun hf' => hkh (r.2.point.faultyAt_mono huH hf')
    have haH : r.2.point.HonestAt (r.2.key a.signer) r.2.horizon := hka ▸ hkh
    have haE : EmittedAt r a i := emittedAt_iff.mpr ⟨q₀, hka ▸ hq₀, hem, hax⟩
    obtain ⟨e, he, het⟩ := cast_event r hv (hka ▸ hq₀) hem
    have hil : i < r.2.events.length := (List.getElem?_eq_some_iff.mp he).1
    have hcut : r.2.cutTime (i + 1) = q₀.time := by
      simpa only [Model.Run.cutTime, he] using het
    have hRun : RunExtends r ⟨b.root, .full⟩ a.target :=
      runExtends_of_tally hv hil (hcut ▸ hax) (hka ▸ hq₀) hext
    obtain ⟨T, hT, hTr⟩ := emitted_target_held hv (hka ▸ hq₀) hem
    have hTH : T ∈ HonestBlocks r :=
      store_subset_honestBlocks hv (Nat.succ_le_of_lt hil) (hcut ▸ hax) hT
    obtain ⟨R, -, hΓ⟩ := runExtends_iff.mp hRun
    obtain ⟨C, hC, hCr, hbC⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, R, ∅⟩) hinj hbH hΓ
    have hBT : ∀ B ∈ HonestBlocks r, B.root = a.target.root → B = T :=
      fun B hB' hBr => hinj hB' hTH (hBr.trans hTr.symm)
    have hCT : C = T := hBT C hC hCr
    have hTs : T.slot ≤ a.slot := castCut_slot_le hv (hka ▸ hq₀) hem T hT
    obtain ⟨hh, hsu, hX⟩ := voter_view_supports_honest_cast hv hnc hD.2.2.2.1.1 haE haH
      (by omega) has hg hq hk hqs hvh hdz
      (fun B hB' hBr => by rw [hBT B hB' hBr, ← hCT]; exact hFb.trans hbC)
      (fun B hB' hBr => by
        rw [hBT B hB' hBr]
        exact ⟨hTs, fun hsl => emitted_target_pending hv haE hT hTr hsl⟩)
    exact ⟨a, hh, hsu, hka, hRun, hX, T, hTH, hTr.symm ▸ rfl, hCT ▸ hbC⟩
  -- the honest seats are more than two thirds of the committee
  have hcard : seats.card = min (Fintype.card V) ep.headSeats := by
    have h := (show r.2.ExecutionValid from hv).selValid (.c1 (b.slot + 1))
    change seats.card = min ep.headSeats (Fintype.card V) at h
    rw [h, min_comm]
  have hfault : 3 * (seats \ H).card < seats.card := by
    have hF := hB.2.1
    change 3 * ((seats.map r.2.key.toEmbedding) ∩ r.2.point.faultyAt r.2.horizon).card <
      (seats.map r.2.key.toEmbedding).card at hF
    have hsd : seats \ H = seats.filter fun k => r.2.key k ∈ r.2.point.faultyAt r.2.horizon := by
      ext k
      simp only [H, Finset.mem_sdiff, Finset.mem_filter]
      constructor
      · rintro ⟨hk, hn⟩
        exact ⟨hk, by by_contra hf'; exact hn ⟨hk, hf'⟩⟩
      · rintro ⟨hk, hf'⟩
        exact ⟨hk, fun h => h.2 hf'⟩
    have hm : (seats.map r.2.key.toEmbedding) ∩ r.2.point.faultyAt r.2.horizon =
        (seats.filter fun k => r.2.key k ∈ r.2.point.faultyAt r.2.horizon).map
          r.2.key.toEmbedding := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_map, Finset.mem_filter, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨⟨k, hk, rfl⟩, hf'⟩; exact ⟨k, ⟨hk, hf'⟩, rfl⟩
      · rintro ⟨k, ⟨hk, hf'⟩, rfl⟩; exact ⟨⟨k, hk, rfl⟩, hf'⟩
    rw [hm, Finset.card_map, Finset.card_map] at hF
    rw [hsd]
    exact hF
  have hsd : (seats \ H).card + H.card = seats.card := by
    have h := Finset.card_sdiff_add_card_inter seats H
    rwa [Finset.inter_eq_right.mpr (show H ⊆ seats from Finset.filter_subset _ _)] at h
  have hHc : seats.card ≤ 2 * H.card ∧ (0 < seats.card → 0 < H.card) := by
    have h1 := hsd
    have h2 := hfault
    clear_value H seats
    omega
  have hcs : (Family.params (Reads.atCut r v k)).committeeSize ≤ 2 * H.card := by
    change min (Fintype.card V) ep.headSeats ≤ 2 * H.card
    rw [← hcard]
    exact hHc.1
  -- `b` in the frame's store, above its finalized block
  have hpos : 0 < seats.card := by
    rw [hcard]; exact lt_min (Fintype.card_pos_iff.mpr ⟨v⟩) ep.headSeats_pos
  obtain ⟨kk, hkk⟩ : H.Nonempty := Finset.card_pos.mp (hHc.2 hpos)
  obtain ⟨a, -, -, -, -, ⟨X, hX, hXr⟩, T, hTH, hTr, hbT⟩ := seat kk hkk
  rw [hf] at hX
  obtain ⟨Y, ⟨hY, -⟩, hYe⟩ := hX
  have hYT : Y = T := by
    refine hinj (hsubH hY) hTH ?_
    have := congrArg Goldilocks.Block.root hYe
    exact this.trans (hXr.trans hTr.symm)
  subst hYT
  have hbY := reachable_anc_of_honest_anc hinj hr hsubH hbT hY
  have hbst : b ∈ st.tree := anc_mem_left hbY hY
  have hFst' : st.Anc st.F b := reachable_anc_of_honest_anc hinj hr hsubH hFbH hbst
  refine ⟨hbst, hFst', H, hcs, fun kk hkk => ?_⟩
  obtain ⟨c, hch, hcs', hck, hcR, hcX, -⟩ := seat kk hkk
  refine ⟨c, hcs', hch, hck, ?_⟩
  rw [hf] at hcX ⊢
  exact frame_extends_of_runExtends hinj hr hsubH ⟨eraseBlock b, ⟨b, ⟨hbst, hFst'⟩, rfl⟩, rfl⟩
    hcX hcR

/-- **An honest ballot of the FULL batch's slot is above `⟨b, FULL⟩`**: a horizon-honest seat of
slot `b.slot + 1` emits once in the slot (`honestEmitsOnce_of_run`), so its ballot is its prompt
HEAD, whose cast frame has it above `⟨b, FULL⟩` (`PromptHeads`, `runExtends_of_tally`). -/
theorem fullBallot_above (hv : (epbsSystem ep V).Valid r) {b : Beacon (Fintype.card V)}
    {full : Option (Beacon (Fintype.card V))} {den : Nat}
    (hB : HealthyBatch ep r (b.slot + 1) den ⟨b.root, .full⟩ full)
    (hH : 4 * r.1.ΔAC * (b.slot + 1 : Nat) + 2 * r.1.ΔAC ≤ r.2.horizon)
    {a : HeadVote (Fintype.card V)} {j : Nat} (ha : EmittedAt r a j)
    (hah : r.2.point.HonestAt (r.2.key a.signer) r.2.horizon)
    (hseat : a.signer ∈ r.2.sel (.c1 (b.slot + 1))) (has : a.slot = b.slot + 1) :
    RunExtends r ⟨b.root, .full⟩ a.target := by
  have honT : r.2.point.HonestAt (r.2.key a.signer)
      (4 * r.1.ΔAC * (b.slot + 1 : Nat) + 2 * r.1.ΔAC) :=
    fun hf' => hah (r.2.point.faultyAt_mono hH hf')
  obtain ⟨i, u', o, a₀, -, hu, -, -, -, -, hka, has₀, q₀, hq₀, -, hem, hqu, hext, -⟩ :=
    hB.2.2 a.signer hseat honT
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have huH : u' ≤ r.2.horizon := by linarith
  have hax : r.2.point.HonestAt (r.2.key a₀.signer) q₀.time := by
    rw [hka, hqu]; exact fun hf' => hah (r.2.point.faultyAt_mono huH hf')
  have haE : EmittedAt r a₀ i := emittedAt_iff.mpr ⟨q₀, hka ▸ hq₀, hem, hax⟩
  obtain ⟨e, he, het⟩ := cast_event r hv (hka ▸ hq₀) hem
  have hil : i < r.2.events.length := (List.getElem?_eq_some_iff.mp he).1
  have hcut : r.2.cutTime (i + 1) = q₀.time := by
    simpa only [Model.Run.cutTime, he] using het
  have heq : a = a₀ := honestEmitsOnce_iff.mp (honestEmitsOnce_of_run hv) a a₀ j i ha haE
    hka.symm (has.trans has₀.symm)
  subst heq
  exact runExtends_of_tally hv hil (hcut ▸ hax) (hka ▸ hq₀) hext

open Classical in
/-- **The FULL batch in an honest voter tally's views.** At an honest voter tally of slot
`b.slot + 1`, under the Healthy batch premise (denominator 3) for `⟨b, FULL⟩` at that slot with
`g ≤ ts(b.slot + 1)`, the slot's seats cover the views' participants, fewer than half (a third)
of them are faulty, and every horizon-honest seat has in the views exactly one held ballot,
supported, rooted in the tally's frame and above `⟨b, FULL⟩` in the run: the seat quorum of
`castBallot_above_full`, up to the frame transport. -/
theorem voterView_full (hv : (epbsSystem ep V).Valid r) (hnc : ¬ (epbsSystem ep V).Excuse r)
    {g aR : Time} {u : Nat} {z : Time} (hD : DrainedAt ep r g aR u z)
    {b : Beacon (Fintype.card V)} (hbH : b ∈ HonestBlocks r)
    {full : Option (Beacon (Fintype.card V))}
    (hB : HealthyBatch ep r (b.slot + 1) 3 ⟨b.root, .full⟩ full)
    (hH : 4 * r.1.ΔAC * (b.slot + 1 : Nat) + 2 * r.1.ΔAC ≤ r.2.horizon)
    (hg : g ≤ 4 * r.1.ΔAC * (b.slot + 1 : Nat))
    (hdz : 4 * r.1.ΔAC * (b.slot + 1 : Nat) + 3 * r.1.ΔAC ≤ z)
    {v : V} {j' : Nat} (hj' : j' < r.2.events.length)
    (hvh : r.2.point.HonestAt v (r.2.cutTime (j' + 1)))
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j') (hk : q.kind = .voter)
    (hqs : q.slot = b.slot + 1)
    (hFb : Goldilocks.Anc (HonestBlocks r) (Reads.atCut r v (j' + 1)).node.fg.F b) :
    let seats := r.2.sel (.c1 (b.slot + 1))
    let H := seats.filter fun k => r.2.point.HonestAt (r.2.key k) r.2.horizon
    H ⊆ seats ∧ 3 * (seats \ H).card < seats.card ∧ q.heads.participants ⊆ seats ∧
      ∀ kk ∈ H, ∃ a ∈ q.heads.held, a.signer = kk ∧ a ∈ q.heads.support ∧
        RunExtends r ⟨b.root, .full⟩ a.target ∧ (∃ X ∈ q.frame.tree, X.root = a.target.root) ∧
        ∀ a' ∈ q.heads.held, a'.signer = kk → a' = a := by
  intro seats H
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hcoh := heldBlocks_coherent hv hnc
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    hcoh.1.mono honestBlocks_subset_held
  obtain ⟨-, -, -, -, W, hVT, -, hWU, -, -⟩ := Family.voter_event hv v hq hk
  obtain ⟨hheads, hslq, -⟩ := AC.voterTally_iff.mp hVT
  have hcutH : r.2.cutTime (j' + 1) ≤ r.2.horizon := by
    change evtTime r j' ≤ _
    rw [Family.evtTime_of (List.getElem?_eq_getElem hj')]
    exact ((show r.2.ExecutionValid from hv).in_horizon _ (List.getElem_mem hj')).2
  -- every held name counts in the walk's pool, kept after the event
  have counts : ∀ c ∈ q.heads.held, c.slot = b.slot + 1 ∧
      ((∃ w, (c, w) ∈ (Reads.atCut r v (j' + 1)).node.ac.heads) ∨
        ∃ b₁ b₂ : HeadVote (Fintype.card V), b₁ ≠ b₂ ∧ b₁.slot = c.slot ∧ b₂.slot = c.slot ∧
          b₁.signer = c.signer ∧ b₂.signer = c.signer ∧
          (∃ w, (b₁, w) ∈ (Reads.atCut r v (j' + 1)).node.ac.heads) ∧
          ∃ w, (b₂, w) ∈ (Reads.atCut r v (j' + 1)).node.ac.heads) := by
    intro c hc
    rw [hheads] at hc
    obtain ⟨hcs, hcc⟩ := AC.views_held_counts hc
    refine ⟨by omega, ?_⟩
    rcases hcc with hcc | ⟨b₁, h₁, b₂, h₂, h12, hs1', hs2', hg1, hg2⟩
    · obtain ⟨⟨_, w⟩, hw, rfl⟩ := List.mem_map.mp hcc
      exact Or.inl ⟨w, hWU _ hw⟩
    · obtain ⟨⟨_, w₁⟩, hw₁, rfl⟩ := List.mem_map.mp h₁
      obtain ⟨⟨_, w₂⟩, hw₂, rfl⟩ := List.mem_map.mp h₂
      exact Or.inr ⟨_, _, h12, hs1', hs2', hg1, hg2, ⟨w₁, hWU _ hw₁⟩, w₂, hWU _ hw₂⟩
  refine ⟨Finset.filter_subset _ _, ?_, ?_, ?_⟩
  · have hF := hB.2.1
    change 3 * ((seats.map r.2.key.toEmbedding) ∩ r.2.point.faultyAt r.2.horizon).card <
      (seats.map r.2.key.toEmbedding).card at hF
    have hsd : seats \ H = seats.filter fun k => r.2.key k ∈ r.2.point.faultyAt r.2.horizon := by
      ext k
      simp only [H, Finset.mem_sdiff, Finset.mem_filter]
      constructor
      · rintro ⟨hk, hn⟩
        exact ⟨hk, by by_contra hf'; exact hn ⟨hk, hf'⟩⟩
      · rintro ⟨hk, hf'⟩
        exact ⟨hk, fun h => h.2 hf'⟩
    have hm : (seats.map r.2.key.toEmbedding) ∩ r.2.point.faultyAt r.2.horizon =
        (seats.filter fun k => r.2.key k ∈ r.2.point.faultyAt r.2.horizon).map
          r.2.key.toEmbedding := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_map, Finset.mem_filter, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨⟨k, hk, rfl⟩, hf'⟩; exact ⟨k, ⟨hk, hf'⟩, rfl⟩
      · rintro ⟨k, ⟨hk, hf'⟩, rfl⟩; exact ⟨⟨k, hk, rfl⟩, hf'⟩
    rw [hm, Finset.card_map, Finset.card_map] at hF
    rw [hsd]
    exact hF
  · intro k hk
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨hcs, hcc⟩ := counts c hc
    rcases hcc with ⟨w, hw⟩ | ⟨b₁, -, -, hs1', -, hg1, -, ⟨w₁, hw₁⟩, -⟩
    · have h := (Compat.seated_iff.mp (Compat.seated_atCut hv v (j' + 1))).2 _ hw
      change c.signer ∈ r.2.sel (.c1 c.slot) at h
      rw [hcs] at h
      exact h
    · have h := (Compat.seated_iff.mp (Compat.seated_atCut hv v (j' + 1))).2 _ hw₁
      change b₁.signer ∈ r.2.sel (.c1 b₁.slot) at h
      rw [hs1', hcs, hg1] at h
      exact h
  · intro kk hkk
    obtain ⟨hks, hkh⟩ := Finset.mem_filter.mp hkk
    have honT : r.2.point.HonestAt (r.2.key kk) (4 * r.1.ΔAC * (b.slot + 1 : Nat) + 2 * r.1.ΔAC) :=
      fun hf' => hkh (r.2.point.faultyAt_mono hH hf')
    obtain ⟨i, u', o, a, -, hu, -, -, -, -, hka, has, q₀, hq₀, -, hem, hqu, hext, -⟩ :=
      hB.2.2 kk hks honT
    have huH : u' ≤ r.2.horizon := by linarith
    have hax : r.2.point.HonestAt (r.2.key a.signer) q₀.time := by
      rw [hka, hqu]; exact fun hf' => hkh (r.2.point.faultyAt_mono huH hf')
    have haH : r.2.point.HonestAt (r.2.key a.signer) r.2.horizon := hka ▸ hkh
    have haE : EmittedAt r a i := emittedAt_iff.mpr ⟨q₀, hka ▸ hq₀, hem, hax⟩
    obtain ⟨e, he, het⟩ := cast_event r hv (hka ▸ hq₀) hem
    have hil : i < r.2.events.length := (List.getElem?_eq_some_iff.mp he).1
    have hcut : r.2.cutTime (i + 1) = q₀.time := by
      simpa only [Model.Run.cutTime, he] using het
    have hRun : RunExtends r ⟨b.root, .full⟩ a.target :=
      runExtends_of_tally hv hil (hcut ▸ hax) (hka ▸ hq₀) hext
    obtain ⟨T, hT, hTr⟩ := emitted_target_held hv (hka ▸ hq₀) hem
    have hTH : T ∈ HonestBlocks r :=
      store_subset_honestBlocks hv (Nat.succ_le_of_lt hil) (hcut ▸ hax) hT
    obtain ⟨R, -, hΓ⟩ := runExtends_iff.mp hRun
    obtain ⟨C, hC, hCr, hbC⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, R, ∅⟩) hinj hbH hΓ
    have hBT : ∀ B ∈ HonestBlocks r, B.root = a.target.root → B = T :=
      fun B hB' hBr => hinj hB' hTH (hBr.trans hTr.symm)
    have hCT : C = T := hBT C hC hCr
    have hTs : T.slot ≤ a.slot := castCut_slot_le hv (hka ▸ hq₀) hem T hT
    obtain ⟨hh, hsu, hX⟩ := voter_view_supports_honest_cast hv hnc hD.2.2.2.1.1 haE haH
      (by omega) has hg hq hk hqs hvh hdz
      (fun B hB' hBr => by rw [hBT B hB' hBr, ← hCT]; exact hFb.trans hbC)
      (fun B hB' hBr => by
        rw [hBT B hB' hBr]
        exact ⟨hTs, fun hsl => emitted_target_pending hv haE hT hTr hsl⟩)
    have pooled : ∀ c : HeadVote (Fintype.card V), c.signer = kk → c.slot = b.slot + 1 →
        ∀ w, (c, w) ∈ (Reads.atCut r v (j' + 1)).node.ac.heads → c = a := by
      intro c hcs hcl w hw
      obtain ⟨j₁, -, he₁⟩ := pool_ballot_emitted hv hj' hw (by
        rw [hcs]; exact fun hf' => hkh (r.2.point.faultyAt_mono hcutH hf'))
      exact honestEmitsOnce_iff.mp (honestEmitsOnce_of_run hv) c a j₁ i he₁ haE
        (hcs.trans hka.symm) (hcl.trans has.symm)
    refine ⟨a, hh, hka, hsu, hRun, hX, fun a' ha' hk' => ?_⟩
    obtain ⟨hs', hcc⟩ := counts a' ha'
    rcases hcc with ⟨w, hw⟩ | ⟨b₁, b₂, h12, hs1', hs2', hg1, hg2, ⟨w₁, hw₁⟩, w₂, hw₂⟩
    · exact pooled a' hk' hs' w hw
    · exact absurd ((pooled b₁ (hg1.trans hk') (hs1'.trans hs') w₁ hw₁).trans
        (pooled b₂ (hg2.trans hk') (hs2'.trans hs') w₂ hw₂).symm) h12

end Consensus.EpbsGoldilocks

end
