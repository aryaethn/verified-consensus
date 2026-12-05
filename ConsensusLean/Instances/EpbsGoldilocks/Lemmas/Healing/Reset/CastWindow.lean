module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.Frame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.StoreFacts
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Tree
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Safety
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.CutStore
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Cache
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.ProposalCross
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.SeedCandidacy

public section

/-! # FG at the cast in a frame window

A HEAD cast reads the erased frame of the FG store replayed to the log index of the AC call that
emits it (`cast_call_store`, from `mem_talliesAt_frame` and `acCall_frame_eq_replay`). In a frame
window (`FrameWindow`: constant `hmax`, `top` and `J` at every honest call store) a block `P` of
that store whose height is at least `M - 1` (with the justification below it at a tight cut,
`LineHeight`) is viable, lies above the store's finalized block, and its line from the finalized
block is in the viable tree of every domain containing `P` and the line
(`fgAtCast_of_frameWindow`). This is the
FrameWindow instance of the joint carry's FG input at the cast (stock `FrameWindow`,
`Generic/Healing.lean`); the line height is stock's proposal-height leaf
(`Window/ProposalViable.lean`), kept as a named premise. -/

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

open Goldilocks FGProjection.RunCuts

/-- **The cast's call store.** A tally of event `j` with an emitted HEAD `h` reads the erased frame
of the FG store replayed to the log index of the logged AC call that emits `h`. -/
theorem cast_call_store (hv : (epbsSystem ep V).Valid r) {v : V} {j : Nat}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j) {h : HeadVote (Fintype.card V)}
    (hh : q.emittedHead = some h) :
    ∃ p e ℓ, (eventLog r v j)[p]? = some e ∧ e.cut = .ac ℓ ∧
      (∃ em ∈ ℓ.emits, em.msg = .head h) ∧ q.frame = eraseFrame (fgBeforeCall r v j p).toFrame := by
  obtain ⟨e, he, ℓ, hc, hem, hf⟩ := Family.mem_talliesAt_frame hv hq hh
  obtain ⟨p, hp⟩ := List.mem_iff_getElem?.mp he
  exact ⟨p, e, ℓ, hp, hc, hem, by rw [hf, acCall_frame_eq_replay hp hc]⟩

/-- **Named premise: `P`'s height in the window** (stock's proposal-height leaf,
`Window/ProposalViable.lean`). At every honest call store of the window holding `P`, `P`'s height
is at least `M - 1`, and at a tight cut (`top`) a height of `M - 1` has the justification `J`
below `P`. -/
def LineHeight (r : (epbsSystem ep V).Run) (lo hi : Time) (M : Nat) (top : Prop)
    (J P : Beacon (Fintype.card V)) : Prop :=
  ∀ y i p, p < (eventLog r y i).length → r.2.point.HonestAt y (evtTime r i) →
    lo ≤ evtTime r i → evtTime r i ≤ hi → P ∈ (fgBeforeCall r y i p).tree →
    M - 1 ≤ ((fgBeforeCall r y i p).σ P.root).h ∧
      (top → ((fgBeforeCall r y i p).σ P.root).h = M - 1 → Anc (HonestBlocks r) J P)

theorem lineHeight_iff {lo hi : Time} {M : Nat} {top : Prop} {J P : Beacon (Fintype.card V)} :
    LineHeight r lo hi M top J P ↔ ∀ y i p, p < (eventLog r y i).length →
      r.2.point.HonestAt y (evtTime r i) → lo ≤ evtTime r i → evtTime r i ≤ hi →
      P ∈ (fgBeforeCall r y i p).tree →
      M - 1 ≤ ((fgBeforeCall r y i p).σ P.root).h ∧
        (top → ((fgBeforeCall r y i p).σ P.root).h = M - 1 → Anc (HonestBlocks r) J P) :=
  Iff.rfl

/-- A viable block at one honest call in the window supplies its line height throughout
that window. The cached justification is common to the tight calls. -/
theorem lineHeight_of_viable {lo hi : Time} {M : Nat} {top : Prop}
    {J P : Beacon (Fintype.card V)} (hW : FrameWindow r lo hi M top J) (hclean : CleanRun r)
    {x : V} {k q : Nat} (hq : q < (eventLog r x k).length)
    (hx : r.2.point.HonestAt x (evtTime r k)) (hl : lo ≤ evtTime r k) (hh : evtTime r k ≤ hi)
    (hP : P ∈ (fgBeforeCall r x k q).tree) (hV : (fgBeforeCall r x k q).IsViable P) :
    LineHeight r lo hi M top J P := by
  obtain ⟨hM, ht, hJ⟩ := hW x k q hq hx hl hh
  have hr := reachable_fgBeforeCall (r := r) x k q
  have hsub := fgBeforeCall_honestBlocks hclean.1 (isCall_of_log_index hq).1 hx (p := q)
  have hcoh := held_coherent r hclean.1 hclean.2
    (S := HonestBlocks r) fun _ ⟨z, l, _, _, _, _, _, hz⟩ => mem_heldBlocks.mpr ⟨z, l, hz⟩
  refine lineHeight_iff.mpr fun y i p hp hy _ _ hPy => ?_
  have hσ := ProtocolBlocks.σ_eq_of_mem (reachable_fgBeforeCall (r := r) y i p) hr hcoh.1
    (fgBeforeCall_honestBlocks hclean.1 (isCall_of_log_index hp).1 hy) hsub hPy hP
  rw [hσ]
  change (fgBeforeCall r x k q).hmax = M at hM
  rcases (Store.isViable_iff (fgBeforeCall r x k q) P).mp hV with h | ⟨h, hfree | hanc⟩
  · have := ProtocolBlocks.hj_lt_hmax_of_reachable hr
    refine ⟨by omega, fun _ hEq => ?_⟩
    exfalso
    omega
  · refine ⟨by omega, fun htop _ => ?_⟩
    have := ht.mpr htop
    change (fgBeforeCall r x k q).hj + 1 < (fgBeforeCall r x k q).hmax at hfree
    omega
  · exact ⟨by omega, fun htop _ => hJ htop ▸ Anc.mono hsub hanc⟩

/-- **The line height of a proposal accepted on a viable parent** (`LineHeight` from the math
leaf `accepted_proposal_height`). When an honest node's logged cut in the window accepts `B` on
a parent `D` held and viable in the store before the cut, carrying every row of that store's
`proposalAttestations` for `D`, then at every honest call store of the window holding `B`, `B`
is at height at least `M - 1`, and at a tight cut strictly above `M - 1`. -/
theorem lineHeight_of_accepted {lo hi : Time} {M : Nat} {top : Prop}
    {J B D : Beacon (Fintype.card V)} (hW : FrameWindow r lo hi M top J) (hclean : CleanRun r)
    {x : V} {k p : Nat} {e : LogEntry (Family.params (Reads.atCut r x k))}
    (he : (eventLog r x k)[p]? = some e) (hc : e.cut = .fg (.block B true))
    (hx : r.2.point.HonestAt x (evtTime r k)) (hl : lo ≤ evtTime r k) (hh : evtTime r k ≤ hi)
    (hp : B.parent = some D.root) (hD : D ∈ (fgBeforeCall r x k p).tree)
    (hv : (fgBeforeCall r x k p).IsViable D)
    (hatts : ∀ a ∈ (fgBeforeCall r x k p).proposalAttestations D, a ∈ B.fgPayload) :
    LineHeight r lo hi M top J B := by
  have hpl : p < (eventLog r x k).length := (List.getElem?_eq_some_iff.mp he).1
  have hkl : k < r.2.events.length := (isCall_of_log_index hpl).1
  obtain ⟨hM, htop, -⟩ := hW x k p hpl hx hl hh
  obtain ⟨hlo, hj⟩ := accepted_proposal_height he hc hp hD hv hatts
  have hcoh := held_coherent r hclean.1 hclean.2
    (S := HonestBlocks r) fun _ ⟨z, l, _, _, _, _, _, hz⟩ => mem_heldBlocks.mpr ⟨z, l, hz⟩
  have hBpost : B ∈ (fgBeforeCall r x k (p + 1)).tree := by
    have h := fgBeforeCall_of_accepted_block he hc
    obtain ⟨-, -, -, -, -, -, hb, -, -⟩ := Store.onBlock_fields h
    change (fgBeforeCall r x k (p + 1)).blocks B.root = some B
    rw [hb, Function.update_self]
    rfl
  have hjM := ProtocolBlocks.hj_lt_hmax_of_reachable (reachable_fgBeforeCall (r := r) x k p)
  intro y i q hq hy hyl hyh hBq
  have hσ := ProtocolBlocks.σ_eq_of_mem (reachable_fgBeforeCall (r := r) y i q)
    (reachable_fgBeforeCall (r := r) x k (p + 1)) hcoh.1
    (fgBeforeCall_honestBlocks hclean.1 (isCall_of_log_index hq).1 hy)
    (fgBeforeCall_honestBlocks hclean.1 hkl hx) hBq hBpost
  rw [hσ]
  refine ⟨by rw [← hM]; exact hlo, fun ht hEq => ?_⟩
  have := htop.2 ht
  omega

/-- **FG at a call store of a frame window.** At an honest call store of the window holding `P`
at its line height, `P` is viable, the store's finalized block is below `P` among the honest
blocks and in the store, and every block between them that lies in a domain `S` containing `P`
is in the viable tree of `S` (`P` is its own viable witness). For the voter's frozen walk domain
the caller supplies `P ∈ S` and the line's membership, e.g. from `P` held before the freeze or
below a block of the cast's slot. -/
theorem fgAtCall_of_frameWindow {lo hi : Time} {M : Nat} {top : Prop}
    {J P : Beacon (Fintype.card V)} (hW : FrameWindow r lo hi M top J) (hclean : CleanRun r)
    (hL : LineHeight r lo hi M top J P)
    (hmargin :
      ({v | r.2.point.HonestAt (r.2.key v) r.2.horizon} : Set (Fin (Fintype.card V)))ᶜ.ncard <
        2 * ((2 * Fintype.card V + 2) / 3) - Fintype.card V)
    {y : V} {i p : Nat} (hp : p < (eventLog r y i).length)
    (hy : r.2.point.HonestAt y (evtTime r i)) (hl : lo ≤ evtTime r i) (hh : evtTime r i ≤ hi)
    (hP : P ∈ (fgBeforeCall r y i p).tree) :
    let st := fgBeforeCall r y i p
    st.IsViable P ∧ Anc (HonestBlocks r) st.F P ∧ st.Anc st.F P ∧
      ∀ S : Set (Beacon (Fintype.card V)), P ∈ S → ∀ X ∈ S, st.Anc st.F X → st.Anc X P →
        X ∈ st.toFrame.viableTree S := by
  intro st
  obtain ⟨hM, hJ⟩ := hL y i p hp hy hl hh hP
  have hV : st.IsViable P := isViable_of_frameWindow hW hclean hp hy hl hh hP hM hJ
  have hFP : Anc (HonestBlocks r) st.F P :=
    floor_anc_of_frameWindow hW hclean hp hp hy hy hl hh hl hh hP hV hmargin
  have hr := reachable_fgBeforeCall (r := r) y i p
  have hcoh := held_coherent r hclean.1 hclean.2
    (S := HonestBlocks r) fun _ ⟨z, l, _, _, _, _, _, hz⟩ => mem_heldBlocks.mpr ⟨z, l, hz⟩
  have hs : st.tree ⊆ HonestBlocks r :=
    fgBeforeCall_honestBlocks hclean.1 (isCall_of_log_index hp).1 hy
  have hFP' : st.Anc st.F P := ProtocolBlocks.anc_of_anc_universe hr hcoh hs hFP hP
  refine ⟨hV, hFP, hFP', fun S hPS X hX hFX hXP => ?_⟩
  exact ⟨hX, Anc.restrict .refl hFX, P, hPS, ⟨hP, hFP', hV⟩, Anc.restrict hFX hXP⟩

/-- **FG at the cast in a frame window** (the FrameWindow instance of the joint carry's FG input
at the cast). An honest HEAD cast of event `j` in the window reads the erased frame of a call
store at which a block `P` held at its line height is viable, above the store's finalized block,
with its line from that block in the viable tree. -/
theorem fgAtCast_of_frameWindow (hv : (epbsSystem ep V).Valid r) {lo hi : Time} {M : Nat}
    {top : Prop} {J P : Beacon (Fintype.card V)} (hW : FrameWindow r lo hi M top J)
    (hclean : CleanRun r) (hL : LineHeight r lo hi M top J P)
    (hmargin :
      ({v | r.2.point.HonestAt (r.2.key v) r.2.horizon} : Set (Fin (Fintype.card V)))ᶜ.ncard <
        2 * ((2 * Fintype.card V + 2) / 3) - Fintype.card V)
    {v : V} {j : Nat} {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {h : HeadVote (Fintype.card V)} (hh : q.emittedHead = some h)
    (hvj : r.2.point.HonestAt v (evtTime r j)) (hl : lo ≤ evtTime r j) (hhi : evtTime r j ≤ hi) :
    ∃ p, p < (eventLog r v j).length ∧ q.frame = eraseFrame (fgBeforeCall r v j p).toFrame ∧
      (P ∈ (fgBeforeCall r v j p).tree →
        let st := fgBeforeCall r v j p
        st.IsViable P ∧ Anc (HonestBlocks r) st.F P ∧ st.Anc st.F P ∧
          ∀ S : Set (Beacon (Fintype.card V)), P ∈ S → ∀ X ∈ S, st.Anc st.F X → st.Anc X P →
            X ∈ st.toFrame.viableTree S) := by
  obtain ⟨p, e, ℓ, he, -, -, hf⟩ := cast_call_store hv hq hh
  have hp : p < (eventLog r v j).length := (List.getElem?_eq_some_iff.mp he).1
  exact ⟨p, hp, hf, fun hP =>
    fgAtCall_of_frameWindow hW hclean hL hmargin hp hvj hl hhi hP⟩

end Consensus.EpbsGoldilocks

end
