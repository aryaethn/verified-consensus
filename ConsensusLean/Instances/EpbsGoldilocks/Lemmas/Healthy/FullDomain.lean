module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.FGLine
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.LineViable
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Cache
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Order
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Quorum
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Prefix
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockFrame
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # A status child of `b` in the domain at a read without a slot bound

At an honest read cut after a line reset, a held block `b` above the reset height, with every
honest attestation since the reset naming a block at or below `b` or at or above a child of `b`
binding a status `st`, is on a viable line with such a child (`viable_line_at_read`), so
`⟨b, st⟩` is in the domain of the node's frame when `b`'s payload is ready for FULL
(`status_domain_at_read`, `full_domain_at_read`). Unlike `viableHead_of_line` this needs no bound
on the slots of the held blocks, so it applies at reads where blocks two slots above `b` are held:
the honest entry below the top height is either on a binding child's line, which reaches a viable
block, or at or below `b`, which puts `b` at the height below the top, where `b` or the
justification's line is viable. Several binding children (an equivocating proposer) are allowed;
any one on a viable line serves. -/

public section

namespace Consensus.EpbsGoldilocks

open Family

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **`b` and a child binding status `st` are on a viable line at an honest read** (no slot
bound). At a cut `k` of `v`, with `b` held above the store's finalized block at state height
above the reset height, and every honest attestation released before `k` above the reset height
naming, in every store, a block at or below `b` or at or above a child of `b` binding `st`
(`hCst`), `b` is in the viable tree of the node's frame, and it is a viable head or has a child
binding `st` in that viable tree. For `st = PENDING` (no child binds it) this makes `b` a viable
head. -/
theorem viable_line_at_read (hv : (epbsSystem ep V).Valid r)
    {g a : Time} {u : Nat} {z : Time} (hD : DrainedAt ep r g a u z)
    {b : Beacon (Fintype.card V)} {v : V} {k : Nat} (hk : k ≤ r.2.events.length) {st₀ : Status}
    (hCst : ∀ j < k, ∀ w t o, r.2.SendsAt w j t → o ∈ r.2.releasesAt j →
      r.2.point.HonestAt w r.2.horizon →
      ∀ a : Goldilocks.FG.Att (Fintype.card V), o.msg = .data (.fg a) → resetHeight r g < a.h →
        ∀ z i, i ≤ r.2.events.length → let st := (Reads.atCut r z i).node.fg
          ∀ X ∈ st.tree, X.root = a.T →
            st.Anc X b ∨ ∃ C ∈ st.tree, ChildBinds b C st₀ ∧ st.Anc C X)
    (hbk : b ∈ (Reads.atCut r v k).node.fg.tree)
    (hFb : (Reads.atCut r v k).node.fg.Anc (Reads.atCut r v k).node.fg.F b)
    (hh : resetHeight r g + 1 ≤ ((Reads.atCut r v k).node.fg.σ b.root).h) :
    let L := Reads.atCut r v k
    let Ψ := Goldilocks.Node.frame L.node
    b ∈ Ψ.viableTree Ψ.tree ∧
      (b ∈ Ψ.viableHeads ∨ ∃ C ∈ Ψ.viableTree Ψ.tree, ChildBinds b C st₀) := by
  intro L Ψ
  classical
  have hn : 0 < (Model.pubOf r.1).n := Fintype.card_pos_iff.mpr ⟨v⟩
  set S := L.node.fg with hS
  have hrK : S.Reachable (epbsAC (Family.params L)).genesisPayload :=
    (AC.nodeChain_iff.mp (Family.nodeChain_atCut r v k)).1
  replace hbk : b ∈ S.tree := hbk
  replace hFb : S.Anc S.F b := hFb
  replace hh : resetHeight r g + 1 ≤ (S.σ b.root).h := hh
  -- fewer than `q` validators are faulty at the horizon
  let Hs : Set (Fin (Fintype.card V)) := {x | r.2.point.HonestAt (r.2.key x) r.2.horizon}
  have hq : Hsᶜ.ncard < (Family.params L).toParams.fg.q := by
    have he : Hsᶜ = r.2.key ⁻¹' (↑(r.2.point.faultyAt r.2.horizon) : Set V) := by
      ext x
      simp [Hs, EnvPoint.HonestAt]
    have hc : Hsᶜ.ncard = r.2.point.faultCount r.2.horizon := by
      rw [he, Set.ncard_preimage_of_injective_subset_range r.2.key.injective,
        Set.ncard_coe_finset]
      · rfl
      · rw [r.2.key.surjective.range_eq]
        exact Set.subset_univ _
    have hf : (r.2.point.faultCount r.2.horizon : ℚ) < 1 / 3 * Fintype.card V :=
      hD.2.2.1.2.1.1
    have hf' : 3 * r.2.point.faultCount r.2.horizon < Fintype.card V := by
      exact_mod_cast (show (3 : ℚ) * r.2.point.faultCount r.2.horizon < Fintype.card V by
        linarith only [hf])
    rw [hc]
    change r.2.point.faultCount r.2.horizon < (2 * Fintype.card V + 2) / 3
    omega
  -- honest attestations above the reset height name blocks at or below `b` or on a child's line
  have hT : ∀ Y ∈ S.tree, ∀ a ∈ Y.fgPayload, a.val ∈ Hs → resetHeight r g < a.h →
      ∀ E ∈ S.tree, E.root = a.T →
        S.Anc E b ∨ ∃ C ∈ S.tree, ChildBinds b C st₀ ∧ S.Anc C E := by
    intro Y hY a ha haH hH E hE hEr
    obtain ⟨j, hj, t, o, hs, ho, hom⟩ := held_att_released hv hn hY ha haH
    exact hCst j hj _ t o hs ho haH a hom hH v k hk E hE hEr
  -- membership in the frame's viable tree from a viable block above
  have frame_anc : ∀ {B W : Beacon (Fintype.card V)}, S.Anc S.F B → S.Anc B W → Ψ.Anc B W := by
    intro B W hFB hBW
    induction hBW with
    | refl => exact .refl
    | @tail Y W' hBY hYW ih =>
      exact ih.tail ⟨⟨hYW.1, hFB.trans hBY⟩, ⟨hYW.2.1, (hFB.trans hBY).tail hYW⟩, hYW.2.2⟩
  have inVT : ∀ {B W : Beacon (Fintype.card V)}, B ∈ S.tree → S.Anc S.F B → W ∈ S.tree →
      S.Anc B W → S.IsViable W → B ∈ Ψ.viableTree Ψ.tree := fun hB hFB hW hBW hWv =>
    ⟨⟨hB, hFB⟩, frame_anc .refl hFB, _, ⟨hW, hFB.trans hBW⟩, ⟨hW, hFB.trans hBW, hWv⟩,
      frame_anc hFB hBW⟩
  have head : S.IsViable b → b ∈ Ψ.viableTree Ψ.tree ∧
      (b ∈ Ψ.viableHeads ∨ ∃ C ∈ Ψ.viableTree Ψ.tree, ChildBinds b C st₀) := fun hbv =>
    ⟨inVT hbk hFb hbk .refl hbv, Or.inl ⟨hbk, hFb, hbv⟩⟩
  have child : ∀ C ∈ S.tree, ChildBinds b C st₀ → ∀ W ∈ S.tree, S.Anc C W → S.IsViable W →
      b ∈ Ψ.viableTree Ψ.tree ∧
        (b ∈ Ψ.viableHeads ∨ ∃ C ∈ Ψ.viableTree Ψ.tree, ChildBinds b C st₀) := by
    intro C hCk hCB W hW hCW hWv
    have hbC : S.Anc b C := (show S.Anc b b from .refl).tail ⟨hbk, hCk, hCB.1⟩
    exact ⟨inVT hbk hFb hW (hbC.trans hCW) hWv,
      Or.inr ⟨C, inVT hCk (hFb.trans hbC) hW hCW hWv, hCB⟩⟩
  have hcoh := (Goldilocks.Store.accepted_tree _ _ _ _ hrK).2.1
  obtain ⟨-, hJt, -, ⟨KJ, hKJt, hKJ, hKj⟩, -, ⟨X, hX, hXh⟩, -⟩ :=
    Goldilocks.Store.cache_invariants _ _ _ S hrK
  by_cases hm : S.hmax ≤ (S.σ b.root).h
  · exact head (Or.inl hm)
  push Not at hm
  -- the honest entry below the top height
  obtain ⟨Z, -, hZX, hZh, Y, hY, a, ha, haH, hah, haT⟩ :=
    ProtocolBlocks.entry_att_of_lt hrK hq hX (S.hmax - 1) (by omega) (by omega)
  obtain ⟨E, hE, hEX, hEh, hET⟩ :=
    ProtocolBlocks.entry_at_height hrK hX (h := S.hmax - 1) (by omega) (by omega)
  have hZT : (S.σ Z.root).Th = E.root := by
    rcases Goldilocks.Anc.total hcoh hZX hEX with h | h
    · exact (Goldilocks.Healing.Th_eq_of_anc hrK h (hZh.trans hEh.symm).symm).symm.trans hET
    · exact (Goldilocks.Healing.Th_eq_of_anc hrK h (hZh.trans hEh.symm)).trans hET
  rcases hT Y hY a ha haH (by omega) E hE (hZT ▸ haT).symm with hEb | ⟨C, hCk, hCB, hCE⟩
  swap
  · exact child C hCk hCB X hX (hCE.trans hEX) (Or.inl hXh.ge)
  -- `b` is at the height below the top
  have hbh : (S.σ b.root).h + 1 = S.hmax := by
    have := Goldilocks.Healing.h_le_of_store_anc hrK hEb
    omega
  by_cases hj : S.hj + 1 < S.hmax
  · exact head (Or.inr ⟨hbh, Or.inl hj⟩)
  have hjm := ProtocolBlocks.hj_lt_hmax_of_reachable hrK
  obtain ⟨Y', hY', a', ha', haH', hah', haT'⟩ :=
    ProtocolBlocks.J_honest_att hrK hq (H := resetHeight r g) (by omega)
  rcases hT Y' hY' a' ha' haH' hah' S.J hJt haT'.symm with hJb | ⟨C, hCk, hCB, hCJ⟩
  · exact head (Or.inr ⟨hbh, Or.inr hJb⟩)
  -- the justification's justifier is viable, above `C`
  obtain ⟨J', hJ', hJr, hJK, -⟩ := Goldilocks.Store.J_entry_hj _ _ hrK hKJt
  obtain rfl : J' = S.J := hcoh.1 hJ' hJt (hJr.trans hKJ)
  have hKh := ProtocolBlocks.hj_lt_h hrK hKJt
  exact child C hCk hCB KJ hKJt (hCJ.trans hJK) (Or.inl (by omega))


/-- **The viable line in an erased frame of the read store** (`viable_line_at_read`), for any
local state `L` whose store is the store at the cut, such as the proposer's read `proposalRead`
(`proposalRead_fg_eq_atCut`). -/
theorem viable_line_at_read_erase (hv : (epbsSystem ep V).Valid r)
    {g a : Time} {u : Nat} {z : Time} (hD : DrainedAt ep r g a u z)
    {b : Beacon (Fintype.card V)} {v : V} {k : Nat} (hk : k ≤ r.2.events.length) {st₀ : Status}
    (hCst : ∀ j < k, ∀ w t o, r.2.SendsAt w j t → o ∈ r.2.releasesAt j →
      r.2.point.HonestAt w r.2.horizon →
      ∀ a : Goldilocks.FG.Att (Fintype.card V), o.msg = .data (.fg a) → resetHeight r g < a.h →
        ∀ z i, i ≤ r.2.events.length → let st := (Reads.atCut r z i).node.fg
          ∀ X ∈ st.tree, X.root = a.T →
            st.Anc X b ∨ ∃ C ∈ st.tree, ChildBinds b C st₀ ∧ st.Anc C X)
    (hbk : b ∈ (Reads.atCut r v k).node.fg.tree)
    (hFb : (Reads.atCut r v k).node.fg.Anc (Reads.atCut r v k).node.fg.F b)
    (hh : resetHeight r g + 1 ≤ ((Reads.atCut r v k).node.fg.σ b.root).h)
    {L : Family.Local ep (Model.pubOf r.1)} (hfg : L.node.fg = (Reads.atCut r v k).node.fg) :
    let Φ := eraseFrame (Goldilocks.Node.frame L.node)
    eraseBlock b ∈ Φ.viableTree Φ.tree ∧ (eraseBlock b ∈ Φ.viableHeads ∨
      ∃ C ∈ Φ.viableTree Φ.tree, ChildBinds (eraseBlock b) C st₀) := by
  intro Φ
  have hΨ : Goldilocks.Node.frame L.node = Goldilocks.Node.frame (Reads.atCut r v k).node := by
    change L.node.fg.toFrame = (Reads.atCut r v k).node.fg.toFrame
    rw [hfg]
  have erase_vt : ∀ {B : Beacon (Fintype.card V)},
      B ∈ (Goldilocks.Node.frame L.node).viableTree (Goldilocks.Node.frame L.node).tree →
      eraseBlock B ∈ Φ.viableTree Φ.tree := by
    rintro B ⟨hB, hFB, W, hW, hWv, hBW⟩
    exact ⟨⟨B, hB, rfl⟩, anc_erase hFB, eraseBlock W, ⟨W, hW, rfl⟩, ⟨W, hWv, rfl⟩, anc_erase hBW⟩
  obtain ⟨hbV, hTop⟩ := viable_line_at_read hv hD hk hCst hbk hFb hh
  rw [← hΨ] at hbV hTop
  refine ⟨erase_vt hbV, hTop.imp (fun h => ⟨b, h, rfl⟩) fun ⟨C, hC, hCB⟩ => ?_⟩
  exact ⟨eraseBlock C, erase_vt hC, hCB⟩

/-- **⟨b, st⟩ is in the domain at an honest read** (no slot bound): `viable_line_at_read`, with
`b`'s payload ready in the node's AC state when `st` is FULL. -/
theorem status_domain_at_read (hv : (epbsSystem ep V).Valid r)
    {g a : Time} {u : Nat} {z : Time} (hD : DrainedAt ep r g a u z)
    {b : Beacon (Fintype.card V)} {v : V} {k : Nat} (hk : k ≤ r.2.events.length) {st₀ : Status}
    (hCst : ∀ j < k, ∀ w t o, r.2.SendsAt w j t → o ∈ r.2.releasesAt j →
      r.2.point.HonestAt w r.2.horizon →
      ∀ a : Goldilocks.FG.Att (Fintype.card V), o.msg = .data (.fg a) → resetHeight r g < a.h →
        ∀ z i, i ≤ r.2.events.length → let st := (Reads.atCut r z i).node.fg
          ∀ X ∈ st.tree, X.root = a.T →
            st.Anc X b ∨ ∃ C ∈ st.tree, ChildBinds b C st₀ ∧ st.Anc C X)
    (hbk : b ∈ (Reads.atCut r v k).node.fg.tree)
    (hFb : (Reads.atCut r v k).node.fg.Anc (Reads.atCut r v k).node.fg.F b)
    (hh : resetHeight r g + 1 ≤ ((Reads.atCut r v k).node.fg.σ b.root).h)
    (hR : st₀ = .full →
      ReadyPayload b (Reads.atCut r v k).node.ac.holds (Reads.atCut r v k).node.ac.sampled id) :
    let L := Reads.atCut r v k
    let Ψ := Goldilocks.Node.frame L.node
    AC.domain (Family.params L) L.node.ac Ψ Ψ.tree ⟨b.root, st₀⟩ := by
  obtain ⟨hbV, hTop⟩ := viable_line_at_read hv hD hk hCst hbk hFb hh
  exact ⟨b, hbV, rfl, Or.inr ⟨hR, hTop⟩⟩

/-- **⟨b, FULL⟩ is in the domain at an honest read** (no slot bound): `status_domain_at_read`
at FULL. -/
theorem full_domain_at_read (hv : (epbsSystem ep V).Valid r)
    {g a : Time} {u : Nat} {z : Time} (hD : DrainedAt ep r g a u z)
    {b : Beacon (Fintype.card V)} {v : V} {k : Nat} (hk : k ≤ r.2.events.length)
    (hCfull : ∀ j < k, ∀ w t o, r.2.SendsAt w j t → o ∈ r.2.releasesAt j →
      r.2.point.HonestAt w r.2.horizon →
      ∀ a : Goldilocks.FG.Att (Fintype.card V), o.msg = .data (.fg a) → resetHeight r g < a.h →
        ∀ z i, i ≤ r.2.events.length → let st := (Reads.atCut r z i).node.fg
          ∀ X ∈ st.tree, X.root = a.T →
            st.Anc X b ∨ ∃ C ∈ st.tree, ChildBinds b C .full ∧ st.Anc C X)
    (hbk : b ∈ (Reads.atCut r v k).node.fg.tree)
    (hFb : (Reads.atCut r v k).node.fg.Anc (Reads.atCut r v k).node.fg.F b)
    (hh : resetHeight r g + 1 ≤ ((Reads.atCut r v k).node.fg.σ b.root).h)
    (hR : ReadyPayload b (Reads.atCut r v k).node.ac.holds (Reads.atCut r v k).node.ac.sampled
      id) :
    let L := Reads.atCut r v k
    let Ψ := Goldilocks.Node.frame L.node
    AC.domain (Family.params L) L.node.ac Ψ Ψ.tree ⟨b.root, .full⟩ :=
  status_domain_at_read hv hD hk hCfull hbk hFb hh fun _ => hR

end Consensus.EpbsGoldilocks

end
