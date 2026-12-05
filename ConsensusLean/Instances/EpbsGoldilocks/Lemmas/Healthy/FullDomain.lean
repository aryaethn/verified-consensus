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
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.RunFrame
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

/-- Fewer than `q` validators are faulty at the horizon of a drained run. -/
theorem drained_faulty_lt_q {g a : Time} {u : Nat} {z : Time} (hD : DrainedAt ep r g a u z)
    (L : Family.Local ep (Model.pubOf r.1)) :
    ({x | r.2.point.HonestAt (r.2.key x) r.2.horizon} : Set (Fin (Fintype.card V)))ᶜ.ncard <
      (Family.params L).toParams.fg.q := by
  let Hs : Set (Fin (Fintype.card V)) := {x | r.2.point.HonestAt (r.2.key x) r.2.horizon}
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
  change Hsᶜ.ncard < (2 * Fintype.card V + 2) / 3
  rw [hc]
  omega

/-- **The store-level case split** behind `viable_line_at_read`: in a reachable store with fewer
than `q` faulty validators, where every honest attestation above `H` names a block at or below
`b` or at or above a child of `b` binding `st₀`, a held `b` at state height above `H` is viable,
or has a held child `C` binding `st₀` below a viable block `E` named by an honest attestation (of
a signer in `Hs`, above `H`). `E` is the entry below the top height or the justification `Σ.J`:
the witnesses are `b` and honestly attested blocks, and `E` has a strict descendant (the top
block, or the justification's justifier). -/
theorem viable_or_child {sp : Goldilocks.AC.ACParams}
    {st : Goldilocks.Store sp.toParams (Header sp.n)} {acp₀ : Header sp.n}
    (hr : st.Reachable acp₀) {Hs : Set (Fin sp.n)} (hq : Hsᶜ.ncard < sp.toParams.fg.q) (H : Nat)
    {b : Beacon sp.n} {st₀ : Status}
    (hT : ∀ Y ∈ st.tree, ∀ a ∈ Y.fgPayload, a.val ∈ Hs → H < a.h → ∀ E ∈ st.tree,
      E.root = a.T → st.Anc E b ∨ ∃ C ∈ st.tree, ChildBinds b C st₀ ∧ st.Anc C E)
    (hbk : b ∈ st.tree) (hh : H + 1 ≤ (st.σ b.root).h) :
    st.IsViable b ∨ ∃ C ∈ st.tree, ChildBinds b C st₀ ∧ ∃ E ∈ st.tree, st.Anc C E ∧
      (∃ Y ∈ st.tree, ∃ a ∈ Y.fgPayload, a.val ∈ Hs ∧ H < a.h ∧ a.T = E.root) ∧
      st.IsViable E ∧ ∃ D ∈ st.tree, st.Anc E D ∧ E ≠ D := by
  have hcoh := (Goldilocks.Store.accepted_tree _ _ _ _ hr).2.1
  obtain ⟨-, hJt, -, ⟨KJ, hKJt, hKJ, hKj⟩, -, ⟨X, hX, hXh⟩, -⟩ :=
    Goldilocks.Store.cache_invariants _ _ _ st hr
  by_cases hm : st.hmax ≤ (st.σ b.root).h
  · exact Or.inl (Or.inl hm)
  push Not at hm
  have hjm := ProtocolBlocks.hj_lt_hmax_of_reachable hr
  -- the justification is viable when it is one below the top height
  have hJv : st.hj + 1 = st.hmax →
      st.IsViable st.J ∧ ∃ D ∈ st.tree, st.Anc st.J D ∧ st.J ≠ D := by
    intro hj1
    obtain ⟨J', hJ', hJr, hJK, hcase⟩ := Goldilocks.Store.J_entry_hj _ _ hr hKJt
    obtain rfl : J' = st.J := hcoh.1 hJ' hJt (hJr.trans hKJ)
    have hKh := ProtocolBlocks.hj_lt_h hr hKJt
    rcases hcase with ⟨-, h0⟩ | ⟨hJh, -⟩
    · omega
    · refine ⟨Or.inr ⟨by omega, Or.inr .refl⟩, KJ, hKJt, hJK, fun he => ?_⟩
      rw [he] at hJh
      omega
  -- the honest entry below the top height
  obtain ⟨Z, -, hZX, hZh, Y, hY, a, ha, haH, hah, haT⟩ :=
    ProtocolBlocks.entry_att_of_lt hr hq hX (st.hmax - 1) (by omega) (by omega)
  obtain ⟨E, hE, hEX, hEh, hET⟩ :=
    ProtocolBlocks.entry_at_height hr hX (h := st.hmax - 1) (by omega) (by omega)
  have hZT : (st.σ Z.root).Th = E.root := by
    rcases Goldilocks.Anc.total hcoh hZX hEX with h | h
    · exact (Goldilocks.Healing.Th_eq_of_anc hr h (hZh.trans hEh.symm).symm).symm.trans hET
    · exact (Goldilocks.Healing.Th_eq_of_anc hr h (hZh.trans hEh.symm)).trans hET
  have hEa : ∃ Y ∈ st.tree, ∃ a ∈ Y.fgPayload, a.val ∈ Hs ∧ H < a.h ∧ a.T = E.root :=
    ⟨Y, hY, a, ha, haH, by omega, haT.trans hZT⟩
  have hED : ∃ D ∈ st.tree, st.Anc E D ∧ E ≠ D := ⟨X, hX, hEX, fun he => by
    rw [he] at hEh
    omega⟩
  rcases hT Y hY a ha haH (by omega) E hE (hZT ▸ haT).symm with hEb | ⟨C, hCk, hCB, hCE⟩
  · -- `b` is at the height below the top
    have hbh : (st.σ b.root).h + 1 = st.hmax := by
      have := Goldilocks.Healing.h_le_of_store_anc hr hEb
      omega
    by_cases hj : st.hj + 1 < st.hmax
    · exact Or.inl (Or.inr ⟨hbh, Or.inl hj⟩)
    obtain ⟨Y', hY', a', ha', haH', hah', haT'⟩ :=
      ProtocolBlocks.J_honest_att hr hq (H := H) (by omega)
    rcases hT Y' hY' a' ha' haH' hah' st.J hJt haT'.symm with hJb | ⟨C, hCk, hCB, hCJ⟩
    · exact Or.inl (Or.inr ⟨hbh, Or.inr hJb⟩)
    · exact Or.inr ⟨C, hCk, hCB, st.J, hJt, hCJ, ⟨Y', hY', a', ha', haH', hah', haT'⟩,
        hJv (by omega)⟩
  · -- the entry is above a binding child
    by_cases hj : st.hj + 1 < st.hmax
    · exact Or.inr ⟨C, hCk, hCB, E, hE, hCE, hEa, Or.inr ⟨by omega, Or.inl hj⟩, hED⟩
    have hbE := Goldilocks.Healing.h_le_of_store_anc hr
      (((show st.Anc b b from .refl).tail ⟨hbk, hCk, hCB.1⟩).trans hCE)
    obtain ⟨Y', hY', a', ha', haH', hah', haT'⟩ :=
      ProtocolBlocks.J_honest_att hr hq (H := H) (by omega)
    rcases hT Y' hY' a' ha' haH' hah' st.J hJt haT'.symm with hJb | ⟨C', hC'k, hC'B, hC'J⟩
    · exact Or.inr ⟨C, hCk, hCB, E, hE, hCE, hEa, Or.inr ⟨by omega, Or.inr
        (hJb.trans (((show st.Anc b b from .refl).tail ⟨hbk, hCk, hCB.1⟩).trans hCE))⟩, hED⟩
    · exact Or.inr ⟨C', hC'k, hC'B, st.J, hJt, hC'J, ⟨Y', hY', a', ha', haH', hah', haT'⟩,
        hJv (by omega)⟩

/-- **`b` and a child binding status `st` are on a viable line at an honest read store** (no
slot bound). At a cut `k` of `v`, with `b` held above the store's finalized block at state height
above the reset height, and every honest attestation released before `k` above the reset height
naming, in the node's store at `k`, a block at or below `b` or at or above a child of `b` binding
`st` (`hCst`), `b` is in the viable tree of the node's frame, and it is a viable head or has a child
binding `st` in that viable tree. For `st = PENDING` (no child binds it) this makes `b` a viable
head. -/
theorem viable_line_at_store (hv : (epbsSystem ep V).Valid r)
    {g a : Time} {u : Nat} {z : Time} (hD : DrainedAt ep r g a u z)
    {b : Beacon (Fintype.card V)} {v : V} {k : Nat} {st₀ : Status}
    (hCst : ∀ j < k, ∀ w t o, r.2.SendsAt w j t → o ∈ r.2.releasesAt j →
      r.2.point.HonestAt w r.2.horizon →
      ∀ a : Goldilocks.FG.Att (Fintype.card V), o.msg = .data (.fg a) → resetHeight r g < a.h →
        let st := (Reads.atCut r v k).node.fg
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
  have hn : 0 < (Model.pubOf r.1).n := Fintype.card_pos_iff.mpr ⟨v⟩
  set S := L.node.fg with hS
  have hrK : S.Reachable (epbsAC (Family.params L)).genesisPayload :=
    (AC.nodeChain_iff.mp (Family.nodeChain_atCut r v k)).1
  replace hbk : b ∈ S.tree := hbk
  replace hFb : S.Anc S.F b := hFb
  replace hh : resetHeight r g + 1 ≤ (S.σ b.root).h := hh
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
  rcases viable_or_child hrK (drained_faulty_lt_q hD L) (resetHeight r g)
      (Hs := ({x | r.2.point.HonestAt (r.2.key x) r.2.horizon} : Set (Fin (Fintype.card V))))
      (fun Y hY a ha haH hH E hE hEr =>
        let ⟨j, hj, t, o, hs, ho, hom⟩ := held_att_released hv hn hY ha haH
        hCst j hj _ t o hs ho haH a hom hH E hE hEr) hbk hh with
    hbv | ⟨C, hCk, hCB, W, hW, hCW, -, hWv, -⟩
  · exact ⟨inVT hbk hFb hbk .refl hbv, Or.inl ⟨hbk, hFb, hbv⟩⟩
  · have hbC : S.Anc b C := (show S.Anc b b from .refl).tail ⟨hbk, hCk, hCB.1⟩
    exact ⟨inVT hbk hFb hW (hbC.trans hCW) hWv,
      Or.inr ⟨C, inVT hCk (hFb.trans hbC) hW hCW hWv, hCB⟩⟩

/-- **The viable line in an erased frame of the read store** (`viable_line_at_store`), for any
local state `L` whose store is the store at the cut, such as the proposer's read `proposalRead`
(`proposalRead_fg_eq_atCut`). -/
theorem viable_line_at_store_erase (hv : (epbsSystem ep V).Valid r)
    {g a : Time} {u : Nat} {z : Time} (hD : DrainedAt ep r g a u z)
    {b : Beacon (Fintype.card V)} {v : V} {k : Nat} {st₀ : Status}
    (hCst : ∀ j < k, ∀ w t o, r.2.SendsAt w j t → o ∈ r.2.releasesAt j →
      r.2.point.HonestAt w r.2.horizon →
      ∀ a : Goldilocks.FG.Att (Fintype.card V), o.msg = .data (.fg a) → resetHeight r g < a.h →
        let st := (Reads.atCut r v k).node.fg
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
  obtain ⟨hbV, hTop⟩ := viable_line_at_store hv hD hCst hbk hFb hh
  rw [← hΨ] at hbV hTop
  refine ⟨erase_vt hbV, hTop.imp (fun h => ⟨b, h, rfl⟩) fun ⟨C, hC, hCB⟩ => ?_⟩
  exact ⟨eraseBlock C, erase_vt hC, hCB⟩

/-- **⟨b, st⟩ is in the domain at an honest read** (no slot bound): `viable_line_at_store`, with
`b`'s payload ready in the node's AC state when `st` is FULL. -/
theorem status_domain_at_store (hv : (epbsSystem ep V).Valid r)
    {g a : Time} {u : Nat} {z : Time} (hD : DrainedAt ep r g a u z)
    {b : Beacon (Fintype.card V)} {v : V} {k : Nat} {st₀ : Status}
    (hCst : ∀ j < k, ∀ w t o, r.2.SendsAt w j t → o ∈ r.2.releasesAt j →
      r.2.point.HonestAt w r.2.horizon →
      ∀ a : Goldilocks.FG.Att (Fintype.card V), o.msg = .data (.fg a) → resetHeight r g < a.h →
        let st := (Reads.atCut r v k).node.fg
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
  obtain ⟨hbV, hTop⟩ := viable_line_at_store hv hD hCst hbk hFb hh
  exact ⟨b, hbV, rfl, Or.inr ⟨hR, hTop⟩⟩

/-- **`b` and a child binding status `st` are on a viable line at an honest read** (no slot
bound): `viable_line_at_store` with the line condition in every store. For `st = PENDING` (no
child binds it) this makes `b` a viable head. -/
theorem viable_line_at_read (hv : (epbsSystem ep V).Valid r)
    {g a : Time} {u : Nat} {z : Time} (hD : DrainedAt ep r g a u z)
    {b : Beacon (Fintype.card V)} {v : V} {k : Nat} (hk : k ≤ r.2.events.length) {st₀ : Status}
    (hCst : ∀ j < k, ∀ w t o, r.2.SendsAt w j t → o ∈ r.2.releasesAt j →
      r.2.point.HonestAt w r.2.horizon →
      ∀ a : Goldilocks.FG.Att (Fintype.card V), o.msg = .data (.fg a) → resetHeight r g < a.h →
        ∀ z i, i ≤ r.2.events.length → let st := (Reads.atCut r z i).node.fg
          ∀ X ∈ st.tree, X.root = a.T → b ∈ st.tree →
            st.Anc X b ∨ ∃ C ∈ st.tree, ChildBinds b C st₀ ∧ st.Anc C X)
    (hbk : b ∈ (Reads.atCut r v k).node.fg.tree)
    (hFb : (Reads.atCut r v k).node.fg.Anc (Reads.atCut r v k).node.fg.F b)
    (hh : resetHeight r g + 1 ≤ ((Reads.atCut r v k).node.fg.σ b.root).h) :
    let L := Reads.atCut r v k
    let Ψ := Goldilocks.Node.frame L.node
    b ∈ Ψ.viableTree Ψ.tree ∧
      (b ∈ Ψ.viableHeads ∨ ∃ C ∈ Ψ.viableTree Ψ.tree, ChildBinds b C st₀) :=
  viable_line_at_store hv hD
    (fun j hj w t o hs ho hw a hm hH X hX hXr =>
      hCst j hj w t o hs ho hw a hm hH v k hk X hX hXr hbk) hbk hFb hh

/-- **The viable line in an erased frame of the read store** (`viable_line_at_store_erase`), with
the line condition in every store. -/
theorem viable_line_at_read_erase (hv : (epbsSystem ep V).Valid r)
    {g a : Time} {u : Nat} {z : Time} (hD : DrainedAt ep r g a u z)
    {b : Beacon (Fintype.card V)} {v : V} {k : Nat} (hk : k ≤ r.2.events.length) {st₀ : Status}
    (hCst : ∀ j < k, ∀ w t o, r.2.SendsAt w j t → o ∈ r.2.releasesAt j →
      r.2.point.HonestAt w r.2.horizon →
      ∀ a : Goldilocks.FG.Att (Fintype.card V), o.msg = .data (.fg a) → resetHeight r g < a.h →
        ∀ z i, i ≤ r.2.events.length → let st := (Reads.atCut r z i).node.fg
          ∀ X ∈ st.tree, X.root = a.T → b ∈ st.tree →
            st.Anc X b ∨ ∃ C ∈ st.tree, ChildBinds b C st₀ ∧ st.Anc C X)
    (hbk : b ∈ (Reads.atCut r v k).node.fg.tree)
    (hFb : (Reads.atCut r v k).node.fg.Anc (Reads.atCut r v k).node.fg.F b)
    (hh : resetHeight r g + 1 ≤ ((Reads.atCut r v k).node.fg.σ b.root).h)
    {L : Family.Local ep (Model.pubOf r.1)} (hfg : L.node.fg = (Reads.atCut r v k).node.fg) :
    let Φ := eraseFrame (Goldilocks.Node.frame L.node)
    eraseBlock b ∈ Φ.viableTree Φ.tree ∧ (eraseBlock b ∈ Φ.viableHeads ∨
      ∃ C ∈ Φ.viableTree Φ.tree, ChildBinds (eraseBlock b) C st₀) :=
  viable_line_at_store_erase hv hD
    (fun j hj w t o hs ho hw a hm hH X hX hXr =>
      hCst j hj w t o hs ho hw a hm hH v k hk X hX hXr hbk) hbk hFb hh hfg

/-- **⟨b, st⟩ is in the domain at an honest read** (`status_domain_at_store`), with the line
condition in every store. -/
theorem status_domain_at_read (hv : (epbsSystem ep V).Valid r)
    {g a : Time} {u : Nat} {z : Time} (hD : DrainedAt ep r g a u z)
    {b : Beacon (Fintype.card V)} {v : V} {k : Nat} (hk : k ≤ r.2.events.length) {st₀ : Status}
    (hCst : ∀ j < k, ∀ w t o, r.2.SendsAt w j t → o ∈ r.2.releasesAt j →
      r.2.point.HonestAt w r.2.horizon →
      ∀ a : Goldilocks.FG.Att (Fintype.card V), o.msg = .data (.fg a) → resetHeight r g < a.h →
        ∀ z i, i ≤ r.2.events.length → let st := (Reads.atCut r z i).node.fg
          ∀ X ∈ st.tree, X.root = a.T → b ∈ st.tree →
            st.Anc X b ∨ ∃ C ∈ st.tree, ChildBinds b C st₀ ∧ st.Anc C X)
    (hbk : b ∈ (Reads.atCut r v k).node.fg.tree)
    (hFb : (Reads.atCut r v k).node.fg.Anc (Reads.atCut r v k).node.fg.F b)
    (hh : resetHeight r g + 1 ≤ ((Reads.atCut r v k).node.fg.σ b.root).h)
    (hR : st₀ = .full →
      ReadyPayload b (Reads.atCut r v k).node.ac.holds (Reads.atCut r v k).node.ac.sampled id) :
    let L := Reads.atCut r v k
    let Ψ := Goldilocks.Node.frame L.node
    AC.domain (Family.params L) L.node.ac Ψ Ψ.tree ⟨b.root, st₀⟩ :=
  status_domain_at_store hv hD
    (fun j hj w t o hs ho hw a hm hH X hX hXr =>
      hCst j hj w t o hs ho hw a hm hH v k hk X hX hXr hbk) hbk hFb hh hR

/-- **⟨b, FULL⟩ is in the domain at an honest read** (no slot bound): `status_domain_at_read`
at FULL. -/
theorem full_domain_at_read (hv : (epbsSystem ep V).Valid r)
    {g a : Time} {u : Nat} {z : Time} (hD : DrainedAt ep r g a u z)
    {b : Beacon (Fintype.card V)} {v : V} {k : Nat} (hk : k ≤ r.2.events.length)
    (hCfull : ∀ j < k, ∀ w t o, r.2.SendsAt w j t → o ∈ r.2.releasesAt j →
      r.2.point.HonestAt w r.2.horizon →
      ∀ a : Goldilocks.FG.Att (Fintype.card V), o.msg = .data (.fg a) → resetHeight r g < a.h →
        ∀ z i, i ≤ r.2.events.length → let st := (Reads.atCut r z i).node.fg
          ∀ X ∈ st.tree, X.root = a.T → b ∈ st.tree →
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

/-- **The viable line in a sub-store, restricted to a down-closed domain set** (no slot bound;
`viable_line_substore` asks only for the witnesses). Let `st` be
a reachable store of blocks held at an honest cut `k` (such as a cast store between two cuts),
holding `b` above its finalized block at state height above the reset height, with `hCst` at `k`.
Then in `st`'s erased frame, `b` is in the viable tree of `S`, and it is a viable head or has a
child binding `st₀` in that viable tree, provided `S` contains every block of `st` from `b` up to
a viable block of `st` (`hS`; the witnesses are `b`, the top block and the justification's
justifier, all at or above `b`). -/
theorem viable_line_substore_closed (hv : (epbsSystem ep V).Valid r)
    {g a : Time} {u : Nat} {z : Time} (hD : DrainedAt ep r g a u z)
    {b : Beacon (Fintype.card V)} {v : V} {k : Nat} (hk : k ≤ r.2.events.length) {st₀ : Status}
    (hCst : ∀ j < k, ∀ w t o, r.2.SendsAt w j t → o ∈ r.2.releasesAt j →
      r.2.point.HonestAt w r.2.horizon →
      ∀ a : Goldilocks.FG.Att (Fintype.card V), o.msg = .data (.fg a) → resetHeight r g < a.h →
        ∀ z i, i ≤ r.2.events.length → let st := (Reads.atCut r z i).node.fg
          ∀ X ∈ st.tree, X.root = a.T → b ∈ st.tree →
            st.Anc X b ∨ ∃ C ∈ st.tree, ChildBinds b C st₀ ∧ st.Anc C X)
    {L : Family.Local ep (Model.pubOf r.1)}
    (st : Goldilocks.Store (Family.params L).toParams (Header (Fintype.card V)))
    (hst : st.Reachable (epbsAC (Family.params L)).genesisPayload)
    (hT : st.tree ⊆ (Reads.atCut r v k).node.fg.tree)
    (hbk : b ∈ st.tree) (hFb : st.Anc st.F b) (hh : resetHeight r g + 1 ≤ (st.σ b.root).h)
    {S : Set (Beacon (Fintype.card V))}
    (hS : ∀ B ∈ st.tree, ∀ W ∈ st.tree, st.Anc b B → st.Anc B W → st.IsViable W →
      eraseBlock B ∈ S ∧ eraseBlock W ∈ S) :
    let Φ := eraseFrame st.toFrame
    eraseBlock b ∈ Φ.viableTree S ∧ (eraseBlock b ∈ Φ.viableHeads ∨
      ∃ C ∈ Φ.viableTree S, ChildBinds (eraseBlock b) C st₀) := by
  intro Φ
  have hn : 0 < (Model.pubOf r.1).n := Fintype.card_pos_iff.mpr ⟨v⟩
  set K := (Reads.atCut r v k).node.fg with hK
  have hrootK : ∀ {X Y : Beacon (Fintype.card V)}, X ∈ K.tree → Y ∈ K.tree → X.root = Y.root →
      X = Y := by
    intro X Y hX hY he
    have hX' : K.blocks X.root = some X := hX
    have hY' : K.blocks Y.root = some Y := hY
    rw [he, hY'] at hX'
    exact (Option.some.inj hX').symm
  -- ancestry in `K` down to a block of `st` is ancestry in `st`
  have hacc := Goldilocks.Store.accepted_tree _ _ _ _ hst
  have restrict : ∀ {E Y : Beacon (Fintype.card V)}, Goldilocks.Anc K.tree E Y → Y ∈ st.tree →
      st.Anc E Y := by
    intro E Y h
    induction h with
    | refl => exact fun _ => .refl
    | @tail Q Y' _ hQY ih =>
      intro hY
      rcases (hacc.2.2.2 Y' hY).cases_tail with hg | ⟨Z, -, hZ⟩
      · exact absurd hQY.2.2 (by rw [hg]; simp [Goldilocks.Params.genesisBlock])
      · obtain rfl : Z = Q := hrootK (hT hZ.1) hQY.1
          (Option.some.inj (hZ.2.2.symm.trans hQY.2.2))
        exact (ih hZ.1).tail hZ
  have hTst : ∀ Y ∈ st.tree, ∀ a ∈ Y.fgPayload,
      a.val ∈ ({x | r.2.point.HonestAt (r.2.key x) r.2.horizon} : Set (Fin (Fintype.card V))) →
      resetHeight r g < a.h → ∀ E ∈ st.tree, E.root = a.T →
        st.Anc E b ∨ ∃ C ∈ st.tree, ChildBinds b C st₀ ∧ st.Anc C E := by
    intro Y hY a ha haH hH E hE hEr
    obtain ⟨j, hj, t, o, hs, ho, hom⟩ := held_att_released hv hn (hT hY) ha haH
    rcases hCst j hj _ t o hs ho haH a hom hH v k hk E (hT hE) hEr
      (hT hbk) with h | ⟨C, -, hCB, hCE⟩
    · exact Or.inl (restrict h hbk)
    · have hCE' := restrict hCE hE
      exact Or.inr ⟨C, anc_mem_left hCE' hE, hCB, hCE'⟩
  have frame_anc : ∀ {B W : Beacon (Fintype.card V)}, st.Anc st.F B → st.Anc B W →
      st.toFrame.Anc B W := by
    intro B W hFB hBW
    induction hBW with
    | refl => exact .refl
    | @tail Y W' hBY hYW ih =>
      exact ih.tail ⟨⟨hYW.1, hFB.trans hBY⟩, ⟨hYW.2.1, (hFB.trans hBY).tail hYW⟩, hYW.2.2⟩
  have inVT : ∀ {B W : Beacon (Fintype.card V)}, B ∈ st.tree → st.Anc st.F B → W ∈ st.tree →
      st.Anc B W → st.IsViable W → eraseBlock B ∈ S → eraseBlock W ∈ S →
      eraseBlock B ∈ Φ.viableTree S := fun {B W} hB hFB hW hBW hWv hBS hWS =>
    ⟨hBS, anc_erase (frame_anc .refl hFB), eraseBlock W, hWS,
      ⟨W, ⟨hW, hFB.trans hBW, hWv⟩, rfl⟩, anc_erase (frame_anc hFB hBW)⟩
  rcases viable_or_child hst (drained_faulty_lt_q hD L) (resetHeight r g) hTst hbk hh with
    hbv | ⟨C, hCk, hCB, W, hW, hCW, -, hWv, -⟩
  · have hbS := (hS b hbk b hbk .refl .refl hbv).1
    exact ⟨inVT hbk hFb hbk .refl hbv hbS hbS, Or.inl ⟨b, ⟨hbk, hFb, hbv⟩, rfl⟩⟩
  · have hbC : st.Anc b C := (show st.Anc b b from .refl).tail ⟨hbk, hCk, hCB.1⟩
    obtain ⟨hbS, hWS⟩ := hS b hbk W hW .refl (hbC.trans hCW) hWv
    obtain ⟨hCS, -⟩ := hS C hCk W hW hbC hCW hWv
    exact ⟨inVT hbk hFb hW (hbC.trans hCW) hWv hbS hWS,
      Or.inr ⟨eraseBlock C, inVT hCk (hFb.trans hbC) hW hCW hWv hCS hWS, hCB⟩⟩

/-- **⟨b, st₀⟩ in a walk domain over a sub-store** (`viable_line_substore_closed`): for any AC
state `A`
with `b`'s payload ready when `st₀` is FULL, `⟨b, st₀⟩` is in `AC.domain` over `st`'s erased
frame and the domain set `S`. -/
theorem status_domain_substore_closed (hv : (epbsSystem ep V).Valid r)
    {g a : Time} {u : Nat} {z : Time} (hD : DrainedAt ep r g a u z)
    {b : Beacon (Fintype.card V)} {v : V} {k : Nat} (hk : k ≤ r.2.events.length) {st₀ : Status}
    (hCst : ∀ j < k, ∀ w t o, r.2.SendsAt w j t → o ∈ r.2.releasesAt j →
      r.2.point.HonestAt w r.2.horizon →
      ∀ a : Goldilocks.FG.Att (Fintype.card V), o.msg = .data (.fg a) → resetHeight r g < a.h →
        ∀ z i, i ≤ r.2.events.length → let st := (Reads.atCut r z i).node.fg
          ∀ X ∈ st.tree, X.root = a.T → b ∈ st.tree →
            st.Anc X b ∨ ∃ C ∈ st.tree, ChildBinds b C st₀ ∧ st.Anc C X)
    {L : Family.Local ep (Model.pubOf r.1)}
    (st : Goldilocks.Store (Family.params L).toParams (Header (Fintype.card V)))
    (hst : st.Reachable (epbsAC (Family.params L)).genesisPayload)
    (hT : st.tree ⊆ (Reads.atCut r v k).node.fg.tree)
    (hbk : b ∈ st.tree) (hFb : st.Anc st.F b) (hh : resetHeight r g + 1 ≤ (st.σ b.root).h)
    {S : Set (Beacon (Fintype.card V))}
    (hS : ∀ B ∈ st.tree, ∀ W ∈ st.tree, st.Anc b B → st.Anc B W → st.IsViable W →
      eraseBlock B ∈ S ∧ eraseBlock W ∈ S)
    (L' : Family.Local ep (Model.pubOf r.1)) (A : State (Fintype.card V))
    (hR : st₀ = .full → ReadyPayload b A.holds A.sampled id) :
    AC.domain (Family.params L') A (eraseFrame st.toFrame) S ⟨b.root, st₀⟩ := by
  obtain ⟨hbV, hTop⟩ := viable_line_substore_closed hv hD hk hCst st hst hT hbk hFb hh hS
  exact ⟨eraseBlock b, hbV, rfl, Or.inr ⟨hR, hTop⟩⟩

/-- **The viable line in a sub-store, restricted to a domain set, from its witnesses, each with a
strict descendant** (no slot bound). As `viable_line_substore_closed`, but `S` need only contain
the witnesses of the case split: `b` when it is viable (`hSb`), and, for a child `C` of `b`
binding `st₀` below a viable block `E` with a strict descendant, named by a horizon-honest
attestation above the reset height (the entry below the top height, or the justification `Σ.J`),
the blocks from `b` up to `E` (`hSE`). -/
theorem viable_line_substore_strict (hv : (epbsSystem ep V).Valid r)
    {g a : Time} {u : Nat} {z : Time} (hD : DrainedAt ep r g a u z)
    {b : Beacon (Fintype.card V)} {v : V} {k : Nat} (hk : k ≤ r.2.events.length) {st₀ : Status}
    (hCst : ∀ j < k, ∀ w t o, r.2.SendsAt w j t → o ∈ r.2.releasesAt j →
      r.2.point.HonestAt w r.2.horizon →
      ∀ a : Goldilocks.FG.Att (Fintype.card V), o.msg = .data (.fg a) → resetHeight r g < a.h →
        ∀ z i, i ≤ r.2.events.length → let st := (Reads.atCut r z i).node.fg
          ∀ X ∈ st.tree, X.root = a.T → b ∈ st.tree →
            st.Anc X b ∨ ∃ C ∈ st.tree, ChildBinds b C st₀ ∧ st.Anc C X)
    {L : Family.Local ep (Model.pubOf r.1)}
    (st : Goldilocks.Store (Family.params L).toParams (Header (Fintype.card V)))
    (hst : st.Reachable (epbsAC (Family.params L)).genesisPayload)
    (hT : st.tree ⊆ (Reads.atCut r v k).node.fg.tree)
    (hbk : b ∈ st.tree) (hFb : st.Anc st.F b) (hh : resetHeight r g + 1 ≤ (st.σ b.root).h)
    {S : Set (Beacon (Fintype.card V))} (hSb : st.IsViable b → eraseBlock b ∈ S)
    (hSE : ∀ C ∈ st.tree, ChildBinds b C st₀ → ∀ E ∈ st.tree, st.Anc C E →
      (∃ Y ∈ st.tree, ∃ a ∈ Y.fgPayload, r.2.point.HonestAt (r.2.key a.val) r.2.horizon ∧
        resetHeight r g < a.h ∧ a.T = E.root) → st.IsViable E →
      (∃ D ∈ st.tree, st.Anc E D ∧ E ≠ D) →
      ∀ B ∈ st.tree, st.Anc b B → st.Anc B E → eraseBlock B ∈ S) :
    let Φ := eraseFrame st.toFrame
    eraseBlock b ∈ Φ.viableTree S ∧ (eraseBlock b ∈ Φ.viableHeads ∨
      ∃ C ∈ Φ.viableTree S, ChildBinds (eraseBlock b) C st₀) := by
  intro Φ
  have hn : 0 < (Model.pubOf r.1).n := Fintype.card_pos_iff.mpr ⟨v⟩
  set K := (Reads.atCut r v k).node.fg with hK
  have hrootK : ∀ {X Y : Beacon (Fintype.card V)}, X ∈ K.tree → Y ∈ K.tree → X.root = Y.root →
      X = Y := by
    intro X Y hX hY he
    have hX' : K.blocks X.root = some X := hX
    have hY' : K.blocks Y.root = some Y := hY
    rw [he, hY'] at hX'
    exact (Option.some.inj hX').symm
  -- ancestry in `K` down to a block of `st` is ancestry in `st`
  have hacc := Goldilocks.Store.accepted_tree _ _ _ _ hst
  have restrict : ∀ {E Y : Beacon (Fintype.card V)}, Goldilocks.Anc K.tree E Y → Y ∈ st.tree →
      st.Anc E Y := by
    intro E Y h
    induction h with
    | refl => exact fun _ => .refl
    | @tail Q Y' _ hQY ih =>
      intro hY
      rcases (hacc.2.2.2 Y' hY).cases_tail with hg | ⟨Z, -, hZ⟩
      · exact absurd hQY.2.2 (by rw [hg]; simp [Goldilocks.Params.genesisBlock])
      · obtain rfl : Z = Q := hrootK (hT hZ.1) hQY.1
          (Option.some.inj (hZ.2.2.symm.trans hQY.2.2))
        exact (ih hZ.1).tail hZ
  have hTst : ∀ Y ∈ st.tree, ∀ a ∈ Y.fgPayload,
      a.val ∈ ({x | r.2.point.HonestAt (r.2.key x) r.2.horizon} : Set (Fin (Fintype.card V))) →
      resetHeight r g < a.h → ∀ E ∈ st.tree, E.root = a.T →
        st.Anc E b ∨ ∃ C ∈ st.tree, ChildBinds b C st₀ ∧ st.Anc C E := by
    intro Y hY a ha haH hH E hE hEr
    obtain ⟨j, hj, t, o, hs, ho, hom⟩ := held_att_released hv hn (hT hY) ha haH
    rcases hCst j hj _ t o hs ho haH a hom hH v k hk E (hT hE) hEr
      (hT hbk) with h | ⟨C, -, hCB, hCE⟩
    · exact Or.inl (restrict h hbk)
    · have hCE' := restrict hCE hE
      exact Or.inr ⟨C, anc_mem_left hCE' hE, hCB, hCE'⟩
  have frame_anc : ∀ {B W : Beacon (Fintype.card V)}, st.Anc st.F B → st.Anc B W →
      st.toFrame.Anc B W := by
    intro B W hFB hBW
    induction hBW with
    | refl => exact .refl
    | @tail Y W' hBY hYW ih =>
      exact ih.tail ⟨⟨hYW.1, hFB.trans hBY⟩, ⟨hYW.2.1, (hFB.trans hBY).tail hYW⟩, hYW.2.2⟩
  have inVT : ∀ {B W : Beacon (Fintype.card V)}, B ∈ st.tree → st.Anc st.F B → W ∈ st.tree →
      st.Anc B W → st.IsViable W → eraseBlock B ∈ S → eraseBlock W ∈ S →
      eraseBlock B ∈ Φ.viableTree S := fun {B W} hB hFB hW hBW hWv hBS hWS =>
    ⟨hBS, anc_erase (frame_anc .refl hFB), eraseBlock W, hWS,
      ⟨W, ⟨hW, hFB.trans hBW, hWv⟩, rfl⟩, anc_erase (frame_anc hFB hBW)⟩
  rcases viable_or_child hst (drained_faulty_lt_q hD L) (resetHeight r g) hTst hbk hh with
    hbv | ⟨C, hCk, hCB, W, hW, hCW, hWa, hWv, hWD⟩
  · have hbS := hSb hbv
    exact ⟨inVT hbk hFb hbk .refl hbv hbS hbS, Or.inl ⟨b, ⟨hbk, hFb, hbv⟩, rfl⟩⟩
  · have hWS := hSE C hCk hCB W hW hCW hWa hWv hWD
    have hbC : st.Anc b C := (show st.Anc b b from .refl).tail ⟨hbk, hCk, hCB.1⟩
    have hWS' := hWS W hW (hbC.trans hCW) .refl
    exact ⟨inVT hbk hFb hW (hbC.trans hCW) hWv (hWS b hbk .refl (hbC.trans hCW)) hWS',
      Or.inr ⟨eraseBlock C, inVT hCk (hFb.trans hbC) hW hCW hWv (hWS C hCk hbC hCW) hWS', hCB⟩⟩

/-- **The viable line in a sub-store, restricted to a domain set, from its witnesses**
(`viable_line_substore_strict` without the strict-descendant hypothesis). -/
theorem viable_line_substore (hv : (epbsSystem ep V).Valid r)
    {g a : Time} {u : Nat} {z : Time} (hD : DrainedAt ep r g a u z)
    {b : Beacon (Fintype.card V)} {v : V} {k : Nat} (hk : k ≤ r.2.events.length) {st₀ : Status}
    (hCst : ∀ j < k, ∀ w t o, r.2.SendsAt w j t → o ∈ r.2.releasesAt j →
      r.2.point.HonestAt w r.2.horizon →
      ∀ a : Goldilocks.FG.Att (Fintype.card V), o.msg = .data (.fg a) → resetHeight r g < a.h →
        ∀ z i, i ≤ r.2.events.length → let st := (Reads.atCut r z i).node.fg
          ∀ X ∈ st.tree, X.root = a.T → b ∈ st.tree →
            st.Anc X b ∨ ∃ C ∈ st.tree, ChildBinds b C st₀ ∧ st.Anc C X)
    {L : Family.Local ep (Model.pubOf r.1)}
    (st : Goldilocks.Store (Family.params L).toParams (Header (Fintype.card V)))
    (hst : st.Reachable (epbsAC (Family.params L)).genesisPayload)
    (hT : st.tree ⊆ (Reads.atCut r v k).node.fg.tree)
    (hbk : b ∈ st.tree) (hFb : st.Anc st.F b) (hh : resetHeight r g + 1 ≤ (st.σ b.root).h)
    {S : Set (Beacon (Fintype.card V))} (hSb : st.IsViable b → eraseBlock b ∈ S)
    (hSE : ∀ C ∈ st.tree, ChildBinds b C st₀ → ∀ E ∈ st.tree, st.Anc C E →
      (∃ Y ∈ st.tree, ∃ a ∈ Y.fgPayload, r.2.point.HonestAt (r.2.key a.val) r.2.horizon ∧
        resetHeight r g < a.h ∧ a.T = E.root) → st.IsViable E →
      ∀ B ∈ st.tree, st.Anc b B → st.Anc B E → eraseBlock B ∈ S) :
    let Φ := eraseFrame st.toFrame
    eraseBlock b ∈ Φ.viableTree S ∧ (eraseBlock b ∈ Φ.viableHeads ∨
      ∃ C ∈ Φ.viableTree S, ChildBinds (eraseBlock b) C st₀) :=
  viable_line_substore_strict hv hD hk hCst st hst hT hbk hFb hh hSb
    fun C hC hB E hE hCE ha hv' _ => hSE C hC hB E hE hCE ha hv'

/-- **⟨b, st₀⟩ in a walk domain over a sub-store, from the witnesses** (`viable_line_substore`):
for any AC state `A` with `b`'s payload ready when `st₀` is FULL, `⟨b, st₀⟩` is in `AC.domain`
over `st`'s erased frame and the domain set `S`. -/
theorem status_domain_substore (hv : (epbsSystem ep V).Valid r)
    {g a : Time} {u : Nat} {z : Time} (hD : DrainedAt ep r g a u z)
    {b : Beacon (Fintype.card V)} {v : V} {k : Nat} (hk : k ≤ r.2.events.length) {st₀ : Status}
    (hCst : ∀ j < k, ∀ w t o, r.2.SendsAt w j t → o ∈ r.2.releasesAt j →
      r.2.point.HonestAt w r.2.horizon →
      ∀ a : Goldilocks.FG.Att (Fintype.card V), o.msg = .data (.fg a) → resetHeight r g < a.h →
        ∀ z i, i ≤ r.2.events.length → let st := (Reads.atCut r z i).node.fg
          ∀ X ∈ st.tree, X.root = a.T → b ∈ st.tree →
            st.Anc X b ∨ ∃ C ∈ st.tree, ChildBinds b C st₀ ∧ st.Anc C X)
    {L : Family.Local ep (Model.pubOf r.1)}
    (st : Goldilocks.Store (Family.params L).toParams (Header (Fintype.card V)))
    (hst : st.Reachable (epbsAC (Family.params L)).genesisPayload)
    (hT : st.tree ⊆ (Reads.atCut r v k).node.fg.tree)
    (hbk : b ∈ st.tree) (hFb : st.Anc st.F b) (hh : resetHeight r g + 1 ≤ (st.σ b.root).h)
    {S : Set (Beacon (Fintype.card V))} (hSb : st.IsViable b → eraseBlock b ∈ S)
    (hSE : ∀ C ∈ st.tree, ChildBinds b C st₀ → ∀ E ∈ st.tree, st.Anc C E →
      (∃ Y ∈ st.tree, ∃ a ∈ Y.fgPayload, r.2.point.HonestAt (r.2.key a.val) r.2.horizon ∧
        resetHeight r g < a.h ∧ a.T = E.root) → st.IsViable E →
      ∀ B ∈ st.tree, st.Anc b B → st.Anc B E → eraseBlock B ∈ S)
    (L' : Family.Local ep (Model.pubOf r.1)) (A : State (Fintype.card V))
    (hR : st₀ = .full → ReadyPayload b A.holds A.sampled id) :
    AC.domain (Family.params L') A (eraseFrame st.toFrame) S ⟨b.root, st₀⟩ := by
  obtain ⟨hbV, hTop⟩ := viable_line_substore hv hD hk hCst st hst hT hbk hFb hh hSb hSE
  exact ⟨eraseBlock b, hbV, rfl, Or.inr ⟨hR, hTop⟩⟩

/-- Slots grow along a store ancestry. -/
private theorem store_slot_le {sp : Goldilocks.AC.ACParams}
    {st : Goldilocks.Store sp.toParams (Header sp.n)} {acp₀ : Header sp.n}
    (hr : st.Reachable acp₀) {A Z : Beacon sp.n} (h : st.Anc A Z) : A.slot ≤ Z.slot := by
  induction h with
  | refl => exact le_rfl
  | @tail Y Y' _ hYY' ih =>
    obtain ⟨hY, hY', hp⟩ := hYY'
    have := (Goldilocks.Store.accepted_tree _ _ _ st hr).2.1.2 Y hY Y' hY' hp
    omega

/-- **The viable line in a sub-store at a cast two slots after `b`** (no slot bound on `b`'s
line, no stamps for the witnesses). In a store whose blocks are of slot at most `T ≤ b.slot + 2`,
every witness above a child of `b` is of slot at least `T - 1` with a strict descendant, so it or
that descendant is of slot `T`: `S` need only contain `b` when it is viable (`hSb`) and every
block below a held block of slot `T` (`hST`, the current-slot clause of a voter's frozen set). -/
theorem viable_line_substore_slot (hv : (epbsSystem ep V).Valid r)
    {g a : Time} {u : Nat} {z : Time} (hD : DrainedAt ep r g a u z)
    {b : Beacon (Fintype.card V)} {v : V} {k : Nat} (hk : k ≤ r.2.events.length) {st₀ : Status}
    (hCst : ∀ j < k, ∀ w t o, r.2.SendsAt w j t → o ∈ r.2.releasesAt j →
      r.2.point.HonestAt w r.2.horizon →
      ∀ a : Goldilocks.FG.Att (Fintype.card V), o.msg = .data (.fg a) → resetHeight r g < a.h →
        ∀ z i, i ≤ r.2.events.length → let st := (Reads.atCut r z i).node.fg
          ∀ X ∈ st.tree, X.root = a.T → b ∈ st.tree →
            st.Anc X b ∨ ∃ C ∈ st.tree, ChildBinds b C st₀ ∧ st.Anc C X)
    {L : Family.Local ep (Model.pubOf r.1)}
    (st : Goldilocks.Store (Family.params L).toParams (Header (Fintype.card V)))
    (hst : st.Reachable (epbsAC (Family.params L)).genesisPayload)
    (hT : st.tree ⊆ (Reads.atCut r v k).node.fg.tree)
    (hbk : b ∈ st.tree) (hFb : st.Anc st.F b) (hh : resetHeight r g + 1 ≤ (st.σ b.root).h)
    {S : Set (Beacon (Fintype.card V))} (hSb : st.IsViable b → eraseBlock b ∈ S)
    {T : Nat} (hslot : ∀ Y ∈ st.tree, Y.slot ≤ T) (hbT : T ≤ b.slot + 2)
    (hST : ∀ B ∈ st.tree, ∀ D ∈ st.tree, D.slot = T → st.Anc B D → eraseBlock B ∈ S) :
    let Φ := eraseFrame st.toFrame
    eraseBlock b ∈ Φ.viableTree S ∧ (eraseBlock b ∈ Φ.viableHeads ∨
      ∃ C ∈ Φ.viableTree S, ChildBinds (eraseBlock b) C st₀) := by
  refine viable_line_substore_strict hv hD hk hCst st hst hT hbk hFb hh hSb
    fun C hCk hCB E hE hCE _ _ ⟨D, hD', hED, hne⟩ B hB _ hBE => ?_
  have hCs := hCB.2.1
  have hCE' := store_slot_le hst hCE
  by_cases hEs : T ≤ E.slot
  · exact hST B hB E hE (le_antisymm (hslot E hE) hEs) hBE
  · rcases hED.cases_tail with he | ⟨Q, hEQ, hQD⟩
    · exact absurd he.symm hne
    have hQ := store_slot_le hst hEQ
    have hQD' := (Goldilocks.Store.accepted_tree _ _ _ st hst).2.1.2 Q hQD.1 D hQD.2.1 hQD.2.2
    exact hST B hB D hD' (le_antisymm (hslot D hD') (by omega)) (hBE.trans hED)

/-- **⟨b, st₀⟩ in a walk domain over a sub-store at a cast two slots after `b`**
(`viable_line_substore_slot`): for any AC state `A` with `b`'s payload ready when `st₀` is FULL,
`⟨b, st₀⟩` is in `AC.domain` over `st`'s erased frame and the domain set `S`. -/
theorem status_domain_substore_slot (hv : (epbsSystem ep V).Valid r)
    {g a : Time} {u : Nat} {z : Time} (hD : DrainedAt ep r g a u z)
    {b : Beacon (Fintype.card V)} {v : V} {k : Nat} (hk : k ≤ r.2.events.length) {st₀ : Status}
    (hCst : ∀ j < k, ∀ w t o, r.2.SendsAt w j t → o ∈ r.2.releasesAt j →
      r.2.point.HonestAt w r.2.horizon →
      ∀ a : Goldilocks.FG.Att (Fintype.card V), o.msg = .data (.fg a) → resetHeight r g < a.h →
        ∀ z i, i ≤ r.2.events.length → let st := (Reads.atCut r z i).node.fg
          ∀ X ∈ st.tree, X.root = a.T → b ∈ st.tree →
            st.Anc X b ∨ ∃ C ∈ st.tree, ChildBinds b C st₀ ∧ st.Anc C X)
    {L : Family.Local ep (Model.pubOf r.1)}
    (st : Goldilocks.Store (Family.params L).toParams (Header (Fintype.card V)))
    (hst : st.Reachable (epbsAC (Family.params L)).genesisPayload)
    (hT : st.tree ⊆ (Reads.atCut r v k).node.fg.tree)
    (hbk : b ∈ st.tree) (hFb : st.Anc st.F b) (hh : resetHeight r g + 1 ≤ (st.σ b.root).h)
    {S : Set (Beacon (Fintype.card V))} (hSb : st.IsViable b → eraseBlock b ∈ S)
    {T : Nat} (hslot : ∀ Y ∈ st.tree, Y.slot ≤ T) (hbT : T ≤ b.slot + 2)
    (hST : ∀ B ∈ st.tree, ∀ D ∈ st.tree, D.slot = T → st.Anc B D → eraseBlock B ∈ S)
    (L' : Family.Local ep (Model.pubOf r.1)) (A : State (Fintype.card V))
    (hR : st₀ = .full → ReadyPayload b A.holds A.sampled id) :
    AC.domain (Family.params L') A (eraseFrame st.toFrame) S ⟨b.root, st₀⟩ := by
  obtain ⟨hbV, hTop⟩ := viable_line_substore_slot hv hD hk hCst st hst hT hbk hFb hh hSb hslot hbT
    hST
  exact ⟨eraseBlock b, hbV, rfl, Or.inr ⟨hR, hTop⟩⟩

end Consensus.EpbsGoldilocks

end
