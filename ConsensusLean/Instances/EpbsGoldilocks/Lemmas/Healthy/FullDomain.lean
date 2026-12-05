module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.FGLine
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.LineViable
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # ⟨b, FULL⟩ in the domain at a read without a slot bound

At an honest read cut after a line reset, a held block `b` above the reset height, with its
payload ready and a FULL-binding child `C` whose line every honest attestation since the reset
follows, has `⟨b, FULL⟩` in the domain of the node's frame. Unlike `viableHead_of_line` this
needs no bound on the slots of the held blocks, so it applies at reads where blocks two slots
above `b` are held and `b` need not be a viable head: `b` and `C` are both in the viable tree
(`ProtocolBlocks.mem_viableTree_of_line` on `C`'s line), and `C` binds `b`'s payload. -/

public section

namespace Consensus.EpbsGoldilocks

open Family

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **⟨b, FULL⟩ is in the domain at an honest read** (no slot bound). At a cut `k` of `v`, with
`b` held above the store's finalized block at state height above the reset height, `b`'s payload
ready in the node's AC state, and a held child `C` of `b` binding its payload FULL such that every
honest attestation released before `k` above the reset height names a block on `C`'s line
(`hC`), `⟨b, FULL⟩` is in the AC domain over the node's frame. -/
theorem full_domain_at_read (hv : (epbsSystem ep V).Valid r)
    {g a : Time} {u : Nat} {z : Time} (hD : DrainedAt ep r g a u z)
    {b : Beacon (Fintype.card V)} {v : V} {k : Nat} (hk : k ≤ r.2.events.length)
    (hC : ∃ C ∈ (Reads.atCut r v k).node.fg.tree, ChildBinds b C .full ∧
      HonestTargetsOnLineBefore r (resetHeight r g) C k)
    (hbk : b ∈ (Reads.atCut r v k).node.fg.tree)
    (hFb : (Reads.atCut r v k).node.fg.Anc (Reads.atCut r v k).node.fg.F b)
    (hh : resetHeight r g + 1 ≤ ((Reads.atCut r v k).node.fg.σ b.root).h)
    (hR : ReadyPayload b (Reads.atCut r v k).node.ac.holds (Reads.atCut r v k).node.ac.sampled
      id) :
    let L := Reads.atCut r v k
    let Ψ := Goldilocks.Node.frame L.node
    AC.domain (Family.params L) L.node.ac Ψ Ψ.tree ⟨b.root, .full⟩ := by
  intro L Ψ
  classical
  obtain ⟨C, hCk, hCB, hTL⟩ := hC
  have hn : 0 < (Model.pubOf r.1).n := Fintype.card_pos_iff.mpr ⟨v⟩
  set K := L.node.fg with hK
  have hrK := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r v k)).1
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
  -- honest attestations above the reset height name blocks on `C`'s line
  have hT : ∀ Y ∈ K.tree, ∀ a ∈ Y.fgPayload, a.val ∈ Hs → resetHeight r g < a.h →
      ∀ E ∈ K.tree, E.root = a.T → K.Anc E C ∨ K.Anc C E := by
    intro Y hY a ha haH hH E hE hEr
    obtain ⟨j, hj, t, o, hs, ho, hom⟩ := held_att_released hv hn hY ha haH
    exact honestTargetsOnLineBefore_iff.mp hTL j hj _ t o hs ho haH a hom hH v k hk E hE hEr C
      hCk rfl
  have hbC : K.Anc b C := (show K.Anc b b from .refl).tail ⟨hbk, hCk, hCB.1⟩
  have hhC : resetHeight r g + 1 ≤ (K.σ C.root).h :=
    hh.trans (Goldilocks.Healing.h_le_of_store_anc hrK hbC)
  -- the viable tree of the store's tree is the viable tree of the frame's tree
  have toFrame : ∀ {B : Beacon (Fintype.card V)}, B ∈ K.toFrame.viableTree K.tree →
      B ∈ Ψ.viableTree Ψ.tree := by
    rintro B ⟨hB, hFB, W, -, hWv, hBW⟩
    exact ⟨⟨hB, Goldilocks.Anc.mono (fun _ h => h.1) hFB⟩, hFB, W, ⟨hWv.1, hWv.2.1⟩, hWv, hBW⟩
  have hbV := toFrame (ProtocolBlocks.mem_viableTree_of_line hrK hq (resetHeight r g) hT hbk hFb
    hbC hh)
  have hCV := toFrame (ProtocolBlocks.mem_viableTree_of_line hrK hq (resetHeight r g) hT hCk
    (hFb.trans hbC) .refl hhC)
  exact ⟨b, hbV, rfl, Or.inr ⟨fun _ => hR, Or.inr ⟨C, hCV, hCB⟩⟩⟩

end Consensus.EpbsGoldilocks

end
