module
public import ConsensusLeanWitness.EpbsGoldilocks.Healthy.Regime

@[expose] public section

/-! # Healthy kit: aligned slot starts on HK

`AlignedStart` at slots 1 and 2: HK is Healthy from `0`, every seat is ready at the slot start,
and the two nodes agree at the start. Every signed object `v` has seen by the end of `t − 2` is
seen by `w` by the end of `t − 1`, and both nodes have the same finalized root, the same unlocked
anchor and the same extension set to it. The nodes' frames are chain frames
(`Sym.Ok.frame_loc`), so the anchors are computed (`anchorC`, `unlockC`, `viewsC`), and the
extension sets agree when the chains have the same roots and bound statuses (`ext_congr`). -/

namespace Consensus.EpbsGoldilocks.Healthy

open Goldilocks Model
open Goldilocks.AC (ACParams)

variable {n : Nat}

/-- What `Ext` reads of a chain: roots and whether each block binds its parent EMPTY. -/
def extKey (c : List (Beacon n)) : List (Nat × Bool) :=
  c.map fun B => (B.root, B.acPayload.parentPayload.isNone)

theorem rootAt_key (c : List (Beacon n)) (i : Nat) :
    rootAt c i = (extKey c)[i]?.map (·.1) := by
  unfold rootAt extKey; rw [List.getElem?_map]; cases c[i]? <;> rfl

theorem bnd_key (c : List (Beacon n)) (i : Nat) :
    bnd c i = (extKey c)[i + 1]?.map fun p => if p.2 then .empty else .full := by
  unfold bnd extKey; rw [List.getElem?_map]
  cases c[i + 1]? with
  | none => rfl
  | some C => simp only [Option.map_some]; congr 1; cases C.acPayload.parentPayload <;> rfl

theorem ext_congr {c c' : List (Beacon n)} (h : extKey c = extKey c') (x y : Node) :
    Ext c x y ↔ Ext c' x y := by
  have hl : c.length = c'.length := by
    simpa [extKey] using congrArg List.length h
  unfold Ext
  simp only [rootAt_key, bnd_key, h, hl]

/-- The pins of a node state at slot start `t`: finalized root, unlocked anchor, and what the
anchor's extension set reads of the frame chain. -/
noncomputable def pinsC (S : Sym) (t : Time) : Nat × Node × List (Nat × Bool) :=
  let c := S.cc.drop S.fi
  (S.fg.F.root, anchorC spH (unlockC spH S.ac c S.fg.F S.hr t (viewsC spH S.ac c t true))
    c S.fg.F S.hr t, extKey c)

/-- The start agreement of slot `s` (start `t = 4s`), on the worlds at `t − 2` and `t − 1`. -/
def AlignFacts (z : Nat) : Prop := ∀ v w : VH,
  (∀ o ∈ (worldH z v).S.seen, o.auth ≠ .none → o ∈ (worldH (z + 1) w).S.seen) ∧
    pinsC (worldH (z + 1) v).S ((z + 2 : Nat) : Time) =
      pinsC (worldH (z + 1) w).S ((z + 2 : Nat) : Time)

noncomputable instance (z : Nat) : Decidable (AlignFacts z) := by unfold AlignFacts; infer_instance

/-- `AlignedStart` at slot `s` from the decided agreement at `4s − 2` and `4s − 1`. -/
theorem alignedStart_of {hz : Nat} (h : HKOkOf hz) (he : EndOkOf hz) {s z : Nat}
    (ht : (4 * (RHof hz).1.ΔAC * s : Time) = ((z + 2 : Nat) : Time))
    (h1 : ((z + 2 : Nat) : Time) - (RHof hz).1.ΔAC - 1 = ((z : Nat) : Time))
    (h2 : ((z + 2 : Nat) : Time) - 1 = ((z + 1 : Nat) : Time))
    (hgst : (0 : Time) ≤ ((z + 2 : Nat) : Time) - (RHof hz).1.ΔAC) (hzz : z + 1 < hz + 1)
    (hz0 : ((z + 2 : Nat) : Time) ≤ hz) (ha : AlignFacts z) : AlignedStart epH (RHof hz) s := by
  dsimp only [AlignedStart]
  rw [ht, h1, h2]
  refine ⟨⟨0, hgst, healthy_H h⟩,
    fun k _ _ => readyRead_H (Int.natCast_nonneg _) hz0, fun v w _ _ => ⟨?_, ?_⟩⟩
  · intro o ho hsg
    rw [localAt_eq h he (by omega)] at ho
    rw [localAt_eq h he hzz]
    exact (ha v w).1 o ho hsg
  · obtain ⟨-, hp⟩ := ha v w
    have hv := (good_worldH h hzz v).ok
    have hw := (good_worldH h hzz w).ok
    rw [localAt_eq h he hzz, localAt_eq h he hzz]
    simp only [params_eq, hv.frame_loc, hw.frame_loc, loc_ac]
    erw [hv.rawRooted.unlock_eq, hw.rawRooted.unlock_eq, views_eq, views_eq,
      hv.rawRooted.anchor_eq, hw.rawRooted.anchor_eq]
    unfold pinsC at hp
    simp only [Prod.mk.injEq] at hp ⊢
    obtain ⟨hF, hA, hK⟩ := hp
    refine ⟨hF, hA, ?_⟩
    rw [hA]
    ext y
    exact hv.rawRooted.chain.extends_iff.trans
      ((ext_congr hK _ _).trans hw.rawRooted.chain.extends_iff.symm)

end Consensus.EpbsGoldilocks.Healthy

end
