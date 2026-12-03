module
public import ConsensusLeanWitness.EpbsGoldilocks.Healthy.Admiss

@[expose] public section

/-! # Healthy kit: reads of HK

A node's read at the end of time `z` is its symbolic state in `worldH z` (`localAt_eq`), and its
confirmed chain is the computable `chainC` of that state (`onChain_iff`). -/

namespace Consensus.EpbsGoldilocks.Healthy

open Goldilocks Model

theorem Sym.Ok.rawRooted {S : Sym} (h : S.Ok) : Rooted (S.cc.drop S.fi) S.fg.F :=
  ⟨chain_drop (FrameOk.chain h) S.fi, by simp [List.getElem?_drop, FrameOk.fidx h]; rfl⟩

/-- The confirmed chain of a symbolic state, computably. -/
noncomputable def chainC (S : Sym) : List (Blk × Status) :=
  refinedPath (S.ac.blocks.map Prod.fst)
    (refinedTipC spH S.ac (S.cc.drop S.fi) S.fg.F S.hr S.time)

theorem chain_eq {S : Sym} (h : S.Ok) (rc : List (Family.ReleaseCheck N)) :
    Family.chain (S.loc rc) .confirmed = chainC S := by
  unfold Family.chain chainC
  dsimp only
  rw [Sym.Ok.frame_loc h rc]
  erw [h.rawRooted.refinedTip_eq]
  rfl

variable {hz : Nat}

theorem good_worldH (h : HKOkOf hz) {z : Nat} (hzz : z < hz + 1) (v : VH) : Good (worldH z v) := by
  have := good_sim (es := esOf hz) h.1 (cutH z) v
  rwa [simW_cutH hzz] at this

theorem localAt_eq (h : HKOkOf hz) (he : EndOkOf hz) {z : Nat} (hzz : z < hz + 1) (v : VH) :
    localAt epH (RHof hz) v (z : Time) = (worldH z v).S.loc (worldH z v).rc := by
  unfold localAt
  rw [endCut_eq he hzz]
  exact atCut_cutH h hzz v

theorem onChain_iff (h : HKOkOf hz) (he : EndOkOf hz) {z : Nat} (hzz : z < hz + 1) (v : VH)
    (B : Blk) (s : Status) :
    OnChain epH (RHof hz) .confirmed v (z : Time) B s ↔ (B, s) ∈ chainC (worldH z v).S := by
  unfold OnChain
  rw [localAt_eq h he hzz, chain_eq (good_worldH h hzz v).ok]
  exact Iff.rfl

theorem honestRead_H {v : VH} {z : Nat} (hzz : z ≤ hz) : HonestRead (RHof hz) v (z : Time) :=
  ⟨by simp only [Time]; omega, by change (z : Time) ≤ (hz : Int); simp only [Time]; omega,
    Finset.notMem_empty _, fun _ _ _ => rfl⟩

/-- The beacon of a signed proposal object. -/
noncomputable def beaconOfObj (o : PH.Object) : Option Blk := match o.msg, o.auth with
  | .item i, .signed k (.proposer _) => some (beaconN i k)
  | _, _ => none

/-- HK's proposal of slot `s`: B1, C2, C3, C4 for `s = 1, 2, 3, 4`. -/
noncomputable def BH (s : Nat) : Blk :=
  (((relOf w0 esH).filterMap fun x => beaconOfObj x.2.2).find? (·.slot == s)).getD G

end Consensus.EpbsGoldilocks.Healthy

end
