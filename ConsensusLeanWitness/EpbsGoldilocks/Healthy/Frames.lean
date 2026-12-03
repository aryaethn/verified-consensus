module
public import ConsensusLeanWitness.EpbsGoldilocks.Healthy.Run

@[expose] public section

/-! # Healthy kit: the FG frame of a store holding a chain

A store whose held blocks are exactly a chain `c` from its finalized tip gives the AC the chain
frame of `c`, with the viable blocks as heads (`frame_eq`). -/

namespace Consensus.EpbsGoldilocks.Healthy

open Goldilocks

abbrev StoreH := Store spH.toParams (Header N)

/-- The genesis store. -/
noncomputable abbrev st0 : StoreH := Store.init acH.genesisPayload

theorem tree_eq {st : StoreH} {c : List Blk} (hb : ∀ B, st.blocks B.root = some B ↔ B ∈ c) :
    st.tree = {B | B ∈ c} := by
  ext B; exact hb B

theorem toFrame_eq {st : StoreH} {c : List Blk} {hr : List Nat} (hc : Rooted c st.F)
    (hb : ∀ B, st.blocks B.root = some B ↔ B ∈ c)
    (hv : ∀ B ∈ c, st.IsViable B ↔ B.root ∈ hr) :
    st.toFrame = chainFrame c st.F hr := by
  have htree := tree_eq hb
  have hanc : ∀ B, B ∈ c → st.Anc st.F B := fun B hB => by
    change Goldilocks.Anc st.tree st.F B
    rw [htree]; exact hc.anc_F hB
  unfold Store.toFrame chainFrame
  congr 1
  · ext B
    exact ⟨fun h => (hb B).1 h.1, fun h => ⟨(hb B).2 h, hanc B h⟩⟩
  · ext B
    exact ⟨fun h => ⟨(hb B).1 h.1, (hv B ((hb B).1 h.1)).1 h.2.2⟩,
      fun h => ⟨(hb B).2 h.1, hanc B h.1, (hv B h.1).2 h.2⟩⟩

theorem eraseFrame_chain {c : List Blk} {F : Blk} {hr : List Nat} (he : ∀ B ∈ c, eraseBlock B = B)
    (hF : eraseBlock F = F) : eraseFrame (chainFrame c F hr) = chainFrame c F hr := by
  unfold eraseFrame chainFrame
  congr 1
  · ext B
    constructor
    · rintro ⟨B', hB', rfl⟩
      exact (congrArg (· ∈ c) (he _ hB')).mpr hB'
    · intro hB
      exact ⟨B, hB, he B hB⟩
  · ext B
    constructor
    · rintro ⟨B', hB', rfl⟩
      exact (congrArg (fun X => X ∈ c ∧ X.root ∈ hr) (he _ hB'.1)).mpr hB'
    · intro hB
      exact ⟨B, hB, he B hB.1⟩

theorem frame_eq {st : StoreH} {c : List Blk} {hr : List Nat} (hc : Rooted c st.F)
    (hb : ∀ B, st.blocks B.root = some B ↔ B ∈ c)
    (hv : ∀ B ∈ c, st.IsViable B ↔ B.root ∈ hr)
    (he : ∀ B ∈ c, eraseBlock B = B) :
    eraseFrame st.toFrame = chainFrame c st.F hr := by
  have htree := tree_eq hb
  have hanc : ∀ B, B ∈ c → st.Anc st.F B := fun B hB => by
    change Goldilocks.Anc st.tree st.F B
    rw [htree]; exact hc.anc_F hB
  have hF := he _ hc.mem
  unfold eraseFrame Store.toFrame chainFrame
  congr 1
  · ext B
    constructor
    · rintro ⟨B', ⟨hB', -⟩, rfl⟩
      have hB'' : B' ∈ c := (hb B').1 hB'
      exact (congrArg (· ∈ c) (he _ hB'')).mpr hB''
    · intro hB
      exact ⟨B, ⟨(hb B).2 hB, hanc B hB⟩, he B hB⟩
  · ext B
    constructor
    · rintro ⟨B', ⟨hB', -, hvi⟩, rfl⟩
      have hB'' : B' ∈ c := (hb B').1 hB'
      exact (congrArg (fun X => X ∈ c ∧ X.root ∈ hr) (he _ hB'')).mpr ⟨hB'', (hv B' hB'').1 hvi⟩
    · rintro ⟨hB, hr'⟩
      exact ⟨B, ⟨(hb B).2 hB, hanc B hB, (hv B hB).2 hr'⟩, he B hB⟩

/-! ## The genesis frame -/

theorem G_erase : eraseBlock G = G := rfl

theorem rooted_G : Rooted [G] G :=
  ⟨⟨by simp, fun i h => by simp at h, fun _ B hB => by simp at hB; subst hB; exact nofun⟩, rfl⟩

theorem st0_blocks (B : Blk) : st0.blocks B.root = some B ↔ B ∈ [G] := by
  simp only [st0, Store.init, List.mem_singleton]
  constructor
  · intro h
    split at h
    · exact (Option.some.inj h).symm
    · cases h
  · rintro rfl; rfl

theorem frame_st0 : st0.toFrame = chainFrame [G] G [0] := by
  refine toFrame_eq rooted_G st0_blocks (fun B hB => ?_)
  rw [List.mem_singleton] at hB; subst hB
  simp [Store.IsViable, st0, Store.init, FG.ChainState.init]
  rfl

end Consensus.EpbsGoldilocks.Healthy

end
