module
public import ConsensusLean.Spec.Problem.Valset.Binding

/-! # Faithful entry clocks from an execution binding

The canonical stamp of an entry of an honest final read is its owning block's epoch, the
block's time lies in that epoch, the block was held by the read, the finalized epoch of a
marker is at most its epoch, and earlier entries carry no later epoch. Everything except the
epoch clock, the read's genesis anchoring and the no-future-block bound of a held read is an
`ExecutionBinding` field. -/

public section
namespace Consensus.Valset

variable {V : Type} [Fintype V] {S : System V}

/-- An entry of a flattened list is entry `j` of the image of one occurrence. -/
private theorem flatMap_eq_append_cons {α β : Type} (f : α → List β) :
    ∀ (L : List α) (pre : List β) (e : β) (post : List β),
      L.flatMap f = pre ++ e :: post →
      ∃ before root after j, L = before ++ root :: after ∧ ∃ hj : j < (f root).length,
        pre.length = (before.flatMap f).length + j ∧ (f root)[j] = e
  | [], pre, e, post, h => by simp at h
  | x :: L, pre, e, post, h => by
    rw [List.flatMap_cons] at h
    by_cases hlt : pre.length < (f x).length
    · refine ⟨[], x, L, pre.length, rfl, hlt, by simp, ?_⟩
      have := congrArg (·[pre.length]?) h
      simp only [List.getElem?_append_left hlt, List.getElem?_append_right le_rfl,
        Nat.sub_self, List.getElem?_cons_zero] at this
      simpa [List.getElem?_eq_getElem hlt] using this
    · obtain ⟨mid, hm, hrest⟩ : ∃ mid, pre = f x ++ mid ∧ L.flatMap f = mid ++ e :: post := by
        rcases List.append_eq_append_iff.mp h with ⟨a', h1, h2⟩ | ⟨c', h1, h2⟩
        · exact ⟨a', h1, h2⟩
        · have hl := congrArg List.length h1
          rw [List.length_append] at hl
          obtain rfl : c' = [] := List.eq_nil_of_length_eq_zero (by omega)
          exact ⟨[], by simpa using h1.symm, by simpa using h2.symm⟩
      obtain ⟨before, root, after, j, hL, hj, hlen, he⟩ :=
        flatMap_eq_append_cons f L mid e post hrest
      refine ⟨x :: before, root, after, j, by rw [hL]; rfl, hj, ?_, he⟩
      rw [hm, List.length_append, hlen, List.flatMap_cons, List.length_append]
      omega

/-- Pairs of adjacent elements of a prefix are adjacent in the whole list. -/
private theorem zip_tail_of_prefix {α : Type} :
    ∀ {c L : List α}, c <+: L → ∀ p ∈ c.zip c.tail, p ∈ L.zip L.tail
  | [], _, _, p, hp => by simp at hp
  | [_], _, _, p, hp => by simp at hp
  | x :: y :: c, L, ⟨t, ht⟩, p, hp => by
    subst ht
    simp only [List.cons_append, List.tail_cons, List.zip_cons_cons, List.mem_cons] at hp ⊢
    rcases hp with rfl | hp
    · exact Or.inl rfl
    · exact Or.inr (zip_tail_of_prefix (c := y :: c) ⟨t, rfl⟩ p hp)

/-- Slots strictly increase along an actual parent-linked list. -/
private theorem slots_increase (D : Decoder) (actual : Nat → Prop)
    (hslot : ∀ b, actual b → D.slot (D.parent b) < D.slot b) :
    ∀ c : List Nat, (∀ b ∈ c, actual b) → (∀ p ∈ c.zip c.tail, D.parent p.2 = p.1) →
      c.Pairwise (fun a b => D.slot a < D.slot b) := by
  intro c ha hp
  refine List.isChain_iff_pairwise.mp ?_
  induction c with
  | nil => exact List.isChain_nil
  | cons x c ih =>
    cases c with
    | nil => exact List.isChain_singleton x
    | cons y c =>
      refine List.IsChain.cons_cons ?_ (ih (fun b hb => ha b (List.mem_cons_of_mem _ hb))
        (fun p hq => hp p (by simp only [List.tail_cons, List.zip_cons_cons]; exact
          List.mem_cons_of_mem _ hq)))
      have hxy : D.parent y = x := hp (x, y) (by simp)
      exact hxy ▸ hslot y (ha y (by simp))

/-- **Faithful stamps from an execution binding.** The epoch clock of actual blocks, the
genesis anchoring of honest reads and the no-future-block bound of honest reads, together
with the binding's stamp, clock, finality, parent-slot and epoch-order fields, give
faithful canonical stamps. -/
theorem faithful_stamps_of_binding {M : Policy (Slot V)} {I : Interface S}
    (B : ExecutionBinding S M I) {Idx : Type} (D : Service Idx) (r : S.Run)
    (hr : S.Valid r ∧ ¬ S.Excuse r)
    (hlog : ∀ g v i, i ≤ (S.trace r).cuts →
      I.finalLog r g v i = I.commitLog r (I.readChain r g v i))
    (clock : ∀ root, B.actualBlock r root →
      ((B.decoder r).epochOf ((B.decoder r).slot root) * D.epochDuration : Nat) *
          (S.pt r).env.ΔAC ≤ B.blockTime r root ∧
        B.blockTime r root <
          (((B.decoder r).epochOf ((B.decoder r).slot root) + 1) * D.epochDuration : Nat) *
            (S.pt r).env.ΔAC)
    (mono : Monotone (B.decoder r).epochOf)
    (head : ∀ g v i, i ≤ (S.trace r).cuts → (S.pt r).HonestAt v ((S.trace r).cutTime i) →
      ∀ x ∈ (I.readChain r g v i).head?, (B.decoder r).parent x = I.genesisRoot)
    (now : ∀ g v i, i ≤ (S.trace r).cuts → (S.pt r).HonestAt v ((S.trace r).cutTime i) →
      ∀ root ∈ I.readChain r g v i, B.blockTime r root ≤ (S.trace r).cutTime i) :
    FaithfulStamps S I D r := by
  intro g v i hi hv pre e post hL
  have hL' : (I.readChain r g v i).flatMap (B.decoder r).entries = pre ++ e :: post := by
    rw [← (B.extraction r _).1, ← hlog g v i hi, hL]
  obtain ⟨before, root, after, j, hread, hj, hlen, he⟩ :=
    flatMap_eq_append_cons _ _ pre e post hL'
  have htime : I.entryTime r (I.readChain r g v i) pre.length = B.blockTime r root := by
    rw [hlen]
    exact B.entryTimeExact r _ before root after j hread hj
  obtain ⟨hact, hlinks⟩ := B.readBlocks r g v i hr hi
  have hroot : B.actualBlock r root := hact root (by rw [hread]; simp)
  -- the entry's epoch is its block's epoch; a marker's finalized epoch is the replay's
  have hmem : e ∈ (B.decoder r).entries root := he ▸ List.getElem_mem hj
  have hepoch : e.epoch = (B.decoder r).epochOf ((B.decoder r).slot root) ∧
      ∀ h f, e = .handoff h f → f = (B.decoder r).epochOf (B.finalizedSlot r root) := by
    simp only [Decoder.entries, List.mem_append, List.mem_map] at hmem
    rcases hmem with ⟨x, -, rfl⟩ | ⟨⟨h, f⟩, hm, rfl⟩
    · exact ⟨rfl, fun _ _ h => by cases h⟩
    · have hmk : (B.decoder r).marker root = some (h, f) := by
        simpa using hm
      obtain ⟨hh, hf⟩ := B.stamp r root hr hroot h f hmk
      exact ⟨hh, fun _ _ heq => by cases heq; exact hf⟩
  -- the finalized slot is at most the block's slot
  have hfin : B.finalizedSlot r root ≤ (B.decoder r).slot root := by
    let c := before ++ [root]
    have hpre : c <+: I.readChain r g v i := by rw [hread]; exact ⟨after, by simp [c]⟩
    have hca : ∀ b ∈ c, B.actualBlock r b := fun b hb => hact b (hpre.subset hb)
    have hcl : ∀ p ∈ c.zip c.tail, (B.decoder r).parent p.2 = p.1 :=
      fun p hp => hlinks p (zip_tail_of_prefix hpre p hp)
    have hhead : ∀ x ∈ c.head?, (B.decoder r).parent x = I.genesisRoot := by
      intro x hx
      apply head g v i hi hv x
      rw [hread]
      cases before <;> simpa [c] using hx
    have hcg : c.head?.map (B.decoder r).parent = some I.genesisRoot := by
      cases hc : c.head? with
      | none => simp [c] at hc
      | some x => simp [hhead x hc]
    obtain ⟨hfp, hfs⟩ := B.finalizedPrefixExact r root c hr hroot (by simp [c]) hca hcl hcg
    have hinc := slots_increase (B.decoder r) (B.actualBlock r)
      (fun b hb => B.parentSlot r b hr hb) c hca hcl
    have hle : ∀ x ∈ c, (B.decoder r).slot x ≤ (B.decoder r).slot root := by
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact (List.pairwise_append.mp hinc).2.2 x hx root (by simp) |>.le
      · rw [List.mem_singleton.mp hx]
    rw [hfs]
    cases hl : (B.finalizedPrefix r root).getLast? with
    | some y =>
      rw [List.getLastD_eq_getLast?, hl, Option.getD_some]
      exact hle y (hfp.subset (List.mem_of_getLast? hl))
    | none =>
      rw [List.getLastD_eq_getLast?, hl, Option.getD_none]
      obtain ⟨x, hx⟩ : ∃ x, c.head? = some x := by
        cases hc : c.head? with
        | none => simp [c] at hc
        | some x => exact ⟨x, rfl⟩
      have hxc := List.mem_of_mem_head? hx
      rw [← hhead x hx]
      exact (B.parentSlot r x hr (hca x hxc)).le.trans (hle x hxc)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [htime]
    change ((e.epoch * D.epochDuration : Nat) : Time) * (S.pt r).env.ΔAC ≤ _
    rw [hepoch.1]
    exact (clock root hroot).1
  · rw [htime]
    change _ < (((e.epoch + 1) * D.epochDuration : Nat) : Time) * (S.pt r).env.ΔAC
    rw [hepoch.1]
    exact (clock root hroot).2
  · rw [htime]
    exact now g v i hi hv root (by rw [hread]; simp)
  · cases e with
    | request x t => trivial
    | handoff h f =>
      have hh : h = (B.decoder r).epochOf ((B.decoder r).slot root) := hepoch.1
      rw [hepoch.2 h f rfl, hh]
      exact mono hfin
  · intro a ha
    have hp := B.epochsMonotone r g v i hr hi
    rw [hL] at hp
    exact (List.pairwise_append.mp hp).2.2 a ha e (by simp)

end Consensus.Valset
end
