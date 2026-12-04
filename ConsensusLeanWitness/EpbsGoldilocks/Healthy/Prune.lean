module
public import ConsensusLeanWitness.EpbsGoldilocks.Healthy.Machine

@[expose] public section

/-! # Healthy kit: the pruned process fold

`process` folds over every part of an object, and an honest object carries every signed object
its sender has seen, so the part list grows exponentially along a run. When the seen list is
closed under carried objects (`Closed`) and the state is stable under the release step, a part
that is already seen changes nothing but the release-check log, and so does every part of it.
`pf` walks the carried tree and skips seen subtrees; `pf_eq` proves it equal to the fold, with
the release checks of a skipped subtree kept as `repChecks`
(copies of the stable state's checks). -/

namespace Consensus.EpbsGoldilocks.Healthy

open Goldilocks Model

abbrev RC := List (Family.ReleaseCheck N)

/-- The seen list is closed under carried objects. -/
def Closed (S : Sym) : Prop := ∀ x ∈ S.seen, ∀ y ∈ x.carried, y ∈ S.seen

/-- Every object of a list is seen. -/
def AllSeen (S : Sym) (l : List Obj) : Prop := ∀ y ∈ l, y ∈ S.seen

noncomputable instance (S : Sym) (l : List Obj) : Decidable (AllSeen S l) := by
  unfold AllSeen; infer_instance

/-- The release step does nothing. -/
def Stable (S : Sym) : Prop := releaseChosen S = none

noncomputable instance (S : Sym) : Decidable (Stable S) := by unfold Stable; infer_instance

theorem repChecks_succ (k : Nat) (l : RC) : repChecks (k + 1) l = l ++ repChecks k l := by
  simp [repChecks, List.replicate_succ]

theorem repChecks_comm (k : Nat) (l : RC) : repChecks k l ++ l = l ++ repChecks k l := by
  induction k with
  | zero => simp [repChecks]
  | succ k ih => rw [repChecks_succ, List.append_assoc, ih]

mutual
theorem closed_parts {S : Sym} (hc : Closed S) :
    ∀ x : Obj, x ∈ S.seen → ∀ y ∈ x.parts, y ∈ S.seen
  | .mk a m cs, hx, y, hy => by
    change y ∈ Obj.mk a m cs :: Obj.parts.partsList cs at hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact hx
    · exact closed_partsList hc cs (fun c hc' => hc _ hx c hc') y hy

theorem closed_partsList {S : Sym} (hc : Closed S) :
    ∀ cs : List Obj, (∀ c ∈ cs, c ∈ S.seen) → ∀ y ∈ Obj.parts.partsList cs, y ∈ S.seen
  | [], _, y, hy => absurd hy List.not_mem_nil
  | c :: cs, h, y, hy => by
    change y ∈ c.parts ++ Obj.parts.partsList cs at hy
    rcases List.mem_append.1 hy with hy | hy
    · exact closed_parts hc c (h c List.mem_cons_self) y hy
    · exact closed_partsList hc cs (fun c' h' => h c' (List.mem_cons_of_mem _ h')) y hy
end

/-! ## One step -/

theorem ingestN_seen {S : Sym} {o : Obj} (h : o ∈ S.seen) : ingestN S o = S := by
  unfold ingestN
  by_cases hw : fwdB o.msg = true
  · exact ite_eq_left hw
  · rw [ite_eq_right hw]; exact ite_eq_left h

theorem ingestN_fwd {S : Sym} {o : Obj} (h : fwdB o.msg = true) : ingestN S o = S := by
  unfold ingestN; exact ite_eq_left h

theorem releaseS_seen (S : Sym) : (releaseS S).seen = S.seen := by
  unfold releaseS; split <;> rfl

theorem Stable.releaseS {S : Sym} (h : Stable S) : releaseS S = S := releaseS_none h

theorem ingestN_seen_mono (S : Sym) (o : Obj) : ∀ x ∈ S.seen, x ∈ (ingestN S o).seen := by
  intro x hx
  unfold ingestN
  split
  · exact hx
  split
  · exact hx
  split
  · exact hx
  split
  · split
    · exact List.mem_cons_of_mem _ hx
    · exact List.mem_cons_of_mem _ hx
  · split
    · exact List.mem_cons_of_mem _ hx
    · exact List.mem_cons_of_mem _ hx
  · exact List.mem_cons_of_mem _ hx
  · split
    · split
      · split
        · exact List.mem_cons_of_mem _ hx
        · exact hx
      · exact hx
    · exact hx

theorem ingestN_seen_new {S : Sym} {o : Obj} (hw : fwdB o.msg = false) (hn : o ∉ S.seen)
    (hi : IngestOk S o) : (ingestN S o).seen = o :: S.seen := by
  have hfu : ¬ futC S o := by
    rcases hi with h | h | ⟨h, -⟩
    · rw [hw] at h; cases h
    · exact absurd h hn
    · exact h
  unfold ingestN
  rw [ite_eq_right (by rw [hw]; exact Bool.false_ne_true), ite_eq_right hn, ite_eq_right hfu]
  split
  · split <;> rfl
  · split <;> rfl
  · rfl
  · rename_i i hm
    have hok : ItemOk S o := by
      rcases hi with h | h | ⟨-, h | h⟩
      · rw [hw] at h; cases h
      · exact absurd h hn
      · rw [hm] at h; cases h
      · exact h
    unfold ItemOk at hok
    rw [hm] at hok
    split
    · rename_i k s ha
      rw [ha] at hok
      dsimp only at hok
      split
      · rename_i σ hσ
        rw [hσ] at hok
        rw [ite_eq_left hok]
        rfl
      · rename_i hσ; rw [hσ] at hok; exact hok.elim
    · rename_i ha
      split at hok
      · exfalso; apply ha <;> assumption
      · exact hok.elim

theorem ingestN_seen_sub (S : Sym) (o : Obj) : ∀ x ∈ (ingestN S o).seen, x = o ∨ x ∈ S.seen := by
  intro x hx
  unfold ingestN at hx
  split at hx
  · exact Or.inr hx
  split at hx
  · exact Or.inr hx
  split at hx
  · exact Or.inr hx
  split at hx
  · split at hx <;> exact List.mem_cons.1 hx
  · split at hx <;> exact List.mem_cons.1 hx
  · exact List.mem_cons.1 hx
  · split at hx
    · split at hx
      · split at hx
        · exact List.mem_cons.1 hx
        · exact Or.inr hx
      · exact Or.inr hx
    · exact Or.inr hx

theorem closed_of_seen {S T : Sym} (h : T.seen = S.seen) (hc : Closed S) : Closed T := by
  unfold Closed; rw [h]; exact hc

theorem closed_ingest {S : Sym} {o : Obj} (hc : Closed S) (hi : IngestOk S o)
    (hcar : ∀ y ∈ o.carried, y ∈ S.seen) : Closed (ingestN S o) := by
  cases hw : fwdB o.msg
  swap
  · rw [ingestN_fwd hw]; exact hc
  by_cases hs : o ∈ S.seen
  · rw [ingestN_seen hs]; exact hc
  · intro x hx y hy
    rw [ingestN_seen_new hw hs hi] at hx ⊢
    rcases List.mem_cons.1 hx with rfl | hx
    · exact List.mem_cons_of_mem _ (hcar y hy)
    · exact List.mem_cons_of_mem _ (hc x hx y hy)

theorem recordOwnN_seen (S : Sym) (o : Obj) :
    (recordOwnN S o).1.seen = (ingestN (noteProposalsS S [o]) o).seen := by
  unfold recordOwnN
  dsimp only
  split
  · split
    · exact releaseS_seen _
    · exact releaseS_seen _
  · exact releaseS_seen _

theorem closed_recordOwn {S : Sym} {o : Obj} (hc : Closed S)
    (hi : IngestOk (noteProposalsS S [o]) o)
    (hcar : ∀ y ∈ o.carried, y ∈ S.seen) : Closed (recordOwnN S o).1 :=
  closed_of_seen (recordOwnN_seen S o) (closed_ingest hc hi hcar)

/-! ## Folds -/

/-- The state part of `foldN`. -/
noncomputable def foldS (S : Sym) (xs : List Obj) : Sym :=
  xs.foldl (fun S x => releaseS (ingestN S x)) S

theorem foldN_fst (xs : List Obj) : ∀ (S : Sym) (rc : RC), (foldN (S, rc) xs).1 = foldS S xs := by
  induction xs with
  | nil => intro S rc; rfl
  | cons x xs ih => intro S rc; exact ih _ _

theorem foldN_append (p : Sym × RC) (xs ys : List Obj) :
    foldN p (xs ++ ys) = foldN (foldN p xs) ys := List.foldl_append ..

theorem foldOk_append : ∀ (xs ys : List Obj) (S : Sym),
    FoldOk S (xs ++ ys) ↔ FoldOk S xs ∧ FoldOk (foldS S xs) ys
  | [], ys, S => by simp [FoldOk, foldS]
  | x :: xs, ys, S => by
    simp only [List.cons_append, FoldOk]
    rw [foldOk_append xs ys, and_assoc]
    rfl

/-- A fold over seen parts from a stable state. -/
theorem foldN_seen {S : Sym} (hs : Stable S) : ∀ (xs : List Obj) (rc : RC),
    (∀ x ∈ xs, x ∈ S.seen) →
      foldN (S, rc) xs = (S, repChecks xs.length (releaseChecksS S) ++ rc) ∧ FoldOk S xs
  | [], rc, _ => ⟨by simp [foldN, repChecks], trivial⟩
  | x :: xs, rc, h => by
    have hx := h x List.mem_cons_self
    have e : (releaseS (ingestN S x), releaseChecksS (ingestN S x) ++ rc) =
        (S, releaseChecksS S ++ rc) := by rw [ingestN_seen hx, hs.releaseS]
    obtain ⟨h1, h2⟩ := foldN_seen hs xs (releaseChecksS S ++ rc)
      (fun y hy => h y (List.mem_cons_of_mem _ hy))
    refine ⟨?_, Or.inr (Or.inl hx), ?_⟩
    · change foldN (releaseS (ingestN S x), releaseChecksS (ingestN S x) ++ rc) xs = _
      rw [e, h1, List.length_cons, repChecks_succ, ← List.append_assoc, repChecks_comm,
        List.append_assoc]
    · rw [ingestN_seen hx, hs.releaseS]; exact h2

/-! ## The pruned fold -/

mutual
/-- The process fold over the parts of an object, skipping seen subtrees. -/
noncomputable def pf (p : Sym × RC) : Obj → Sym × RC
  | .mk a m cs =>
    if Obj.mk a m cs ∈ p.1.seen then
      (p.1, repChecks (cntPart (Obj.mk a m cs)) (releaseChecksS p.1) ++ p.2)
    else
      let q := pfL p cs
      (releaseS (ingestN q.1 (.mk a m cs)), releaseChecksS (ingestN q.1 (.mk a m cs)) ++ q.2)

/-- `pf` over a carried list, last first. -/
noncomputable def pfL (p : Sym × RC) : List Obj → Sym × RC
  | [] => p
  | c :: cs => pf (pfL p cs) c
end

mutual
/-- The checks `pf` needs: every visited new part is ingested, and the state stays stable. -/
def PfOk (p : Sym × RC) : Obj → Prop
  | .mk a m cs => Obj.mk a m cs ∈ p.1.seen ∨
      (PfLOk p cs ∧ IngestOk (pfL p cs).1 (.mk a m cs) ∧
        Stable (releaseS (ingestN (pfL p cs).1 (.mk a m cs))) ∧
        (fwdB m = false → ∀ c ∈ cs, fwdB c.msg = false))

def PfLOk (p : Sym × RC) : List Obj → Prop
  | [] => True
  | c :: cs => PfLOk p cs ∧ PfOk (pfL p cs) c
end

mutual
noncomputable def decPfOk (p : Sym × RC) : (o : Obj) → Decidable (PfOk p o)
  | .mk a m cs => by
    unfold PfOk
    haveI := decPfLOk p cs
    infer_instance

noncomputable def decPfLOk (p : Sym × RC) : (cs : List Obj) → Decidable (PfLOk p cs)
  | [] => isTrue trivial
  | c :: cs => by
    unfold PfLOk
    haveI := decPfLOk p cs
    haveI := decPfOk (pfL p cs) c
    infer_instance
end

noncomputable instance (p : Sym × RC) (o : Obj) : Decidable (PfOk p o) := decPfOk p o

/-- What a pruned fold keeps. -/
structure Inv (S : Sym) : Prop where
  ok : S.Ok
  closed : Closed S
  stable : Stable S

mutual
theorem pf_eq (p : Sym × RC) (hp : Inv p.1) : ∀ o : Obj, PfOk p o →
    foldN p o.parts.reverse = pf p o ∧ FoldOk p.1 o.parts.reverse ∧ Inv (pf p o).1 ∧
      (fwdB o.msg = false → o ∈ (pf p o).1.seen) ∧ ∀ x ∈ p.1.seen, x ∈ (pf p o).1.seen
  | .mk a m cs, h => by
    by_cases hs : Obj.mk a m cs ∈ p.1.seen
    · have hall := closed_parts hp.closed _ hs
      obtain ⟨h1, h2⟩ := foldN_seen hp.stable (Obj.mk a m cs).parts.reverse p.2
        (fun x hx => hall x (List.mem_reverse.1 hx))
      unfold pf
      rw [ite_eq_left hs]
      refine ⟨?_, h2, hp, fun _ => hs, fun x hx => hx⟩
      rw [List.length_reverse, ← cntPart_eq] at h1; exact h1
    · unfold PfOk at h
      obtain ⟨hl, hi, hst, hcw⟩ := h.resolve_left hs
      obtain ⟨l1, l2, l3, l4, l5⟩ := pfL_eq p hp cs hl
      have e : (Obj.mk a m cs).parts.reverse =
          (Obj.parts.partsList cs).reverse ++ [Obj.mk a m cs] :=
        by change (Obj.mk a m cs :: Obj.parts.partsList cs).reverse = _; rw [List.reverse_cons]
      have hT : (releaseS (ingestN (pfL p cs).1 (.mk a m cs))).seen =
          (ingestN (pfL p cs).1 (.mk a m cs)).seen := releaseS_seen _
      have hseen : ∀ x, x ∈ (ingestN (pfL p cs).1 (.mk a m cs)).seen ↔
          (fwdB m = false ∧ x = Obj.mk a m cs) ∨ x ∈ (pfL p cs).1.seen := by
        intro x
        cases hw : fwdB m
        · by_cases hq : Obj.mk a m cs ∈ (pfL p cs).1.seen
          · rw [ingestN_seen hq]
            exact ⟨Or.inr, fun h => h.elim (fun h => h.2 ▸ hq) id⟩
          · rw [ingestN_seen_new (o := Obj.mk a m cs) hw hq hi, List.mem_cons]
            simp
        · rw [ingestN_fwd (o := Obj.mk a m cs) hw]
          simp
      unfold pf
      rw [ite_eq_right hs]
      dsimp only
      refine ⟨?_, ?_, ⟨(l3.ok.ingestN _).release, ?_, hst⟩, ?_, ?_⟩
      · rw [e, foldN_append, l1]; rfl
      · rw [e, foldOk_append, ← foldN_fst _ _ p.2]
        refine ⟨l2, ?_⟩
        rw [show (foldN (p.1, p.2) (Obj.parts.partsList cs).reverse) = pfL p cs from l1]
        exact ⟨hi, trivial⟩
      · intro x hx y hy
        rw [hT, hseen] at hx ⊢
        rcases hx with ⟨hw, rfl⟩ | hx
        · exact Or.inr (l4 y hy (hcw hw y hy))
        · exact Or.inr (l3.closed x hx y hy)
      · intro hw; rw [hT, hseen]; exact Or.inl ⟨hw, rfl⟩
      · intro x hx; rw [hT, hseen]; exact Or.inr (l5 x hx)

theorem pfL_eq (p : Sym × RC) (hp : Inv p.1) : ∀ cs : List Obj, PfLOk p cs →
    foldN p (Obj.parts.partsList cs).reverse = pfL p cs ∧
      FoldOk p.1 (Obj.parts.partsList cs).reverse ∧ Inv (pfL p cs).1 ∧
      (∀ c ∈ cs, fwdB c.msg = false → c ∈ (pfL p cs).1.seen) ∧
      ∀ x ∈ p.1.seen, x ∈ (pfL p cs).1.seen
  | [], _ => ⟨rfl, trivial, hp, fun _ h => absurd h List.not_mem_nil, fun _ h => h⟩
  | c :: cs, h => by
    obtain ⟨hl, hc⟩ := h
    obtain ⟨l1, l2, l3, l4, l5⟩ := pfL_eq p hp cs hl
    obtain ⟨c1, c2, c3, c4, c5⟩ := pf_eq (pfL p cs) l3 c hc
    have e : (Obj.parts.partsList (c :: cs)).reverse =
        (Obj.parts.partsList cs).reverse ++ c.parts.reverse := by
      change (c.parts ++ Obj.parts.partsList cs).reverse = _
      rw [List.reverse_append]
    refine ⟨?_, ?_, c3, ?_, fun x hx => c5 x (l5 x hx)⟩
    · rw [e, foldN_append, l1, c1]; rfl
    · rw [e, foldOk_append, ← foldN_fst _ _ p.2]
      refine ⟨l2, ?_⟩
      rw [show (foldN (p.1, p.2) (Obj.parts.partsList cs).reverse) = pfL p cs from l1]
      exact c2
    · intro x hx hw
      rcases List.mem_cons.1 hx with rfl | hx
      · exact c4 hw
      · exact c5 x (l4 x hx hw)
end

mutual
theorem pf_seen (p : Sym × RC) : ∀ o : Obj, ∀ x ∈ (pf p o).1.seen, x ∈ p.1.seen ∨ x ∈ o.parts
  | .mk a m cs, x, hx => by
    unfold pf at hx
    split at hx
    · exact Or.inl hx
    · dsimp only at hx
      rw [releaseS_seen] at hx
      rcases ingestN_seen_sub _ _ x hx with rfl | hx
      · exact Or.inr List.mem_cons_self
      · rcases pfL_seen p cs x hx with h | h
        · exact Or.inl h
        · exact Or.inr (List.mem_cons_of_mem _ h)

theorem pfL_seen (p : Sym × RC) :
    ∀ cs : List Obj, ∀ x ∈ (pfL p cs).1.seen, x ∈ p.1.seen ∨ x ∈ Obj.parts.partsList cs
  | [], x, hx => Or.inl hx
  | c :: cs, x, hx => by
    change x ∈ (pf (pfL p cs) c).1.seen at hx
    rcases pf_seen (pfL p cs) c x hx with h | h
    · rcases pfL_seen p cs x h with h | h
      · exact Or.inl h
      · exact Or.inr (List.mem_append_right _ h)
    · exact Or.inr (List.mem_append_left _ h)
end

end Consensus.EpbsGoldilocks.Healthy

end
