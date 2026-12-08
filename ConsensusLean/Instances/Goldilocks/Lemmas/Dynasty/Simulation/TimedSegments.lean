module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedAdmissionTags

/-! Receipt segment starts and the accepted-block pair invariant on raw cuts. -/

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Goldilocks.AsChainShape

variable {sp : AC.ACParams}

/-- Admission starts a receipt group. The following AC block cut stays with
its successful FG admission; raw cut addresses are not changed. -/
def receiptStart (cs : List (Cut (goldilocksNode sp))) : Nat → Nat
  | 0 => 0
  | q + 1 => if ((cs[q + 1]?).bind admissionTag).isSome then q + 1
      else receiptStart cs q

theorem receiptStart_zero (cs : List (Cut (goldilocksNode sp))) :
    receiptStart cs 0 = 0 := by rfl

theorem receiptStart_succ (cs : List (Cut (goldilocksNode sp))) (q : Nat) :
    receiptStart cs (q + 1) =
      if ((cs[q + 1]?).bind admissionTag).isSome then q + 1 else receiptStart cs q := by
  rfl

theorem receiptStart_le (cs : List (Cut (goldilocksNode sp))) (q : Nat) :
    receiptStart cs q ≤ q := by
  induction q with
  | zero => rfl
  | succ q ih => rw [receiptStart_succ]; split <;> omega

theorem receiptStart_mono (cs : List (Cut (goldilocksNode sp))) :
    Monotone (receiptStart cs) := by
  apply monotone_nat_of_le_succ
  intro q
  rw [receiptStart_succ]
  split
  · exact (receiptStart_le cs q).trans (Nat.le_succ q)
  · exact le_rfl

theorem receiptStart_of_tag {cs : List (Cut (goldilocksNode sp))} {q : Nat}
    {c : Cut (goldilocksNode sp)} {tag : Goldilocks.Node.Event (goldilocksNode sp)}
    (hc : cs[q]? = some c) (ht : admissionTag c = some tag) :
    receiptStart cs q = q := by
  cases q with
  | zero => rfl
  | succ q => simp only [receiptStart_succ, hc, Option.bind_some, ht, Option.isSome_some,
      ite_true]

theorem receiptStart_between (cs : List (Cut (goldilocksNode sp))) {q r : Nat}
    (hlo : receiptStart cs q ≤ r) (hhi : r ≤ q) :
    receiptStart cs r = receiptStart cs q := by
  induction q generalizing r with
  | zero =>
    have hr : r = 0 := by omega
    subst r
    rfl
  | succ q ih =>
    by_cases hr : r = q + 1
    · subst r; rfl
    · have hlt : r ≤ q := by omega
      rw [receiptStart_succ] at hlo ⊢
      split at hlo
      · omega
      · rename_i htag
        rw [ite_eq_right htag]
        exact ih hlo hlt

/-- Receipt lists consist of tagged admissions, with only an accepted
block's matching AC call allowed between admission boundaries. -/
inductive ReceiptShape : List (Cut (goldilocksNode sp)) → Prop
  | nil : ReceiptShape []
  | tagged (c : Cut (goldilocksNode sp)) (cs)
      (tag : Goldilocks.Node.Event (goldilocksNode sp))
      (head : admissionTag c = some tag) (tail : ReceiptShape cs) :
      ReceiptShape (c :: cs)
  | accepted (B : (goldilocksNode sp).Blk) (l : ACLabel (goldilocksNode sp)) (cs)
      (call : l.call = .block B) (tail : ReceiptShape cs) :
      ReceiptShape (.fg (.block B true) :: .ac l :: cs)

theorem receiptShape_append {cs ds : List (Cut (goldilocksNode sp))}
    (hc : ReceiptShape cs) (hd : ReceiptShape ds) : ReceiptShape (cs ++ ds) := by
  induction hc with
  | nil => exact hd
  | tagged c cs tag ht _ ih => exact .tagged c _ tag ht ih
  | accepted B l cs hl _ ih => exact .accepted B l _ hl ih

theorem receiptShape_head {c : Cut (goldilocksNode sp)} {cs}
    (h : ReceiptShape (c :: cs)) : ∃ tag, admissionTag c = some tag := by
  cases h with
  | tagged c cs tag ht _ => exact ⟨tag, ht⟩
  | accepted B l cs hl _ => exact ⟨.block B, by rw [admissionTag_eq]⟩

theorem receiptShape_untagged {cs : List (Cut (goldilocksNode sp))}
    (h : ReceiptShape cs) {q : Nat} {c : Cut (goldilocksNode sp)}
    (hc : cs[q]? = some c) (ht : admissionTag c = none) :
    ∃ B l j, q = j + 1 ∧ c = .ac l ∧ l.call = .block B ∧
      cs[j]? = some (.fg (.block B true)) := by
  induction h generalizing q with
  | nil => simp at hc
  | tagged d ds tag hd _ ih =>
    cases q with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hc
      subst c
      rw [hd] at ht
      contradiction
    | succ q =>
      obtain ⟨B, l, j, hj, hl, hb, hp⟩ := ih hc
      exact ⟨B, l, j + 1, by omega, hl, hb, by simpa using hp⟩
  | accepted B l ds hb _ ih =>
    cases q with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hc
      subst c
      simp only [admissionTag_eq] at ht
      contradiction
    | succ q =>
      cases q with
      | zero =>
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.some.injEq] at hc
        exact ⟨B, l, 0, rfl, hc.symm, hb, rfl⟩
      | succ q =>
        obtain ⟨B', l', j, hj, hl, hb', hp⟩ := ih hc
        exact ⟨B', l', j + 2, by omega, hl, hb', by simpa using hp⟩

theorem receiptStart_of_untagged {cs : List (Cut (goldilocksNode sp))}
    (h : ReceiptShape cs) {q : Nat} {c : Cut (goldilocksNode sp)}
    (hc : cs[q]? = some c) (ht : admissionTag c = none) :
    receiptStart cs q + 1 = q := by
  obtain ⟨B, l, j, rfl, _, _, hj⟩ := receiptShape_untagged h hc ht
  have hs : receiptStart cs j = j :=
    receiptStart_of_tag hj (by rw [admissionTag_eq])
  simp only [receiptStart_succ, hc, Option.bind_some, ht, Option.isSome_none,
    Bool.false_eq_true, ite_false, hs]

/-- A receipt occupies its admission cut and at most one matching AC block cut. -/
theorem receiptStart_offset_le_one {cs : List (Cut (goldilocksNode sp))}
    (h : ReceiptShape cs) {q : Nat} (hq : q < cs.length) :
    q - receiptStart cs q ≤ 1 := by
  cases ht : admissionTag cs[q] with
  | none =>
    have hs := receiptStart_of_untagged h (List.getElem?_eq_getElem hq) ht
    omega
  | some tag =>
    rw [receiptStart_of_tag (List.getElem?_eq_getElem hq) ht]
    omega

/-- A following untagged cut is the matching AC block call, not another receipt. -/
def receiptLength (cs : List (Cut (goldilocksNode sp))) (a : Nat) : Nat :=
  if a + 1 < cs.length ∧ (cs[a + 1]?.bind admissionTag) = none then 2 else 1

theorem receiptLength_eq (cs : List (Cut (goldilocksNode sp))) (a : Nat) :
    receiptLength cs a =
      if a + 1 < cs.length ∧ (cs[a + 1]?.bind admissionTag) = none then 2 else 1 := by
  rfl

theorem receiptStart_eq_iff {cs : List (Cut (goldilocksNode sp))}
    (h : ReceiptShape cs) {a q : Nat} (ha : a < cs.length)
    (hstart : receiptStart cs a = a) (hq : q < cs.length) :
    receiptStart cs q = a ↔ a ≤ q ∧ q < a + receiptLength cs a := by
  have hle := receiptStart_le cs q
  have hoff := receiptStart_offset_le_one h hq
  rw [receiptLength_eq]
  split
  · rename_i hnext
    have hn : receiptStart cs (a + 1) = a := by
      rw [receiptStart_succ, hnext.2]
      simp only [Option.isSome_none, Bool.false_eq_true, ite_false, hstart]
    constructor
    · intro he
      omega
    · rintro ⟨hlo, hhi⟩
      rcases (show q = a ∨ q = a + 1 by omega) with rfl | rfl
      · exact hstart
      · exact hn
  · rename_i hnext
    constructor
    · intro he
      have hqa : q = a := by
        by_contra hne
        have hq' : q = a + 1 := by omega
        subst q
        apply hnext
        refine ⟨hq, ?_⟩
        cases ht : cs[a + 1]?.bind admissionTag with
        | none => rfl
        | some tag =>
          have hs : receiptStart cs (a + 1) = a + 1 := by
            simp only [receiptStart_succ, ht, Option.isSome_some, ite_true]
          omega
      omega
    · rintro ⟨hlo, hhi⟩
      have hqa : q = a := by omega
      simpa only [hqa] using hstart

theorem receiptLength_pos (cs : List (Cut (goldilocksNode sp))) (a : Nat) :
    0 < receiptLength cs a := by
  rw [receiptLength_eq]
  split <;> omega

theorem receiptLength_bound {cs : List (Cut (goldilocksNode sp))} {a : Nat}
    (ha : a < cs.length) : a + receiptLength cs a ≤ cs.length := by
  rw [receiptLength_eq]
  split <;> omega

theorem receiptStart_idem (cs : List (Cut (goldilocksNode sp))) (q : Nat) :
    receiptStart cs (receiptStart cs q) = receiptStart cs q :=
  receiptStart_between cs le_rfl (receiptStart_le cs q)

theorem receiptStart_tagged {cs : List (Cut (goldilocksNode sp))}
    (h : ReceiptShape cs) {a : Nat} (ha : a < cs.length)
    (hs : receiptStart cs a = a) : ∃ c tag, cs[a]? = some c ∧ admissionTag c = some tag := by
  cases ht : admissionTag cs[a] with
  | some tag => exact ⟨_, tag, List.getElem?_eq_getElem ha, ht⟩
  | none =>
    have hp := receiptStart_of_untagged h (List.getElem?_eq_getElem ha) ht
    omega

theorem receiptLength_accept_next {cs : List (Cut (goldilocksNode sp))}
    (hnext : ∀ k B, cs[k]? = some (.fg (.block B true)) →
      ∃ l : ACLabel (goldilocksNode sp), cs[k + 1]? = some (.ac l) ∧ l.call = .block B)
    {a k : Nat} {B : (goldilocksNode sp).Blk}
    (hc : ((cs.drop a).take (receiptLength cs a))[k]? = some (.fg (.block B true))) :
    ∃ l : ACLabel (goldilocksNode sp),
      ((cs.drop a).take (receiptLength cs a))[k + 1]? = some (.ac l) ∧ l.call = .block B := by
  have hk := (List.getElem?_eq_some_iff.mp hc).1
  have hkl : k < receiptLength cs a := lt_of_lt_of_le hk (List.length_take_le _ _)
  rw [List.getElem?_take_of_lt hkl, List.getElem?_drop] at hc
  have hk0 : k = 0 := by
    rw [receiptLength_eq] at hkl
    split at hkl
    · rename_i htwo
      have hkn : k = 0 ∨ k = 1 := by omega
      rcases hkn with hzero | rfl
      · exact hzero
      · rw [hc, Option.bind_some, admissionTag_eq] at htwo
        cases htwo.2
    · omega
  subst k
  simp only [Nat.add_zero] at hc
  obtain ⟨l, hl, hb⟩ := hnext a B hc
  have htag : admissionTag (.ac l) = none := by simp only [admissionTag_eq, hb]
  have hlen : receiptLength cs a = 2 := by
    rw [receiptLength_eq, ite_eq_left]
    exact ⟨(List.getElem?_eq_some_iff.mp hl).1, by rw [hl, Option.bind_some, htag]⟩
  refine ⟨l, ?_, hb⟩
  rw [hlen, List.getElem?_take_of_lt (by decide : 0 + 1 < 2), List.getElem?_drop]
  exact hl

theorem receiptLength_block_prev {cs : List (Cut (goldilocksNode sp))}
    (hprev : ∀ k (l : ACLabel (goldilocksNode sp)) B,
      cs[k]? = some (.ac l) → l.call = .block B →
        ∃ j, k = j + 1 ∧ cs[j]? = some (.fg (.block B true)))
    {a k : Nat} {l : ACLabel (goldilocksNode sp)} {B : (goldilocksNode sp).Blk}
    (ha : receiptStart cs a = a)
    (hc : ((cs.drop a).take (receiptLength cs a))[k]? = some (.ac l))
    (hb : l.call = .block B) :
    ∃ j, k = j + 1 ∧
      ((cs.drop a).take (receiptLength cs a))[j]? = some (.fg (.block B true)) := by
  have hk := (List.getElem?_eq_some_iff.mp hc).1
  have hkl : k < receiptLength cs a := lt_of_lt_of_le hk (List.length_take_le _ _)
  rw [List.getElem?_take_of_lt hkl, List.getElem?_drop] at hc
  have hk0 : k ≠ 0 := by
    intro hz
    subst k
    simp only [Nat.add_zero] at hc
    obtain ⟨j, rfl, _⟩ := hprev a l B hc hb
    have ht : admissionTag (.ac l) = none := by simp only [admissionTag_eq, hb]
    simp only [receiptStart_succ, hc, Option.bind_some, ht, Option.isSome_none,
      Bool.false_eq_true, ite_false] at ha
    have := receiptStart_le cs j
    omega
  have hk1 : k = 1 := by
    rw [receiptLength_eq] at hkl
    split at hkl <;> omega
  subst k
  obtain ⟨j, hj, hjc⟩ := hprev (a + 1) l B hc hb
  have hja : j = a := by omega
  subst j
  refine ⟨0, rfl, ?_⟩
  rw [List.getElem?_take_of_lt (by omega : 0 < receiptLength cs a),
    List.getElem?_drop, Nat.add_zero]
  exact hjc

/-- Positive receipt position witnesses the AC call paired with an accepted FG block. -/
theorem receiptStart_pos_source {cs : List (Cut (goldilocksNode sp))}
    (h : ReceiptShape cs) {q : Nat} {c : Cut (goldilocksNode sp)}
    (hc : cs[q]? = some c) (hp : 0 < q - receiptStart cs q) :
    ∃ B l, c = .ac l ∧ l.call = .block B ∧
      cs[receiptStart cs q]? = some (.fg (.block B true)) := by
  have ht : admissionTag c = none := by
    cases ht : admissionTag c with
    | none => rfl
    | some tag =>
      have hs := receiptStart_of_tag hc ht
      omega
  obtain ⟨B, l, j, hj, hl, hb, hs⟩ := receiptShape_untagged h hc ht
  have hstart := receiptStart_of_untagged h hc ht
  exact ⟨B, l, hl, hb, by simpa only [show receiptStart cs q = j by omega] using hs⟩

open Shape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

/-- Public clocks and restarts stay whole; deliveries and private clocks split at admissions. -/
noncomputable def nativeSegmentStart (i q : Nat) : Nat := by
  classical
  exact match rho.events[i]? with
  | none => 0
  | some e =>
    let cs := (timedCutsAt S epochOf rho hn e.node i).map Prod.snd
    match e with
    | .deliver _ _ _ => receiptStart cs q
    | .tick _ t => if (S.params (pubOf E) hn).toParams.IsPublic t then 0
        else receiptStart cs q
    | .restart _ _ => 0

open Classical in
theorem nativeSegmentStart_eq (i q : Nat) : nativeSegmentStart S epochOf rho hn i q =
    match rho.events[i]? with
    | none => 0
    | some e =>
      let cs := (timedCutsAt S epochOf rho hn e.node i).map Prod.snd
      match e with
      | .deliver _ _ _ => receiptStart cs q
      | .tick _ t => if (S.params (pubOf E) hn).toParams.IsPublic t then 0
          else receiptStart cs q
      | .restart _ _ => 0 := by rfl

theorem nativeSegmentStart_le (i q : Nat) : nativeSegmentStart S epochOf rho hn i q ≤ q := by
  classical
  unfold nativeSegmentStart
  split
  · omega
  · dsimp only
    split
    · exact receiptStart_le _ _
    · split
      · omega
      · exact receiptStart_le _ _
    · omega

theorem nativeSegmentStart_idem (i q : Nat) :
    nativeSegmentStart S epochOf rho hn i (nativeSegmentStart S epochOf rho hn i q) =
      nativeSegmentStart S epochOf rho hn i q := by
  classical
  cases he : rho.events[i]? with
  | none => simp only [nativeSegmentStart, he]
  | some e =>
    cases e with
    | deliver v o t => simp only [nativeSegmentStart, he, receiptStart_idem]
    | restart v t => simp only [nativeSegmentStart, he]
    | tick v t =>
      by_cases hp : (S.params (pubOf E) hn).toParams.IsPublic t <;>
        simp only [nativeSegmentStart, he, hp, ite_true, ite_false, receiptStart_idem]

/-- Length of the group starting at raw offset `a` in engine event `i`. -/
noncomputable def nativeSegmentLength (i a : Nat) : Nat := by
  classical
  exact match rho.events[i]? with
  | none => 0
  | some e =>
    let cs := (timedCutsAt S epochOf rho hn e.node i).map Prod.snd
    match e with
    | .deliver _ _ _ => receiptLength cs a
    | .tick _ t => if (S.params (pubOf E) hn).toParams.IsPublic t then cs.length
        else receiptLength cs a
    | .restart _ _ => cs.length

open Classical in
theorem nativeSegmentLength_eq (i a : Nat) : nativeSegmentLength S epochOf rho hn i a =
    match rho.events[i]? with
    | none => 0
    | some e =>
      let cs := (timedCutsAt S epochOf rho hn e.node i).map Prod.snd
      match e with
      | .deliver _ _ _ => receiptLength cs a
      | .tick _ t => if (S.params (pubOf E) hn).toParams.IsPublic t then cs.length
          else receiptLength cs a
      | .restart _ _ => cs.length := by rfl

theorem nativeSegmentStart_zero (i : Nat) : nativeSegmentStart S epochOf rho hn i 0 = 0 := by
  classical
  unfold nativeSegmentStart
  split
  · rfl
  · dsimp only
    split
    · exact receiptStart_zero _
    · split
      · rfl
      · exact receiptStart_zero _
    · rfl

noncomputable def nativeSegmentLabels (i a : Nat) :
    List (Cut (goldilocksNode (S.params (pubOf E) hn))) :=
  match rho.events[i]? with
  | none => []
  | some e => ((timedCutsAt S epochOf rho hn e.node i).map Prod.snd).drop a
      |>.take (nativeSegmentLength S epochOf rho hn i a)

theorem nativeSegmentLabels_eq (i a : Nat) : nativeSegmentLabels S epochOf rho hn i a =
    match rho.events[i]? with
    | none => []
    | some e => ((timedCutsAt S epochOf rho hn e.node i).map Prod.snd).drop a
        |>.take (nativeSegmentLength S epochOf rho hn i a) := by rfl

end Consensus.Goldilocks.Dynasty.Simulation
end
