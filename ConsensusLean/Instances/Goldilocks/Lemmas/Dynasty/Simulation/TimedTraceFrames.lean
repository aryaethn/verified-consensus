module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedTrace

public section

/-! # Frame transport on the flattened native dynasty history -/

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

/-- Acceptance cannot straddle an event boundary: its paired AC call is
the very next flattened cut, on the same node. -/
theorem nativeTrace_accept_next {y : Fin (Fintype.card V)} {k : Nat}
    {b : (goldilocksNode (S.params (pubOf E) hn)).Blk}
    (hc : (nativeTrace S epochOf rho hn).CallAt y k (.fg (.block b true))) :
    ∃ l, (nativeTrace S epochOf rho hn).CallAt y (k + 1) (.ac l) ∧ l.call = .block b := by
  obtain ⟨i, j, e, he, hg, hk, hnode⟩ := nativeTrace_origin S epochOf rho hn hc.2
  obtain ⟨fg, _, _, hnext⟩ := timedMicroState_accept_next S epochOf rho hn e.node i j _ b hg
  have ht := nativeTrace_at S epochOf rho hn he hnext
  let l : ACLabel (goldilocksNode (S.params (pubOf E) hn)) :=
    ⟨.block b, fg.toStore.toFrame,
      ((goldilocksNode (S.params (pubOf E) hn)).step (rho.ownKey e.node)
      (timedMicroState S epochOf rho hn e.node i j).ac fg.toStore.toFrame
      ((nativeTrace S epochOf rho hn).time k) (.block b)).2⟩
  refine ⟨l, ⟨?_, ?_⟩, rfl⟩
  · rw [hk, show nativeCutMap S epochOf rho hn i + j + 1 =
      nativeCutMap S epochOf rho hn i + (j + 1) by omega, ht.1]
    exact hnode.symm.trans hc.1
  · simpa only [l, Node.acCall, hk, Nat.add_assoc] using ht.2.2.2.2.1

/-- A nonaccepting flattened cut preserves every node's frame, not only
within a single engine event. -/
theorem nativeTrace_frame_succ {y : Fin (Fintype.card V)} {k : Nat}
    (ha : ∀ b, ¬ (nativeTrace S epochOf rho hn).CallAt y k (.fg (.block b true))) :
    ((nativeTrace S epochOf rho hn).state y (k + 1)).fg.toStore.toFrame =
      ((nativeTrace S epochOf rho hn).state y k).fg.toStore.toFrame := by
  classical
  rw [Trace.state]
  split
  · rename_i h
    obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp h.2
    obtain ⟨i, j, e, he, hg, hk, hnode⟩ := nativeTrace_origin S epochOf rho hn hc
    have ht := nativeTrace_at S epochOf rho hn he hg
    rw [hk, ht.2.2.2.2.2, ← h.1, hnode,
      nativeTrace_state_at S epochOf rho hn he (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hg).1)]
    exact timedMicroState_frame_eq S epochOf rho hn e.node i j _ c hg
      (fun b hb => ha b ⟨h.1, by rwa [hb] at hc⟩)
  · rfl

/-- An AC-free flattened interval has constant frame unless its last cut
is an acceptance awaiting the immediately following AC block call. -/
theorem nativeTrace_frame_flat (y : Fin (Fintype.card V)) (a b : Nat)
    (hab : a ≤ b)
    (hno : ∀ k, a ≤ k → k < b → ∀ l,
      ¬ (nativeTrace S epochOf rho hn).CallAt y k (.ac l)) :
    ((nativeTrace S epochOf rho hn).state y b).fg.toStore.toFrame =
        ((nativeTrace S epochOf rho hn).state y a).fg.toStore.toFrame ∨
    ∃ j block, b = j + 1 ∧ a ≤ j ∧
      (nativeTrace S epochOf rho hn).CallAt y j (.fg (.block block true)) ∧
      ((nativeTrace S epochOf rho hn).state y j).fg.toStore.toFrame =
        ((nativeTrace S epochOf rho hn).state y a).fg.toStore.toFrame := by
  induction b, hab using Nat.le_induction with
  | base => exact Or.inl rfl
  | succ b hab ih =>
    rcases ih (fun k hka hkb => hno k hka (by omega)) with he | hacc
    · by_cases ha : ∃ block, (nativeTrace S epochOf rho hn).CallAt y b (.fg (.block block true))
      · obtain ⟨block, hc⟩ := ha
        exact Or.inr ⟨b, block, rfl, hab, hc, he⟩
      · exact Or.inl ((nativeTrace_frame_succ S epochOf rho hn
          (fun block hc => ha ⟨block, hc⟩)).trans he)
    · obtain ⟨j, block, rfl, haj, hc, _⟩ := hacc
      obtain ⟨l, hl, _⟩ := nativeTrace_accept_next S epochOf rho hn hc
      exact (hno (j + 1) (by omega) (by omega) l hl).elim

/-- Every flattened AC block call retains its immediately preceding native
acceptance, including when earlier calls belong to other engine events. -/
theorem nativeTrace_block_prev {y : Fin (Fintype.card V)} {k : Nat}
    {l : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    {b : (goldilocksNode (S.params (pubOf E) hn)).Blk}
    (hc : (nativeTrace S epochOf rho hn).CallAt y k (.ac l)) (hb : l.call = .block b) :
    ∃ j, k = j + 1 ∧ (nativeTrace S epochOf rho hn).CallAt y j (.fg (.block b true)) := by
  obtain ⟨i, j, e, he, hg, hk, hnode⟩ := nativeTrace_origin S epochOf rho hn hc.2
  obtain ⟨a, rfl, ha⟩ := timedMicroState_block_prev S epochOf rho hn e.node i j _ l b hg hb
  have ht := nativeTrace_at S epochOf rho hn he ha
  exact ⟨nativeCutMap S epochOf rho hn i + a, by omega,
    ⟨ht.1.trans (hnode.symm.trans hc.1), ht.2.2.2.2.1⟩⟩

/-- The native frame step and slot bound survive flattening unchanged. -/
theorem nativeTrace_accept_frame_step {y : Fin (Fintype.card V)} {k : Nat}
    {b : (goldilocksNode (S.params (pubOf E) hn)).Blk}
    (hc : (nativeTrace S epochOf rho hn).CallAt y k (.fg (.block b true))) :
    FrameStep ((nativeTrace S epochOf rho hn).state y k).fg.toStore.toFrame b
        ((nativeTrace S epochOf rho hn).state y (k + 1)).fg.toStore.toFrame ∧
      b.slot ≤ (S.params (pubOf E) hn).toParams.slotOf ((nativeTrace S epochOf rho hn).time k) := by
  obtain ⟨i, j, e, he, hg, hk, hnode⟩ := nativeTrace_origin S epochOf rho hn hc.2
  have hj := (List.getElem?_eq_some_iff.mp hg).1
  have ht := nativeTrace_at S epochOf rho hn he hg
  have hs : (nativeTrace S epochOf rho hn).state y (k + 1) =
      timedMicroState S epochOf rho hn e.node i (j + 1) := by
    rw [Trace.state, ite_eq_left ⟨hc.1, by rw [hc.2]; simp⟩, hk, ht.2.2.2.2.2]
  rw [hs, ← hc.1, hnode, hk, nativeTrace_state_at S epochOf rho hn he hj.le]
  refine ⟨timedMicroState_accept_frame_step S epochOf rho hn e.node i j _ b hg, ?_⟩
  simpa only [hk] using
    (timedMicroState_accept_next S epochOf rho hn e.node i j _ b hg).choose_spec.2.1

/-- The frame part of `CallOK` across arbitrary engine-event boundaries.
The interval starts outside an acceptance/AC-block pair. -/
theorem nativeTrace_call_frame (y : Fin (Fintype.card V)) (a k : Nat)
    (l : ACLabel (goldilocksNode (S.params (pubOf E) hn)))
    (hc : (nativeTrace S epochOf rho hn).CallAt y k (.ac l)) (hak : a ≤ k)
    (hno : ∀ j, a ≤ j → j < k → ∀ l',
      ¬ (nativeTrace S epochOf rho hn).CallAt y j (.ac l'))
    (ha : ∀ j b, j + 1 = a →
      ¬ (nativeTrace S epochOf rho hn).CallAt y j (.fg (.block b true))) :
    match l.call with
    | .block b =>
        FrameStep ((nativeTrace S epochOf rho hn).state y a).fg.toStore.toFrame b l.frame ∧
        b.slot ≤ (S.params (pubOf E) hn).toParams.slotOf ((nativeTrace S epochOf rho hn).time k)
    | _ => l.frame = ((nativeTrace S epochOf rho hn).state y a).fg.toStore.toFrame := by
  obtain ⟨i, j, e, he, hg, hk, hnode⟩ := nativeTrace_origin S epochOf rho hn hc.2
  have hfr : l.frame = ((nativeTrace S epochOf rho hn).state y k).fg.toStore.toFrame := by
    rw [← hc.1, hnode, hk,
      nativeTrace_state_at S epochOf rho hn he (List.getElem?_eq_some_iff.mp hg).1.le]
    exact (timedMicroState_ac_law S epochOf rho hn e.node i j _ l hg).1
  have unique {j : Nat} {l' : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
      (h : (nativeTrace S epochOf rho hn).CallAt y j (.ac l')) (hj : j = k) : l' = l := by
    subst j
    cases Option.some.inj (h.2.symm.trans hc.2)
    rfl
  cases hl : l.call with
  | block b =>
    obtain ⟨z, hz, hacc⟩ := nativeTrace_block_prev S epochOf rho hn hc hl
    have haz : a ≤ z := by
      by_contra hn
      exact ha z b (by omega) hacc
    have hzfr : ((nativeTrace S epochOf rho hn).state y z).fg.toStore.toFrame =
        ((nativeTrace S epochOf rho hn).state y a).fg.toStore.toFrame := by
      rcases nativeTrace_frame_flat S epochOf rho hn y a z haz
          (fun q hq hqz => hno q hq (by omega)) with h | ⟨q, b', hq, _, hacc', _⟩
      · exact h
      · obtain ⟨l', hnxt, _⟩ := nativeTrace_accept_next S epochOf rho hn hacc'
        exact (hno (q + 1) (by omega) (by omega) l' hnxt).elim
    obtain ⟨hs, ht⟩ := nativeTrace_accept_frame_step S epochOf rho hn hacc
    have htime : (nativeTrace S epochOf rho hn).time z = (nativeTrace S epochOf rho hn).time k := by
      obtain ⟨ii, jj, ee, hee, hgg, hkk, _⟩ := nativeTrace_origin S epochOf rho hn hacc.2
      obtain ⟨fg, _, _, hnxt⟩ := timedMicroState_accept_next S epochOf rho hn ee.node ii jj _ b hgg
      have h := (nativeTrace_at S epochOf rho hn hee hnxt).2.1
      simpa only [hz, hkk, Nat.add_assoc] using h.symm
    exact ⟨hzfr ▸ hfr ▸ hz ▸ hs, htime ▸ ht⟩
  | _ =>
    rcases nativeTrace_frame_flat S epochOf rho hn y a k hak hno with h |
        ⟨j, b, hj, _, hacc, _⟩
    · exact hfr.trans h
    · obtain ⟨l', hnxt, hb⟩ := nativeTrace_accept_next S epochOf rho hn hacc
      have heq := unique hnxt hj.symm
      rw [heq, hl] at hb
      cases hb

/-- An AC call leaves the FG frame unchanged, so its label is the correct
left endpoint for the next call's frame contract. -/
theorem nativeTrace_frame_after_call {y : Fin (Fintype.card V)} {k : Nat}
    {l : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (hc : (nativeTrace S epochOf rho hn).CallAt y k (.ac l)) :
    ((nativeTrace S epochOf rho hn).state y (k + 1)).fg.toStore.toFrame = l.frame := by
  rw [nativeTrace_frame_succ S epochOf rho hn (fun b hb => by
    cases Option.some.inj (hc.2.symm.trans hb.2))]
  obtain ⟨i, j, e, he, hg, hk, hnode⟩ := nativeTrace_origin S epochOf rho hn hc.2
  rw [← hc.1, hnode, hk,
    nativeTrace_state_at S epochOf rho hn he (List.getElem?_eq_some_iff.mp hg).1.le]
  exact (timedMicroState_ac_law S epochOf rho hn e.node i j _ l hg).1.symm

/-- Successive AC observations obey the native frame transition even when
their cuts lie in different engine events. Payload and message validity are
separate inputs to the full `CallOK` contract. -/
theorem nativeTrace_frame_between (y : Fin (Fintype.card V)) (j k : Nat)
    (prev l : ACLabel (goldilocksNode (S.params (pubOf E) hn)))
    (hprev : (nativeTrace S epochOf rho hn).CallAt y j (.ac prev))
    (hc : (nativeTrace S epochOf rho hn).CallAt y k (.ac l)) (hjk : j < k)
    (hno : (nativeACTrace S epochOf rho hn).NoCallBetween y (j + 1) k) :
    match l.call with
    | .block b => FrameStep prev.frame b l.frame ∧
        b.slot ≤ (S.params (pubOf E) hn).toParams.slotOf ((nativeTrace S epochOf rho hn).time k)
    | _ => l.frame = prev.frame := by
  have h := nativeTrace_call_frame S epochOf rho hn y (j + 1) k l hc (by omega)
    (fun z hz hzk l' hl' => hno z hz hzk l'
      ((nativeACTrace_callAt S epochOf rho hn y z l').mpr hl'))
    (fun z b hz hb => by
      have hzz : z = j := by omega
      subst z
      cases Option.some.inj (hprev.2.symm.trans hb.2))
  rwa [nativeTrace_frame_after_call S epochOf rho hn hprev] at h

/-- The first AC observation starts from the actual native initial frame. -/
theorem nativeTrace_frame_first (y : Fin (Fintype.card V)) (k : Nat)
    (l : ACLabel (goldilocksNode (S.params (pubOf E) hn)))
    (hc : (nativeTrace S epochOf rho hn).CallAt y k (.ac l))
    (hno : (nativeACTrace S epochOf rho hn).NoCallBetween y 0 k) :
    match l.call with
    | .block b => FrameStep ((nativeTrace S epochOf rho hn).init y).fg.toStore.toFrame b l.frame ∧
        b.slot ≤ (S.params (pubOf E) hn).toParams.slotOf ((nativeTrace S epochOf rho hn).time k)
    | _ => l.frame = ((nativeTrace S epochOf rho hn).init y).fg.toStore.toFrame := by
  exact nativeTrace_call_frame S epochOf rho hn y 0 k l hc (Nat.zero_le _)
    (fun z hz hzk l' hl' => hno z hz hzk l'
      ((nativeACTrace_callAt S epochOf rho hn y z l').mpr hl'))
    (fun z b hz => by omega)

end Consensus.Goldilocks.Dynasty.Simulation

end
