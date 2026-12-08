module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedTrace
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedReceiptShape
public import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Handlers

public section

/-! # Whole native event groups

Native engine-event identifiers cover exactly their consecutive micro-cuts.
The grouping transport is independent of the chosen canonical receipt tag.
-/

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

theorem nativeTrace_event_origin {k i a : Nat} (hi : i < rho.events.length)
    (he : (nativeTrace S epochOf rho hn).event k = Nat.pair i a) :
    ∃ j e, rho.events[i]? = some e ∧
      j < (timedCutsAt S epochOf rho hn e.node i).length ∧
      k = nativeCutMap S epochOf rho hn i + j ∧ nativeSegmentStart S epochOf rho hn i j = a := by
  rw [nativeTrace_event_eq] at he
  cases ha : (nativeAddresses S epochOf rho hn rho.events.length)[k]? with
  | none =>
    simp only [ha, Option.map_none, Option.getD_none, Nat.pair_eq_pair] at he
    omega
  | some addr =>
    rcases addr with ⟨q, j⟩
    simp only [ha, Option.map_some, Option.getD_some] at he
    obtain ⟨rfl, hs⟩ := Nat.pair_eq_pair.mp he
    obtain ⟨e, he, _, hk, hj⟩ := nativeAddress_origin S epochOf rho hn ha
    exact ⟨j, e, he, hj, hk, hs⟩

theorem nativeTrace_groupAt
    (hv : rho.ExecutionValid)
    (tr : RunTrace (goldilocksNode (S.params (pubOf E) hn)))
    (hnodes : ∀ k, tr.node k = (nativeTrace S epochOf rho hn).node k)
    (htimes : ∀ k, tr.time k = (nativeTrace S epochOf rho hn).time k)
    (hevents : ∀ k, tr.event k = (nativeTrace S epochOf rho hn).event k)
    (hpos : ∀ k, tr.pos k = (nativeTrace S epochOf rho hn).pos k)
    (hlabels : ∀ k, tr.label k = (nativeTrace S epochOf rho hn).label k)
    (labels : RunTrace.EventLabels (goldilocksNode (S.params (pubOf E) hn)))
    {i a : Nat}
        {e : Model.Event V
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object}
    (he : rho.events[i]? = some e)
    (ha : a < (timedCutsAt S epochOf rho hn e.node i).length)
    (hstart : nativeSegmentStart S epochOf rho hn i a = a)
    (tag : Goldilocks.Node.Event (goldilocksNode (S.params (pubOf E) hn)))
    (hl : labels (rho.ownKey e.node) (nativeCutMap S epochOf rho hn i + a) e.time tag =
      nativeSegmentLabels S epochOf rho hn i a) :
    tr.GroupAtWith labels (rho.ownKey e.node) (nativeCutMap S epochOf rho hn i + a) e.time tag := by
  have hlen := nativeSegmentLength_bound S epochOf rho hn he ha hstart
  have hlabelsLen := nativeSegmentLabels_length S epochOf rho hn he ha hstart
  have hg0 := List.getElem?_eq_getElem ha
  have ht0 := nativeTrace_at S epochOf rho hn he hg0
  have hid : tr.event (nativeCutMap S epochOf rho hn i + a) = Nat.pair i a := by
    rw [hevents, ht0.2.2.1, hstart]
  change _ ≠ [] ∧ _
  rw [hl]
  refine ⟨List.length_pos_iff.mp (by omega), ?_, ?_⟩
  · intro j hj
    have hjlen : j < nativeSegmentLength S epochOf rho hn i a := by omega
    have hj' : a + j < (timedCutsAt S epochOf rho hn e.node i).length := by omega
    have hg := List.getElem?_eq_getElem hj'
    have ht := nativeTrace_at S epochOf rho hn he hg
    have hs := (nativeSegmentStart_eq_iff S epochOf rho hn hv he ha hstart hj').mpr
      (show a ≤ a + j ∧ a + j < a + nativeSegmentLength S epochOf rho hn i a from by omega)
    rw [Nat.add_assoc]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hnodes]; exact ht.1
    · rw [htimes, ht.2.1]
      exact timedCutsAt_clock S epochOf rho hn hv he rfl (List.mem_of_getElem? hg)
    · rw [hevents, ht.2.2.1, hs, hid]
    · rw [hpos, ht.2.2.2.1, hs]; omega
    · rw [hlabels, ht.2.2.2.2.1]
      have hx := nativeSegmentLabels_getElem S epochOf rho hn he hjlen
      rw [hg, Option.map_some, List.getElem?_eq_getElem hj, Option.some.injEq] at hx
      exact congrArg some hx.symm
  · intro k hk
    rw [hid, hevents] at hk
    obtain ⟨j, f, hf, hj, hkj, hs⟩ := nativeTrace_event_origin S epochOf rho hn
      (List.getElem?_eq_some_iff.mp he).1 hk
    cases he.symm.trans hf
    have hb := (nativeSegmentStart_eq_iff S epochOf rho hn hv he ha hstart hj).mp hs
    rw [hkj]
    constructor <;> omega

theorem engineEventCuts_accept_next (v : V)
    (w : V → Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
        E))
    (e : Model.Event V
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object)
    (hkey : ((w v).st.1 hn).envelope.self = rho.ownKey v)
    {k : Nat} {B : (goldilocksNode (S.params (pubOf E) hn)).Blk}
    (hc : (engineEventCuts S epochOf rho hn v w e)[k]? = some (.fg (.block B true))) :
    ∃ l : ACLabel (goldilocksNode (S.params (pubOf E) hn)),
      (engineEventCuts S epochOf rho hn v w e)[k + 1]? = some (.ac l) ∧ l.call = .block B := by
  obtain ⟨fg, _, _, hnext⟩ := Node.blockLaws_accept_next AsChainShape.encodeAC
    (rho.ownKey v) (engineEventClock S epochOf hn v w e) ((w v).st.1 hn).node _
    (blockLaws_engineEventCuts S epochOf rho hn v w e hkey) k B hc
  refine ⟨_, hnext, rfl⟩

theorem engineEventCuts_block_prev (v : V)
    (w : V → Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
        E))
    (e : Model.Event V
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object)
    (hkey : ((w v).st.1 hn).envelope.self = rho.ownKey v)
    {k : Nat} {l : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    {B : (goldilocksNode (S.params (pubOf E) hn)).Blk}
    (hc : (engineEventCuts S epochOf rho hn v w e)[k]? = some (.ac l))
    (hcall : l.call = .block B) :
    ∃ j, k = j + 1 ∧
      (engineEventCuts S epochOf rho hn v w e)[j]? = some (.fg (.block B true)) :=
  Node.blockLaws_block_prev AsChainShape.encodeAC (rho.ownKey v)
    (engineEventClock S epochOf hn v w e) ((w v).st.1 hn).node _
    (blockLaws_engineEventCuts S epochOf rho hn v w e hkey) k l B hc hcall

theorem nativeSegmentLabels_accept_next {i a k : Nat}
    {e : Model.Event V
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object}
    (he : rho.events[i]? = some e)
    (hstart : nativeSegmentStart S epochOf rho hn i a = a)
    {B : (goldilocksNode (S.params (pubOf E) hn)).Blk}
    (hc : (nativeSegmentLabels S epochOf rho hn i a)[k]? = some (.fg (.block B true))) :
    ∃ l : ACLabel (goldilocksNode (S.params (pubOf E) hn)),
      (nativeSegmentLabels S epochOf rho hn i a)[k + 1]? = some (.ac l) ∧ l.call = .block B := by
  classical
  have hnext : ∀ k B,
      ((timedCutsAt S epochOf rho hn e.node i).map Prod.snd)[k]? = some (.fg (.block B true)) →
      ∃ l : ACLabel (goldilocksNode (S.params (pubOf E) hn)),
        ((timedCutsAt S epochOf rho hn e.node i).map Prod.snd)[k + 1]? = some (.ac l) ∧
        l.call = .block B := by
    have hl : (timedCutsAt S epochOf rho hn e.node i).map Prod.snd =
        engineEventCuts S epochOf rho hn e.node (rho.stateBefore i) e := by
      rw [timedCutsAt_eq S epochOf rho hn _ he, List.map_map]
      exact congrFun List.map_id_fun _
    rw [hl]
    exact fun k B hc => engineEventCuts_accept_next S epochOf rho hn _ _ _
      (self_eq_ownKey S epochOf rho hn _ _) hc
  rw [nativeSegmentLabels_eq, he] at hc ⊢
  cases e with
  | deliver v o t =>
    simp only [nativeSegmentLength_eq, he] at hc ⊢
    exact receiptLength_accept_next hnext hc
  | tick v t =>
    by_cases hp : (S.params (pubOf E) hn).toParams.IsPublic t
    · simp only [nativeSegmentStart_eq, he, hp, ite_true] at hstart
      subst a
      simp only [nativeSegmentLength_eq, he, hp, ite_true, List.drop_zero,
        List.take_length] at hc ⊢
      exact hnext k B hc
    · simp only [nativeSegmentLength_eq, he, hp, ite_false] at hc ⊢
      exact receiptLength_accept_next hnext hc
  | restart v t =>
    simp only [nativeSegmentStart_eq, he] at hstart
    subst a
    simp only [nativeSegmentLength_eq, he, List.drop_zero, List.take_length] at hc ⊢
    exact hnext k B hc

theorem nativeSegmentLabels_block_prev {i a k : Nat}
    {e : Model.Event V
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object}
    (he : rho.events[i]? = some e)
    (hstart : nativeSegmentStart S epochOf rho hn i a = a)
    {l : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    {B : (goldilocksNode (S.params (pubOf E) hn)).Blk}
    (hc : (nativeSegmentLabels S epochOf rho hn i a)[k]? = some (.ac l))
    (hb : l.call = .block B) :
    ∃ j, k = j + 1 ∧
      (nativeSegmentLabels S epochOf rho hn i a)[j]? = some (.fg (.block B true)) := by
  classical
  have hprev : ∀ k (l : ACLabel (goldilocksNode (S.params (pubOf E) hn))) B,
      ((timedCutsAt S epochOf rho hn e.node i).map Prod.snd)[k]? = some (.ac l) →
      l.call = .block B → ∃ j, k = j + 1 ∧
        ((timedCutsAt S epochOf rho hn e.node i).map Prod.snd)[j]? = some (.fg (.block B true)) :=
            by
    have hl : (timedCutsAt S epochOf rho hn e.node i).map Prod.snd =
        engineEventCuts S epochOf rho hn e.node (rho.stateBefore i) e := by
      rw [timedCutsAt_eq S epochOf rho hn _ he, List.map_map]
      exact congrFun List.map_id_fun _
    rw [hl]
    exact fun k l B hc hb => engineEventCuts_block_prev S epochOf rho hn _ _ _
      (self_eq_ownKey S epochOf rho hn _ _) hc hb
  rw [nativeSegmentLabels_eq, he] at hc ⊢
  cases e with
  | deliver v o t =>
    simp only [nativeSegmentLength_eq, he] at hc ⊢
    simp only [nativeSegmentStart_eq, he] at hstart
    exact receiptLength_block_prev hprev hstart hc hb
  | tick v t =>
    by_cases hp : (S.params (pubOf E) hn).toParams.IsPublic t
    · simp only [nativeSegmentStart_eq, he, hp, ite_true] at hstart
      subst a
      simp only [nativeSegmentLength_eq, he, hp, ite_true, List.drop_zero,
        List.take_length] at hc ⊢
      exact hprev k l B hc hb
    · simp only [nativeSegmentLength_eq, he, hp, ite_false] at hc ⊢
      simp only [nativeSegmentStart_eq, he, hp, ite_false] at hstart
      exact receiptLength_block_prev hprev hstart hc hb
  | restart v t =>
    simp only [nativeSegmentStart_eq, he] at hstart
    subst a
    simp only [nativeSegmentLength_eq, he, List.drop_zero, List.take_length] at hc ⊢
    exact hprev k l B hc hb

end Consensus.Goldilocks.Dynasty.Simulation
end
