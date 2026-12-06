module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedTrace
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
  (S : Setup) (P : ∀ n, Valset.FGPolicy n)
  (rho : Model.Run (compiled (AsChainShape.goldilocks S P)) E)
  (hn : 1 ≤ Fintype.card V)

theorem nativeTrace_event_origin {k i : Nat} (hi : i < rho.events.length)
    (he : (nativeTrace S P rho hn).event k = i) :
    ∃ j e, rho.events[i]? = some e ∧
      j < (timedCutsAt S P rho hn e.node i).length ∧
      k = nativeCutMap S P rho hn i + j := by
  rw [nativeTrace_event_eq] at he
  cases ha : (nativeAddresses S P rho hn rho.events.length)[k]? with
  | none => simp only [ha, Option.map_none, Option.getD_none] at he; omega
  | some a =>
    rcases a with ⟨q, j⟩
    simp only [ha, Option.map_some, Option.getD_some] at he
    subst q
    obtain ⟨e, he, _, hk, hj⟩ := nativeAddress_origin S P rho hn ha
    exact ⟨j, e, he, hj, hk⟩

theorem nativeTrace_groupAt
    (hv : rho.ExecutionValid)
    (tr : RunTrace (goldilocksNode (S.params (pubOf E) hn)))
    (hnodes : ∀ k, tr.node k = (nativeTrace S P rho hn).node k)
    (htimes : ∀ k, tr.time k = (nativeTrace S P rho hn).time k)
    (hevents : ∀ k, tr.event k = (nativeTrace S P rho hn).event k)
    (hpos : ∀ k, tr.pos k = (nativeTrace S P rho hn).pos k)
    (hlabels : ∀ k, tr.label k = (nativeTrace S P rho hn).label k)
    (labels : RunTrace.EventLabels (goldilocksNode (S.params (pubOf E) hn)))
    {i : Nat} {e : Model.Event V (protoOf (compiled (AsChainShape.goldilocks S P)) E).Object}
    (he : rho.events[i]? = some e)
    (hne : timedCutsAt S P rho hn e.node i ≠ [])
    (tag : Goldilocks.Node.Event (goldilocksNode (S.params (pubOf E) hn)))
    (hl : labels (rho.ownKey e.node) (nativeCutMap S P rho hn i) e.time tag =
      (timedCutsAt S P rho hn e.node i).map Prod.snd) :
    tr.GroupAtWith labels (rho.ownKey e.node) (nativeCutMap S P rho hn i) e.time tag := by
  have hzero : 0 < (timedCutsAt S P rho hn e.node i).length := List.length_pos_iff.mpr hne
  have hg0 := List.getElem?_eq_getElem hzero
  have ht0 := nativeTrace_at S P rho hn he hg0
  have hid : tr.event (nativeCutMap S P rho hn i) = i := by
    rw [hevents]
    simpa only [Nat.add_zero] using ht0.2.2.1
  change _ ≠ [] ∧ _
  rw [hl]
  refine ⟨by simpa using hne, ?_, ?_⟩
  · intro j hj
    have hj' : j < (timedCutsAt S P rho hn e.node i).length := by simpa using hj
    have hg := List.getElem?_eq_getElem hj'
    have ht := nativeTrace_at S P rho hn he hg
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hnodes]; exact ht.1
    · rw [htimes, ht.2.1]
      exact timedCutsAt_clock S P rho hn hv he rfl (List.mem_of_getElem? hg)
    · rw [hevents, ht.2.2.1, hid]
    · rw [hpos]; exact ht.2.2.2.1
    · rw [hlabels, ht.2.2.2.2.1, List.getElem_map]
  · intro k hk
    rw [hid, hevents] at hk
    obtain ⟨j, f, hf, hj, hkj⟩ := nativeTrace_event_origin S P rho hn
      (List.getElem?_eq_some_iff.mp he).1 hk
    cases he.symm.trans hf
    rw [hkj, List.length_map]
    constructor <;> omega

theorem engineEventCuts_accept_next (v : V)
    (w : V → Model.Node (protoOf (compiled (AsChainShape.goldilocks S P)) E))
    (e : Model.Event V (protoOf (compiled (AsChainShape.goldilocks S P)) E).Object)
    (hkey : ((w v).st.1 hn).envelope.self = rho.ownKey v)
    {k : Nat} {B : (goldilocksNode (S.params (pubOf E) hn)).Blk}
    (hc : (engineEventCuts S P rho hn v w e)[k]? = some (.fg (.block B true))) :
    ∃ l : ACLabel (goldilocksNode (S.params (pubOf E) hn)),
      (engineEventCuts S P rho hn v w e)[k + 1]? = some (.ac l) ∧ l.call = .block B := by
  obtain ⟨fg, _, _, hnext⟩ := Node.blockLaws_accept_next AsChainShape.encodeAC
    (rho.ownKey v) (engineEventClock S P hn v w e) ((w v).st.1 hn).node _
    (blockLaws_engineEventCuts S P rho hn v w e hkey) k B hc
  refine ⟨_, hnext, rfl⟩

theorem engineEventCuts_block_prev (v : V)
    (w : V → Model.Node (protoOf (compiled (AsChainShape.goldilocks S P)) E))
    (e : Model.Event V (protoOf (compiled (AsChainShape.goldilocks S P)) E).Object)
    (hkey : ((w v).st.1 hn).envelope.self = rho.ownKey v)
    {k : Nat} {l : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    {B : (goldilocksNode (S.params (pubOf E) hn)).Blk}
    (hc : (engineEventCuts S P rho hn v w e)[k]? = some (.ac l))
    (hcall : l.call = .block B) :
    ∃ j, k = j + 1 ∧
      (engineEventCuts S P rho hn v w e)[j]? = some (.fg (.block B true)) :=
  Node.blockLaws_block_prev AsChainShape.encodeAC (rho.ownKey v)
    (engineEventClock S P hn v w e) ((w v).st.1 hn).node _
    (blockLaws_engineEventCuts S P rho hn v w e hkey) k l B hc hcall

end Consensus.Goldilocks.Dynasty.Simulation
end
