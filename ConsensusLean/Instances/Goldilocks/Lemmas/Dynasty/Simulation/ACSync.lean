module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.ACService
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Run.Growing.Model
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.MicroCoherence
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedReaderCarrier
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedBlockValidity
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.ProcessingCut
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.Projection

public section

/-! # Native AC synchrony after GST

The honest block universe includes source holdings after the publishing event
at that event's own time. Finalized ancestry transports backward during shared
processing-cut descent; neither a stock FG replay nor a service premise is used.
-/

namespace Consensus.Goldilocks.Dynasty.Simulation
open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)
variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

private theorem source_prefix_time (hv : rho.ExecutionValid) {a : Nat}
    {e : Model.Event V
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object}
    (he : rho.events[a]? = some e) {k : Nat}
    (hk : k < nativeCutMap S epochOf rho hn (a + 1)) :
    (nativeTrace S epochOf rho hn).time k ≤ e.time := by
  have hlen : k < (nativeAddresses S epochOf rho hn (a + 1)).length := by
    rwa [nativeCutMap_eq] at hk
  obtain ⟨⟨i, j⟩, ha⟩ : ∃ p, (nativeAddresses S epochOf rho hn (a + 1))[k]? = some p :=
    ⟨_, List.getElem?_eq_getElem hlen⟩
  obtain ⟨f, hf, hi, hki, hj⟩ := nativeAddress_origin S epochOf rho hn ha
  have hg := List.getElem?_eq_getElem hj
  have ht := nativeTrace_at S epochOf rho hn hf hg
  have htime := timedCutsAt_clock S epochOf rho hn hv hf rfl (List.mem_of_getElem? hg)
  rw [hki, ht.2.1, htime]
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi | rfl
  · exact (NodeAsChainShape.CanonicalTrace.keyLe_of_lt rho hv hf he hi).elim
      le_of_lt (fun h => h.1.le)
  · cases hf.symm.trans he
    exact le_rfl

private theorem source_post_tree_in_universe (hv : rho.ExecutionValid) {a : Nat}
    {e : Model.Event V
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object}
    (he : rho.events[a]? = some e) (x : Fin (Fintype.card V))
    (hx : rho.key x ∉ rho.faultyAt e.time) :
    (stateAt S epochOf rho hn (rho.key x) (a + 1)).fg.tree ⊆
      (projectedTrace S epochOf rho hn).HonestBlocksAt
        (fun t => {y | rho.key y ∉ rho.faultyAt t}) := by
  intro B hB
  refine ⟨x, nativeCutMap S epochOf rho hn (a + 1), e.time,
    (hv.in_horizon _ (List.mem_of_getElem? he)).1, ?_, hx, ?_⟩
  · intro k hk
    rw [projectedTrace_time]
    exact source_prefix_time S epochOf rho hn hv he hk
  · rwa [projectedTrace_state, project_eq, nativeTrace_state_boundary]

private theorem acceptance_scope_earlier {U : Set (Blk (S.params (pubOf E) hn))}
    {y : Fin (Fintype.card V)} {k j : Nat} {B : Blk (S.params (pubOf E) hn)}
    (hkj : k ≤ j)
    (hs : ((nativeTrace S epochOf rho hn).state y j).fg.tree ⊆ U ∧
      Goldilocks.Anc U ((nativeTrace S epochOf rho hn).state y j).fg.F B) :
    ((nativeTrace S epochOf rho hn).state y k).fg.tree ⊆ U ∧
      Goldilocks.Anc U ((nativeTrace S epochOf rho hn).state y k).fg.F B := by
  exact ⟨(nativeTrace_tree_mono S epochOf rho hn y hkj).trans hs.1,
    ((nativeTrace_finalized_anc S epochOf rho hn y hkj).mono hs.1).trans hs.2⟩

private theorem reader_tree_in_universe (hv : rho.ExecutionValid)
    {y : Fin (Fintype.card V)} {j : Nat}
    (hy : rho.key y ∉ rho.faultyAt ((nativeACTrace S epochOf rho hn).time j)) :
    ((nativeTrace S epochOf rho hn).state y j).fg.tree ⊆
      (projectedTrace S epochOf rho hn).HonestBlocksAt
        (fun t => {y | rho.key y ∉ rho.faultyAt t}) := by
  apply nativeTrace_tree_in_honestBlocksAt S epochOf rho hn hv
    (projectedTrace S epochOf rho hn)
  · funext k
    exact projectedTrace_time S epochOf rho hn k
  · intro v k
    rw [projectedTrace_state, project_eq]
  · change rho.key y ∉ rho.faultyAt ((nativeTrace S epochOf rho hn).time j)
    simpa only [nativeACTrace_time_eq] using hy

private theorem accepted_slot_positive (hv : rho.ExecutionValid)
    {x : Fin (Fintype.card V)} {i : Nat} {B : Blk (S.params (pubOf E) hn)}
    (hx : rho.key x ∉ rho.faultyAt ((nativeACTrace S epochOf rho hn).time i))
    (hi : (nativeACTrace S epochOf rho hn).AcceptAt x i B) : 0 < B.slot := by
  obtain ⟨_, _, Pb, _, hs, _⟩ := nativeACTrace_blocks S epochOf rho hn hv hx hi
  exact (Nat.zero_le Pb.slot).trans_lt hs

private theorem acceptance_processing_service (hv : rho.ExecutionValid)
    (hcol : ¬ rho.HashCollision) {g : Time} (hnet : rho.log.PSync rho.point g)
    {x y : Fin (Fintype.card V)} {i j : Nat} {B : Blk (S.params (pubOf E) hn)}
    (hx : rho.key x ∉ rho.faultyAt ((nativeACTrace S epochOf rho hn).time i))
    (hi : (nativeACTrace S epochOf rho hn).AcceptAt x i B)
    (hg : g ≤ (nativeACTrace S epochOf rho hn).time i)
    (hy : rho.key y ∉ rho.faultyAt ((nativeACTrace S epochOf rho hn).time j))
    {l : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (hc : (nativeACTrace S epochOf rho hn).CallAt y j l)
    (hd : (nativeACTrace S epochOf rho hn).deadline y j
      ((nativeACTrace S epochOf rho hn).time i) ≤ (nativeACTrace S epochOf rho hn).time j)
    (hFB : Goldilocks.Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt
      (fun t => {y | rho.key y ∉ rho.faultyAt t}))
      ((nativeTrace S epochOf rho hn).state y j).fg.F B) :
    ∃ k ≤ j, (nativeACTrace S epochOf rho hn).AcceptAt y k B ∧
      (nativeACTrace S epochOf rho hn).time k < (nativeACTrace S epochOf rho hn).deadline y k
        ((nativeACTrace S epochOf rho hn).time i) := by
  let U := (projectedTrace S epochOf rho hn).HonestBlocksAt
    (fun t => {y | rho.key y ∉ rho.faultyAt t})
  have hτ : 0 ≤ (nativeACTrace S epochOf rho hn).time i := by
    rw [nativeACTrace_time_eq]
    exact nativeTrace_time_nonneg S epochOf rho hn hv i
  have hs := accepted_slot_positive S epochOf rho hn hv hx hi
  have hU := projectedTrace_honest_blocks_coherent S epochOf rho hn hv hcol
  have hmono : Monotone (nativeACTrace S epochOf rho hn).time := by
    intro a b hab
    simp only [nativeACTrace_time_eq]
    exact nativeTrace_time_mono S epochOf rho hn hv hab
  apply RunTrace.service_at_processing_cut_of_antitone
    (honest := fun k => rho.key y ∉ rho.faultyAt ((nativeACTrace S epochOf rho hn).time k))
    (call := fun k => ∃ l, (nativeACTrace S epochOf rho hn).CallAt y k l)
    (inScope := fun k => ((nativeTrace S epochOf rho hn).state y k).fg.tree ⊆ U ∧
      Goldilocks.Anc U ((nativeTrace S epochOf rho hn).state y k).fg.F B)
    (fun _ _ h hh hf => hh (rho.faultyAt_mono (hmono h) hf))
    (fun h _ hscope => acceptance_scope_earlier S epochOf rho hn h hscope) ?_
    hy ⟨l, hc⟩ ⟨reader_tree_in_universe S epochOf rho hn hv hy, hFB⟩ hd
  intro r hyr hcall hscope hdr
  obtain ⟨lr, hcr⟩ := hcall
  obtain ⟨k, hkr, hak, hkt⟩ := acceptance_service_before_reader S epochOf rho hn hv hnet
    hx hi hg hτ hs hyr hcr hdr hU (fun a e he _ ht => by
      apply source_post_tree_in_universe S epochOf rho hn hv he x
      rwa [ht]) hscope.1 hscope.2
  exact ⟨k, hkr.le, ⟨hak.choose, hak.choose_spec.1⟩, hak, hkt⟩

/-- Actual native messages from a source honest at its cut meet their
processing cut's own deadline after GST, for reader deadlines up to the
delivery cut. -/
theorem nativeACTrace_message_upTo (hv : rho.ExecutionValid)
    {g cut : Time} (hnet : rho.log.Delivers rho.point
      (fun a => max a g + E.ΔAC - 1) (fun a => max a g + E.ΔFG - 1) cut)
    (x : Fin (Fintype.card V)) (i : Nat) (m : AC.Vote (Fintype.card V))
    (hx : rho.key x ∉ rho.faultyAt ((nativeACTrace S epochOf rho hn).time i))
    (hs : (nativeACTrace S epochOf rho hn).SendOrAdmit x i m)
    (hg : g ≤ (nativeACTrace S epochOf rho hn).time i)
    (y : Fin (Fintype.card V)) (j : Nat)
    (l : ACLabel (goldilocksNode (S.params (pubOf E) hn)))
    (hy : rho.key y ∉ rho.faultyAt ((nativeACTrace S epochOf rho hn).time j))
    (hc : (nativeACTrace S epochOf rho hn).CallAt y j l)
    (hb : (nativeACTrace S epochOf rho hn).deadline y j ((nativeACTrace S epochOf rho hn).time i) ≤
        cut)
    (hd : (nativeACTrace S epochOf rho hn).deadline y j ((nativeACTrace S epochOf rho hn).time i) ≤
      (nativeACTrace S epochOf rho hn).time j) :
    ∃ k ≤ j, (nativeACTrace S epochOf rho hn).time i ≤ (nativeACTrace S epochOf rho hn).time k ∧
      (nativeACTrace S epochOf rho hn).ProcessAt y k m ∧
      (nativeACTrace S epochOf rho hn).time k <
        (nativeACTrace S epochOf rho hn).deadline y k
            ((nativeACTrace S epochOf rho hn).time i) := by
  have htime (k : Nat) : (projectedTrace S epochOf rho hn).time k =
      (nativeACTrace S epochOf rho hn).time k := by
    rw [projectedTrace_time, nativeACTrace_time_eq]
  have hdeadline (y : Fin (Fintype.card V)) (k : Nat) (t : Time) :
      (projectedTrace S epochOf rho hn).deadline y k t (S.params (pubOf E) hn).Δ =
        (nativeACTrace S epochOf rho hn).deadline y k t := by
    rw [← projectedTrace_projAC S epochOf rho hn, Compose.projAC_deadline]
  have hhonest {y : Fin (Fintype.card V)} {k : Nat}
      (hy : rho.key y ∉ rho.faultyAt ((nativeACTrace S epochOf rho hn).time k)) :
      y ∈ NodeAsChainShape.CanonicalTrace.honestKeysAt rho
        ((projectedTrace S epochOf rho hn).time k) := by
    rw [NodeAsChainShape.CanonicalTrace.mem_honestKeysAt_iff, htime]
    exact fun hf => hy (rho.faultyAt_mono (min_le_left _ _) hf)
  have hsource : (projectedTrace S epochOf rho hn).SendOrAdmitAt x i m := by
    obtain ⟨li, hci, hm⟩ := hs
    refine ⟨li, Compose.projAC_callAt.mp
      ((projectedTrace_projAC_callAt S epochOf rho hn x i li).mpr hci), ?_⟩
    rcases hm with he | ⟨hnr, hold, hnew⟩
    · exact Or.inl he
    · refine Or.inr ⟨hnr, ?_, ?_⟩
      · rw [projectedTrace_state, project_eq]
        rwa [nativeACTrace_state] at hold
      · rw [projectedTrace_post, project_eq]
        rwa [nativeACTrace_post_eq] at hnew
  have hreader : (projectedTrace S epochOf rho hn).IsCall y j :=
    ⟨.ac l, Compose.projAC_callAt.mp
      ((projectedTrace_projAC_callAt S epochOf rho hn y j l).mpr hc)⟩
  have hmax : max ((projectedTrace S epochOf rho hn).time i) g =
      (nativeACTrace S epochOf rho hn).time i := by rw [htime, max_eq_left hg]
  have hbudget : (projectedTrace S epochOf rho hn).deadline y j
      (max ((projectedTrace S epochOf rho hn).time i) g) (S.params (pubOf E) hn).Δ ≤
      (projectedTrace S epochOf rho hn).time j := by
    rwa [hmax, hdeadline, htime]
  obtain ⟨k, hkj, hlo, hp, hhi⟩ := projectedTrace_message_service_upTo S epochOf rho hn hv hnet
    x i m (hhonest hx) hsource y j (hhonest hy) hreader hbudget (by rwa [hmax, hdeadline])
  refine ⟨k, hkj, ?_, ?_, ?_⟩
  · simpa only [htime] using hlo
  · rcases hp with ⟨lk, hck, hm⟩ | ⟨lk, hck, hm⟩
    · exact ⟨lk, (projectedTrace_projAC_callAt S epochOf rho hn y k lk).mp
        (Compose.projAC_callAt.mpr hck), Or.inl hm⟩
    · exact ⟨lk, (projectedTrace_projAC_callAt S epochOf rho hn y k lk).mp
        (Compose.projAC_callAt.mpr hck), Or.inr hm⟩
  · simpa only [htime, hdeadline, max_eq_left hg] using hhi
/-- Actual native messages and acceptances meet their processing cut's own
deadline throughout the post-GST source window. At GST zero this also supplies
the unchanged sleepy service consumer's source interval. -/
theorem nativeACTrace_syncACAt (hv : rho.ExecutionValid)
    (hcol : ¬ rho.HashCollision) {g : Time} (hnet : rho.log.PSync rho.point g) :
    SyncACAt (goldilocksNode (S.params (pubOf E) hn))
      (fun t => {y | rho.key y ∉ rho.faultyAt t})
      ((projectedTrace S epochOf rho hn).HonestBlocksAt
        (fun t => {y | rho.key y ∉ rho.faultyAt t})) g rho.horizon
      (nativeACTrace S epochOf rho hn) := by
  constructor
  · intro x i m hx hs hg _ y j l hy hc hd
    have hreader : (projectedTrace S epochOf rho hn).IsCall y j :=
      ⟨.ac l, Compose.projAC_callAt.mp
        ((projectedTrace_projAC_callAt S epochOf rho hn y j l).mpr hc)⟩
    have hjh : (nativeACTrace S epochOf rho hn).time j ≤ rho.horizon := by
      rw [nativeACTrace_time_eq, ← projectedTrace_time]
      exact projectedTrace_call_le_horizon S epochOf rho hn hv hreader
    exact nativeACTrace_message_upTo S epochOf rho hn hv hnet x i m hx hs hg y j l hy hc
      (hd.trans hjh) hd
  · intro x i B hx hi hg _ y j l hy hc hd hFB
    rw [nativeACTrace_frame_eq S epochOf rho hn hc] at hFB
    exact acceptance_processing_service S epochOf rho hn hv hcol hnet hx hi hg hy hc hd hFB
end Consensus.Goldilocks.Dynasty.Simulation
end
