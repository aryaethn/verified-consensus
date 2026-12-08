module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeAcceptanceCarrier
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.PostCarrierDeadline
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.CarrierStamp
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedBlockValidity
import ConsensusLean.Lemmas.Tactic.Linarith

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape Goldilocks.Simulation
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

private theorem nativeCutMap_eq_length (i : Nat) :
    nativeCutMap S epochOf rho hn i = (nativeAddresses S epochOf rho hn i).length := by
  induction i with
  | zero => rw [nativeCutMap_zero, nativeAddresses_zero]; rfl
  | succ i ih => rw [nativeCutMap_succ, nativeAddresses_succ, List.length_append, ih]

/-- Every micro-cut before an event's post-boundary has clock at most that
event's clock, even when the next event is much later. -/
theorem nativeTrace_time_before_post_event (hv : rho.ExecutionValid) {i : Nat}
    {e : Model.Event V
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object}
    (he : rho.events[i]? = some e) {q : Nat}
    (hq : q < nativeCutMap S epochOf rho hn (i + 1)) :
    (nativeTrace S epochOf rho hn).time q ≤ e.time := by
  rw [nativeCutMap_eq_length] at hq
  obtain ⟨f, hf, hfi, hidx, hp⟩ := nativeAddress_origin S epochOf rho hn
    (List.getElem?_eq_getElem hq)
  have hg := List.getElem?_eq_getElem hp
  have ht := nativeTrace_at S epochOf rho hn hf hg
  rw [hidx, ht.2.1]
  have hclock := timedCutsAt_clock S epochOf rho hn hv hf rfl (List.mem_of_getElem? hg)
  rw [hclock]
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hfi) with hlt | heq
  · exact (Goldilocks.NodeAsChainShape.CanonicalTrace.keyLe_of_lt
      rho hv hf he hlt).elim le_of_lt (fun h => h.1.le)
  · rw [heq, he] at hf
    cases hf
    exact le_rfl

/-- Published carriers reach arbitrary observation cuts, including the
terminal cut. No call by the reader at the observation is required. -/
theorem post_held_carrier_before_cut (hv : rho.ExecutionValid)
    (v : V) (a : Nat) {y : Fin (Fintype.card V)} {j : Nat} {t d D : Time}
    {ea : Model.Event V
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object}
    (hea : rho.events[a]? = some ea) (hsourceTime : ea.time < D)
    {o : Wire (Fintype.card V) S.vote}
    (ho : CarrierBlocks (stateAt S epochOf rho hn v (a + 1)).fg.tree o)
    {B : Blk (S.params (pubOf E) hn)} {p : Option (Wire (Fintype.card V) S.vote)}
    (hd : decodeForward (S.params (pubOf E) hn) (Model.digests rho.hash o) o =
      some (rho.ownKey v, t, p, B))
    (hs : 0 < B.slot) (hstamp : v ∉ rho.faultyAt t)
    (hheld : rho.log.Held rho.point (rho.key y) o d) (hdD : d < D)
    (hread : D ≤ (nativeACTrace S epochOf rho hn).time j)
    {U : Set (Blk (S.params (pubOf E) hn))} (hU : Goldilocks.Coherent U)
    (hsrc : (stateAt S epochOf rho hn v (a + 1)).fg.tree ⊆ U)
    (hreader : ((nativeTrace S epochOf rho hn).state y j).fg.tree ⊆ U)
    (hFB : Goldilocks.Anc U ((nativeTrace S epochOf rho hn).state y j).fg.F B) :
    ∃ k < j, (nativeACTrace S epochOf rho hn).AcceptAt y k B ∧
      (nativeACTrace S epochOf rho hn).time k < D := by
  have before {i : Nat}
      {e : Model.Event V
          (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object}
      (he : rho.events[i]? = some e) (ht : e.time < D) :
      nativeCutMap S epochOf rho hn (i + 1) ≤ j := by
    by_contra! h
    have hb := nativeTrace_time_before_post_event S epochOf rho hn hv he h
    rw [← nativeACTrace_time_eq] at hb
    exact (not_lt_of_ge (hread.trans hb) ht).elim
  obtain ⟨u, hud, hservice, _⟩ := hheld
  have huD : u < D := hud.trans_lt hdD
  have hb := carrier_decoded_child_held S epochOf rho hn hv v (a + 1) ho (.refl _) hd
  have hg := held_positive_nonGenesis S epochOf rho hn v (a + 1) hb hs
  rcases hservice with ⟨i, hi, ho'⟩ | ⟨i, hi⟩
  · have hkey := released_carrier_signer S epochOf rho hn hi ho' hd
    have hvy : v = rho.key y := rho.key.symm.injective hkey
    obtain ⟨k, hk, hac, ht⟩ := post_held_nativeACTrace_before S epochOf rho hn hv
      hea hsourceTime B hg hb
    refine ⟨k, hk.trans_le (before hea hsourceTime), ?_, ht⟩
    simpa only [hvy, Model.Run.ownKey, rho.key.symm_apply_apply] using hac
  · apply delivered_parent_first_reader_accepts_before S epochOf rho hn hv hi
      (Nat.lt_succ_self i) (before hi huD) huD hU B (rho.ownKey v) t p hd _ hg hreader
      (carrier_source_stores S epochOf rho hn hv v (a + 1) ho hsrc) hFB
    apply receipt_source_clock S epochOf rho hn hv hi
    apply received_forward_stamp_le_of_stamp_at S epochOf rho hn hv hi (.refl _) _ hd
    simpa only [Model.Run.ownKey, rho.key.apply_symm_apply] using hstamp

/-- Normal service at the deadline supplies the holding witness consumed by
arbitrary-cut transport. -/
theorem post_published_carrier_ready_before_cut (hv : rho.ExecutionValid)
    {g : Time} (hnet : rho.log.PSync rho.point g)
    (v : V) (a : Nat) {y : Fin (Fintype.card V)} {j : Nat} {t τ D c : Time}
    {ea : Model.Event V
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object}
    (hea : rho.events[a]? = some ea) (hsourceTime : ea.time < D)
    {o : Wire (Fintype.card V) S.vote}
    (ho : CarrierBlocks (stateAt S epochOf rho hn v (a + 1)).fg.tree o)
    {B : Blk (S.params (pubOf E) hn)} {p : Option (Wire (Fintype.card V) S.vote)}
    (hd : decodeForward (S.params (pubOf E) hn) (Model.digests rho.hash o) o =
      some (rho.ownKey v, t, p, B))
    (hs : 0 < B.slot) (hrel : rho.releases v o τ)
    (hhonest : rho.point.HonestAt v τ) (hstamp : v ∉ rho.faultyAt t)
    (hhor : D ≤ rho.horizon) (hdelay : E.ΔAC ≤ c + 1)
    (hτ : τ ≤ D - E.ΔAC) (hstart : max 0 g + E.ΔAC ≤ D)
    (hready : rho.point.Ready c (rho.key y) D)
    (hread : D ≤ (nativeACTrace S epochOf rho hn).time j)
    {U : Set (Blk (S.params (pubOf E) hn))} (hU : Goldilocks.Coherent U)
    (hsrc : (stateAt S epochOf rho hn v (a + 1)).fg.tree ⊆ U)
    (hreader : ((nativeTrace S epochOf rho hn).state y j).fg.tree ⊆ U)
    (hFB : Goldilocks.Anc U ((nativeTrace S epochOf rho hn).state y j).fg.F B) :
    ∃ k < j, (nativeACTrace S epochOf rho hn).AcceptAt y k B ∧
      (nativeACTrace S epochOf rho hn).time k < D := by
  have hrow : ¬ rho.log.fgAtt o := by
    rw [forwardObj_of_decodeForward _ _ _ _ _ _ hd]
    change ¬ isFGAtt (forwardObj (S.params (pubOf E) hn) (rho.ownKey v) t p B)
    simp only [forwardObj, isFGAtt, IsAttObj, not_false_eq_true]
  exact post_held_carrier_before_cut S epochOf rho hn hv v a hea hsourceTime ho hd hs hstamp
    (publication_held_ready S epochOf rho hnet hrel hhonest hrow hhor hdelay hτ hstart hready)
    (sub_lt_self D zero_lt_one) hread hU hsrc hreader hFB

/-- Arbitrary native acceptance is served to a later native reader. All
publication witnesses come from the actual acceptance; the shared universe
must contain the source's post-event tree, not its pre-acceptance tree. -/
theorem nativeACTrace_acceptance_ready_before_cut (hv : rho.ExecutionValid)
    {g : Time} (hnet : rho.log.PSync rho.point g)
    {x y : Fin (Fintype.card V)} {a j : Nat} {B : Blk (S.params (pubOf E) hn)}
    (hac : (nativeACTrace S epochOf rho hn).AcceptAt x a B)
    (hhonest : rho.point.HonestAt (rho.key x) ((nativeACTrace S epochOf rho hn).time a))
    (hs : 0 < B.slot) {D c : Time}
    (hsourceTime : (nativeACTrace S epochOf rho hn).time a < D)
    (hhor : D ≤ rho.horizon) (hdelay : E.ΔAC ≤ c + 1)
    (hτ : (nativeACTrace S epochOf rho hn).time a ≤ D - E.ΔAC)
    (hstart : max 0 g + E.ΔAC ≤ D)
    (hready : rho.point.Ready c (rho.key y) D)
    (hread : D ≤ (nativeACTrace S epochOf rho hn).time j)
    {U : Set (Blk (S.params (pubOf E) hn))} (hU : Goldilocks.Coherent U)
    (hsrc : ∀ i e, rho.events[i]? = some e → e.node = rho.key x →
      e.time = (nativeACTrace S epochOf rho hn).time a →
      (stateAt S epochOf rho hn (rho.key x) (i + 1)).fg.tree ⊆ U)
    (hreader : ((nativeTrace S epochOf rho hn).state y j).fg.tree ⊆ U)
    (hFB : Goldilocks.Anc U ((nativeTrace S epochOf rho hn).state y j).fg.F B) :
    ∃ k < j, (nativeACTrace S epochOf rho hn).AcceptAt y k B ∧
      (nativeACTrace S epochOf rho hn).time k < D := by
  obtain ⟨i, e, he, hn', ht, p, hr, hh, hd⟩ :=
    nativeACTrace_acceptance_carrier S epochOf rho hn hv hac
  have hd' : decodeForward (S.params (pubOf E) hn)
      (Model.digests rho.hash (forwardObj (S.params (pubOf E) hn) x e.time p B))
      (forwardObj (S.params (pubOf E) hn) x e.time p B) =
        some (rho.ownKey (rho.key x), e.time, p, B) := by
    simpa only [Model.Run.ownKey, rho.key.symm_apply_apply] using hd
  exact post_published_carrier_ready_before_cut S epochOf rho hn hv hnet (rho.key x) i
    he (ht ▸ hsourceTime) hh hd' hs hr (ht ▸ hhonest) (ht ▸ hhonest)
    hhor hdelay (ht ▸ hτ) hstart hready hread hU (hsrc i e he hn' ht) hreader hFB

/-- Source honesty is needed only at acceptance, and reader honesty only at
the observation horizon. The honest universe supplies both store embeddings. -/
theorem nativeACTrace_acceptance_honest_ready_before_cut (hv : rho.ExecutionValid)
    (hcol : ¬ rho.HashCollision) {g : Time} (hnet : rho.log.PSync rho.point g)
    {x y : Fin (Fintype.card V)} {a j : Nat} {B : Blk (S.params (pubOf E) hn)}
    (hac : (nativeACTrace S epochOf rho hn).AcceptAt x a B)
    (hhonest : rho.point.HonestAt (rho.key x) ((nativeACTrace S epochOf rho hn).time a))
    (hs : 0 < B.slot) {D c T : Time}
    (hsourceTime : (nativeACTrace S epochOf rho hn).time a < D)
    (hhor : D ≤ rho.horizon) (hdelay : E.ΔAC ≤ c + 1)
    (hτ : (nativeACTrace S epochOf rho hn).time a ≤ D - E.ΔAC)
    (hstart : max 0 g + E.ΔAC ≤ D)
    (hready : rho.point.Ready c (rho.key y) D)
    (hread : D ≤ (nativeACTrace S epochOf rho hn).time j)
    (hT : 0 ≤ T)
    (hreaderTime : ∀ q < j, (projectedTrace S epochOf rho hn).time q ≤ T)
    (hreaderHonest : rho.key y ∉ rho.faultyAt T)
    (hFB : Goldilocks.Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt
      (fun t => {z | rho.key z ∉ rho.faultyAt t}))
      ((nativeTrace S epochOf rho hn).state y j).fg.F B) :
    ∃ k < j, (nativeACTrace S epochOf rho hn).AcceptAt y k B ∧
      (nativeACTrace S epochOf rho hn).time k < D := by
  apply nativeACTrace_acceptance_ready_before_cut S epochOf rho hn hv hnet hac hhonest hs
    hsourceTime hhor hdelay hτ hstart hready hread
    (projectedTrace_honest_blocks_coherent S epochOf rho hn hv hcol) _ _ hFB
  · intro i e he _ ht C hC
    refine ⟨x, nativeCutMap S epochOf rho hn (i + 1), e.time,
      (hv.in_horizon _ (List.mem_of_getElem? he)).1, ?_, ?_, ?_⟩
    · intro q hq
      rw [projectedTrace_time]
      exact nativeTrace_time_before_post_event S epochOf rho hn hv he hq
    · change rho.key x ∉ rho.faultyAt e.time
      rw [ht]
      exact hhonest
    · rw [projectedTrace_state, project_eq, nativeTrace_state_boundary]
      exact hC
  · intro C hC
    refine ⟨y, j, T, hT, hreaderTime, hreaderHonest, ?_⟩
    rw [projectedTrace_state, project_eq]
    exact hC

/-- Old native acceptances catch up at an arbitrary first observation after
the two-delay window, even if that observation is beyond the event horizon. -/
theorem nativeACTrace_catch_at_snapshot (hv : rho.ExecutionValid)
    (hcol : ¬ rho.HashCollision) {g : Time} (hnet : rho.log.PSync rho.point g)
    (hawake : ∀ v u, max g 0 ≤ u → u ≤ rho.horizon →
      u ≤ max g 0 + E.ΔAC - 1 → v ∉ rho.faultyAt u → E.awake v u = true)
    {x y : Fin (Fintype.card V)} {a j : Nat} {B : Blk (S.params (pubOf E) hn)}
    (hac : (nativeACTrace S epochOf rho hn).AcceptAt x a B)
    (hx : rho.key x ∉ rho.faultyAt ((nativeACTrace S epochOf rho hn).time a))
    (ha : (nativeACTrace S epochOf rho hn).time a < max g 0)
    (hy : rho.key y ∉ rho.faultyAt (max g 0 + 2 * E.ΔAC))
    (hj : max g 0 + 2 * E.ΔAC ≤ (nativeACTrace S epochOf rho hn).time j)
    (hprefix : ∀ q < j, (nativeACTrace S epochOf rho hn).time q < max g 0 + 2 * E.ΔAC)
    (hFB : Goldilocks.Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt
      (fun t => {z | rho.key z ∉ rho.faultyAt t}))
      ((nativeTrace S epochOf rho hn).state y j).fg.F B) :
    ∃ k < j, (nativeACTrace S epochOf rho hn).AcceptAt y k B := by
  have hpos := E.ΔAC_pos
  have hbound : (nativeACTrace S epochOf rho hn).time j ≤ rho.horizon + 1 := by
    rw [nativeACTrace_time_eq]
    cases hl : (nativeTrace S epochOf rho hn).label j with
    | none => rw [nativeTrace_time_none S epochOf rho hn hl]
    | some c =>
      obtain ⟨i, off, e, he, _, ht, _, _⟩ := nativeTrace_time_event S epochOf rho hn hv hl
      rw [ht]
      exact ((hv.in_horizon _ (List.mem_of_getElem? he)).2).trans (by linarith)
  have hservice : max g 0 + E.ΔAC - 1 ≤ rho.horizon := by linarith
  obtain ⟨i, e, he, _, ht, p, hr, ho, hd⟩ :=
    nativeACTrace_acceptance_carrier S epochOf rho hn hv hac
  have hd' : decodeForward (S.params (pubOf E) hn)
      (Model.digests rho.hash (forwardObj (S.params (pubOf E) hn) x e.time p B))
      (forwardObj (S.params (pubOf E) hn) x e.time p B) =
        some (rho.ownKey (rho.key x), e.time, p, B) := by
    simpa only [Model.Run.ownKey, rho.key.symm_apply_apply] using hd
  have hrow : ¬ rho.log.fgAtt (forwardObj (S.params (pubOf E) hn) x e.time p B) := by
    change ¬ isFGAtt (forwardObj (S.params (pubOf E) hn) x e.time p B)
    simp only [forwardObj, isFGAtt, IsAttObj, not_false_eq_true]
  have hmax : max (max g 0) g = max g 0 := max_eq_left (le_max_left _ _)
  have hheld := hnet.msgs _ _ _ hr (ht ▸ hx) hrow (rho.key y) (max g 0)
    (ht ▸ ha.le) (hmax.symm ▸ hservice) (hmax.symm ▸ hservice)
    (hmax.symm ▸ (show rho.key y ∉ rho.faultyAt (max g 0 + E.ΔAC - 1) from
      fun hf => hy (rho.faultyAt_mono (by linarith) hf)))
    (hmax.symm ▸ (show rho.point.AwakeOnClosed (rho.key y) (max g 0)
        (max g 0 + E.ΔAC - 1) from
      fun u hlo hhi => hawake _ u hlo (hhi.trans hservice) hhi
        (fun hf => hy (rho.faultyAt_mono (by linarith) hf))))
  change rho.log.Held rho.point (rho.key y) _
    (max (max g 0) g + E.ΔAC - 1) at hheld
  rw [hmax] at hheld
  obtain ⟨_, _, Pb, _, hs, _⟩ := nativeACTrace_blocks S epochOf rho hn hv hx hac
  have hsrc : (stateAt S epochOf rho hn (rho.key x) (i + 1)).fg.tree ⊆
      (projectedTrace S epochOf rho hn).HonestBlocksAt
        (fun t => {z | rho.key z ∉ rho.faultyAt t}) := by
    intro C hC
    refine ⟨x, nativeCutMap S epochOf rho hn (i + 1), e.time,
      (hv.in_horizon _ (List.mem_of_getElem? he)).1, ?_, ?_, ?_⟩
    · intro q hq
      rw [projectedTrace_time]
      exact nativeTrace_time_before_post_event S epochOf rho hn hv he hq
    · change rho.key x ∉ rho.faultyAt e.time
      rw [ht]; exact hx
    · rw [projectedTrace_state, project_eq, nativeTrace_state_boundary]
      exact hC
  have hreader : ((nativeTrace S epochOf rho hn).state y j).fg.tree ⊆
      (projectedTrace S epochOf rho hn).HonestBlocksAt
        (fun t => {z | rho.key z ∉ rho.faultyAt t}) := by
    intro C hC
    refine ⟨y, j, max g 0 + 2 * E.ΔAC, ?_, ?_, hy, ?_⟩
    · have := le_max_right g (0 : Time); linarith
    · intro q hq
      rw [projectedTrace_time, ← nativeACTrace_time_eq]
      exact (hprefix q hq).le
    · rw [projectedTrace_state, project_eq]; exact hC
  obtain ⟨k, hk, hac', _⟩ := post_held_carrier_before_cut S epochOf rho hn hv
    (rho.key x) i he (show e.time < max g 0 + E.ΔAC by rw [ht]; linarith)
    ho hd' (by omega) (ht ▸ hx) hheld (by linarith)
    (show max g 0 + E.ΔAC ≤ (nativeACTrace S epochOf rho hn).time j by linarith)
    (projectedTrace_honest_blocks_coherent S epochOf rho hn hv hcol) hsrc hreader hFB
  exact ⟨k, hk, hac'⟩

end Consensus.Goldilocks.Dynasty.Simulation

end
