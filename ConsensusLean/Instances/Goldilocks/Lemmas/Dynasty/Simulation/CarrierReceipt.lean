module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.CarrierTraversal
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.CarrierAncestry
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.Coherence
public import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.Shape
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.CarrierIndex
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.NodeInventorySchedule

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Goldilocks.AsChainShape
open Goldilocks.Simulation

variable {sp : AC.ACParams} {R : Registry sp.n} {binding : VoteBinding}

theorem canonEvent_block_of_decode (io : VoteAuth sp.n binding) hs (B : Blk sp)
    (hb : decodeBlock sp hs (blockObj sp (binding := binding) B) = some B) :
    Goldilocks.NodeAsChainShape.canonEvent (wireCodec sp binding io) hs
      (blockObj sp B) = some (.block B) := by
  unfold Goldilocks.NodeAsChainShape.canonEvent
  have h : Goldilocks.NodeAsChainShape.decodeBlock (wireCodec sp binding io).decode
      (wireCodec sp binding io).carried (goldilocksNode sp).validPayload hs
      (blockObj sp B) = decodeBlock sp hs (blockObj sp B) := rfl
  rw [h, hb]

/-- Parent-first native receipt supplies the held chain under the consumer's
finalized-ancestry premise. Source stores retain their actual registry replay. -/
theorem forward_visit_held (io : VoteAuth sp.n binding) hs
    {acp₀ : AC.Payload sp.n} {U : Set (Blk sp)} (hU : Goldilocks.Coherent U)
    (B : Blk sp) :
    ∀ (A : Blk sp) (o : Wire sp.n binding) (st : AsChainShape.State sp R binding)
      (x : Fin sp.n) (t : Time) (p : Option (Wire sp.n binding)),
      decodeForward sp hs o = some (x, t, p, A) →
      Store.Reachable AsChainShape.encodeAC acp₀ st.fg →
      (NodeAsChainShape.visit (wireCodec sp binding io)
        (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st o).fg.tree ⊆ U →
      Goldilocks.Anc U
        (NodeAsChainShape.visit (wireCodec sp binding io)
          (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st o).fg.F B →
      t ≤ st.envelope.now → Goldilocks.Anc U A B →
      (∀ q tq pq C, Model.Obj.Contains o q →
        decodeForward sp hs q = some (x, tq, pq, C) →
        ∃ src : Store sp.toParams (AC.Payload sp.n) R,
          Store.Reachable AsChainShape.encodeAC acp₀ src ∧ src.tree ⊆ U ∧ C ∈ src.tree) →
      A ∈ (NodeAsChainShape.visit (wireCodec sp binding io)
        (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st o).fg.tree := by
  intro A
  induction hslot : A.slot using Nat.strong_induction_on generalizing A with
  | h n ih =>
    intro o st x t p hd hr hsub hFB htime hAB hsource
    obtain ⟨src, hrs, hsrc, hA⟩ := hsource o t p A (Model.Obj.Contains.refl _) hd
    have child (st' : AsChainShape.State sp R binding)
        (hr' : Store.Reachable AsChainShape.encodeAC acp₀ st'.fg)
        (hsub' : (NodeAsChainShape.visit (wireCodec sp binding io)
          (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st'
          (blockObj sp A)).fg.tree ⊆ U)
        (hFB' : Goldilocks.Anc U
          (NodeAsChainShape.visit (wireCodec sp binding io)
            (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st'
            (blockObj sp A)).fg.F B)
        (htime' : t ≤ st'.envelope.now) (H : Blk sp)
        (hH : H ∈ st'.fg.tree) (hp : A.parent = some H.root) :
        A ∈ (NodeAsChainShape.visit (wireCodec sp binding io)
          (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st'
          (blockObj sp A)).fg.tree := by
      have hlocal := (visit_tree_mono st' io hs (blockObj sp A)).trans hsub'
      have hF := ((visit_finalized_anc st' io hs (blockObj sp A) hr').mono hsub').trans hFB'
      rcases held_or_accepts_of_reader_anc hrs hr' hU hsrc hlocal hA hAB hF hp hH with
        hheld | ⟨post, ha⟩
      · exact visit_tree_mono st' io hs _ hheld
      · have ht := (decodeForward_child hd).2.trans htime'
        have hsl : A.slot ≤ sp.toParams.slotOf st'.envelope.now := by
          apply Nat.le_findGreatest _ ht
          have hcast := (le_slotTime sp.toParams A.slot).trans ht
          exact (Int.le_toNat (le_trans (Int.natCast_nonneg _) hcast)).2 hcast
        exact visit_block_mem st' io hs A
          (canonEvent_block_of_decode io hs A (decodeForward_child hd).1) hsl ha
    rcases decodeForward_parent_cases hd with ⟨hp, hg⟩ |
      ⟨parent, pt, pp, P, hp, hdec, hpar, _, hlt, hpt⟩
    · subst p
      have ho := forwardObj_of_decodeForward hs o x t none A hd
      rw [ho, visit_forward_genesis] at hsub hFB ⊢
      exact child st hr hsub hFB htime _ (genesis_held hr) hg
    · subst p
      have ho := forwardObj_of_decodeForward hs o x t (some parent) A hd
      have hc : Model.Obj.Contains o parent := by
        rw [ho]
        exact Model.Obj.Contains.step (by simp [forwardObj, Model.Obj.carried])
          (Model.Obj.Contains.refl _)
      obtain ⟨srcP, hrP, hsrcP, hP⟩ := hsource parent pt pp P hc hdec
      have hPB : Goldilocks.Anc U P B :=
        (Relation.ReflTransGen.single ⟨hsrcP hP, hsrc hA, hpar⟩).trans hAB
      rw [ho, visit_forward_parent] at hsub hFB ⊢
      let mid := NodeAsChainShape.visit (wireCodec sp binding io)
        (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st parent
      have hmid := visit_reachable io acp₀ st hs parent hr
      have hmidU := (visit_tree_mono mid io hs (blockObj sp A)).trans hsub
      have hmidF := ((visit_finalized_anc mid io hs (blockObj sp A) hmid).mono hsub).trans hFB
      have hnow := congrArg Prod.snd (visit_identity io hs st parent)
      change mid.envelope.now = st.envelope.now at hnow
      have hheld := ih P.slot (by omega) P rfl parent st x pt pp hdec hr hmidU hmidF
        ((hpt.trans htime)) hPB
        (fun q tq pq C hq hqd => hsource q tq pq C (hc.trans hq) hqd)
      exact child mid hmid hsub hFB (hnow.symm ▸ htime) P hheld hpar

/-- A fresh child delivered in an authenticated parent-first carrier has an
actual accepted native cut; held membership alone is not used as acceptance. -/
theorem forward_visit_accepts (io : VoteAuth sp.n binding) hs
    {acp₀ : AC.Payload sp.n} {U : Set (Blk sp)} (hU : Goldilocks.Coherent U)
    (B : Blk sp) (o : Wire sp.n binding) (st : AsChainShape.State sp R binding)
    (x : Fin sp.n) (t : Time) (p : Option (Wire sp.n binding))
    (hd : decodeForward sp hs o = some (x, t, p, B))
    (hr : Store.Reachable AsChainShape.encodeAC acp₀ st.fg)
    (hsub : (NodeAsChainShape.visit (wireCodec sp binding io)
      (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st o).fg.tree ⊆ U)
    (hFB : Goldilocks.Anc U
      (NodeAsChainShape.visit (wireCodec sp binding io)
        (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st o).fg.F B)
    (htime : t ≤ st.envelope.now) (hfresh : B ∉ st.fg.tree)
    (hsource : ∀ q tq pq C, Model.Obj.Contains o q →
      decodeForward sp hs q = some (x, tq, pq, C) →
      ∃ src : Store sp.toParams (AC.Payload sp.n) R,
        Store.Reachable AsChainShape.encodeAC acp₀ src ∧ src.tree ⊆ U ∧ C ∈ src.tree) :
    ∃ k : Nat, (visitCuts io hs st o)[k]? = some (.fg (.block B true)) := by
  have hb := forward_visit_held io hs hU B B o st x t p hd hr hsub hFB htime .refl hsource
  have hc := (visit_mem_origin st io hs o B hb).resolve_left hfresh
  exact List.mem_iff_getElem?.mp hc

open Shape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

/-- A carrier traversal's accepted child maps to the native indexed AC trace
inside the receipt event, strictly before a later reader and time bound. -/
theorem delivered_carrier_accepts_before {v : V} {i j : Nat} {u d : Time}
    {o : Wire (Fintype.card V) S.vote}
    (he : rho.events[i]? = some (.deliver v o u))
    (B : Blk (S.params (pubOf E) hn))
    (hk : ∃ k : Nat,
      (visitCuts (stateAt S epochOf rho hn v i).envelope.voteIO (Model.digests rho.hash o)
        (stateAt S epochOf rho hn v i) o)[k]? = some (.fg (.block B true)))
    (hij : i < j) (ht : (stateAt S epochOf rho hn v i).envelope.now < d) :
    ∃ a < nativeCutMap S epochOf rho hn j,
      (nativeACTrace S epochOf rho hn).AcceptAt (rho.ownKey v) a B ∧
      (nativeACTrace S epochOf rho hn).time a < d := by
  obtain ⟨k, hk⟩ := hk
  apply accepted_nativeACTrace_before S epochOf rho hn he (k := k) (t := _) _ hij ht
  change (timedCutsAt S epochOf rho hn v i)[k]? = some (_, .fg (.block B true))
  rw [timedCutsAt_deliver S epochOf rho hn v i u o he]
  simp only [List.getElem?_map]
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hk).1, hk]
  rfl

/-- A non-genesis block held at an engine cut came from an earlier native
acceptance on that node, not an arbitrary abstract store witness. -/
theorem held_accepted_before (v : V) (j : Nat)
    (B : Blk (S.params (pubOf E) hn))
    (hg : B.root ≠ (S.params (pubOf E) hn).genesisRoot)
    (hb : B ∈ (stateAt S epochOf rho hn v j).fg.tree) :
    ∃ i < j, ∃ (k : Nat) (t : Time),
      (timedCutsAt S epochOf rho hn v i)[k]? = some (t, .fg (.block B true)) := by
  induction j with
  | zero =>
    change (if B.root = S.genesisRoot then some _ else none) = some B at hb
    have hn' : B.root ≠ S.genesisRoot := hg
    simp only [hn', ↓reduceIte, reduceCtorEq] at hb
  | succ j ih =>
    have hmem : B ∈ ((timedCutsAt S epochOf rho hn v j).foldl
        (fun s tc => Node.cutPost AsChainShape.encodeAC (rho.ownKey v) tc.1 s tc.2)
        (stateAt S epochOf rho hn v j).node).fg.tree := by
      have he := timedMicroState_end S epochOf rho hn v j
      rw [timedMicroState_eq, List.take_length, timedNativeState_eq] at he
      rw [he]
      exact hb
    rcases timedFold_mem_origin (rho.ownKey v) _ _ B hmem with hp | ⟨t, ht⟩
    · obtain ⟨i, hi, k, t, hk⟩ := ih hp
      exact ⟨i, by omega, k, t, hk⟩
    · obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp ht
      exact ⟨j, by omega, k, t, hk⟩

/-- Already-held non-genesis children supply prior indexed acceptance before
the observation bound, closing the nonfresh branch of carrier receipt. -/
theorem held_nativeACTrace_before (hv : rho.ExecutionValid) {v : V} {j : Nat}
    {e : Model.Event V
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object}
    (he : rho.events[j]? = some e) {d : Time} (hd : e.time < d)
    (B : Blk (S.params (pubOf E) hn))
    (hg : B.root ≠ (S.params (pubOf E) hn).genesisRoot)
    (hb : B ∈ (stateAt S epochOf rho hn v j).fg.tree) :
    ∃ a < nativeCutMap S epochOf rho hn j,
      (nativeACTrace S epochOf rho hn).AcceptAt (rho.ownKey v) a B ∧
      (nativeACTrace S epochOf rho hn).time a < d := by
  obtain ⟨i, hij, k, t, hk⟩ := held_accepted_before S epochOf rho hn v j B hg hb
  cases hi : rho.events[i]? with
  | none =>
    rw [timedCutsAt_none S epochOf rho hn v hi] at hk
    cases hk
  | some f =>
    have hmem := List.mem_of_getElem? hk
    have hnode := timedCutsAt_node S epochOf rho hn hi hmem
    have hclock := timedCutsAt_clock S epochOf rho hn hv hi hnode hmem
    have horder := Goldilocks.NodeAsChainShape.CanonicalTrace.keyLe_of_lt rho hv hi he hij
    have htd : t < d := hclock.trans_le (horder.elim le_of_lt (fun h => h.1.le)) |>.trans_lt hd
    have hk' : (timedCutsAt S epochOf rho hn f.node i)[k]? = some (t, .fg (.block B true)) := by
      rwa [hnode]
    have h := accepted_nativeACTrace_before S epochOf rho hn hi hk' hij htd
    simpa only [hnode] using h

/-- Finality transport follows the actual engine history, including outages,
refused receipts and changes of the installed dynasty configuration. -/
theorem stateAt_finalized_anc (v : V) {i j : Nat} (hij : i ≤ j) :
    Goldilocks.Anc (stateAt S epochOf rho hn v j).fg.tree
      (stateAt S epochOf rho hn v i).fg.F (stateAt S epochOf rho hn v j).fg.F := by
  induction j, hij using Nat.le_induction with
  | base => exact .refl
  | succ j hij ih =>
    have h := timedFold_finalized_anc (rho.ownKey v)
      (stateAt S epochOf rho hn v j).node (timedCutsAt S epochOf rho hn v j)
      (engine_reachable S epochOf rho hn v j)
    have he := timedMicroState_end S epochOf rho hn v j
    rw [timedMicroState_eq, List.take_length, timedNativeState_eq] at he
    rw [he] at h
    exact (ih.mono (stateAt_tree_mono S epochOf rho hn v (Nat.le_succ j))).trans h

end Consensus.Goldilocks.Dynasty.Simulation

end
