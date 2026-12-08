module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedRestart

public section

/-! # Restart origin in the native dynasty cut history -/

namespace Consensus.Goldilocks.Dynasty.Simulation

open Goldilocks.AsChainShape

private def NoRestart {P : Params} {A : NodeAC P} (cs : List (Cut A)) : Prop :=
  ∀ l : ACLabel A, .ac l ∈ cs → l.call ≠ .restart

private theorem noRestart_append {P : Params} {A : NodeAC P} {cs ds : List (Cut A)}
    (hc : NoRestart cs) (hd : NoRestart ds) : NoRestart (cs ++ ds) := by
  intro l hl
  rcases List.mem_append.mp hl with hl | hl
  · exact hc l hl
  · exact hd l hl

private theorem noRestart_nil {P : Params} {A : NodeAC P} : NoRestart ([] : List (Cut A)) := by
  intro l hl
  cases hl

private theorem noRestart_ac {P : Params} {A : NodeAC P} (l : ACLabel A)
    (h : l.call ≠ .restart) : NoRestart [.ac l] := by
  intro l' hl
  cases List.mem_singleton.mp hl
  exact h

private theorem noRestart_fg {P : Params} {A : NodeAC P} (l : FGLabel P A.Payload) :
    NoRestart [.fg l] := by
  intro l' hl
  cases List.mem_singleton.mp hl

private theorem noRestart_onBlock {P : Params} {A : NodeAC P} {R : Registry P.n}
    (encode : A.Payload → Nat) (self : Fin P.n) (st : NodeState A R) (t : Time) (b : A.Blk) :
    NoRestart (Node.onBlock encode self st t b).2 := by
  rcases Node.onBlock_cuts_cases encode self t st b with h | h | ⟨fg, _, _, h⟩
  · rw [h]; exact noRestart_nil
  · rw [h]; exact noRestart_fg _
  · rw [h]
    intro l hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with h | h
    · cases h
    · have he : l = _ := Cut.ac.inj h
      subst l
      intro h
      cases h

private theorem noRestart_attest {P : Params} {A : NodeAC P} {R : Registry P.n}
    (self : Fin P.n) (st : NodeState A R) (b : A.Blk) :
    NoRestart (Node.attest self st b).2 := by
  unfold Node.attest
  cases h : st.fg.toStore.attest st.record self b with
  | none => exact noRestart_fg _
  | some a => exact noRestart_fg _

variable {sp : AC.ACParams} {R : Registry sp.n} {binding : VoteBinding}

private theorem noRestart_tickCuts (st : AsChainShape.State sp R binding) :
    NoRestart (tickCuts st) := by
  classical
  rw [tickCuts_eq]
  split
  · exact noRestart_ac _ (by intro h; cases h)
  · exact noRestart_nil

private theorem noRestart_proposalCuts (st : AsChainShape.State sp R binding) :
    NoRestart (proposalCuts st) := by
  rw [proposalCuts_eq]
  exact noRestart_ac _ (by intro h; cases h)

private theorem noRestart_updateCuts (st : AsChainShape.State sp R binding) :
    NoRestart (updateCuts st) := by
  rw [updateCuts_eq]
  apply noRestart_append (noRestart_ac _ (by intro h; cases h))
  split
  · exact noRestart_nil
  · exact noRestart_attest _ _ _

private theorem noRestart_updateAdmissions (release : Fin sp.n → Time → Bool)
    (st : AsChainShape.State sp R binding) : NoRestart (updateAdmissions release st) := by
  rw [updateAdmissions_eq]
  dsimp only
  split
  · exact noRestart_nil
  · split
    · exact noRestart_nil
    · split
      · exact noRestart_fg _
      · exact noRestart_nil

private theorem noRestart_admissionCuts (as : List (FG.Att sp.n)) :
    NoRestart (admissionCuts as : List (Cut (goldilocksNode sp))) := by
  induction as with
  | nil => rw [admissionCuts_nil]; exact noRestart_nil
  | cons a as ih =>
    rw [admissionCuts_cons]
    exact noRestart_append (cs := [.fg (.attestation a)]) (noRestart_fg _) ih

private theorem noRestart_pollCuts (release : Fin sp.n → Time → Bool)
    (st : AsChainShape.State sp R binding) : NoRestart (pollCuts release st) := by
  classical
  rw [pollCuts_eq]
  apply noRestart_append
  · split
    · exact noRestart_admissionCuts _
    · exact noRestart_nil
  · dsimp only
    split
    · exact noRestart_append (noRestart_updateCuts _) (noRestart_updateAdmissions _ _)
    · exact noRestart_nil

private theorem noRestart_recordBlockCuts (st : AsChainShape.State sp R binding)
    (k : Fin sp.n) (h : Blocks.Header Info) (hs : List (Blocks.Header Info × Nat)) :
    NoRestart (recordBlockCuts st k h hs) := by
  rw [recordBlockCuts_eq]
  split
  · exact noRestart_onBlock _ _ _ _ _
  · exact noRestart_nil

private theorem noRestart_recordOwnCuts (st : AsChainShape.State sp R binding)
    (o : Wire sp.n binding) (hs : List (Blocks.Header Info × Nat)) :
    NoRestart (recordOwnCuts st o hs) := by
  rw [recordOwnCuts_eq]
  split
  · exact noRestart_recordBlockCuts _ _ _ _
  · exact noRestart_nil

private theorem noRestart_processOneCuts (io : VoteAuth sp.n binding)
    (hs : List (Blocks.Header Info × Nat)) (st : AsChainShape.State sp R binding)
    (o : Wire sp.n binding) : NoRestart (processOneCuts io hs st o) := by
  cases he : Goldilocks.NodeAsChainShape.canonEvent (wireCodec sp binding io) hs o with
  | none => rw [processOneCuts_none _ _ _ _ he]; exact noRestart_nil
  | some e =>
    cases e with
    | block b => rw [processOneCuts_block _ _ _ _ _ he]; exact noRestart_onBlock _ _ _ _ _
    | message m =>
      rw [processOneCuts_message _ _ _ _ _ he]
      exact noRestart_ac _ (by intro h; cases h)
    | attestation a => rw [processOneCuts_attestation _ _ _ _ _ he]; exact noRestart_fg _
    | tick x due => rw [processOneCuts_tick _ _ _ _ _ _ he]; exact noRestart_nil
    | restart => rw [processOneCuts_restart _ _ _ _ he]; exact noRestart_nil

mutual
private theorem noRestart_visitCuts (io : VoteAuth sp.n binding)
    (hs : List (Blocks.Header Info × Nat)) (st : AsChainShape.State sp R binding)
    (o : Wire sp.n binding) : NoRestart (visitCuts io hs st o) := by
  classical
  cases o with
  | mk a m cs =>
    rw [visitCuts_mk]
    dsimp only
    split
    · exact noRestart_processOneCuts _ _ _ _
    · exact noRestart_append (noRestart_processOneCuts _ _ _ _)
        (noRestart_visitListCuts _ _ _ cs)

private theorem noRestart_visitListCuts (io : VoteAuth sp.n binding)
    (hs : List (Blocks.Header Info × Nat)) (st : AsChainShape.State sp R binding)
    (os : List (Wire sp.n binding)) : NoRestart (visitListCuts io hs st os) := by
  cases os with
  | nil => rw [visitListCuts_nil]; exact noRestart_nil
  | cons o os =>
    rw [visitListCuts_cons]
    exact noRestart_append (noRestart_visitCuts _ _ _ o) (noRestart_visitListCuts _ _ _ os)
end

open Shape
open Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

omit [DecidableEq V] in
private theorem noRestart_actCuts
    (st : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).State)
    (d : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Duty) :
    NoRestart (actCuts S epochOf hn st d) := by
  cases d with
  | propose s hs => rw [actCuts_propose]; exact noRestart_proposalCuts _
  | act s k => rw [actCuts_act]; exact noRestart_nil
  | pollPropose t => rw [actCuts_pollPropose]; exact noRestart_tickCuts _
  | poll t => rw [actCuts_poll]; exact noRestart_pollCuts _ _

omit [DecidableEq V] in
private theorem noRestart_releaseCuts (k : Model.Key (pubOf E))
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (cs : List
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object) :
    NoRestart (releaseCuts S epochOf rho hn k nd cs) := by
  induction cs generalizing nd with
  | nil => rw [releaseCuts_nil]; exact noRestart_nil
  | cons c cs ih =>
    rw [releaseCuts_cons]
    split
    · exact noRestart_append (noRestart_recordOwnCuts _ _ _) (ih _)
    · exact ih _

omit [DecidableEq V] in
private theorem noRestart_dutyCuts (v : V)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (d : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Duty) :
    NoRestart (dutyCuts S epochOf rho hn v nd d) := by
  classical
  rw [dutyCuts_eq]
  split
  · exact noRestart_append (noRestart_actCuts S epochOf hn _ _) (noRestart_releaseCuts S epochOf rho
      hn _ _ _)
  · exact noRestart_nil

omit [DecidableEq V] in
private theorem noRestart_dutiesCuts (v : V)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (ds : List (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Duty) :
    NoRestart (dutiesCuts S epochOf rho hn v nd ds) := by
  induction ds generalizing nd with
  | nil => rw [dutiesCuts_nil]; exact noRestart_nil
  | cons d ds ih =>
    rw [dutiesCuts_cons]
    exact noRestart_append (noRestart_dutyCuts S epochOf rho hn _ _ _) (ih _)

omit [DecidableEq V] in
private theorem noRestart_dutiesGossipCuts (v : V) (t : Time)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (ds : List (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Duty) :
    NoRestart (dutiesGossipCuts S epochOf rho hn v t nd ds) := by
  rw [dutiesGossipCuts_eq]
  exact noRestart_append (noRestart_dutiesCuts S epochOf rho hn _ _ _)
    (noRestart_releaseCuts S epochOf rho hn _ _ _)

omit [DecidableEq V] in
private theorem noRestart_engineTickCuts (v : V) (t : Time)
    (nd : Model.Node
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)) :
    NoRestart (engineTickCuts S epochOf rho hn v t nd) := by
  rw [engineTickCuts_eq]
  split
  · exact noRestart_dutiesGossipCuts S epochOf rho hn _ _ _ _
  · exact noRestart_nil

omit [DecidableEq V] in
private theorem noRestart_engineDeliveryCuts (v : V) (t : Time)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (o : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object) :
    NoRestart (engineDeliveryCuts S epochOf rho hn v t nd o) := by
  rw [engineDeliveryCuts_eq]
  exact noRestart_append (noRestart_visitCuts _ _ _ _)
    (noRestart_dutiesGossipCuts S epochOf rho hn _ _ _ _)

/-- A restart label comes only from the actual restart event and is its
first cut. Ordinary duties, admissions and recursive receipt traversal do
not manufacture restart calls. -/
theorem nativeACTrace_restart_origin {y : Fin (Fintype.card V)} {k : Nat}
    (hr : (nativeACTrace S epochOf rho hn).RestartAt y k) :
    ∃ i t, rho.events[i]? = some (.restart (rho.key y) t) ∧
      k = nativeCutMap S epochOf rho hn i ∧ (nativeACTrace S epochOf rho hn).time k = t := by
  obtain ⟨l, hc, hl⟩ := hr
  have hcn := (nativeACTrace_callAt S epochOf rho hn y k l).mp hc
  obtain ⟨i, j, e, he, hg, hk, hnode⟩ := nativeTrace_origin S epochOf rho hn hcn.2
  have hkey : e.node = rho.key y := by
    rw [← hcn.1, hnode]
    exact (rho.key.apply_symm_apply e.node).symm
  cases e with
  | tick v t =>
    change (timedCutsAt S epochOf rho hn v i)[j]? = _ at hg
    rw [timedCutsAt_tick S epochOf rho hn v i t he] at hg
    obtain ⟨c, hm, hc'⟩ := List.mem_map.mp (List.mem_of_getElem? hg)
    cases Prod.mk.inj hc' |>.2
    exact (noRestart_engineTickCuts S epochOf rho hn _ _ _ l hm hl).elim
  | deliver v o t =>
    change (timedCutsAt S epochOf rho hn v i)[j]? = _ at hg
    rw [timedCutsAt_deliver S epochOf rho hn v i t o he] at hg
    obtain ⟨c, hm, hc'⟩ := List.mem_map.mp (List.mem_of_getElem? hg)
    cases Prod.mk.inj hc' |>.2
    have hnr := noRestart_engineDeliveryCuts S epochOf rho hn v t (rho.stateBefore i v) o
    rw [engineDeliveryCuts_eq] at hnr
    exact (hnr l hm hl).elim
  | restart v t =>
    change (timedCutsAt S epochOf rho hn v i)[j]? = _ at hg
    rw [timedCutsAt_restart S epochOf rho hn v i t he, restartCuts_eq] at hg
    have hj : j = 0 := by
      have hlen := (List.getElem?_eq_some_iff.mp hg).1
      change j < 1 at hlen
      omega
    have ht := (nativeACTrace_restart_at S epochOf rho hn he).2
    refine ⟨i, t, ?_, ?_, ?_⟩
    · simpa only [show v = rho.key y from hkey] using he
    · simpa only [hj, Nat.add_zero] using hk
    · simpa only [hk, hj, Nat.add_zero] using ht

/-- Any observed native restart has the sleep and earlier-call separation
required by the growing AC local-run contract. -/
theorem nativeACTrace_sleep_of_restart (hv : rho.ExecutionValid)
    {y : Fin (Fintype.card V)} {k : Nat}
    (hr : (nativeACTrace S epochOf rho hn).RestartAt y k) :
    ∃ u : Time, 0 ≤ u ∧ u < (nativeACTrace S epochOf rho hn).time k ∧
      ¬ (nativeACTrace S epochOf rho hn).awake y u ∧
      ∀ j < k, ∀ l, (nativeACTrace S epochOf rho hn).CallAt y j l →
        (nativeACTrace S epochOf rho hn).time j < u := by
  obtain ⟨i, t, he, rfl, _⟩ := nativeACTrace_restart_origin S epochOf rho hn hr
  exact nativeACTrace_sleep_at_restart S epochOf rho hn hv he

end Consensus.Goldilocks.Dynasty.Simulation

end
