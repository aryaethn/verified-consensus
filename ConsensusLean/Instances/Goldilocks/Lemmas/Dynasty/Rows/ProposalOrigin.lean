module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.DrivenProposal
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedDriven
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedBlockOrigin

public section
namespace Consensus.Goldilocks.Dynasty
open Shape Goldilocks.AsChainShape Blocks
open Consensus.Model (pubOf protoOf)
open Consensus.Goldilocks.Dynasty.Simulation

private def NoProposal {sp : AC.ACParams} (cs : List (Cut (goldilocksNode sp))) : Prop :=
  ∀ l, .ac l ∈ cs → l.call ≠ .proposal

private theorem np_append {sp : AC.ACParams} {xs ys : List (Cut (goldilocksNode sp))}
    (hx : NoProposal xs) (hy : NoProposal ys) : NoProposal (xs ++ ys) := by
  intro l hl
  exact (List.mem_append.mp hl).elim (hx l) (hy l)

private theorem np_nil {sp : AC.ACParams} : NoProposal ([] : List (Cut (goldilocksNode sp))) := by
  intro l hl; cases hl

private theorem np_fg {sp : AC.ACParams} (l : FGLabel sp.toParams (AC.Payload sp.n)) :
    NoProposal [.fg l] := by
  intro l' h; cases List.mem_singleton.mp h

private theorem np_ac {sp : AC.ACParams} (l : ACLabel (goldilocksNode sp))
    (h : l.call ≠ .proposal) : NoProposal [.ac l] := by
  intro l' hl; cases List.mem_singleton.mp hl; exact h

variable {sp : AC.ACParams} {R : Registry sp.n} {binding : VoteBinding}

private theorem np_block (self : Fin sp.n) (st : NodeState (goldilocksNode sp) R)
    (t : Time) (b : (goldilocksNode sp).Blk) :
    NoProposal (Node.onBlock AsChainShape.encodeAC self st t b).2 := by
  rcases Node.onBlock_cuts_cases AsChainShape.encodeAC self t st b with h | h | ⟨fg, _, _, h⟩
  · rw [h]; exact np_nil
  · rw [h]; exact np_fg _
  · rw [h]; exact np_append (np_fg _) (np_ac _ (by intro h; cases h))

private theorem np_attest (self : Fin sp.n) (st : NodeState (goldilocksNode sp) R)
    (b : (goldilocksNode sp).Blk) : NoProposal (Node.attest self st b).2 := by
  unfold Node.attest
  split <;> exact np_fg _

private theorem np_poll (release : Fin sp.n → Time → Bool)
    (st : AsChainShape.State sp R binding) : NoProposal (pollCuts release st) := by
  have admissions (as : List (FG.Att sp.n)) :
      NoProposal (admissionCuts as : List (Cut (goldilocksNode sp))) := by
    induction as with
    | nil => rw [admissionCuts_nil]; exact np_nil
    | cons a as ih => rw [admissionCuts_cons]; exact np_append (np_fg _) ih
  have update (st : AsChainShape.State sp R binding) : NoProposal (updateCuts st) := by
    rw [updateCuts_eq]
    apply np_append (np_ac _ (by intro h; cases h))
    split
    · exact np_nil
    · exact np_attest _ _ _
  have extra (st : AsChainShape.State sp R binding) :
      NoProposal (updateAdmissions release st) := by
    rw [updateAdmissions_eq]
    dsimp only
    split
    · exact np_nil
    · split
      · exact np_nil
      · split
        · exact np_fg _
        · exact np_nil
  rw [pollCuts_eq]
  apply np_append
  · split
    · exact admissions _
    · exact np_nil
  · dsimp only
    split
    · exact np_append (update _) (extra _)
    · exact np_nil

private theorem np_recordOwn (st : AsChainShape.State sp R binding)
    (o : Wire sp.n binding) hs : NoProposal (recordOwnCuts st o hs) := by
  rw [recordOwnCuts_eq]
  split
  · rw [recordBlockCuts_eq]
    split
    · exact np_block _ _ _ _
    · exact np_nil
  · exact np_nil

private theorem np_process (io : VoteAuth sp.n binding) hs
    (st : AsChainShape.State sp R binding) (o : Wire sp.n binding) :
    NoProposal (processOneCuts io hs st o) := by
  cases he : Goldilocks.NodeAsChainShape.canonEvent (wireCodec sp binding io) hs o with
  | none => rw [processOneCuts_none _ _ _ _ he]; exact np_nil
  | some e =>
    cases e with
    | block b => rw [processOneCuts_block _ _ _ _ _ he]; exact np_block _ _ _ _
    | message m =>
      rw [processOneCuts_message _ _ _ _ _ he]
      exact np_ac _ (by intro h; cases h)
    | attestation a => rw [processOneCuts_attestation _ _ _ _ _ he]; exact np_fg _
    | tick t due => rw [processOneCuts_tick _ _ _ _ _ _ he]; exact np_nil
    | restart => rw [processOneCuts_restart _ _ _ _ he]; exact np_nil

mutual
private theorem np_visit (io : VoteAuth sp.n binding) hs
    (st : AsChainShape.State sp R binding) (o : Wire sp.n binding) :
    NoProposal (visitCuts io hs st o) := by
  classical
  cases o with
  | mk a m cs =>
    rw [visitCuts_mk]
    dsimp only
    split
    · exact np_process _ _ _ _
    · exact np_append (np_process _ _ _ _) (np_visitList _ _ _ _)

private theorem np_visitList (io : VoteAuth sp.n binding) hs
    (st : AsChainShape.State sp R binding) (os : List (Wire sp.n binding)) :
    NoProposal (visitListCuts io hs st os) := by
  cases os with
  | nil => rw [visitListCuts_nil]; exact np_nil
  | cons o os => rw [visitListCuts_cons]; exact np_append (np_visit _ _ _ _) (np_visitList _ _ _ _)
end

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (P : ∀ n, Valset.FGPolicy n)
  (rho : Model.Run (compiled (AsChainShape.goldilocks S P)) E)
  (hn : 1 ≤ Fintype.card V)

omit [DecidableEq V] in
private theorem np_release (k : Model.Key (pubOf E))
    (nd : Model.Node (protoOf (compiled (AsChainShape.goldilocks S P)) E)) cs :
    NoProposal (releaseCuts S P rho hn k nd cs) := by
  induction cs generalizing nd with
  | nil => rw [releaseCuts_nil]; exact np_nil
  | cons c cs ih =>
    rw [releaseCuts_cons]
    split
    · exact np_append (np_recordOwn _ _ _) (ih _)
    · exact ih _

omit [DecidableEq V] in
private theorem np_duties (v : V)
    (nd : Model.Node (protoOf (compiled (AsChainShape.goldilocks S P)) E))
    (ds : List (protoOf (compiled (AsChainShape.goldilocks S P)) E).Duty)
    (hd : ∀ s hs, .propose s hs ∉ ds) : NoProposal (dutiesCuts S P rho hn v nd ds) := by
  induction ds generalizing nd with
  | nil => rw [dutiesCuts_nil]; exact np_nil
  | cons d ds ih =>
    rw [dutiesCuts_cons]
    apply np_append
    · rw [dutyCuts_eq]
      split
      · apply np_append
        · cases d with
          | propose s hs => exact (hd s hs List.mem_cons_self).elim
          | act s k => rw [actCuts_act]; exact np_nil
          | poll t => rw [actCuts_poll]; exact np_poll _ _
          | pollPropose t =>
            rw [actCuts_pollPropose, tickCuts_eq]
            split
            · exact np_ac _ (by intro h; cases h)
            · exact np_nil
        · exact np_release S P rho hn _ _ _
      · exact np_nil
    · exact ih _ (fun s hs hm => hd s hs (List.mem_cons_of_mem _ hm))

omit [DecidableEq V] in
private theorem duties_proposal_source (v : V)
    (nd : Model.Node (protoOf (compiled (AsChainShape.goldilocks S P)) E))
    (ds : List (protoOf (compiled (AsChainShape.goldilocks S P)) E).Duty)
    (l : ACLabel (goldilocksNode (S.params (pubOf E) hn)))
    (hc : .ac l ∈ dutiesCuts S P rho hn v nd ds) (hp : l.call = .proposal) :
    ∃ pre post s hs, ds = pre ++ .propose s hs :: post ∧
      rho.ownKey v ∈ rho.sel (.proposer s) := by
  induction ds generalizing nd with
  | nil => rw [dutiesCuts_nil] at hc; cases hc
  | cons d ds ih =>
    rw [dutiesCuts_cons] at hc
    rcases List.mem_append.mp hc with hc | hc
    · rw [dutyCuts_eq] at hc
      split at hc
      · rename_i hsel
        rcases List.mem_append.mp hc with hc | hc
        · cases d with
          | propose s hs => exact ⟨[], ds, s, hs, rfl, hsel⟩
          | act s k => rw [actCuts_act] at hc; cases hc
          | poll t => exact (np_poll _ _ l (by rwa [actCuts_poll] at hc) hp).elim
          | pollPropose t =>
            rw [actCuts_pollPropose, tickCuts_eq] at hc
            split at hc
            · have := List.mem_singleton.mp hc
              cases this
              cases hp
            · cases hc
        · exact (np_release S P rho hn _ _ _ l hc hp).elim
      · cases hc
    · obtain ⟨pre, post, s, hs, hd, hsel⟩ := ih _ hc
      exact ⟨d :: pre, post, s, hs, by rw [hd]; rfl, hsel⟩

/-- Proposal labels cannot be manufactured by received objects or catch-up duties. -/
theorem nativeACTrace_proposal_tick_origin (hv : rho.ExecutionValid)
    {y : Fin (Fintype.card V)} {k : Nat}
    {l : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (hc : (nativeACTrace S P rho hn).CallAt y k l) (hp : l.call = .proposal) :
    ∃ i t, rho.events[i]? = some (.tick (rho.key y) t) ∧
      nativeCutMap S P rho hn i ≤ k ∧ k < nativeCutMap S P rho hn (i + 1) ∧
      (nativeACTrace S P rho hn).time k = t := by
  have hcn := (nativeACTrace_callAt S P rho hn y k l).mp hc
  obtain ⟨i, j, e, he, hg, hk, hnode⟩ := nativeTrace_origin S P rho hn hcn.2
  have hkey : e.node = rho.key y := by
    rw [← hcn.1, hnode]
    exact (rho.key.apply_symm_apply e.node).symm
  have hm := List.mem_of_getElem? hg
  cases e with
  | tick v t =>
    refine ⟨i, t, ?_, by omega, ?_, ?_⟩
    · simpa only [show v = rho.key y from hkey] using he
    · rw [nativeCutMap_succ, nativeEventAddresses_length S P rho hn he]
      have := (List.getElem?_eq_some_iff.mp hg).1
      omega
    · rw [nativeACTrace_time_eq]
      exact timedCutsAt_clock S P rho hn hv he rfl hm
  | restart v t =>
    dsimp only [Model.Event.node] at hm
    rw [timedCutsAt_restart S P rho hn v i t he, restartCuts_eq] at hm
    simp only [Node.restart, Node.acCall, List.mem_map, List.mem_singleton] at hm
    obtain ⟨c, rfl, heq⟩ := hm
    have h := congrArg (fun z => match z.2 with | .ac l => l.call | _ => .restart) heq
    change ACInterface.Call.restart = l.call at h
    rw [hp] at h; cases h
  | deliver v o t =>
    dsimp only [Model.Event.node] at hm
    rw [timedCutsAt_deliver S P rho hn v i t o he] at hm
    obtain ⟨c, hm, heq⟩ := List.mem_map.mp hm
    cases Prod.mk.inj heq |>.2
    rcases List.mem_append.mp hm with hm | hm
    · exact (np_visit _ _ _ _ l hm hp).elim
    · rw [dutiesGossipCuts_eq] at hm
      rcases List.mem_append.mp hm with hm | hm
      · apply (np_duties S P rho hn v _ _ _ l hm hp).elim
        intro s hs hm
        have ht := (hv.in_horizon _ (List.mem_of_getElem? he)).1
        change ShapeDuty.propose s hs ∈ (skeleton (pubOf E) S.vote).deliverDuties t at hm
        have hd := Goldilocks.Simulation.deliverDuties_eq (E := E) S t ht
        change (skeleton (pubOf E) S.vote).deliverDuties t = _ at hd
        rw [hd] at hm
        change ShapeDuty.propose s hs ∈ ([.poll t.toNat] : List (ShapeDuty S.vote.Kind)) at hm
        simp only [List.mem_singleton, reduceCtorEq] at hm
      · exact (np_release S P rho hn _ _ _ l hm hp).elim

/-- Every proposal call is attached to a positive slot's selected scheduled duty. -/
theorem nativeACTrace_proposal_scheduled (hv : rho.ExecutionValid)
    {y : Fin (Fintype.card V)} {k : Nat}
    {l : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (hc : (nativeACTrace S P rho hn).CallAt y k l) (hp : l.call = .proposal) :
    ∃ (i s : Nat), 0 < s ∧
      rho.events[i]? = some (.tick (rho.key y) ((S.params (pubOf E) hn).ts s)) ∧
      y ∈ rho.sel (.proposer s) ∧
      (nativeACTrace S P rho hn).time k = (S.params (pubOf E) hn).ts s := by
  obtain ⟨i, t, he, hlo, hhi, ht⟩ := nativeACTrace_proposal_tick_origin S P rho hn hv hc hp
  have hcn := (nativeACTrace_callAt S P rho hn y k l).mp hc
  obtain ⟨a, j, e, ha, hg, hk, hnode⟩ := nativeTrace_origin S P rho hn hcn.2
  have hai : a = i := by
    have hlen := (List.getElem?_eq_some_iff.mp hg).1
    have hlast : k < nativeCutMap S P rho hn (a + 1) := by
      rw [nativeCutMap_succ, nativeEventAddresses_length S P rho hn ha]; omega
    rcases lt_trichotomy a i with h | h | h
    · have hm := nativeCutMap_mono S P rho hn (Nat.succ_le_of_lt h)
      change nativeCutMap S P rho hn (a + 1) ≤ nativeCutMap S P rho hn i at hm
      omega
    · exact h
    · have hm := nativeCutMap_mono S P rho hn (Nat.succ_le_of_lt h)
      change nativeCutMap S P rho hn (i + 1) ≤ nativeCutMap S P rho hn a at hm
      omega
  subst a
  cases ha.symm.trans he
  dsimp only [Model.Event.node] at hg
  have hm := List.mem_of_getElem? hg
  rw [timedCutsAt_tick S P rho hn (rho.key y) i t he] at hm
  obtain ⟨c, hm, heq⟩ := List.mem_map.mp hm
  cases Prod.mk.inj heq |>.2
  rw [engineTickCuts_eq] at hm
  split at hm
  · rw [dutiesGossipCuts_eq] at hm
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨pre, post, s, hs, hd, hsel⟩ := duties_proposal_source S P rho hn _ _ _ l hm hp
      obtain ⟨_, htime⟩ := scheduled_proposal_prefix_unique S P hn t
        (hv.in_horizon _ (List.mem_of_getElem? he)).1 pre post s hs hd
      have hts : t = (S.params (pubOf E) hn).ts s :=
        htime.trans ((S.params (pubOf E) hn).slotTime_eq s)
      refine ⟨i, s, hs, hts ▸ he, ?_, ht.trans hts⟩
      simpa only [Model.Run.ownKey, rho.key.symm_apply_apply] using hsel
    · exact (np_release S P rho hn _ _ _ l hm hp).elim
  · cases hm

/-- Same-time deliveries occur strictly after the actual proposal's engine event. -/
theorem projected_proposal_before_message (hv : rho.ExecutionValid)
    {y : Fin (Fintype.card V)} {i j : Nat}
    {l l' : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (hi : (projectedTrace S P rho hn).projAC.CallAt y i l)
    (hj : (projectedTrace S P rho hn).projAC.CallAt y j l')
    (hp : l'.call = .proposal)
    (ht : (projectedTrace S P rho hn).projAC.time i =
      (projectedTrace S P rho hn).projAC.time j)
    (hm : ∃ m, l.call = .message m) : j < i := by
  rw [projectedTrace_projAC] at hi hj ht
  obtain ⟨m, hm⟩ := hm
  obtain ⟨a, o, t, he, hlo, htime⟩ := nativeACTrace_message_origin S P rho hn hv hi hm
  obtain ⟨b, u, hb, _, hhi, htime'⟩ := nativeACTrace_proposal_tick_origin S P rho hn hv hj hp
  have htu : t = u := htime.symm.trans (ht.trans htime')
  have hba : b < a := by
    rcases lt_trichotomy b a with h | h | h
    · exact h
    · rw [h, he] at hb; cases hb
    · have horder := NodeAsChainShape.CanonicalTrace.keyLe_of_lt rho hv he hb h
      simp [Model.Event.keyLe, Model.Event.time, Model.Event.phase] at horder
      exact (lt_irrefl _ (htu ▸ horder)).elim
  have hmono := nativeCutMap_mono S P rho hn (Nat.succ_le_of_lt hba)
  change nativeCutMap S P rho hn (b + 1) ≤ nativeCutMap S P rho hn a at hmono
  omega

end Consensus.Goldilocks.Dynasty
end
