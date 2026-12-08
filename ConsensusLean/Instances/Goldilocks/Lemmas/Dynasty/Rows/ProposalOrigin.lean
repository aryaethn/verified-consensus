module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.DrivenProposal
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedDriven
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedBlockOrigin
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedDutiesCuts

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
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

omit [DecidableEq V] in
private theorem np_release (k : Model.Key (pubOf E))
    (nd : Model.Node
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)) cs :
    NoProposal (releaseCuts S epochOf rho hn k nd cs) := by
  induction cs generalizing nd with
  | nil => rw [releaseCuts_nil]; exact np_nil
  | cons c cs ih =>
    rw [releaseCuts_cons]
    split
    · exact np_append (np_recordOwn _ _ _) (ih _)
    · exact ih _

omit [DecidableEq V] in
private theorem np_duties (v : V)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (ds : List (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Duty)
    (hd : ∀ s hs, .propose s hs ∉ ds) : NoProposal (dutiesCuts S epochOf rho hn v nd ds) := by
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
        · exact np_release S epochOf rho hn _ _ _
      · exact np_nil
    · exact ih _ (fun s hs hm => hd s hs (List.mem_cons_of_mem _ hm))

omit [DecidableEq V] in
private theorem duties_proposal_source (v : V)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (ds : List (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Duty)
    (l : ACLabel (goldilocksNode (S.params (pubOf E) hn)))
    (hc : .ac l ∈ dutiesCuts S epochOf rho hn v nd ds) (hp : l.call = .proposal) :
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
        · exact (np_release S epochOf rho hn _ _ _ l hc hp).elim
      · cases hc
    · obtain ⟨pre, post, s, hs, hd, hsel⟩ := ih _ hc
      exact ⟨d :: pre, post, s, hs, by rw [hd]; rfl, hsel⟩

/-- Proposal labels cannot be manufactured by received objects or catch-up duties. -/
theorem nativeACTrace_proposal_tick_origin (hv : rho.ExecutionValid)
    {y : Fin (Fintype.card V)} {k : Nat}
    {l : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (hc : (nativeACTrace S epochOf rho hn).CallAt y k l) (hp : l.call = .proposal) :
    ∃ i t, rho.events[i]? = some (.tick (rho.key y) t) ∧
      nativeCutMap S epochOf rho hn i ≤ k ∧ k < nativeCutMap S epochOf rho hn (i + 1) ∧
      (nativeACTrace S epochOf rho hn).time k = t := by
  have hcn := (nativeACTrace_callAt S epochOf rho hn y k l).mp hc
  obtain ⟨i, j, e, he, hg, hk, hnode⟩ := nativeTrace_origin S epochOf rho hn hcn.2
  have hkey : e.node = rho.key y := by
    rw [← hcn.1, hnode]
    exact (rho.key.apply_symm_apply e.node).symm
  have hm := List.mem_of_getElem? hg
  cases e with
  | tick v t =>
    refine ⟨i, t, ?_, by omega, ?_, ?_⟩
    · simpa only [show v = rho.key y from hkey] using he
    · rw [nativeCutMap_succ, nativeEventAddresses_length S epochOf rho hn he]
      have := (List.getElem?_eq_some_iff.mp hg).1
      omega
    · rw [nativeACTrace_time_eq]
      exact timedCutsAt_clock S epochOf rho hn hv he rfl hm
  | restart v t =>
    dsimp only [Model.Event.node] at hm
    rw [timedCutsAt_restart S epochOf rho hn v i t he, restartCuts_eq] at hm
    simp only [Node.restart, Node.acCall, List.mem_map, List.mem_singleton] at hm
    obtain ⟨c, rfl, heq⟩ := hm
    have h := congrArg (fun z => match z.2 with | .ac l => l.call | _ => .restart) heq
    change ACInterface.Call.restart = l.call at h
    rw [hp] at h; cases h
  | deliver v o t =>
    dsimp only [Model.Event.node] at hm
    rw [timedCutsAt_deliver S epochOf rho hn v i t o he] at hm
    obtain ⟨c, hm, heq⟩ := List.mem_map.mp hm
    cases Prod.mk.inj heq |>.2
    rcases List.mem_append.mp hm with hm | hm
    · exact (np_visit _ _ _ _ l hm hp).elim
    · rw [dutiesGossipCuts_eq] at hm
      rcases List.mem_append.mp hm with hm | hm
      · apply (np_duties S epochOf rho hn v _ _ _ l hm hp).elim
        intro s hs hm
        have ht := (hv.in_horizon _ (List.mem_of_getElem? he)).1
        change ShapeDuty.propose s hs ∈ (skeleton (pubOf E) S.vote).deliverDuties t at hm
        have hd := Goldilocks.Simulation.deliverDuties_eq (E := E) S t ht
        change (skeleton (pubOf E) S.vote).deliverDuties t = _ at hd
        rw [hd] at hm
        change ShapeDuty.propose s hs ∈ ([.poll t.toNat] : List (ShapeDuty S.vote.Kind)) at hm
        simp only [List.mem_singleton, reduceCtorEq] at hm
      · exact (np_release S epochOf rho hn _ _ _ l hm hp).elim

/-- Every proposal call is attached to a positive slot's selected scheduled duty. -/
theorem nativeACTrace_proposal_scheduled (hv : rho.ExecutionValid)
    {y : Fin (Fintype.card V)} {k : Nat}
    {l : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (hc : (nativeACTrace S epochOf rho hn).CallAt y k l) (hp : l.call = .proposal) :
    ∃ (i s : Nat), 0 < s ∧
      rho.events[i]? = some (.tick (rho.key y) ((S.params (pubOf E) hn).ts s)) ∧
      y ∈ rho.sel (.proposer s) ∧
      (nativeACTrace S epochOf rho hn).time k = (S.params (pubOf E) hn).ts s := by
  obtain ⟨i, t, he, hlo, hhi, ht⟩ := nativeACTrace_proposal_tick_origin S epochOf rho hn hv hc hp
  have hcn := (nativeACTrace_callAt S epochOf rho hn y k l).mp hc
  obtain ⟨a, j, e, ha, hg, hk, hnode⟩ := nativeTrace_origin S epochOf rho hn hcn.2
  have hai : a = i := by
    have hlen := (List.getElem?_eq_some_iff.mp hg).1
    have hlast : k < nativeCutMap S epochOf rho hn (a + 1) := by
      rw [nativeCutMap_succ, nativeEventAddresses_length S epochOf rho hn ha]; omega
    rcases lt_trichotomy a i with h | h | h
    · have hm := nativeCutMap_mono S epochOf rho hn (Nat.succ_le_of_lt h)
      change nativeCutMap S epochOf rho hn (a + 1) ≤ nativeCutMap S epochOf rho hn i at hm
      omega
    · exact h
    · have hm := nativeCutMap_mono S epochOf rho hn (Nat.succ_le_of_lt h)
      change nativeCutMap S epochOf rho hn (i + 1) ≤ nativeCutMap S epochOf rho hn a at hm
      omega
  subst a
  cases ha.symm.trans he
  dsimp only [Model.Event.node] at hg
  have hm := List.mem_of_getElem? hg
  rw [timedCutsAt_tick S epochOf rho hn (rho.key y) i t he] at hm
  obtain ⟨c, hm, heq⟩ := List.mem_map.mp hm
  cases Prod.mk.inj heq |>.2
  rw [engineTickCuts_eq] at hm
  split at hm
  · rw [dutiesGossipCuts_eq] at hm
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨pre, post, s, hs, hd, hsel⟩ := duties_proposal_source S epochOf rho hn _ _ _ l hm hp
      obtain ⟨_, htime⟩ := scheduled_proposal_prefix_unique S epochOf hn t
        (hv.in_horizon _ (List.mem_of_getElem? he)).1 pre post s hs hd
      have hts : t = (S.params (pubOf E) hn).ts s :=
        htime.trans ((S.params (pubOf E) hn).slotTime_eq s)
      refine ⟨i, s, hs, hts ▸ he, ?_, ht.trans hts⟩
      simpa only [Model.Run.ownKey, rho.key.symm_apply_apply] using hsel
    · exact (np_release S epochOf rho hn _ _ _ l hm hp).elim
  · cases hm

/-- Same-time deliveries occur strictly after the actual proposal's engine event. -/
theorem projected_proposal_before_message (hv : rho.ExecutionValid)
    {y : Fin (Fintype.card V)} {i j : Nat}
    {l l' : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (hi : (projectedTrace S epochOf rho hn).projAC.CallAt y i l)
    (hj : (projectedTrace S epochOf rho hn).projAC.CallAt y j l')
    (hp : l'.call = .proposal)
    (ht : (projectedTrace S epochOf rho hn).projAC.time i =
      (projectedTrace S epochOf rho hn).projAC.time j)
    (hm : ∃ m, l.call = .message m) : j < i := by
  rw [projectedTrace_projAC] at hi hj ht
  obtain ⟨m, hm⟩ := hm
  obtain ⟨a, o, t, he, hlo, htime⟩ := nativeACTrace_message_origin S epochOf rho hn hv hi hm
  obtain ⟨b, u, hb, _, hhi, htime'⟩ := nativeACTrace_proposal_tick_origin S epochOf rho hn hv hj hp
  have htu : t = u := htime.symm.trans (ht.trans htime')
  have hba : b < a := by
    rcases lt_trichotomy b a with h | h | h
    · exact h
    · rw [h, he] at hb; cases hb
    · have horder := NodeAsChainShape.CanonicalTrace.keyLe_of_lt rho hv he hb h
      simp [Model.Event.keyLe, Model.Event.time, Model.Event.phase] at horder
      exact (lt_irrefl _ (htu ▸ horder)).elim
  have hmono := nativeCutMap_mono S epochOf rho hn (Nat.succ_le_of_lt hba)
  change nativeCutMap S epochOf rho hn (b + 1) ≤ nativeCutMap S epochOf rho hn a at hmono
  omega

private theorem tick_proposal_split (hv : rho.ExecutionValid) {v : V} {i s : Nat}
    (hs : 0 < s)
    (he : rho.events[i]? = some (.tick v ((S.params (pubOf E) hn).ts s)))
    (hsel : rho.ownKey v ∈ rho.sel (.proposer s)) :
    ∃ xs ys lp, engineTickCuts S epochOf rho hn v ((S.params (pubOf E) hn).ts s)
        (rho.stateBefore i v) = xs ++ .ac lp :: ys ∧
      lp.call = .proposal ∧ NoProposal xs ∧ NoProposal ys ∧
      (∀ l, .ac l ∈ xs → ∀ B, l.call ≠ .block B) ∧
      (∀ l, Cut.fg l ∉ xs) := by
  let t := (S.params (pubOf E) hn).ts s
  let clk : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
      E) :=
    ⟨(protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).clock
      (rho.stateBefore i v).st t (Model.mempool rho.inbox v t), (rho.stateBefore i v).seen⟩
  let pre := proposalPrefix S epochOf rho v i t
  let xs := dutiesCuts S epochOf rho hn v clk [.poll t.toNat, .poll t.toNat, .pollPropose t.toNat]
  have ht : 0 ≤ t := le_trans (Int.natCast_nonneg s)
    (Goldilocks.Simulation.le_slotTime (S.params (pubOf E) hn).toParams s)
  have hslot : (skeleton (pubOf E) S.vote).grid.slotAt? 0 t = some s :=
    (Goldilocks.Simulation.slotAt?_zero_iff _ _ _).mpr
      ((S.params (pubOf E) hn).slotTime_eq s |>.symm |>.trans
        (Goldilocks.Simulation.slotTime_eq S hn s))
  have hd : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).duties t =
      [.poll t.toNat, .poll t.toNat, .pollPropose t.toNat,
        .propose s hs, .poll t.toNat, .poll t.toNat] := by
    have hd := Goldilocks.Simulation.duties_eq (E := E) S t ht
    change (skeleton (pubOf E) S.vote).duties t = _ at hd ⊢
    rw [hd]
    dsimp only [Goldilocks.Simulation.dutiesInit]
    simp only [Skeleton.proposeAt, hslot, hs, dite_true]
    rfl
  have split : ∃ ys, engineTickCuts S epochOf rho hn v t (rho.stateBefore i v) =
      xs ++ .ac ⟨.proposal, (pre.st.1 hn).fg.toStore.toFrame, []⟩ :: ys ∧ NoProposal ys := by
    rw [engineTickCuts_eq, hv.tick_awake _ _ (List.mem_of_getElem? he),
      ite_eq_left rfl, dutiesGossipCuts_eq, hd]
    dsimp only
    change ∃ ys, dutiesCuts S epochOf rho hn v clk
      ([.poll t.toNat, .poll t.toNat, .pollPropose t.toNat] ++
        [.propose s hs, .poll t.toNat, .poll t.toNat]) ++ _ = xs ++ _ :: ys ∧ NoProposal ys
    rw (config := { transparency := .default })
      [dutiesCuts_append, ← proposalPrefix_eq,
      dutiesCuts_cons S epochOf rho hn v pre (.propose s hs),
      dutyCuts_eq S epochOf rho hn v pre (.propose s hs),
      ite_eq_left hsel, actCuts_propose, proposalCuts_eq]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    refine ⟨_, rfl, ?_⟩
    apply np_append (np_release S epochOf rho hn _ _ _)
      (np_append
        (np_duties S epochOf rho hn _ _ _ (by
          intro r hr hm
          change ShapeDuty.propose r hr ∈ [ShapeDuty.poll t.toNat, .poll t.toNat] at hm
          simp at hm)) (np_release S epochOf rho hn _ _ _))
  obtain ⟨ys, heq, hys⟩ := split
  refine ⟨xs, ys, _, heq, rfl, ?_, hys, ?_, ?_⟩
  · exact np_duties S epochOf rho hn _ _ _ (by
      intro r hr hm
      change ShapeDuty.propose r hr ∈
        [ShapeDuty.poll t.toNat, .poll t.toNat, .pollPropose t.toNat] at hm
      simp at hm)
  · intro l hl B hb
    have hx : xs = tickCuts
        ((rho.dutyStep v (rho.dutyStep v clk (.poll t.toNat)).1 (.poll t.toNat)).1.st.1 hn) :=
      leading_dutiesCuts S epochOf rho hn v clk t.toNat (engine_poll_selected S epochOf rho hv v)
        rfl (engine_outbox_due S epochOf rho hn hv v i).2
    rw [hx, tickCuts_eq] at hl
    split at hl
    · cases List.mem_singleton.mp hl
      cases hb
    · cases hl
  · exact leading_dutiesCuts_no_fg S epochOf rho hn hv v i t

private theorem split_proposal_before_block {sp : AC.ACParams}
    {xs ys : List (Cut (goldilocksNode sp))} {lp l l' : ACLabel (goldilocksNode sp)}
    {i j : Nat} {B : (goldilocksNode sp).Blk}
    (hp : lp.call = .proposal) (hx : NoProposal xs) (hy : NoProposal ys)
    (hxb : ∀ l, .ac l ∈ xs → ∀ B, l.call ≠ .block B)
    (hi : (xs ++ .ac lp :: ys)[i]? = some (.ac l))
    (hj : (xs ++ .ac lp :: ys)[j]? = some (.ac l'))
    (hb : l.call = .block B) (hp' : l'.call = .proposal) : j < i := by
  have hjx : j = xs.length := by
    rcases lt_trichotomy j xs.length with h | h | h
    · rw [List.getElem?_append_left h] at hj
      exact (hx l' (List.mem_of_getElem? hj) hp').elim
    · exact h
    · rw [List.getElem?_append_right (by omega)] at hj
      have hsub : j - xs.length = (j - xs.length - 1) + 1 := by omega
      rw [hsub, List.getElem?_cons_succ] at hj
      exact (hy l' (List.mem_of_getElem? hj) hp').elim
  rw [hjx]
  rcases lt_trichotomy i xs.length with h | h | h
  · rw [List.getElem?_append_left h] at hi
    exact (hxb l (List.mem_of_getElem? hi) B hb).elim
  · rw [h, List.getElem?_append_right (by omega), Nat.sub_self,
      List.getElem?_cons_zero, Option.some.injEq] at hi
    cases hi
    rw [hp] at hb
    cases hb
  · exact h

/-- A same-time native block handler follows the node's scheduled proposal call. -/
theorem projected_proposal_before_block (hv : rho.ExecutionValid)
    {y : Fin (Fintype.card V)} {i j : Nat}
    {l l' : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (hi : (projectedTrace S epochOf rho hn).projAC.CallAt y i l)
    (hj : (projectedTrace S epochOf rho hn).projAC.CallAt y j l')
    (hp : l'.call = .proposal)
    (ht : (projectedTrace S epochOf rho hn).projAC.time i =
      (projectedTrace S epochOf rho hn).projAC.time j)
    (hb : ∃ B, l.call = .block B) : j < i := by
  rw [projectedTrace_projAC] at hi hj ht
  obtain ⟨B, hb⟩ := hb
  have hin := (nativeACTrace_callAt S epochOf rho hn y i l).mp hi
  have hjn := (nativeACTrace_callAt S epochOf rho hn y j l').mp hj
  obtain ⟨a, p, e, ha, hia, hta, hna, hga⟩ := nativeTrace_time_event S epochOf rho hn hv hin.2
  obtain ⟨b, q, f, hf, hjb, htb, hnb, hgb⟩ := nativeTrace_time_event S epochOf rho hn hv hjn.2
  obtain ⟨c, s, hs, hc, hsel, hts⟩ := nativeACTrace_proposal_scheduled S epochOf rho hn hv hj hp
  simp only [nativeACTrace_time_eq] at ht hts
  have hfc : f = .tick (rho.key y) ((S.params (pubOf E) hn).ts s) := by
    have hnode : f.node = rho.key y := by
      apply rho.key.symm.injective
      simpa only [Model.Run.ownKey, rho.key.symm_apply_apply] using hnb.symm.trans hjn.1
    have htime : f.time = (S.params (pubOf E) hn).ts s := htb.symm.trans hts
    cases f with
    | tick v t => simp only [Model.Event.node, Model.Event.time] at hnode htime; subst v t; rfl
    | deliver v o t =>
      obtain ⟨d, u, hd, hlo, hhi, _⟩ := nativeACTrace_proposal_tick_origin S epochOf rho hn hv hj hp
      have hlen := (List.getElem?_eq_some_iff.mp hgb).1
      have hlast : j < nativeCutMap S epochOf rho hn (b + 1) := by
        rw [nativeCutMap_succ, nativeEventAddresses_length S epochOf rho hn hf]; omega
      have hbd : b = d := by
        rcases lt_trichotomy b d with h | h | h
        · have hm := nativeCutMap_mono S epochOf rho hn (Nat.succ_le_of_lt h)
          change nativeCutMap S epochOf rho hn (b + 1) ≤ nativeCutMap S epochOf rho hn d at hm
          omega
        · exact h
        · have hm := nativeCutMap_mono S epochOf rho hn (Nat.succ_le_of_lt h)
          change nativeCutMap S epochOf rho hn (d + 1) ≤ nativeCutMap S epochOf rho hn b at hm
          omega
      rw [hbd, hd] at hf; cases hf
    | restart v t =>
      dsimp only [Model.Event.node, Model.Event.time] at hgb
      rw [timedCutsAt_restart S epochOf rho hn v b t hf, restartCuts_eq] at hgb
      have hm := List.mem_of_getElem? hgb
      simp only [Node.restart, Node.acCall, List.mem_map, List.mem_singleton] at hm
      obtain ⟨c, rfl, heq⟩ := hm
      have h := congrArg (fun z => match z.2 with | .ac l => l.call | _ => .restart) heq
      change ACInterface.Call.restart = l'.call at h
      rw [hp] at h; cases h
  subst f
  have htime : e.time = (S.params (pubOf E) hn).ts s := by
    exact hta.symm.trans (ht.trans hts)
  have hnode : e.node = rho.key y := by
    apply rho.key.symm.injective
    simpa only [Model.Run.ownKey, rho.key.symm_apply_apply] using hna.symm.trans hin.1
  rcases lt_trichotomy b a with h | h | h
  · have hlen := (List.getElem?_eq_some_iff.mp hgb).1
    have hlast : j < nativeCutMap S epochOf rho hn (b + 1) := by
      rw [nativeCutMap_succ, nativeEventAddresses_length S epochOf rho hn hf]; omega
    have hm := nativeCutMap_mono S epochOf rho hn (Nat.succ_le_of_lt h)
    change nativeCutMap S epochOf rho hn (b + 1) ≤ nativeCutMap S epochOf rho hn a at hm
    omega
  · subst a
    cases ha.symm.trans hf
    dsimp only [Model.Event.node, Model.Event.time] at hga hgb
    rw [timedCutsAt_tick S epochOf rho hn _ _ _ hf, List.getElem?_map] at hga hgb
    obtain ⟨ca, hca, heqa⟩ := Option.map_eq_some_iff.mp hga
    obtain ⟨cb, hcb, heqb⟩ := Option.map_eq_some_iff.mp hgb
    have hca' : ca = .ac l := (Prod.mk.inj heqa).2
    have hcb' : cb = .ac l' := (Prod.mk.inj heqb).2
    rw [hca'] at hca
    rw [hcb'] at hcb
    obtain ⟨xs, ys, lp, heq, hlp, hx, hy, hxb, _⟩ := tick_proposal_split S epochOf rho hn hv hs hf
      (by simpa only [Model.Run.ownKey, rho.key.symm_apply_apply] using hsel)
    rw [heq] at hca hcb
    have := split_proposal_before_block hlp hx hy hxb hca hcb hb hp
    omega
  · have ho := NodeAsChainShape.CanonicalTrace.keyLe_of_lt rho hv ha hf h
    cases e with
    | deliver v o t =>
      simp only [Model.Event.keyLe, Model.Event.time, Model.Event.phase] at ho
      change t = _ at htime
      simp [htime] at ho
    | restart v t =>
      dsimp only [Model.Event.node, Model.Event.time] at hga
      rw [timedCutsAt_restart S epochOf rho hn v a t ha, restartCuts_eq] at hga
      have hm := List.mem_of_getElem? hga
      simp only [Node.restart, Node.acCall, List.mem_map, List.mem_singleton] at hm
      obtain ⟨c, rfl, heq⟩ := hm
      have he := congrArg (fun z => match z.2 with | .ac l => l.call | _ => .restart) heq
      change ACInterface.Call.restart = l.call at he
      rw [hb] at he; cases he
    | tick v t =>
      change v = rho.key y at hnode
      change t = _ at htime
      subst v t
      obtain ⟨_, ha'⟩ := List.getElem?_eq_some_iff.mp ha
      obtain ⟨_, hf'⟩ := List.getElem?_eq_some_iff.mp hf
      have := hv.nodup.getElem_inj_iff.mp (ha'.trans hf'.symm)
      omega

/-- Inside one scheduled tick, every FG block call follows its actual
proposal call. In particular, refused calls cannot precede own admission. -/
theorem nativeTrace_proposal_before_fg_block_same_event (hv : rho.ExecutionValid)
    {y : Fin (Fintype.card V)} {i j : Nat}
    {l : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    {B : Blk (S.params (pubOf E) hn)} {acc : Bool}
    (hi : (nativeTrace S epochOf rho hn).CallAt y i (.fg (.block B acc)))
    (hj : (nativeTrace S epochOf rho hn).CallAt y j (.ac l)) (hp : l.call = .proposal)
    (hevent : (nativeTrace S epochOf rho hn).event i = (nativeTrace S epochOf rho hn).event j) :
    j < i := by
  have hjac := (nativeACTrace_callAt S epochOf rho hn y j l).mpr hj
  obtain ⟨a, p, e, ha, hga, hia, _⟩ := nativeTrace_origin S epochOf rho hn hi.2
  obtain ⟨b, q, f, hb, hgb, hjb, _⟩ := nativeTrace_origin S epochOf rho hn hj.2
  have hat := nativeTrace_at S epochOf rho hn ha hga
  have hbt := nativeTrace_at S epochOf rho hn hb hgb
  have hab : a = b := by
    rw [hia, hjb, hat.2.2.1, hbt.2.2.1] at hevent
    exact (Nat.pair_eq_pair.mp hevent).1
  subst b
  cases ha.symm.trans hb
  obtain ⟨c, s, hs, hc, hsel, hts⟩ := nativeACTrace_proposal_scheduled S epochOf rho hn hv hjac hp
  obtain ⟨d, t, hd, hlo, hhi, _⟩ := nativeACTrace_proposal_tick_origin S epochOf rho hn hv hjac hp
  have hlast : j < nativeCutMap S epochOf rho hn (a + 1) := by
    rw [nativeCutMap_succ, nativeEventAddresses_length S epochOf rho hn ha]
    have := (List.getElem?_eq_some_iff.mp hgb).1
    omega
  have had : a = d := by
    rcases lt_trichotomy a d with h | h | h
    · have hm := nativeCutMap_mono S epochOf rho hn (Nat.succ_le_of_lt h)
      change nativeCutMap S epochOf rho hn (a + 1) ≤ nativeCutMap S epochOf rho hn d at hm
      omega
    · exact h
    · have hm := nativeCutMap_mono S epochOf rho hn (Nat.succ_le_of_lt h)
      change nativeCutMap S epochOf rho hn (d + 1) ≤ nativeCutMap S epochOf rho hn a at hm
      omega
  have heq : e = .tick (rho.key y) t := Option.some.inj (ha.symm.trans (had ▸ hd))
  subst e
  have htime := (hbt.2.1.symm.trans
    (by simpa only [nativeACTrace_time_eq, hjb] using hts))
  have ht : t = (S.params (pubOf E) hn).ts s := by
    have hclock := timedCutsAt_clock S epochOf rho hn hv ha rfl (List.mem_of_getElem? hgb)
    exact hclock.symm.trans htime
  rw [ht] at ha hga hgb
  simp only [Model.Event.node] at hga hgb
  rw [timedCutsAt_tick S epochOf rho hn _ _ _ ha, List.getElem?_map] at hga hgb
  obtain ⟨ca, hca, heqa⟩ := Option.map_eq_some_iff.mp hga
  obtain ⟨cb, hcb, heqb⟩ := Option.map_eq_some_iff.mp hgb
  have hca' : ca = .fg (.block B acc) := (Prod.mk.inj heqa).2
  have hcb' : cb = .ac l := (Prod.mk.inj heqb).2
  rw [hca'] at hca
  rw [hcb'] at hcb
  obtain ⟨xs, ys, lp, heq, hlp, hx, hy, _, hxfg⟩ :=
    tick_proposal_split S epochOf rho hn hv (v := rho.key y) (i := a) hs ha
      (by simpa only [Model.Run.ownKey, rho.key.symm_apply_apply] using hsel)
  rw [heq] at hca hcb
  have hqx : q = xs.length := by
    rcases lt_trichotomy q xs.length with h | h | h
    · rw [List.getElem?_append_left h] at hcb
      exact (hx l (List.mem_of_getElem? hcb) hp).elim
    · exact h
    · rw [List.getElem?_append_right (by omega)] at hcb
      have hsub : q - xs.length = (q - xs.length - 1) + 1 := by omega
      rw [hsub, List.getElem?_cons_succ] at hcb
      exact (hy l (List.mem_of_getElem? hcb) hp).elim
  have hpx : xs.length < p := by
    by_contra! h
    rcases h.lt_or_eq with h | h
    · rw [List.getElem?_append_left h] at hca
      exact hxfg _ (List.mem_of_getElem? hca)
    · rw [h, List.getElem?_append_right (by omega), Nat.sub_self,
        List.getElem?_cons_zero] at hca
      cases hca
  omega

/-- The native projection supplies the complete proposal-first field, with no window guard. -/
theorem projected_driven_proposal_first (hv : rho.ExecutionValid)
    {y : Fin (Fintype.card V)} {i j : Nat}
    {l l' : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (hi : (projectedTrace S epochOf rho hn).projAC.CallAt y i l)
    (hj : (projectedTrace S epochOf rho hn).projAC.CallAt y j l')
    (hp : l'.call = .proposal)
    (ht : (projectedTrace S epochOf rho hn).projAC.time i =
      (projectedTrace S epochOf rho hn).projAC.time j)
    (hc : (∃ m, l.call = .message m) ∨ ∃ B, l.call = .block B) : j < i := by
  exact hc.elim (projected_proposal_before_message S epochOf rho hn hv hi hj hp ht)
    (projected_proposal_before_block S epochOf rho hn hv hi hj hp ht)

end Consensus.Goldilocks.Dynasty
end
