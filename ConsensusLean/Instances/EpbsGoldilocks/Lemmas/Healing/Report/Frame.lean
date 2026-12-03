module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Tree

/-! # The source of a logged healing report

The AC chooses in the payment-erased frame. The report contract names a
representative in the raw pre-call frame, not necessarily the erased beacon.
-/

public section

namespace Consensus.EpbsGoldilocks

private theorem toFG_mem_erased_frame {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} {B : Beacon sp.n}
    (h : ((epbsAC sp).toFG A Φ t).2 = some B) :
    B ∈ (eraseFrame Φ).tree := by
  classical
  simp only [epbsAC] at h
  split at h
  · obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [Confirmation.deepest] at hx
    split at hx
    · rename_i hBest
      cases hx
      obtain ⟨W, hW, hRoot, _⟩ := hBest.choose_spec.1.1
      have hExists : ∃ C ∈ (eraseFrame Φ).tree, C.root = hBest.choose.root :=
        ⟨W, hW.1, hRoot⟩
      simp only [AC.beacon, dite_eq_left hExists]
      exact hExists.choose_spec.1
    · contradiction
  · contradiction

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]
  {r : (epbsSystem ep V).Run} {y : V} {i p : Nat}
  {Φ : Frame (Fintype.card V)} {B : Beacon (Fintype.card V)}

/-- A successful report in a rooted raw frame has a raw representative above its floor. -/
theorem report_entry_in_rooted_frame (hΦ : ∀ R ∈ Φ.tree, Φ.Anc Φ.F R)
    (h : ReportEntry r y i p Φ B) :
    ∃ R ∈ Φ.tree, eraseBlock R = B ∧ Φ.Anc Φ.F R := by
  obtain ⟨_, _, ℓ, _, _, rfl, hsrc⟩ := h
  obtain ⟨R, hR, hErase⟩ := toFG_mem_erased_frame hsrc
  exact ⟨R, hR, hErase, hΦ R hR⟩

private theorem toFrame_root_anc {P : Goldilocks.Params} {ACP : Type}
    (fg : Goldilocks.Store P ACP) {R : Goldilocks.NodeBlock P ACP} (hR : R ∈ fg.toFrame.tree) :
    fg.toFrame.Anc fg.toFrame.F R :=
  Goldilocks.Anc.restrict .refl hR.2

namespace CallLog

open Family
open Goldilocks (ACLabel)

variable {pp : Model.Public}

/-- Rootedness is local to the FG store of each AC cut (an FG block cut can precede it). -/
private def RootedAC {sp : Goldilocks.AC.ACParams} (es : List (LogEntry sp)) : Prop :=
  ∀ e ∈ es, ∀ ℓ, e.cut = .ac ℓ → ∀ R ∈ ℓ.frame.tree, ℓ.frame.Anc ℓ.frame.F R

private theorem RootedAC.nil {sp : Goldilocks.AC.ACParams} : RootedAC ([] : List (LogEntry sp)) :=
  fun _ h => (List.not_mem_nil h).elim

private theorem RootedAC.append {sp : Goldilocks.AC.ACParams} {es fs : List (LogEntry sp)}
    (he : RootedAC es) (hf : RootedAC fs) : RootedAC (es ++ fs) := by
  intro e h
  exact (List.mem_append.mp h).elim (he e) (hf e)

private theorem rooted_entries (L : Local ep pp) (o : Origin pp.n) (out)
    (h : ∀ ℓ : ACLabel (epbsAC (params L)), Goldilocks.Cut.ac ℓ ∈ out.2 →
      ∃ fg, ℓ.frame = Goldilocks.Store.toFrame fg) : RootedAC (entries L o out) := by
  intro e hm ℓ he R hR
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hm
  simp only at he
  subst c
  obtain ⟨fg, hfg⟩ := h ℓ hc
  rw [hfg] at hR ⊢
  exact toFrame_root_anc fg hR

private theorem rooted_onMessage (L : Local ep pp) (o : Origin pp.n) (m) :
    RootedAC (entries L o (Goldilocks.Node.onMessage L.key L.node L.time m)) := by
  apply rooted_entries
  simp only [Goldilocks.Node.onMessage, Goldilocks.Node.acCall, List.mem_singleton,
    Goldilocks.Cut.ac.injEq]
  intro ℓ h
  subst ℓ
  exact ⟨L.node.fg, rfl⟩

private theorem rooted_onBlock (L : Local ep pp) (o : Origin pp.n) (B) :
    RootedAC (entries L o (Goldilocks.Node.onBlock L.key L.node L.time B)) := by
  classical
  apply rooted_entries
  simp only [Goldilocks.Node.onBlock]
  split
  · intro _ h
    cases h
  · split
    · simp
    · rename_i fg _
      simp only [Goldilocks.Node.acCall, List.mem_cons, List.not_mem_nil, or_false,
        Goldilocks.Cut.ac.injEq, reduceCtorEq, false_or]
      intro ℓ h
      subst ℓ
      exact ⟨fg, rfl⟩

private theorem rooted_ingestLog (L : Local ep pp) (o : Wire.Object pp.n) (ds)
    (origin : Origin pp.n) : RootedAC (ingestLog L o ds origin).2 := by
  classical
  unfold ingestLog
  split; · exact .nil
  split; · exact .nil
  split; · exact .nil
  cases hm : o.msg with
  | data b =>
    cases b with
    | ac m =>
      dsimp only
      split
      · exact rooted_onMessage _ _ _
      · exact .nil
    | fg a =>
      dsimp only
      split
      · apply rooted_entries
        simp [Goldilocks.Node.onAttestation]
      · exact .nil
    | forwarded => exact .nil
  | item i =>
    dsimp only
    split
    · split
      · erw [apply_ite Prod.snd, ite_self]
        exact rooted_onBlock _ _ _
      · exact .nil
    · exact .nil

private theorem rooted_retryLog (k : Nat) (L : Local ep pp) : RootedAC (retryLog k L).2 := by
  induction k generalizing L with
  | zero => exact .nil
  | succ k ih =>
    unfold retryLog
    split
    · exact .nil
    · exact (rooted_ingestLog _ _ _ _).append (ih _)

private theorem RootedAC.foldLog {α β : Type} {sp : Goldilocks.AC.ACParams}
    {f : β → α → β × List (LogEntry sp)} (hf : ∀ b a, RootedAC (f b a).2)
    (b : β) (xs : List α) : RootedAC (CallLog.foldLog f b xs).2 := by
  suffices ∀ (start : β × List (LogEntry sp)), RootedAC start.2 →
      RootedAC (xs.foldl (fun u x => ((f u.1 x).1, u.2 ++ (f u.1 x).2)) start).2 from
    this (b, []) .nil
  induction xs with
  | nil => exact fun _ h => h
  | cons a xs ih => exact fun start h => ih _ (h.append (hf start.1 a))

private theorem rooted_processLog (L : Local ep pp) (o : Wire.Object pp.n) (ds)
    (origin : Origin pp.n) : RootedAC (processLog L o ds origin).2 := by
  unfold processLog
  apply RootedAC.foldLog
  intro u x
  exact (rooted_ingestLog u x ds origin).append (rooted_retryLog _ _)

private theorem rooted_recordOwnLog (L : Local ep pp) (o : Wire.Object pp.n) (ds d) :
    RootedAC (recordOwnLog L o ds d).2 := by
  classical
  unfold recordOwnLog
  dsimp only
  generalize ha : ingestLog (noteProposals L [o] ds) o ds (.own d o true) = a
  have h : RootedAC a.2 := ha ▸ rooted_ingestLog _ _ _ _
  generalize hb : retryLog (if L.atTick then 0 else (release a.1).pending.length) (release a.1) = b
  have hr : RootedAC b.2 := hb ▸ rooted_retryLog _ _
  split
  · rename_i e _
    by_cases hObs : e.signer = L.key ∧ Wire.authentic o (.envelope e) ∧
        ∃ B u, (B,u) ∈ b.1.node.ac.blocks ∧ e.Binds B id
    · rw [ite_eq_left hObs]
      exact (((h.append hr).append (rooted_onMessage b.1 _ _)).append (rooted_retryLog _ _))
    · rw [ite_eq_right hObs]
      exact h.append hr
  · exact h.append hr

private theorem rooted_actLog (L : Local ep pp) (d : Duty) : RootedAC (actLog L d).2 := by
  classical
  cases d with
  | retry => exact rooted_retryLog _ _
  | receive t =>
    simp only [actLog]
    apply RootedAC.foldLog
    exact fun _ _ => rooted_processLog _ _ _ _
  | tick t =>
    apply rooted_entries
    simp only [Goldilocks.Node.acCall, List.mem_singleton, Goldilocks.Cut.ac.injEq]
    rintro ℓ rfl
    exact ⟨L.node.fg, rfl⟩
  | propose s =>
    have h : RootedAC (entries L (.duty (.propose s))
        ((Goldilocks.Node.acProposal L.node L.time).1,
          [(Goldilocks.Node.acProposal L.node L.time).2.1])) := by
      apply rooted_entries
      simp only [Goldilocks.Node.acProposal, List.mem_singleton, Goldilocks.Cut.ac.injEq]
      rintro ℓ rfl
      exact ⟨L.node.fg, rfl⟩
    simp only [actLog]
    split <;> exact h
  | offer s => exact .nil
  | release => exact .nil
  | attest =>
    have h : RootedAC (entries L (.duty .attest)
        ((Goldilocks.Node.acToFG L.node L.time).1,
          [(Goldilocks.Node.acToFG L.node L.time).2.1])) := by
      apply rooted_entries
      simp only [Goldilocks.Node.acToFG, List.mem_singleton, Goldilocks.Cut.ac.injEq]
      rintro ℓ rfl
      exact ⟨L.node.fg, rfl⟩
    simp only [actLog]
    split
    · exact .nil
    · split
      · exact h
      · split <;> exact h.append (by simp [RootedAC])

variable {W : Type} [Fintype W] {E : Env W} (ρ : Model.Run (epbsFamily ep) E)

private theorem rooted_releaseAllLog (y : W) (d : Option Duty) (nd : EngineNode ep E) (cs) :
    RootedAC (releaseAllLog ρ y d nd cs).2 := by
  induction cs generalizing nd with
  | nil => exact .nil
  | cons c cs ih =>
    unfold releaseAllLog
    dsimp only
    split
    · exact (rooted_recordOwnLog _ _ _ _).append (ih _)
    · exact ih _

private theorem rooted_runDutiesLog (y : W) (nd : EngineNode ep E) (ds) :
    RootedAC (runDutiesLog ρ y nd ds).2 := by
  unfold runDutiesLog
  apply RootedAC.foldLog
  intro u d
  simp only [dutyStepLog]
  split
  · exact (rooted_actLog _ _).append (rooted_releaseAllLog ρ _ _ _ _)
  · exact .nil

private theorem rooted_eventLog (r : (epbsSystem ep V).Run) (y : V) (i : Nat) :
    RootedAC (eventLog r y i) := by
  classical
  unfold eventLog
  split
  · split
    · simp only [tickLog]
      split
      · exact (rooted_runDutiesLog r.2 _ _ _).append (rooted_releaseAllLog r.2 _ _ _ _)
      · exact .nil
    · exact .nil
  · split
    · exact (rooted_runDutiesLog r.2 _ _ _).append (rooted_releaseAllLog r.2 _ _ _ _)
    · exact .nil
  · split
    · apply rooted_entries
      simp only [Goldilocks.Node.restart, Goldilocks.Node.acCall, List.mem_singleton,
        Goldilocks.Cut.ac.injEq]
      rintro ℓ rfl
      exact ⟨_, rfl⟩
    · exact .nil
  · exact .nil

end CallLog

/-- Every actual report names a projected representative of a beacon above the floor of its
own pre-call frame; no assumptions on synchrony or honest quorum sizes are needed. -/
theorem report_in_frame : ReportInFrame r y i := by
  intro p Φ B h
  obtain ⟨e, he, ℓ, hcut, hcall, rfl, hsrc⟩ := h
  exact report_entry_in_rooted_frame
    (CallLog.rooted_eventLog r y i e (List.mem_of_getElem? he) ℓ hcut)
    ⟨e, he, ℓ, hcut, hcall, rfl, hsrc⟩

end Consensus.EpbsGoldilocks

end
