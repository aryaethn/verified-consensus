module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockChain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextComparable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.StoreFacts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Provenance.Provenance
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Tree
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.CutStore
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.SeedCandidacy

/-! # The source of a logged healing report

The AC chooses in the payment-erased frame. The report contract names a
representative in the raw pre-call frame, not necessarily the erased beacon.
-/

public section

namespace Consensus.EpbsGoldilocks

/-- A PENDING candidate in the domain below an active fast lock is extended by the
actual report. It need not be a viable head, and the frame may change at other calls. -/
theorem toFG_extends_pending {sp : Goldilocks.AC.ACParams} {A : State sp.n} {Φ : Frame sp.n}
    {t : Time} {B : Beacon sp.n} (hB : B ∈ Φ.tree) (hfin : Φ.tree.Finite)
    (hkey : Set.InjOn (fun X : Beacon sp.n => X.root) Φ.tree)
    (hjoin : AC.joined sp (eraseState A) t) (hchain : AC.LockChain (eraseFrame Φ) A)
    (hdom : AC.domain sp (eraseState A) (eraseFrame Φ) (eraseFrame Φ).tree ⟨B.root,.pending⟩)
    (hlock : ∃ l ∈ AC.live sp (eraseState A) (eraseFrame Φ) t, l.fast ∧
      sp.slot t ≤ l.slot + 2 ∧ Extends (eraseFrame Φ) ⟨B.root,.pending⟩ l.target) :
    ∃ R ∈ Φ.tree, ((epbsAC sp).toFG A Φ t).2 = some (eraseBlock R) ∧ Φ.Anc B R := by
  classical
  let Ψ := eraseFrame Φ
  let S := eraseState A
  let b : Node := ⟨B.root,.pending⟩
  let p := fun x => AC.domain sp S Ψ Ψ.tree x ∧
    ∃ l ∈ AC.live sp S Ψ t, l.fast ∧ sp.slot t ≤ l.slot + 2 ∧ Extends Ψ x l.target
  have hroot : Set.InjOn (fun X : Beacon sp.n => X.root) Ψ.tree := by
    rintro _ ⟨X, hX, rfl⟩ _ ⟨Y, hY, rfl⟩ h
    exact congrArg eraseBlock (hkey hX hY h)
  have hfinite : Ψ.tree.Finite := hfin.image _
  have rooted (x : Node) (hx : p x) : ∃ X ∈ Ψ.tree, X.root = x.root := by
    obtain ⟨X, hX, hr, _⟩ := hx.1
    exact ⟨X, hX.1, hr⟩
  have hb : p b := ⟨hdom, hlock⟩
  obtain ⟨m, hm⟩ := Confirmation.deepest_exists hfinite hb rooted
  have hpm := (Confirmation.deepest_spec hm).1
  obtain ⟨l, hl, _, _, hbl⟩ := hlock
  obtain ⟨k, hk, _, _, hmk⟩ := hpm.2
  have hL : AC.LocksComparable Ψ (AC.live sp S Ψ t) :=
    AC.live_comparable_of_chain hroot (AC.lockChain_of_locks_eq (A := A) (B := S) rfl hchain)
  have hbm : Extends Ψ b m := Confirmation.extends_deepest hfinite hroot hm hb
    (AC.comparable_ancestors hroot
      ((AC.locksComparable_iff.mp hL) l hl k hk (AC.live_root hl) (AC.live_root hk)) hbl hmk)
  obtain ⟨E, hE, hEr, hBE⟩ := anc_of_extends hroot (B := eraseBlock B) (i := .pending)
    ⟨B, hB, rfl⟩ hbm
  have he : AC.beacon sp Ψ m = E := by
    have hs := Consensus.EpbsGoldilocks.AC.beacon_spec (sp := sp) (Φ := Ψ) (rooted m hpm)
    exact hroot hs.1 hE (hs.2.trans hEr.symm)
  obtain ⟨R, hR, hRe, hBR⟩ := anc_of_anc_erase hkey hB hBE
  refine ⟨R, hR, ?_, hBR⟩
  change (if AC.joined sp S t then (Confirmation.deepest Ψ p).map (AC.beacon sp Ψ) else none) = _
  rw [ite_eq_left hjoin, hm, Option.map_some, he, hRe]

/-- Read PENDING eligibility and the live lock in the report's frame, not the
regular update's frame. For an exact PENDING lock the viability witness suffices;
no FULL envelope or sample is needed. -/
theorem pending_live_of_viable_stored {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} {B : Beacon sp.n} {s expiry : Nat}
    (hfin : Φ.tree.Finite) (hkey : Set.InjOn (fun X : Beacon sp.n => X.root) Φ.tree)
    (hB : B ∈ Φ.viableTree Φ.tree) (hl : (⟨⟨B.root,.pending⟩,s,true,expiry⟩ : Lock) ∈ A.locks)
    (hexp : sp.slot t ≤ expiry) (hslot : sp.slot t ≤ s + 2) :
    let Ψ := eraseFrame Φ
    let b : Node := ⟨B.root,.pending⟩
    AC.domain sp (eraseState A) Ψ Ψ.tree b ∧
      ∃ l ∈ AC.live sp (eraseState A) Ψ t, l.fast ∧ sp.slot t ≤ l.slot + 2 ∧
        Extends Ψ b l.target := by
  intro Ψ b
  have hinj : Set.InjOn (fun X : Beacon sp.n => X.root) Ψ.tree := by
    rintro _ ⟨X, hX, rfl⟩ _ ⟨Y, hY, rfl⟩ h
    exact congrArg eraseBlock (hkey hX hY h)
  obtain ⟨hBt, hFB, W, hWt, hWv, hBW⟩ := hB
  have hBe : eraseBlock B ∈ Ψ.tree := ⟨B, hBt, rfl⟩
  have hv : eraseBlock B ∈ Ψ.viableTree Ψ.tree :=
    ⟨hBe, anc_erase hFB, eraseBlock W, ⟨W, hWt, rfl⟩, ⟨W, hWv, rfl⟩, anc_erase hBW⟩
  have hd : AC.domain sp (eraseState A) Ψ Ψ.tree b := ⟨eraseBlock B, hv, rfl, Or.inl rfl⟩
  obtain ⟨l, hmem, hs, hfast, _, hpath⟩ := AC.exists_live (t := t) (hfin.image _) hinj
    (show (⟨b,s,true,expiry⟩ : Lock) ∈ (eraseState A).locks from hl) hexp
    ⟨eraseBlock B, hBe, rfl⟩ hd Relation.ReflTransGen.refl
  exact ⟨hd, l, hmem, hfast, hs ▸ hslot, hpath⟩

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

/-- Read the selected descendant at this exact log index, without requiring FG to sign. -/
theorem report_entry_extends_pending
    {e : LogEntry (Family.params (Reads.atCut r y i))}
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y i)))}
    (he : (eventLog r y i)[p]? = some e) (hc : e.cut = .ac ℓ) (ht : ℓ.call = .toFG)
    (hB : B ∈ ℓ.frame.tree) (hf : ℓ.frame.tree.Finite)
    (hk : Set.InjOn (fun X : Beacon (Fintype.card V) => X.root) ℓ.frame.tree)
    (hU : ℓ.frame.tree ⊆ HonestBlocks r)
    (hready : let sp := Family.params (Reads.atCut r y i)
      let Ψ := eraseFrame ℓ.frame
      let A := eraseState e.acPre
      let t := evtTime r i
      let b : Node := ⟨B.root,.pending⟩
      AC.joined sp A t ∧ AC.LockChain Ψ e.acPre ∧ AC.domain sp A Ψ Ψ.tree b ∧
      ∃ l ∈ AC.live sp A Ψ t, l.fast ∧ sp.slot t ≤ l.slot + 2 ∧ Extends Ψ b l.target) :
    ∃ E R, ReportEntry r y i p ℓ.frame E ∧ R ∈ ℓ.frame.tree ∧ eraseBlock R = E ∧
      Goldilocks.Anc (HonestBlocks r) B R := by
  obtain ⟨hj, hchain, hd, hl⟩ := hready
  obtain ⟨R, hR, hreport, hBR⟩ := toFG_extends_pending hB hf hk hj hchain hd hl
  exact ⟨eraseBlock R, R, ⟨e, he, ℓ, hc, ht, rfl, hreport⟩, hR, rfl, hBR.mono hU⟩

open FGProjection.RunCuts in
private theorem reportStore_honestBlocks (hv : (epbsSystem ep V).Valid r)
    (hi : i < r.2.events.length) (hy : r.2.point.HonestAt y (evtTime r i)) :
    (fgBeforeCall r y i p).tree ⊆ HonestBlocks r := by
  intro C hC
  have htime {k : Nat} (hk : k < r.2.events.length) : evtTime r k = evTime r.2 k := by
    rw [evTime_of (List.getElem?_eq_getElem hk)]
    simp only [evtTime, Model.Run.cutTime, List.getElem?_eq_getElem hk]
  refine ⟨y, i+1, evtTime r i, hi, ?_, ?_, hy, (fgBeforeCall_tree_bounds y i p).2 hC⟩
  · rw [htime hi]; exact evTime_nonneg r.2 hv i
  · intro k hk
    rw [htime (by omega), htime hi]
    exact evTime_mono r.2 hv (by omega)

/-- A viable anchor in the replayed store, with its stored PENDING fast lock still
unexpired, supplies both the eligibility and report of the direct close branch. -/
theorem report_entry_of_viable_stored
    {e : LogEntry (Family.params (Reads.atCut r y i))}
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y i)))}
    (he : (eventLog r y i)[p]? = some e) (hc : e.cut = .ac ℓ) (ht : ℓ.call = .toFG)
    (hf : ℓ.frame = (fgBeforeCall r y i p).toFrame)
    (hv : (epbsSystem ep V).Valid r) (hy : r.2.point.HonestAt y (evtTime r i))
    (hB : B ∈ ℓ.frame.viableTree ℓ.frame.tree)
    {s expiry : Nat}
    (hl : (⟨⟨B.root, .pending⟩, s, true, expiry⟩ : Lock) ∈ e.acPre.locks) :
    let sp := Family.params (Reads.atCut r y i)
    let Ψ := eraseFrame ℓ.frame
    let A := eraseState e.acPre
    let t := evtTime r i
    let b : Node := ⟨B.root,.pending⟩
    sp.slot t ≤ expiry → sp.slot t ≤ s + 2 → AC.joined sp A t → AC.LockChain Ψ e.acPre →
    AC.domain sp A Ψ Ψ.tree b ∧
    (∃ l ∈ AC.live sp A Ψ t, l.fast ∧ sp.slot t ≤ l.slot + 2 ∧ Extends Ψ b l.target) ∧
    ∃ E R, ReportEntry r y i p ℓ.frame E ∧ R ∈ ℓ.frame.tree ∧ eraseBlock R = E ∧
      Goldilocks.Anc (HonestBlocks r) B R := by
  intro sp Ψ A t b hexp hslot hj hchain
  have hr := reachable_fgBeforeCall (r := r) y i p
  have hTree := Goldilocks.Store.accepted_tree _ _ _ _ hr
  have hfin : ℓ.frame.tree.Finite := hf ▸ hTree.1.subset (fun _ h => h.1)
  have hkey : Set.InjOn (fun X : Beacon sp.n => X.root) ℓ.frame.tree := by
    rw [hf]
    exact fun _ hX _ hY => hTree.2.1.1 hX.1 hY.1
  have hU : ℓ.frame.tree ⊆ HonestBlocks r := by
    rw [hf]
    have hi := (isCall_of_log_index (List.getElem?_eq_some_iff.mp he).1).1
    exact fun _ hC => reportStore_honestBlocks hv hi hy hC.1
  obtain ⟨hd, hlock⟩ := pending_live_of_viable_stored hfin hkey hB hl hexp hslot
  exact ⟨hd, hlock, report_entry_extends_pending he hc ht hB.1 hfin hkey hU ⟨hj, hchain, hd, hlock⟩⟩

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
    | forwarded | forward | messageForward => exact .nil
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

open Goldilocks in
/-- When a tight frame's justified entry is comparable with the anchor, either
the anchor is viable (possibly below a viable `J`) or the store crossed its next height. -/
private theorem close_viable_or_crossed {P : Goldilocks.Params} {ACP : Type} {genesis : ACP}
    {st : Store P ACP} {X : NodeBlock P ACP} (hr : st.Reachable genesis)
    (hX : X ∈ st.toFrame.tree)
    (hJ : st.hmax = st.hj + 1 → (st.σ X.root).h + 1 = st.hmax →
      Goldilocks.Compatible st.tree st.J X) :
    X ∈ st.toFrame.viableTree st.toFrame.tree ∨
      ∃ W ∈ st.tree, (st.σ X.root).h + 1 < (st.σ W.root).h := by
  obtain ⟨_, hJt, _, _, _, ⟨C, hC, hCh⟩, _⟩ :=
    Store.cache_invariants _ _ _ _ hr
  have finish {Y : NodeBlock P ACP} (hY : Y ∈ st.tree) (ha : st.Anc X Y) (hv : st.IsViable Y) :
      X ∈ st.toFrame.viableTree st.toFrame.tree :=
    ⟨hX, Anc.restrict .refl hX.2, Y, ⟨hY, hX.2.trans ha⟩, ⟨hY, hX.2.trans ha, hv⟩,
      Anc.restrict hX.2 ha⟩
  by_cases htop : st.hmax ≤ (st.σ X.root).h
  · exact Or.inl (finish hX.1 .refl (Or.inl htop))
  by_cases hlow : (st.σ X.root).h + 1 < st.hmax
  · exact Or.inr ⟨C, hC, hCh ▸ hlow⟩
  have hx : (st.σ X.root).h + 1 = st.hmax := by omega
  by_cases hgap : st.hj + 1 < st.hmax
  · exact Or.inl (finish hX.1 .refl (Or.inr ⟨hx, Or.inl hgap⟩))
  have htight : st.hmax = st.hj + 1 := by
    have := ProtocolBlocks.hj_lt_hmax_of_reachable hr
    omega
  rcases hJ htight hx with hJX | hXJ
  · exact Or.inl (finish hX.1 .refl (Or.inr ⟨hx, Or.inr hJX⟩))
  · have hJhigh := Healing.h_le_of_store_anc hr hXJ
    have hJv : st.IsViable st.J := by
      by_cases h : st.hmax ≤ (st.σ st.J.root).h
      · exact Or.inl h
      · exact Or.inr ⟨by omega, Or.inr .refl⟩
    exact Or.inl (finish hJt hXJ hJv)

open Goldilocks in
/-- Reverse-index a higher signature to its own report. The comparability input is
at the signed target (the FG entry), not at the beacon the AC reported. A strict
height inequality rules out the entry being below the anchor. -/
theorem report_of_higher_sign {x : V} {k : Nat} {a : Goldilocks.FG.Att (Fintype.card V)}
    (hclean : CleanRun r) (hx : r.2.point.HonestAt x (evtTime r k))
    (hy : r.2.point.HonestAt y (evtTime r i)) (hi : i < r.2.events.length)
    (hB : B ∈ (fgBeforeCall r y i p).tree) (hhigh : ((fgBeforeCall r y i p).σ B.root).h < a.h)
    (hs : SignAt r x k a)
    (hindex : SignAt r x k a → ∃ q Φ E,
      ReportEntry r x k q Φ E ∧ Φ = (fgBeforeCall r x k q).toFrame ∧
      let st := fgBeforeCall r x k q
      a.h = (st.σ (st.σ E.root).Th).h ∧ a.T = (st.σ (st.σ E.root).Th).Th)
    (hcmp : ∀ T ∈ HonestBlocks r, T.root = a.T → Goldilocks.Compatible (HonestBlocks r) B T) :
    ∃ q Φ E R, ReportEntry r x k q Φ E ∧ R ∈ Φ.tree ∧ eraseBlock R = E ∧
      B ∈ (fgBeforeCall r x k q).tree ∧ R ∈ (fgBeforeCall r x k q).tree ∧
      Goldilocks.Anc (HonestBlocks r) B R ∧
      ((fgBeforeCall r x k q).σ B.root).h < ((fgBeforeCall r x k q).σ R.root).h := by
  obtain ⟨q, Φ, E, hrep, hf, hh, hT⟩ := hindex hs
  obtain ⟨R, hR, hRe, _⟩ := report_in_frame q Φ E hrep
  let st := fgBeforeCall r x k q
  have hr := reachable_fgBeforeCall (r := r) x k q
  have hRt : R ∈ st.tree := (hf ▸ hR).1
  obtain ⟨⟨T, hTs, hTr, hTR, hTh, hTT⟩, _⟩ := Store.entry_state_of_source _ _ _ _ hr R hRt
  have hEr : E.root = R.root := calc
    E.root = (eraseBlock R).root := congrArg Block.root hRe.symm
    _ = R.root := rfl
  have hTr' : (st.σ E.root).Th = T.root := (congrArg (fun u => (st.σ u).Th) hEr).trans hTr.symm
  have haH : a.h = (st.σ T.root).h := hh.trans (congrArg (fun u => (st.σ u).h) hTr')
  have haT : a.T = T.root :=
    (hT.trans (congrArg (fun u => (st.σ u).Th) hTr')).trans (hTT.trans hTr.symm)
  have hk : k < r.2.events.length := by obtain ⟨_, hk, _, _, _⟩ := hs; exact hk
  have hU : st.tree ⊆ HonestBlocks r := reportStore_honestBlocks hclean.1 hk hx
  have hV : (fgBeforeCall r y i p).tree ⊆ HonestBlocks r := reportStore_honestBlocks hclean.1 hi hy
  have hcoh := FGProjection.RunCuts.held_coherent r hclean.1 hclean.2
    (S := HonestBlocks r) fun _ ⟨z, l, _, _, _, _, _, hz⟩ =>
      FGProjection.RunCuts.mem_heldBlocks.mpr ⟨z, l, hz⟩
  have hr' := reachable_fgBeforeCall (r := r) y i p
  have hne : B ≠ T := by
    intro he
    have hEq := ProtocolBlocks.σ_eq_of_mem hr' hr hcoh.1 hV hU hB (he.symm ▸ hTs)
    exact (lt_irrefl a.h) (by rwa [hEq, he, ← haH] at hhigh)
  rcases hcmp T (hU hTs) haT.symm with hBT | hTB
  · have hb := (Anc.mem (ProtocolBlocks.anc_of_anc_universe hr hcoh hU hBT hTs) hne).1
    have hEq := ProtocolBlocks.σ_eq_of_mem hr' hr hcoh.1 hV hU hB hb
    have hBR : (st.σ B.root).h < (st.σ R.root).h := by rwa [← hTh, ← haH, ← hEq]
    exact ⟨q, Φ, E, R, hrep, hR, hRe, hb, hRt, hBT.trans (Anc.mono hU hTR), hBR⟩
  · have hTB' := ProtocolBlocks.anc_of_anc_universe hr' hcoh hV hTB hB
    have hTt := (Anc.mem hTB' hne.symm).1
    have hEq := ProtocolBlocks.σ_eq_of_mem hr' hr hcoh.1 hV hU hTt hTs
    have hle := Healing.h_le_of_store_anc hr' hTB'
    rw [hEq, ← haH] at hle
    exact (not_le_of_gt hhigh hle).elim

open Goldilocks FGProjection.RunCuts in
/-- The high-frame fallback uses the row at successor height, not an arbitrary
signature carried by a higher beacon. The crossing only bounds its event by `i`. -/
theorem close_viable_or_higher_report {g a : Time} (hreset : IsReset r g a)
    (hclean : CleanRun r)
    (hfault : (r.2.point.faultCount r.2.horizon : ℚ) < (1 / 3 : ℚ) * Fintype.card V)
    (hcut : resetCut r g ≤ r.2.horizon) (hi : i < r.2.events.length)
    (hy : r.2.point.HonestAt y (evtTime r i))
    (hB : B ∈ (fgBeforeCall r y i p).toFrame.tree)
    (hhigh : resetHeight r g < ((fgBeforeCall r y i p).σ B.root).h + 1)
    (hJ : let st := fgBeforeCall r y i p
      st.hmax = st.hj + 1 → (st.σ B.root).h + 1 = st.hmax →
      Goldilocks.Compatible st.tree st.J B)
    (hindex : ∀ {x k row}, SignAt r x k row → ∃ q Φ E,
      ReportEntry r x k q Φ E ∧ Φ = (fgBeforeCall r x k q).toFrame ∧
      let st := fgBeforeCall r x k q
      row.h = (st.σ (st.σ E.root).Th).h ∧ row.T = (st.σ (st.σ E.root).Th).Th)
    (hcmp : ∀ {x k row}, r.2.point.HonestAt x r.2.horizon → a ≤ evtTime r k →
      SignAt r x k row → row.h = ((fgBeforeCall r y i p).σ B.root).h + 1 →
      ∀ T ∈ HonestBlocks r, T.root = row.T → Goldilocks.Compatible (HonestBlocks r) B T) :
    (let Φ := (fgBeforeCall r y i p).toFrame; B ∈ Φ.viableTree Φ.tree) ∨
    ∃ x k q Φ E R, k ≤ i ∧ r.2.point.HonestAt x (max (resetCut r g) (evtTime r k)) ∧
      ReportEntry r x k q Φ E ∧ R ∈ Φ.tree ∧ eraseBlock R = E ∧
      B ∈ (fgBeforeCall r x k q).tree ∧ R ∈ (fgBeforeCall r x k q).tree ∧
      Anc (HonestBlocks r) B R ∧
      ((fgBeforeCall r x k q).σ B.root).h < ((fgBeforeCall r x k q).σ R.root).h := by
  rcases close_viable_or_crossed (reachable_fgBeforeCall (r := r) y i p) hB hJ with hv | hW
  · exact Or.inl hv
  obtain ⟨W, hW, hcross⟩ := hW
  obtain ⟨-, -, row, -, hh, hx, k, hk, hs, hka⟩ :=
    high_crossing_signed_after_reset hreset hclean.1 hfault hcut hi hW hhigh hcross
  have hktime : evtTime r k ≤ r.2.horizon := by
    have he := List.getElem?_eq_getElem (hk.trans_lt hi)
    have eqTime : evtTime r k = evTime r.2 k := by
      rw [evTime_of he]
      simp only [evtTime, Model.Run.cutTime, he]
    exact eqTime.symm ▸ evTime_le_horizon r.2 hclean.1 k
  have hxmax : r.2.point.HonestAt (r.2.key row.val) (max (resetCut r g) (evtTime r k)) :=
    fun hf => hx (r.2.faultyAt_mono (max_le hcut hktime) hf)
  have hxk : r.2.point.HonestAt (r.2.key row.val) (evtTime r k) :=
    fun hf => hx (r.2.faultyAt_mono hktime hf)
  have hlt : ((fgBeforeCall r y i p).σ B.root).h < row.h := by omega
  obtain ⟨q, Φ, E, R, hrep, hR, hRe, hBt, hRt, hAnc, hHeight⟩ :=
    report_of_higher_sign hclean hxk hy hi hB.1 hlt hs hindex (hcmp hx hka hs hh)
  exact Or.inr ⟨_, k, q, Φ, E, R, hk, hxmax, hrep, hR, hRe, hBt, hRt, hAnc, hHeight⟩

end Consensus.EpbsGoldilocks

end
