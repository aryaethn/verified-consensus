module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.Calls
import ConsensusLean.Lemmas.Model.Candidates

public section

/-! # PTC pool frames

The PTC analogue of `HeadFrame`'s `grow` and `admit` (HeadRelayFrame.lean): through a node's
local actions and call log, the PTC pool only grows, and every new entry is admitted by a logged
non-restart AC call that receives it (it was not held before and is held after), or emits it. At
the AC level a non-restart call adds only the received or emitted ballot, stamped at the call
(`AC.ptc_step`). -/

namespace Consensus.EpbsGoldilocks
namespace AC

variable {sp : Goldilocks.AC.ACParams}

private theorem optimistic_ptc' (A : State sp.n) (Φ : Frame sp.n) (t : Time) :
    (optimistic sp A Φ t).ptc = A.ptc := by
  classical
  unfold optimistic record
  dsimp only
  split <;> split_ifs <;> rfl

private theorem regular_ptc' (A : State sp.n) (Φ : Frame sp.n) (t : Time) (s : Nat) :
    (regular sp A Φ t s).ptc = A.ptc := by
  classical
  unfold regular record
  dsimp only
  split <;> (try split_ifs) <;> rfl

/-- A receipt adds to the PTC pool only the received ballot, stamped at the call, when no entry
of it was held. -/
private theorem receive_ptc (A : State sp.n) (t : Time) (m : Message sp.n) :
    (∀ x ∈ A.ptc, x ∈ (receive sp A t m).ptc) ∧
      ∀ x ∈ (receive sp A t m).ptc, x ∉ A.ptc →
        m = .ptc x.1 ∧ x.2 = t ∧ ¬ ∃ u, (x.1, u) ∈ A.ptc := by
  classical
  cases m with
  | ptc v =>
    change (∀ x ∈ A.ptc, x ∈ A.ptc.receive sp t (fun _ => True) v) ∧
      ∀ x ∈ A.ptc.receive sp t (fun _ => True) v, x ∉ A.ptc → _
    unfold Pool.receive
    dsimp only
    split_ifs with hc
    · refine ⟨fun x hx => List.mem_cons_of_mem _ hx, fun x hx hn => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · refine ⟨rfl, rfl, fun ⟨u, hu⟩ => hc.2.2.2.1 ?_⟩
        exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_, hu, rfl⟩, by simp⟩
      · exact absurd hx hn
    · exact ⟨fun x hx => hx, fun x hx hn => absurd hx hn⟩
  | head _ => exact ⟨fun x hx => hx, fun x hx hn => absurd hx hn⟩
  | bid _ =>
    dsimp only [receive]
    split <;> exact ⟨fun x hx => hx, fun x hx hn => absurd hx hn⟩
  | envelope _ =>
    dsimp only [receive]
    split <;> exact ⟨fun x hx => hx, fun x hx hn => absurd hx hn⟩
  | observation _ =>
    dsimp only [receive]
    split <;> exact ⟨fun x hx => hx, fun x hx hn => absurd hx hn⟩

private theorem tryHead_ptc (A : State sp.n) (Φ : Frame sp.n) (t : Time) (i : Fin sp.n) :
    (tryHead sp A Φ t i).1.ptc = A.ptc := by
  classical
  unfold tryHead
  dsimp only
  generalize hw : walk sp A Φ t false = w
  obtain ⟨U, H, d⟩ := w
  have hU : U.ptc = A.ptc := by
    rw [← show (walk sp A Φ t false).1.ptc = A.ptc from rfl, hw]
  split
  · rfl
  split
  · rfl
  split
  · exact hU
  rw [optimistic_ptc']
  exact hU

/-- **A non-restart AC call grows the PTC pool and adds only its received or emitted ballot**,
stamped at the call and not held before. -/
theorem ptc_step (A : State sp.n) (Φ : Frame sp.n) (t : Time) (i : Fin sp.n)
    (call : (epbsAC sp).Call) (hc : call ≠ .restart) :
    (∀ x ∈ A.ptc, x ∈ ((epbsAC sp).step i A Φ t call).1.ptc) ∧
      ∀ x ∈ ((epbsAC sp).step i A Φ t call).1.ptc, x ∉ A.ptc → x.2 = t ∧
        (¬ ∃ u, (x.1, u) ∈ A.ptc) ∧
        (call = .message (.ptc x.1) ∨
          ∃ em ∈ ((epbsAC sp).step i A Φ t call).2, em.msg = .ptc x.1) := by
  classical
  have hE : (eraseState A).ptc = A.ptc := rfl
  cases call with
  | tick =>
    change (∀ x ∈ A.ptc, x ∈ (tick sp (eraseState A) (eraseFrame Φ) t i).1.ptc) ∧
      ∀ x ∈ (tick sp (eraseState A) (eraseFrame Φ) t i).1.ptc, x ∉ A.ptc → x.2 = t ∧ _ ∧
        (_ ∨ ∃ em ∈ (tick sp (eraseState A) (eraseFrame Φ) t i).2, _)
    unfold tick
    dsimp only
    split
    · exact ⟨fun x hx => hx, fun x hx hn => absurd hx hn⟩
    split
    · rw [tryHead_ptc]; exact ⟨fun x hx => hx, fun x hx hn => absurd hx hn⟩
    split
    · have hU : (if sp.slot t = 0 then eraseState A else
          regular sp (eraseState A) (eraseFrame Φ) t (sp.slot t - 1)).ptc = A.ptc := by
        split
        · rfl
        · exact regular_ptc' _ _ _ _
      generalize (if sp.slot t = 0 then eraseState A else
        regular sp (eraseState A) (eraseFrame Φ) t (sp.slot t - 1)) = U at hU ⊢
      split
      · obtain ⟨hg, hn⟩ := receive_ptc {U with tallies :=
          (walk sp U (eraseFrame Φ) t false true).1.tallies} t
          (.ptc (payloadBallot i (sp.slot t) (walk sp U (eraseFrame Φ) t false true).2.2.head
            U.holds U.sampled id))
        refine ⟨fun x hx => hg x (by change x ∈ U.ptc; rw [hU]; exact hx), fun x hx hxn => ?_⟩
        obtain ⟨hm, ht, hnu⟩ := hn x hx (by change x ∉ U.ptc; rw [hU]; exact hxn)
        refine ⟨ht, fun ⟨u, hu⟩ => hnu ⟨u, by change _ ∈ U.ptc; rw [hU]; exact hu⟩,
          Or.inr ⟨_, List.mem_singleton_self _, ?_⟩⟩
        exact hm
      · rw [hU]; exact ⟨fun x hx => hx, fun x hx hn => absurd hx hn⟩
    · exact ⟨fun x hx => hx, fun x hx hn => absurd hx hn⟩
  | proposal =>
    have : ((epbsAC sp).step i A Φ t .proposal).1.ptc = A.ptc := by
      change (proposal sp (eraseState A) (eraseFrame Φ) t).1.ptc = A.ptc
      unfold proposal
      dsimp only
      split <;> rfl
    rw [this]; exact ⟨fun x hx => hx, fun x hx hn => absurd hx hn⟩
  | toFG => exact ⟨fun x hx => hx, fun x hx hn => absurd hx hn⟩
  | message m =>
    change (∀ x ∈ A.ptc, x ∈ (tryHead sp (optimistic sp (receive sp (eraseState A) t m)
      (eraseFrame Φ) t) (eraseFrame Φ) t i).1.ptc) ∧ ∀ x ∈ (tryHead sp (optimistic sp
        (receive sp (eraseState A) t m) (eraseFrame Φ) t) (eraseFrame Φ) t i).1.ptc, _
    rw [tryHead_ptc, optimistic_ptc']
    obtain ⟨hg, hn⟩ := receive_ptc (eraseState A) t m
    refine ⟨fun x hx => hg x (hE ▸ hx), fun x hx hxn => ?_⟩
    obtain ⟨hm, ht, hnu⟩ := hn x hx (hE ▸ hxn)
    exact ⟨ht, hnu, Or.inl (by rw [hm])⟩
  | block B =>
    have : ((epbsAC sp).step i A Φ t (.block B)).1.ptc = A.ptc := by
      change (tryHead sp (optimistic sp _ (eraseFrame Φ) t) (eraseFrame Φ) t i).1.ptc = A.ptc
      rw [tryHead_ptc, optimistic_ptc']
      split <;> rfl
    rw [this]; exact ⟨fun x hx => hx, fun x hx hn => absurd hx hn⟩
  | restart => exact absurd rfl hc

end AC

namespace Family

open AC Model Wire

variable {ep : EpbsParams} {p : Public}

/-- A logged AC call admits the PTC ballot `v`: it emits it, or, not a restart, it holds `v`
after and not before. -/
def PtcAdmit {sp : Goldilocks.AC.ACParams} (v : PtcVote sp.n) (e : LogEntry sp) : Prop :=
  ∃ ℓ, e.cut = .ac ℓ ∧ ((∃ em ∈ ℓ.emits, em.msg = .ptc v) ∨ (ℓ.call ≠ .restart ∧
    ¬ (∃ u, (v, u) ∈ e.acPre.ptc) ∧ ∃ u, (v, u) ∈ e.acPost.ptc))

theorem ptcAdmit_iff {sp : Goldilocks.AC.ACParams} {v : PtcVote sp.n} {e : LogEntry sp} :
    PtcAdmit v e ↔ ∃ ℓ, e.cut = .ac ℓ ∧ ((∃ em ∈ ℓ.emits, em.msg = .ptc v) ∨
      (ℓ.call ≠ .restart ∧ ¬ (∃ u, (v, u) ∈ e.acPre.ptc) ∧ ∃ u, (v, u) ∈ e.acPost.ptc)) :=
  Iff.rfl

/-- **PTC pool frame**: from `L` to `U` with log `log`, the PTC pool grows and every new entry is
admitted by a logged call. -/
structure PtcFrame (L U : Local ep p) (log : List (LogEntry (params L))) : Prop where
  pgrow : ∀ x ∈ L.node.ac.ptc, x ∈ U.node.ac.ptc
  padmit : ∀ x ∈ U.node.ac.ptc, x ∉ L.node.ac.ptc → ∃ e ∈ log, PtcAdmit x.1 e
  ppost : ∀ e ∈ log, ∀ x ∈ e.acPost.ptc, x ∈ U.node.ac.ptc

/-- The entries of a handler result whose AC state keeps the PTC pool post no new PTC entry. -/
theorem entries_post {L : Local ep p} {origin : Origin p.n}
    {r : Goldilocks.NodeState (epbsAC (params L)) × List (Goldilocks.Cut (epbsAC (params L)))}
    (hU : r.1.ac.ptc = L.node.ac.ptc) :
    ∀ e ∈ CallLog.entries L origin r, ∀ x ∈ e.acPost.ptc, x ∈ L.node.ac.ptc := by
  intro e he x hx
  obtain ⟨c, -, rfl⟩ := List.mem_map.mp he
  cases c with
  | fg _ => exact hx
  | ac _ => exact hU ▸ hx

/-- A change that keeps the PTC pool is a frame with any log posting no new PTC entry. -/
theorem PtcFrame.of_eq {L U : Local ep p} {log : List (LogEntry (params L))}
    (h : U.node.ac.ptc = L.node.ac.ptc)
    (hlog : ∀ e ∈ log, ∀ x ∈ e.acPost.ptc, x ∈ L.node.ac.ptc := by
      first
      | exact entries_post rfl
      | exact entries_post ‹_›
      | (intro e he; cases he; done)) : PtcFrame L U log :=
  ⟨fun _ hx => h ▸ hx, fun _ hx hn => absurd (h ▸ hx) hn, fun e he x hx => h ▸ hlog e he x hx⟩

theorem PtcFrame.append {L U W : Local ep p} {pre : List (LogEntry (params L))}
    {post : List (LogEntry (params U))} (h : PtcFrame L U pre) (k : PtcFrame U W post) :
    PtcFrame L W (pre ++ post) := by
  refine ⟨fun x hx => k.pgrow x (h.pgrow x hx), fun x hx hn => ?_, fun e he x hx => ?_⟩
  swap
  · rcases List.mem_append.mp he with he | he
    · exact k.pgrow x (h.ppost e he x hx)
    · exact k.ppost e he x hx
  by_cases hU : x ∈ U.node.ac.ptc
  · obtain ⟨e, he, hE⟩ := h.padmit x hU hn
    exact ⟨e, List.mem_append_left _ he, hE⟩
  · obtain ⟨e, he, hE⟩ := k.padmit x hx hU
    exact ⟨e, List.mem_append_right _ he, hE⟩

theorem PtcFrame.congr {L U U' : Local ep p} {log : List (LogEntry (params L))}
    (h : PtcFrame L U log) (hn : U'.node = U.node) : PtcFrame L U' log :=
  ⟨fun x hx => hn ▸ h.pgrow x hx, fun x hx hxn => h.padmit x (hn ▸ hx) hxn,
    fun e he x hx => hn ▸ h.ppost e he x hx⟩

theorem PtcFrame.pre {L M U : Local ep p} (hh : M.node.ac.ptc = L.node.ac.ptc)
    {log : List (LogEntry (params M))} (k : PtcFrame M U log) : PtcFrame L U log :=
  ⟨fun x hx => k.pgrow x (hh ▸ hx), fun x hx hn => k.padmit x hx (hh ▸ hn), k.ppost⟩

/-- An AC call other than a restart, after FG cuts `cs`. -/
theorem PtcFrame.acCall (L : Local ep p) (origin : Origin p.n)
    (nd : Goldilocks.NodeState (epbsAC (params L))) (hnd : nd.ac = L.node.ac) (τ : Time)
    (c : (epbsAC (params L)).Call) (hc : c ≠ .restart)
    (cs : List (Goldilocks.Cut (epbsAC (params L)))) :
    PtcFrame L (transition L ((Goldilocks.Node.acCall L.key nd τ c).1,
      cs ++ [(Goldilocks.Node.acCall L.key nd τ c).2]))
      (CallLog.entries L origin ((Goldilocks.Node.acCall L.key nd τ c).1,
        cs ++ [(Goldilocks.Node.acCall L.key nd τ c).2])) := by
  obtain ⟨hg, hn⟩ := ptc_step (sp := params L) nd.ac (Goldilocks.Node.frame nd) τ L.key c hc
  rw [hnd] at hg hn
  have hac : (transition L ((Goldilocks.Node.acCall L.key nd τ c).1,
      cs ++ [(Goldilocks.Node.acCall L.key nd τ c).2])).node.ac =
      ((epbsAC (params L)).step L.key nd.ac (Goldilocks.Node.frame nd) τ c).1 := rfl
  rw [hnd] at hac
  have hmem : (⟨origin, (Goldilocks.Node.acCall L.key nd τ c).2, L.node.ac,
      ((Goldilocks.Node.acCall L.key nd τ c).1).ac⟩ : LogEntry (params L)) ∈
      CallLog.entries L origin ((Goldilocks.Node.acCall L.key nd τ c).1,
        cs ++ [(Goldilocks.Node.acCall L.key nd τ c).2]) := by
    simp only [CallLog.entries, List.map_append, List.map_cons, List.map_nil]
    exact List.mem_append_right _ (List.mem_singleton_self _)
  refine ⟨fun x hx => hac ▸ hg x hx, fun x hx hxL => ?_, fun e he x hx => ?_⟩
  swap
  · simp only [CallLog.entries, List.map_append, List.map_cons, List.map_nil, List.mem_append,
      List.mem_singleton] at he
    rcases he with he | rfl
    · obtain ⟨y, -, rfl⟩ := List.mem_map.mp he
      cases y with
      | fg _ => exact hac ▸ hg x hx
      | ac _ => exact hx
    · exact hx
  have hx0 := hx
  rw [hac] at hx
  obtain ⟨-, hnu, hcase⟩ := hn x hx hxL
  refine ⟨_, hmem, _, rfl, ?_⟩
  rcases hcase with hcall | ⟨em, hem, hm⟩
  · exact Or.inr ⟨hc, hnu, x.2, hx0⟩
  · refine Or.inl ⟨em, ?_, hm⟩
    change em ∈ ((epbsAC (params L)).step L.key nd.ac (Goldilocks.Node.frame nd) τ c).2
    rw [hnd]; exact hem

private theorem PtcFrame.onBlock (L : Local ep p) (origin : Origin p.n) (B : Beacon p.n) :
    PtcFrame L (transition L (Goldilocks.Node.onBlock L.key L.node L.time B))
      (CallLog.entries L origin (Goldilocks.Node.onBlock L.key L.node L.time B)) := by
  unfold Goldilocks.Node.onBlock
  split
  · exact PtcFrame.of_eq rfl
  split
  · exact PtcFrame.of_eq rfl
  · rename_i fg' _
    exact PtcFrame.acCall L origin {L.node with fg := fg'} rfl L.time (.block B)
      (by intro h; cases h) [.fg (.block B true)]

private theorem PtcFrame.onMessage (L : Local ep p) (origin : Origin p.n) (m : Message p.n) :
    PtcFrame L (transition L (Goldilocks.Node.onMessage L.key L.node L.time m))
      (CallLog.entries L origin (Goldilocks.Node.onMessage L.key L.node L.time m)) :=
  PtcFrame.acCall L origin L.node rfl L.time (.message m) (by intro h; cases h) []

private theorem PtcFrame.ingest (L : Local ep p) (o : Object p.n) (ds) (origin : Origin p.n) :
    PtcFrame L (CallLog.ingestLog L o ds origin).1 (CallLog.ingestLog L o ds origin).2 := by
  classical
  unfold CallLog.ingestLog
  split
  · exact PtcFrame.of_eq rfl
  split
  · exact PtcFrame.of_eq rfl
  split
  · exact PtcFrame.of_eq rfl
  split
  · exact PtcFrame.of_eq rfl
  dsimp only
  split
  · rename_i m hm
    split
    · let M : Local ep p := {L with
        seen := o :: L.seen
        relay := if ∀ x, m ≠ .observation x then o :: L.relay else L.relay}
      exact PtcFrame.pre (L := L) (M := M) rfl ((PtcFrame.onMessage M origin m).congr rfl)
    · exact PtcFrame.of_eq rfl
  · split
    · refine PtcFrame.of_eq rfl fun e he x hx => ?_
      obtain ⟨c, -, rfl⟩ := List.mem_map.mp he
      cases c with
      | fg _ => exact hx
      | ac _ => exact hx
    · exact PtcFrame.of_eq rfl
  · exact PtcFrame.of_eq rfl
  · split <;> try exact PtcFrame.of_eq rfl
    split
    · rename_i i _ _ _ k s digest _ _ _
      let B := i.beacon ep.genesisRoot digest k
      let held := i.header.heads.held.filter fun v => v.slot + 1 = s
      let decl : Nat → Declaration p.n Node := Function.update L.node.ac.declarations B.root
        ⟨held, i.header.heads.support ∩ held⟩
      let M : Local ep p := {L with
        seen := o :: L.seen
        node := {L.node with ac := {L.node.ac with declarations := decl}}}
      have h := PtcFrame.pre (L := L) (M := M) rfl
        ((PtcFrame.onBlock M origin B).congr (U' := Family.publish M (some o) _) rfl)
      by_cases hc : (Family.publish M (some o)
          (Goldilocks.Node.onBlock M.key M.node M.time B)).node.fg.blocks
          B.root = some B
      · repeat erw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
        exact ⟨h.pgrow, h.padmit, h.ppost⟩
      · repeat erw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
        exact h
    · exact PtcFrame.of_eq rfl

private theorem PtcFrame.release (L : Local ep p) : PtcFrame L (Family.release L) [] :=
  PtcFrame.of_eq (by rw [(FGProjection.Calls.release_node L).1])

private theorem PtcFrame.retry (k : Nat) (L : Local ep p) :
    PtcFrame L (CallLog.retryLog k L).1 (CallLog.retryLog k L).2 := by
  classical
  induction k generalizing L with
  | zero => exact PtcFrame.of_eq rfl
  | succ k ih =>
    unfold CallLog.retryLog
    split
    · exact PtcFrame.of_eq rfl
    · rename_i e he
      let M := {L with pending := L.pending.erase e}
      let a := CallLog.ingestLog M e.1 e.2 (.retry e.1)
      exact PtcFrame.pre (L := L) (M := M) rfl
        ((PtcFrame.ingest M e.1 e.2 (.retry e.1)).append
          (PtcFrame.pre (L := a.1) (M := Family.release a.1)
            (by rw [(FGProjection.Calls.release_node a.1).1]) (ih (Family.release a.1))))

private theorem PtcFrame.fold {α β : Type} (state : β → Local ep p) (b : β)
    (f : β → α → β × List (LogEntry (params (state b))))
    (xs : List α) (hf : ∀ b, ∀ a ∈ xs, PtcFrame (state b) (state (f b a).1) (f b a).2) :
    PtcFrame (state b) (state (CallLog.foldLog f b xs).1) (CallLog.foldLog f b xs).2 := by
  let step := fun (u : β × _) a => let v := f u.1 a; (v.1, u.2 ++ v.2)
  suffices ∀ u, PtcFrame (state b) (state u.1) u.2 →
      PtcFrame (state b) (state (xs.foldl step u).1) (xs.foldl step u).2 from
    this (b, []) (PtcFrame.of_eq rfl)
  induction xs with
  | nil => intro u hu; exact hu
  | cons a xs ih =>
    intro u hu
    rw [List.foldl_cons]
    exact ih (fun b a ha => hf b a (List.mem_cons_of_mem _ ha)) (step u a)
      (hu.append (hf u.1 a List.mem_cons_self))

private theorem PtcFrame.process (L : Local ep p) (o : Object p.n) (ds) (origin : Origin p.n) :
    PtcFrame L (CallLog.processLog L o ds origin).1 (CallLog.processLog L o ds origin).2 := by
  unfold CallLog.processLog
  let M := Family.noteProposals L o.parts ds
  let f := fun (U : Local ep p) (x : Object p.n) =>
    let a := CallLog.ingestLog U x ds origin
    let b := Family.release a.1
    let c := CallLog.retryLog b.pending.length b
    (c.1, a.2 ++ c.2)
  have hf U x : PtcFrame U (f U x).1 (f U x).2 := by
    let a := CallLog.ingestLog U x ds origin
    let b := Family.release a.1
    exact (PtcFrame.ingest U x ds origin).append (PtcFrame.pre (L := a.1) (M := b)
      (by rw [(FGProjection.Calls.release_node a.1).1]) (PtcFrame.retry b.pending.length b))
  have h := PtcFrame.fold id M f o.parts.reverse fun U x _ => hf U x
  exact PtcFrame.pre (L := L) (M := M) rfl h

private theorem PtcFrame.recordOwn (L : Local ep p) (o : Object p.n) (ds) (d) :
    PtcFrame L (CallLog.recordOwnLog L o ds d).1 (CallLog.recordOwnLog L o ds d).2 := by
  classical
  let M := Family.noteProposals L [o] ds
  let a := CallLog.ingestLog M o ds (.own d o true)
  let b := Family.release a.1
  let c := CallLog.retryLog (if L.atTick then 0 else b.pending.length) b
  have h : PtcFrame L c.1 (a.2 ++ c.2) :=
    PtcFrame.pre (L := L) (M := M) rfl ((PtcFrame.ingest M o ds (.own d o true)).append
      (PtcFrame.pre (L := a.1) (M := b) (by rw [(FGProjection.Calls.release_node a.1).1])
        (PtcFrame.retry _ b)))
  unfold CallLog.recordOwnLog
  dsimp only
  split <;> try exact h
  rename_i e _
  by_cases he : e.signer = L.key ∧ authentic o (.envelope e) ∧
      (∃ B u, (B,u) ∈ c.1.node.ac.blocks ∧ e.Binds B id)
  · repeat erw [ite_eq_left_of_eq_true _ _ (eq_true he)]
    let result := Goldilocks.Node.onMessage c.1.key c.1.node c.1.time
      (.observation ⟨e.slot,e.root,e.payload⟩)
    let U := Family.publish c.1 none result
    have hs : PtcFrame c.1 U (CallLog.entries c.1 (.own d o false) result) :=
      (PtcFrame.acCall c.1 _ c.1.node rfl c.1.time _ (by intro h; cases h) []).congr rfl
    exact (h.append hs).append (PtcFrame.retry _ U)
  · repeat erw [ite_eq_right_of_eq_false _ _ (eq_false he)]
    exact h

private theorem proposal_ptc {sp : Goldilocks.AC.ACParams} (A : State sp.n) (Φ : Frame sp.n)
    (t : Time) : (AC.proposal sp (eraseState A) Φ t).1.ptc = A.ptc := by
  unfold AC.proposal
  dsimp only
  split <;> rfl

private theorem PtcFrame.act (L : Local ep p) (d : Duty) :
    PtcFrame L (CallLog.actLog L d).1.1 (CallLog.actLog L d).2 := by
  classical
  cases d with
  | retry =>
    have h := PtcFrame.retry L.pending.length L
    exact ⟨h.pgrow, h.padmit, h.ppost⟩
  | receive u =>
    let M := {L with time := u, inbox := []}
    let f := fun (U : Local ep p) (x : Object p.n × List (Item p.n × Nat)) =>
      CallLog.processLog U x.1 x.2 (.duty (.receive u))
    have h := PtcFrame.fold id M f L.inbox fun U x _ => PtcFrame.process U x.1 x.2 _
    have h1 := (PtcFrame.of_eq (L := L) (U := M) (log := []) rfl).append h
    exact ⟨h1.pgrow, h1.padmit, h1.ppost⟩
  | tick u =>
    have h := PtcFrame.acCall L (.duty (.tick u)) L.node rfl u .tick (by intro h; cases h) []
    exact ⟨h.pgrow, h.padmit, h.ppost⟩
  | propose s =>
    unfold CallLog.actLog
    dsimp only
    split <;> exact PtcFrame.of_eq (proposal_ptc _ _ _) (entries_post (proposal_ptc _ _ _))
  | offer s =>
    simp only [CallLog.actLog, Family.act]
    split <;> exact PtcFrame.of_eq rfl
  | release =>
    refine PtcFrame.of_eq ?_
    change (Family.release L).node.ac.ptc = L.node.ac.ptc
    rw [(FGProjection.Calls.release_node L).1]
  | attest =>
    unfold CallLog.actLog
    by_cases hp : ¬ (params L).toParams.IsPublic L.time
    · repeat erw [ite_eq_left_of_eq_true _ _ (eq_true hp)]
      exact PtcFrame.of_eq rfl
    · repeat erw [ite_eq_right_of_eq_false _ _ (eq_false hp)]
      dsimp only
      split
      · exact PtcFrame.of_eq rfl
      · split <;> refine PtcFrame.of_eq rfl fun e he => ?_ <;>
          rcases List.mem_append.mp he with he | he
        all_goals first
          | exact entries_post rfl e he
          | (obtain rfl := List.mem_singleton.mp he; exact fun x hx => hx)

section Engine

variable {W : Type} [Fintype W] {E : Env W} (ρ : Model.Run (epbsFamily ep) E)

private theorem PtcFrame.releaseAll (y : W) (d) (nd : CallLog.EngineNode ep E) (cs) :
    PtcFrame nd.st (CallLog.releaseAllLog ρ y d nd cs).1.1.st
      (CallLog.releaseAllLog ρ y d nd cs).2 := by
  induction cs generalizing nd with
  | nil => exact PtcFrame.of_eq rfl
  | cons c cs ih =>
    unfold CallLog.releaseAllLog
    dsimp only
    split
    · let a := CallLog.recordOwnLog nd.st c (digests (P := protoOf (epbsFamily ep) E) ρ.hash c) d
      exact (PtcFrame.recordOwn nd.st c _ d).append (ih ⟨a.1, nd.seen ++ [c]⟩)
    · exact ih nd

private theorem PtcFrame.dutyStep (y : W) (nd : CallLog.EngineNode ep E) (d : Duty) :
    PtcFrame nd.st (CallLog.dutyStepLog ρ y nd d).1.1.st (CallLog.dutyStepLog ρ y nd d).2 := by
  unfold CallLog.dutyStepLog
  dsimp only
  split
  · let a := CallLog.actLog nd.st d
    exact (PtcFrame.act nd.st d).append
      (PtcFrame.releaseAll ρ y (some d) ⟨a.1.1, nd.seen⟩ (ρ.signedCandidate y d a.1.2))
  · exact PtcFrame.of_eq rfl

private theorem PtcFrame.runDuties (y : W) (nd : CallLog.EngineNode ep E) (ds : List Duty) :
    PtcFrame nd.st (CallLog.runDutiesLog ρ y nd ds).1.1.st (CallLog.runDutiesLog ρ y nd ds).2 := by
  unfold CallLog.runDutiesLog
  let f (u : CallLog.EngineNode ep E × List (protoOf (epbsFamily ep) E).Object) d :=
    let a := CallLog.dutyStepLog ρ y u.1 d
    ((a.1.1, u.2 ++ a.1.2), a.2)
  exact PtcFrame.fold (fun u => u.1.st) (nd, []) f ds (fun u d _ => PtcFrame.dutyStep ρ y u.1 d)

/-- **A tick event's PTC frame.** -/
theorem PtcFrame.tick (y : W) (nd : CallLog.EngineNode ep E) (t : Time) :
    PtcFrame nd.st (CallLog.tickLog ρ nd y t).1.1.st (CallLog.tickLog ρ nd y t).2 := by
  unfold CallLog.tickLog
  dsimp only
  split
  · let P := protoOf (epbsFamily ep) E
    let start : CallLog.EngineNode ep E := ⟨P.clock nd.st t (mempool ρ.inbox y t), nd.seen⟩
    let a := CallLog.runDutiesLog ρ y start (P.duties t)
    exact ((PtcFrame.of_eq (L := nd.st) (U := start.st) (log := []) rfl).append
      (PtcFrame.runDuties ρ y start (P.duties t))).append
      (PtcFrame.releaseAll ρ y none a.1.1 (gossipCandidates P a.1.1.st t))
  · exact PtcFrame.of_eq rfl

/-- **A delivery event's PTC frame.** -/
theorem PtcFrame.deliver (y : W) (nd : CallLog.EngineNode ep E)
    (o : (protoOf (epbsFamily ep) E).Object) (t : Time) :
    PtcFrame nd.st (CallLog.deliverLog ρ nd y o t).1.1.st (CallLog.deliverLog ρ nd y o t).2 := by
  let P := protoOf (epbsFamily ep) E
  let start : CallLog.EngineNode ep E := ⟨P.process nd.st o (digests ρ.hash o), nd.seen ++ [o]⟩
  let a := CallLog.runDutiesLog ρ y start (P.deliverDuties t)
  exact PtcFrame.pre (L := nd.st) (M := start.st) rfl ((PtcFrame.runDuties ρ y start
    (P.deliverDuties t)).append
      (PtcFrame.releaseAll ρ y none a.1.1 (gossipCandidates P a.1.1.st t)))

end Engine

end Family

end Consensus.EpbsGoldilocks

end
