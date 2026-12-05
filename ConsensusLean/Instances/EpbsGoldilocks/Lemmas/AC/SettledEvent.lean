module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.SettledSuffix
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.OwnHeadProvenance
import ConsensusLean.Lemmas.Model.Objects

/-! # Draining duties leave a final node

Retries and releases end quiet; a processed delivery ends quiet with every queued item blocked;
queued items stay of a slot at most the clock's. -/

public section

namespace Consensus.EpbsGoldilocks.Family

open Wire Model

variable {ep : EpbsParams} {p : Model.Public}

/-- **A retry from a quiet node ends quiet.** -/
theorem retry_quiet (k : Nat) {L : Local ep p} (hh : Headers L) (hq : QuietRelease L) :
    QuietRelease (retry k L) := by
  classical
  induction k generalizing L with
  | zero => exact hq
  | succ k ih =>
    simp only [retry]
    split
    · exact hq
    · rename_i e _
      have hh₀ : Headers {L with pending := L.pending.erase e} := hh.of_eq rfl rfl
      exact ih (hh₀.ingest e.1 e.2).release (release_step (hh₀.ingest e.1 e.2)).2.1

/-- **A processed object ends quiet with every queued item blocked.** -/
theorem process_final {L : Local ep p} (hh : Headers L) (o : Object p.n)
    (ds : List (Item p.n × Nat)) :
    QuietRelease (process L o ds) ∧
      ∀ e ∈ (process L o ds).pending, missingDependency (process L o ds) e.1 := by
  unfold process
  obtain ⟨l, x, hl⟩ : ∃ l x, o.parts.reverse = l ++ [x] := by
    rcases List.eq_nil_or_concat o.parts.reverse with h | ⟨l, x, h⟩
    · rw [Obj.parts_eq] at h; simp at h
    · exact ⟨l, x, by rw [h, List.concat_eq_append]⟩
  rw [hl, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hu : Headers (l.foldl (fun u x =>
      let v := release (ingest u x ds)
      retry v.pending.length v) (noteProposals L o.parts ds)) :=
    List.foldlRecOn (motive := Headers) _ _ (hh.of_eq rfl rfl)
      fun U hU x _ => ((hU.ingest x ds).release).retry _
  generalize l.foldl _ (noteProposals L o.parts ds) = u at hu ⊢
  have h1 := hu.ingest x ds
  exact ⟨retry_quiet _ h1.release (release_step h1).2.1, retry_all_missing _ le_rfl⟩

/-- Queued items of a slot at most the clock's stay so when the queue shrinks. -/
theorem PendSlot.of_sub {L U : Local ep p} (h : PendSlot L) (hs : U.pending ⊆ L.pending)
    (ht : U.time = L.time) : PendSlot U := by
  rw [pendSlot_iff] at h ⊢
  intro e he i hi
  rw [ht]
  exact h e (hs he) i hi

theorem ingest_pendSlot {L : Local ep p} (h : PendSlot L) (o : Object p.n)
    (ds : List (Item p.n × Nat)) : PendSlot (ingest L o ds) := by
  classical
  have ht : (ingest L o ds).time = L.time := (Prod.mk.inj (ingest_key_time L o ds)).2
  by_cases hm : missingDependency L o
  · rw [pendSlot_iff] at h ⊢
    rw [ht]
    unfold ingest
    by_cases hF : Forwarding o
    · simp only [hF, ↓reduceIte]; exact h
    by_cases hS : o ∈ L.seen
    · simp only [hF, hS, ↓reduceIte]; exact h
    by_cases hU : futureSlot L o
    · simp only [hF, hS, hU, ↓reduceIte]; exact h
    simp only [hF, hS, hU, hm, ↓reduceIte]
    intro e he i hi
    split at he
    · exact h e he i hi
    · rcases List.mem_append.mp he with he | he
      · exact h e he i hi
      · obtain rfl := List.mem_singleton.mp he
        by_contra hc
        exact hU (Or.inr (Or.inr ⟨i, hi, Nat.lt_of_not_le hc⟩))
  · exact h.of_sub (by rw [ingest_pending _ hm]) ht

theorem release_pendSlot {L : Local ep p} (h : PendSlot L) : PendSlot (release L) :=
  h.of_sub (by rw [release_pending]) (by
    rcases release_cases L with ⟨cs, h⟩ | ⟨B, u, cs, c, -, -, -, h⟩ <;> rw [h])

theorem retry_pendSlot (k : Nat) {L : Local ep p} (h : PendSlot L) : PendSlot (retry k L) := by
  classical
  induction k generalizing L with
  | zero => exact h
  | succ k ih =>
    simp only [retry]
    split
    · exact h
    · rename_i e _
      exact ih (release_pendSlot (ingest_pendSlot
        (h.of_sub (U := {L with pending := L.pending.erase e}) List.erase_subset rfl) e.1 e.2))

theorem process_pendSlot {L : Local ep p} (h : PendSlot L) (o : Object p.n)
    (ds : List (Item p.n × Nat)) : PendSlot (process L o ds) := by
  unfold process
  exact List.foldlRecOn (motive := PendSlot) _ _ (h.of_sub (fun _ h => h) rfl)
    fun U hU x _ => retry_pendSlot _ (release_pendSlot (ingest_pendSlot hU x ds))

theorem recordOwn_pendSlot {L : Local ep p} (h : PendSlot L) (o : Object p.n)
    (ds : List (Item p.n × Nat)) : PendSlot (recordOwn L o ds) := by
  have hU := retry_pendSlot (if L.atTick then 0 else
    (release (ingest (noteProposals L [o] ds) o ds)).pending.length)
    (release_pendSlot (ingest_pendSlot (h.of_sub (fun _ h => h) rfl : PendSlot
      (noteProposals L [o] ds)) o ds))
  unfold recordOwn
  dsimp only
  generalize retry _ _ = U at hU ⊢
  split
  · split
    · exact retry_pendSlot _ (hU.of_sub (fun _ h => h) rfl)
    · exact hU
  · exact hU

/-- A candidate from a draining duty: safe, or a forwarding body. -/
def DrainCand (L : Local ep p) (m : Model.Msg (Item p.n) (Body p.n)) : Prop :=
  CandOK L m ∨ (∃ t, m = .data (.forward t)) ∨ ∃ t m', m = .data (.messageForward t m')

theorem drainCand_iff {L : Local ep p} {m : Model.Msg (Item p.n) (Body p.n)} : DrainCand L m ↔
    CandOK L m ∨ (∃ t, m = .data (.forward t)) ∨ ∃ t m', m = .data (.messageForward t m') :=
  Iff.rfl

/-- A signed or unsigned object whose message is a drained candidate is safe on a final node. -/
theorem DrainCand.finalCand {L : Local ep p} {o : Object p.n} (h : DrainCand L o.msg) :
    FinalCand L o := by
  rw [finalCand_iff]
  rcases drainCand_iff.mp h with h | ⟨t, h⟩ | ⟨t, m, h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨t, Or.inl h⟩)
  · exact Or.inr (Or.inl ⟨t, Or.inr ⟨m, h⟩⟩)

/-- The node's queue status reads only the node. -/
theorem missing_of_node {L U : Local ep p} (hn : U.node = L.node) (o : Object p.n) :
    missingDependency U o ↔ missingDependency L o := by
  unfold missingDependency
  rw [hn]
  constructor <;> rintro ⟨i, hi, hm⟩ <;> refine ⟨i, hi, ?_⟩ <;> revert hm <;>
    cases L.node.fg.blocks (parentRoot ep.genesisRoot i.parent) <;> exact id

/-- **A drain of a good, quiet node with blocked queue leaves a final node** whose drained
candidates are safe. -/
theorem drain_final {s : Nat} {U : Local ep p} (hg : Good U) (hq : QuietRelease U)
    (hp : U.atTick = false → PendOK U ∧ PendSlot U) (hh : Headers U)
    (hs : (params U).slot U.time = s) (hn : AC.NodeChain (sp := params U) U.node)
    (hl : AC.LockSlot (sp := params U) s U.node) :
    let D : Local ep p := {U with outbox := [], forwards := []}
    FinalOK s D ∧ ∀ c ∈ U.outbox ++ U.forwards.map forwardCandidate, DrainCand D c.1 := by
  intro D
  have hm : Mono U D := mono_iff.mpr ⟨rfl, rfl, fun _ h => h, fun _ h => h, ⟨[], rfl⟩, id⟩
  have hsD : Sett U → Sett D := fun h => h.of_same rfl rfl rfl rfl
  refine ⟨finalOK_iff.mpr ⟨rfl, QuietRelease.of_inputs hq rfl rfl rfl rfl rfl rfl rfl,
    fun h => ⟨pendOK_iff.mpr fun e he => ?_, (hp h).2.of_sub (fun _ h => h) rfl⟩, hh.of_eq rfl rfl,
    hs, hn, hl⟩, fun c hc => drainCand_iff.mpr ?_⟩
  · rcases (pendOK_iff.mp (hp h).1) e he with h' | h'
    · exact Or.inl ((missing_of_node (U := D) (L := U) rfl e.1).mpr h')
    · obtain ⟨i, hi, P, hP, hr, hsl⟩ := harmless_iff.mp h'
      exact Or.inr (harmless_iff.mpr ⟨i, hi, P, hP, hr, hsl⟩)
  · rcases List.mem_append.mp hc with hc | hc
    · exact Or.inl ((oB_iff.mp (good_iff.mp hg).2 c hc).mono hm hsD)
    · obtain ⟨⟨t, m?, cs⟩, -, rfl⟩ := List.mem_map.mp hc
      cases m? with
      | none => exact Or.inr (Or.inl ⟨t, rfl⟩)
      | some m => exact Or.inr (Or.inr ⟨t, m, rfl⟩)

section Drains

variable {G : Time → Prop} {s : Nat}
  (H : NodeStepOn (fun _ => True) G (fun L : Local ep p => AC.LockSlot (sp := params L) s L.node))
include H

omit H in
/-- The lock-slot bound and node chain out of the lifted invariant. -/
theorem InvG.chain_slot {L : Local ep p}
    (h : InvG (fun _ => True) G (fun L : Local ep p => AC.LockSlot (sp := params L) s L.node) L) :
    AC.NodeChain (sp := params L) L.node ∧ AC.LockSlot (sp := params L) s L.node :=
  ⟨(invG_iff.mp h).1.1.2, (invG_iff.mp h).1.1.1⟩

/-- **A delivery's receive duty** leaves a final node with safe candidates. -/
theorem receive_final {L : Local ep p} {o : Object p.n} {ds : List (Item p.n × Nat)} {t : Time}
    (hI : InvG (fun _ => True) G (fun L : Local ep p => AC.LockSlot (sp := params L) s L.node) L)
    (hG : G t) (hin : L.inbox = [(o, ds)]) (hob : L.outbox = [])
    (hq : QuietRelease {L with time := t, inbox := []}) (hh : Headers L)
    (hps : PendSlot {L with time := t, inbox := []}) (hs : (params L).slot t = s) :
    FinalOK s (act L (.receive t)).1 ∧
      ∀ c ∈ (act L (.receive t)).2, DrainCand (act L (.receive t)).1 c.1 := by
  let P₀ : Local ep p := {L with time := t, inbox := []}
  have hI' := invG_iff.mp hI
  have hI₀ : InvG (fun _ => True) G (fun L : Local ep p => AC.LockSlot (sp := params L) s L.node)
      P₀ := invG_iff.mpr ⟨⟨⟨H.frame L P₀ hI'.1.1.2 (fun _ _ => trivial) hI'.1.1.1 rfl rfl,
        hI'.1.1.2⟩, seenOk_iff.mpr ⟨fun _ _ => trivial, fun _ _ _ _ => trivial⟩⟩, hG⟩
  have hh₀ : Headers P₀ := hh.of_eq rfl rfl
  have hg₀ : Good P₀ := good_iff.mpr ⟨Or.inl hq, oB_iff.mpr fun c hc => by
    change c ∈ L.outbox at hc; rw [hob] at hc; cases hc⟩
  have he₀ : ∀ c ∈ P₀.outbox, ∀ E, c.1 ≠ .data (.ac (.envelope E)) := by
    intro c hc; change c ∈ L.outbox at hc; rw [hob] at hc; cases hc
  obtain ⟨-, hgU⟩ := process_step H hI₀ hh₀ hq he₀ o ds
  obtain ⟨hqU, hmU⟩ := process_final hh₀ o ds
  have hIU := invProcess H hI₀ o ds (fun _ _ => trivial)
  have hact : act L (.receive t) = ({process P₀ o ds with outbox := [], forwards := []},
      (process P₀ o ds).outbox ++ (process P₀ o ds).forwards.map forwardCandidate) := by
    unfold act; dsimp only; rw [hin]; rfl
  have htU : (process P₀ o ds).time = t := by
    have := (Prod.mk.inj (act_key_time L (.receive t))).2
    rw [hact] at this; exact this
  rw [hact]
  exact drain_final (hgU hg₀) hqU (fun _ => ⟨pendOK_iff.mpr fun e he => Or.inl (hmU e he),
    process_pendSlot hps o ds⟩) (hh₀.process o ds) (by rw [htU]; exact hs)
    hIU.chain_slot.1 hIU.chain_slot.2

omit H in
/-- Queue status survives a change that keeps the node and shrinks the queue. -/
theorem PendOK.of_node {L U : Local ep p} (h : PendOK L) (hn : U.node = L.node)
    (hp : U.pending ⊆ L.pending) : PendOK U := by
  rw [pendOK_iff] at h ⊢
  intro e he
  rcases h e (hp he) with h' | h'
  · exact Or.inl ((missing_of_node hn e.1).mpr h')
  · obtain ⟨i, hi, P, hP, hr, hsl⟩ := harmless_iff.mp h'
    exact Or.inr (harmless_iff.mpr ⟨i, hi, P, by rw [hn]; exact hP, hr, hsl⟩)

/-- **A release duty on a good node** leaves a final node with safe candidates. -/
theorem release_final {L : Local ep p}
    (hI : InvG (fun _ => True) G (fun L : Local ep p => AC.LockSlot (sp := params L) s L.node) L)
    (hg : Good L) (hp : L.atTick = false → PendOK L ∧ PendSlot L) (hh : Headers L)
    (hs : (params L).slot L.time = s) :
    FinalOK s (act L .release).1 ∧ ∀ c ∈ (act L .release).2, DrainCand (act L .release).1 c.1 := by
  obtain ⟨-, hqR, hgR⟩ := release_step hh
  have hIR := invRelease H hI
  have hnode : (release L).node = L.node ∧ (release L).pending = L.pending ∧
      (release L).time = L.time ∧ (release L).atTick = L.atTick := by
    rcases release_cases L with ⟨cs, h⟩ | ⟨B, u, cs, c, -, -, -, h⟩ <;> rw [h] <;>
      exact ⟨rfl, rfl, rfl, rfl⟩
  exact drain_final (U := release L) (hgR hg) hqR
    (fun h => ⟨(hp (hnode.2.2.2 ▸ h)).1.of_node hnode.1 (by rw [hnode.2.1]),
      release_pendSlot (hp (hnode.2.2.2 ▸ h)).2⟩)
    hh.release (by rw [hnode.2.2.1]; exact hs) hIR.chain_slot.1 hIR.chain_slot.2

/-- **A retry duty on a good quiet node** leaves a final node with safe candidates. -/
theorem retry_final {L : Local ep p}
    (hI : InvG (fun _ => True) G (fun L : Local ep p => AC.LockSlot (sp := params L) s L.node) L)
    (hg : Good L) (hq : QuietRelease L) (hps : PendSlot L) (hh : Headers L)
    (hs : (params L).slot L.time = s) :
    FinalOK s (act L .retry).1 ∧ ∀ c ∈ (act L .retry).2, DrainCand (act L .retry).1 c.1 := by
  have hIR := invRetry H L.pending.length hI
  have hH₀ : NodeStepOn (fun _ => True) G (fun _ : Local ep p => True) :=
    ((nodeLift_true (ep := ep) (p := p) (fun _ => True)).on G).toStep
  have hI₀ : InvG (fun _ => True) G (fun _ : Local ep p => True) L := by
    have := invG_iff.mp hI
    exact invG_iff.mpr ⟨⟨⟨trivial, this.1.1.2⟩, this.1.2⟩, this.2⟩
  obtain ⟨-, hgR⟩ := retry_step hH₀ L.pending.length hI₀ hh
  have ht : (retry L.pending.length L).time = L.time :=
    (Prod.mk.inj (act_key_time L .retry)).2
  exact drain_final (U := retry L.pending.length L) (hgR hg) (retry_quiet _ hh hq)
    (fun _ => ⟨pendOK_iff.mpr fun e he => Or.inl (retry_all_missing _ le_rfl e he),
      retry_pendSlot _ hps⟩)
    (hh.retry _) (by rw [ht]; exact hs) hIR.chain_slot.1 hIR.chain_slot.2

end Drains

end Consensus.EpbsGoldilocks.Family

end
