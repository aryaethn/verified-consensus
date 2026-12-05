module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.SettledSuffix
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.OwnHeadProvenance
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AttestDuty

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

/-! ## Non-final duties keep a good node -/

/-- A node change keeping the store, the release inputs and the outbox up to a drain, whose AC
state is the old one up to the tallies, keeps a good node. -/
theorem Good.of_tallies {L U : Local ep p} (hg : Good L) (hk : U.key = L.key)
    (ht : U.time = L.time) (hfg : U.node.fg = L.node.fg) (hr : U.released = L.released)
    (hof : U.offered = L.offered) (hres : U.reservations = L.reservations)
    (ho : U.outbox = L.outbox ∨ U.outbox = [])
    (hac : U.node.ac = L.node.ac ∨ ∃ tl, U.node.ac = { L.node.ac with tallies := tl }) :
    Good U := by
  have hfr : Goldilocks.Node.frame U.node = Goldilocks.Node.frame L.node := by
    change U.node.fg.toFrame = _; rw [hfg]; rfl
  have hhv : U.node.ac.headView (Goldilocks.Node.frame U.node) ((params U).slot U.time) ⊤ =
      L.node.ac.headView (Goldilocks.Node.frame L.node) ((params L).slot L.time) ⊤ := by
    rw [hfr, ht]
    rcases hac with h | ⟨tl, h⟩
    · rw [h]
    · rw [h]; rfl
  have hb : U.node.ac.blocks = L.node.ac.blocks := by
    rcases hac with h | ⟨tl, h⟩
    · rw [h]
    · rw [h]
  have hs : Sett L → Sett U := by
    intro h
    rw [sett_iff] at h ⊢
    change AC.Settled (sp := params L) U.node.ac (eraseFrame (Goldilocks.Node.frame U.node))
      U.time U.key
    rw [hfr, ht, hk]
    rcases hac with h' | ⟨tl, h'⟩
    · rw [h']; exact h
    · rw [h']
      exact AC.Settled.of_walkAgree h (fun B hB => hB.tallies tl) rfl rfl
  have hhe : U.node.ac.heads = L.node.ac.heads ∧ U.node.ac.voted = L.node.ac.voted := by
    rcases hac with h | ⟨tl, h⟩
    · rw [h]; exact ⟨rfl, rfl⟩
    · rw [h]; exact ⟨rfl, rfl⟩
  have hm : Mono L U := mono_iff.mpr ⟨hk, ht, by rw [hr], by rw [hb], ⟨[], by rw [hhe.1]; rfl⟩,
    fun h => by rw [hhe.2]; exact h⟩
  rw [good_iff] at hg ⊢
  refine ⟨hg.1.imp (fun hq => QuietRelease.of_inputs hq hk ht hr hof hres hb hhv) hs, ?_⟩
  rcases ho with ho | ho
  · exact hg.2.mono hm hs ⟨[], by rw [ho, List.append_nil], fun _ h => by cases h⟩
  · exact oB_iff.mpr fun c hc => by rw [ho] at hc; cases hc

/-- **The tick duty at the node's clock** keeps a good node. -/
theorem tick_good {L : Local ep p} (hh : Headers L) (hg : Good L) {t : Time} (ht : L.time = t) :
    Good (act L (.tick t)).1 := by
  have hac : (act L (.tick t)).1.node.ac =
      (AC.tick (params L) L.node.ac (acFrame L) t L.key).1 := by
    change (AC.tick (params L) (eraseState L.node.ac) (acFrame L) t L.key).1 = _
    rw [hh.eraseState_eq]
  rcases AC.tick_cases (sp := params L) L.node.ac (acFrame L) t L.key with h | h
  · exact hg.of_tallies rfl rfl rfl rfl rfl rfl (Or.inr rfl) (Or.inl (hac.trans h))
  · refine good_iff.mpr ⟨Or.inr (sett_iff.mpr (AC.settled_iff.mpr (Or.inl ?_))),
      oB_iff.mpr fun c hc => by cases hc⟩
    change AC.HeadIdle (sp := params L) (act L (.tick t)).1.node.ac L.time
    rw [hac, ht]; exact h

/-- **The proposal duty** keeps a good node and its outbox. -/
theorem propose_good {L : Local ep p} (hh : Headers L) (hg : Good L) (s : Nat) :
    Good (act L (.propose s)).1 ∧ (act L (.propose s)).1.outbox = L.outbox := by
  have hac : (Goldilocks.Node.acProposal L.node L.time).1.ac = L.node.ac ∨
      ∃ tl, (Goldilocks.Node.acProposal L.node L.time).1.ac = {L.node.ac with tallies := tl} := by
    change (AC.proposal (params L) (eraseState L.node.ac) (acFrame L) L.time).1 = _ ∨
      ∃ tl, (AC.proposal (params L) (eraseState L.node.ac) (acFrame L) L.time).1 = _
    rw [hh.eraseState_eq]
    unfold AC.proposal
    dsimp only
    split
    · exact Or.inl rfl
    · exact Or.inr ⟨_, rfl⟩
  unfold act
  dsimp only
  split
  · exact ⟨hg.of_tallies rfl rfl rfl rfl rfl rfl (Or.inl rfl) hac, rfl⟩
  · exact ⟨hg.of_tallies rfl rfl rfl rfl rfl rfl (Or.inl rfl) hac, rfl⟩

/-- **The offer duty past the HEAD deadline** keeps a good node and its outbox. -/
theorem offer_good {L : Local ep p} (hg : Good L)
    (hd : (params L).ts ((params L).slot L.time) + (params L).Δ < L.time) (s : Nat) :
    Good (act L (.offer s)).1 ∧ (act L (.offer s)).1.outbox = L.outbox := by
  unfold act
  dsimp only
  split
  · refine ⟨good_iff.mpr ⟨Or.inr (sett_iff.mpr (AC.settled_iff.mpr (Or.inl
      (AC.headIdle_iff.mpr (Or.inr (Or.inr hd)))))), ?_⟩, rfl⟩
    exact (good_iff.mp hg).2.mono (mono_iff.mpr ⟨rfl, rfl, fun _ h => h, fun _ h => h, ⟨[], rfl⟩,
      id⟩) (fun h => h.of_same rfl rfl rfl rfl) ⟨[], by rw [List.append_nil], fun _ h => by cases h⟩
  · exact ⟨hg, rfl⟩

/-- **The receive duty of a tick, with an empty inbox,** keeps a good node. -/
theorem receive_tick_good {L : Local ep p} (hg : Good L) {t : Time} (hin : L.inbox = [])
    (ht : L.time = t) : Good (act L (.receive t)).1 := by
  have hact : (act L (.receive t)).1 = {L with
      time := t
      inbox := []
      outbox := []
      forwards := []} := by
    unfold act; dsimp only; rw [hin]; rfl
  rw [hact]
  exact hg.of_tallies rfl ht.symm rfl rfl rfl rfl (Or.inr rfl) (Or.inl rfl)

/-- A node change that keeps the store, the AC state, the queue and the release inputs is quiet. -/
theorem quietly_of_eq {L U : Local ep p} (ho : U.outbox = L.outbox) (hk : U.key = L.key)
    (ht : U.time = L.time) (hr : U.released = L.released) (hof : U.offered = L.offered)
    (hres : U.reservations = L.reservations) (hfg : U.node.fg = L.node.fg)
    (ha : U.atTick = L.atTick) (hp : U.pending = L.pending) (hac : U.node.ac = L.node.ac) :
    Quietly L U :=
  quietly_iff.mpr ⟨ho, hk, ht, hr, hof, hres, hfg, ha, by rw [hp], L.node.ac.declarations,
    by rw [hac]; rfl, fun _ _ => rfl⟩

theorem FinalOK.of_quietly {s : Nat} {L U : Local ep p} (h : FinalOK s L) (hq : Quietly L U) :
    FinalOK s U := by
  obtain ⟨ho, hqr, hpp, hh, hs, hn, hl⟩ := finalOK_iff.mp h
  have hk := quietly_iff.mp hq
  refine finalOK_iff.mpr ⟨by rw [hk.1, ho], hq.quiet hqr, fun ha => ?_, hq.headers hh,
    by rw [hk.2.2.1]; exact hs, hq.nodeChain hn, hq.lockSlot hl⟩
  have ha' : L.atTick = false := hk.2.2.2.2.2.2.2.1 ▸ ha
  exact ⟨hq.pendOK (hpp ha').1, (hpp ha').2.of_sub hk.2.2.2.2.2.2.2.2.1 hk.2.2.1⟩

/-- **The attestation duty on a final node** keeps it final; its candidate is an attestation. -/
theorem attest_final {s : Nat} {L : Local ep p} (hF : FinalOK s L) :
    FinalOK s (act L .attest).1 ∧ (act L .attest).1.atTick = L.atTick ∧
      ∀ c ∈ (act L .attest).2, ∃ a, c.1 = .data (.fg a) := by
  have hh := (finalOK_iff.mp hF).2.2.2.1
  by_cases hp : (params L).toParams.IsPublic L.time
  · rw [act_attest_of_public L hp]
    have hac : (Goldilocks.Node.acToFG L.node L.time).1.ac = L.node.ac := by
      change eraseState L.node.ac = _; exact hh.eraseState_eq
    dsimp only
    split
    · exact ⟨hF.of_quietly (quietly_of_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl hac), rfl,
        fun _ h => by cases h⟩
    · split
      · exact ⟨hF.of_quietly (quietly_of_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl hac), rfl,
          fun _ h => by cases h⟩
      · rename_i a record _
        exact ⟨hF.of_quietly (quietly_of_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl hac), rfl,
          fun c h => ⟨a, by rw [List.mem_singleton.mp h]⟩⟩
  · rw [act_attest_of_not_public L hp]
    exact ⟨hF, rfl, fun _ h => by cases h⟩

/-- Ingesting keeps the inbox and the tick flag. -/
theorem ingest_inbox_atTick (L : Local ep p) (o : Object p.n) (ds : List (Item p.n × Nat)) :
    (ingest L o ds).inbox = L.inbox ∧ (ingest L o ds).atTick = L.atTick := by
  classical
  unfold ingest
  dsimp only
  repeat' split
  all_goals exact ⟨rfl, rfl⟩

theorem release_inbox_atTick (L : Local ep p) :
    (release L).inbox = L.inbox ∧ (release L).atTick = L.atTick := by
  rcases release_cases L with ⟨cs, h⟩ | ⟨B, u, cs, c, -, -, -, h⟩ <;> rw [h] <;> exact ⟨rfl, rfl⟩

theorem retry_inbox_atTick (k : Nat) (L : Local ep p) :
    (retry k L).inbox = L.inbox ∧ (retry k L).atTick = L.atTick := by
  classical
  induction k generalizing L with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    simp only [retry]
    split
    · exact ⟨rfl, rfl⟩
    · rename_i e _
      obtain ⟨h1, h2⟩ := ih (release (ingest {L with pending := L.pending.erase e} e.1 e.2))
      obtain ⟨h3, h4⟩ := release_inbox_atTick (ingest {L with pending := L.pending.erase e} e.1 e.2)
      obtain ⟨h5, h6⟩ := ingest_inbox_atTick {L with pending := L.pending.erase e} e.1 e.2
      exact ⟨h1.trans (h3.trans h5), h2.trans (h4.trans h6)⟩

/-- Recording keeps the inbox and the tick flag. -/
theorem recordOwn_inbox_atTick (L : Local ep p) (o : Object p.n) (ds : List (Item p.n × Nat)) :
    (recordOwn L o ds).inbox = L.inbox ∧ (recordOwn L o ds).atTick = L.atTick := by
  have key : ∀ U : Local ep p, U.inbox = L.inbox ∧ U.atTick = L.atTick → ∀ k,
      (retry k U).inbox = L.inbox ∧ (retry k U).atTick = L.atTick := fun U hU k =>
    ⟨(retry_inbox_atTick k U).1.trans hU.1, (retry_inbox_atTick k U).2.trans hU.2⟩
  have hU : (release (ingest (noteProposals L [o] ds) o ds)).inbox = L.inbox ∧
      (release (ingest (noteProposals L [o] ds) o ds)).atTick = L.atTick :=
    ⟨(release_inbox_atTick _).1.trans (ingest_inbox_atTick _ o ds).1,
      (release_inbox_atTick _).2.trans (ingest_inbox_atTick _ o ds).2⟩
  have hW := key _ hU (if L.atTick then 0 else
    (release (ingest (noteProposals L [o] ds) o ds)).pending.length)
  unfold recordOwn
  dsimp only
  generalize retry _ _ = W at hW ⊢
  split
  · split
    · exact key (publish W none _) hW _
    · exact hW
  · exact hW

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
