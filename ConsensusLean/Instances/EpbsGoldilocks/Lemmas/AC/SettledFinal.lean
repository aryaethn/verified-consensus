module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.SettledStep
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Forwarding
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FutureSlot
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant

/-! # Quiet retries

A retry of queued items that each either still miss a dependency or name a parent of a slot at
least their own changes nothing the AC walk, the builder release or the outbox reads: the FG store
refuses every such item, which then only leaves a declaration at a root that names no held
block. -/

public section

namespace Consensus.EpbsGoldilocks.Family

open Wire

variable {ep : EpbsParams} {p : Model.Public}

/-- `U` differs from `L` only in fields nobody downstream reads: the seen log, relay, check log,
forwarding state, a shorter queue, and declarations at roots that name no held block. -/
def Quietly (L U : Local ep p) : Prop :=
  U.outbox = L.outbox ∧ U.key = L.key ∧ U.time = L.time ∧ U.released = L.released ∧
    U.offered = L.offered ∧ U.reservations = L.reservations ∧ U.node.fg = L.node.fg ∧
    U.atTick = L.atTick ∧ U.pending ⊆ L.pending ∧
    ∃ dec, U.node.ac = {L.node.ac with declarations := dec} ∧
      ∀ e ∈ L.node.ac.blocks, dec e.1.root = L.node.ac.declarations e.1.root

theorem quietly_iff {L U : Local ep p} : Quietly L U ↔
    U.outbox = L.outbox ∧ U.key = L.key ∧ U.time = L.time ∧ U.released = L.released ∧
    U.offered = L.offered ∧ U.reservations = L.reservations ∧ U.node.fg = L.node.fg ∧
    U.atTick = L.atTick ∧ U.pending ⊆ L.pending ∧
    ∃ dec, U.node.ac = {L.node.ac with declarations := dec} ∧
      ∀ e ∈ L.node.ac.blocks, dec e.1.root = L.node.ac.declarations e.1.root := Iff.rfl

theorem Quietly.refl (L : Local ep p) : Quietly L L :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => h, L.node.ac.declarations, rfl,
    fun _ _ => rfl⟩

theorem Quietly.trans {L U W : Local ep p} (h₁ : Quietly L U) (h₂ : Quietly U W) :
    Quietly L W := by
  obtain ⟨o1, k1, t1, r1, f1, s1, g1, a1, p1, d1, hd1, hb1⟩ := h₁
  obtain ⟨o2, k2, t2, r2, f2, s2, g2, a2, p2, d2, hd2, hb2⟩ := h₂
  refine ⟨o2.trans o1, k2.trans k1, t2.trans t1, r2.trans r1, f2.trans f1, s2.trans s1,
    g2.trans g1, a2.trans a1, List.Subset.trans p2 p1, d2, by rw [hd2, hd1], fun e he => ?_⟩
  have he' : e ∈ U.node.ac.blocks := by rw [hd1]; exact he
  rw [hb2 e he', hd1]
  exact hb1 e he

/-- The frame reads only the store. -/
theorem Quietly.frame {L U : Local ep p} (h : Quietly L U) :
    Goldilocks.Node.frame U.node = Goldilocks.Node.frame L.node := by
  change U.node.fg.toFrame = L.node.fg.toFrame
  rw [h.2.2.2.2.2.2.1]

theorem Quietly.mono {L U : Local ep p} (h : Quietly L U) : Mono L U := by
  obtain ⟨-, k, t, r, -, -, -, -, -, d, hd, -⟩ := h
  exact mono_iff.mpr ⟨k, t, r ▸ fun _ h => h, by rw [hd], ⟨[], by rw [hd]; rfl⟩,
    fun h => by rw [hd]; exact h⟩

theorem Quietly.quiet {L U : Local ep p} (h : Quietly L U) (hq : QuietRelease L) :
    QuietRelease U := by
  have hfr := h.frame
  obtain ⟨-, k, t, r, f, s, -, -, -, d, hd, -⟩ := h
  refine QuietRelease.of_inputs hq k t r f s (by rw [hd]) ?_
  rw [hd, hfr, t]
  rfl

theorem Quietly.sett {L U : Local ep p} (h : Quietly L U) (hs : Sett L) : Sett U := by
  have hfr := h.frame
  obtain ⟨-, k, t, -, -, -, -, -, -, d, hd, hb⟩ := h
  rw [sett_iff] at hs ⊢
  change AC.Settled (sp := params L) U.node.ac (eraseFrame (Goldilocks.Node.frame U.node))
    U.time U.key
  rw [hfr, k, t, hd]
  refine AC.Settled.of_walkAgree hs (fun B hB => ?_) rfl rfl
  obtain ⟨tal, dec, he, hdec⟩ := AC.walkAgree_iff.mp hB
  refine AC.walkAgree_iff.mpr ?_
  refine ⟨tal, d, by rw [he], fun e he' => ?_⟩
  have he'' : e ∈ L.node.ac.blocks := by rw [he]; exact he'
  rw [hb e he'', he]
  exact hdec e he'

theorem Quietly.good {L U : Local ep p} (h : Quietly L U) (hg : Good L) : Good U := by
  rw [good_iff] at hg ⊢
  refine ⟨hg.1.imp h.quiet h.sett, hg.2.mono h.mono h.sett ⟨[], ?_, fun _ h => by cases h⟩⟩
  rw [h.1, List.append_nil]

theorem Quietly.headers {L U : Local ep p} (h : Quietly L U) (hh : Headers L) : Headers U := by
  obtain ⟨-, -, -, -, -, -, g, -, -, d, hd, -⟩ := h
  exact hh.of_eq (by rw [hd]) g

theorem Quietly.missing {L U : Local ep p} (h : Quietly L U) (o : Object p.n) :
    missingDependency U o ↔ missingDependency L o := by
  obtain ⟨-, -, -, -, -, -, g, -, -, d, hd, -⟩ := h
  unfold missingDependency
  have e1 : U.node.ac.holds = L.node.ac.holds := by
    rw [hd]; funext x; simp only [State.holds]
  have e2 : U.node.ac.sampled = L.node.ac.sampled := by
    rw [hd]; funext x; simp only [State.sampled]
  rw [g, e1, e2]
  constructor <;> rintro ⟨i, hi, hm⟩ <;> refine ⟨i, hi, ?_⟩ <;> revert hm <;>
    cases L.node.fg.blocks (parentRoot ep.genesisRoot i.parent) <;> exact id

/-- A quiet release only rewrites its check log. -/
theorem release_of_quiet {L : Local ep p} (hq : QuietRelease L) :
    ∃ cs, release L = {L with releaseChecks := cs} := by
  rcases release_cases L with h | ⟨B, u, cs, c, -, -, -, he⟩
  · exact h
  · exfalso
    have := congrArg List.length ((quietRelease_iff L).mp hq)
    rw [he] at this
    simp at this

/-- A quiet release changes nothing that matters. -/
theorem Quietly.release_of_quiet {L : Local ep p} (hq : QuietRelease L) :
    Quietly L (release L) ∧ QuietRelease (release L) := by
  obtain ⟨cs, he⟩ := Family.release_of_quiet hq
  rw [he]
  exact ⟨Quietly.refl L |> fun h => h, QuietRelease.of_inputs hq rfl rfl rfl rfl rfl rfl rfl⟩

/-- A queued item that the store refuses: its parent is held, at a slot at least its own. -/
def Harmless (L : Local ep p) (o : Object p.n) : Prop :=
  ∃ i, o.msg = .item i ∧ ∃ P ∈ L.node.fg.tree, P.root = parentRoot ep.genesisRoot i.parent ∧
    i.slot ≤ P.slot

theorem harmless_iff {L : Local ep p} {o : Object p.n} : Harmless L o ↔
    ∃ i, o.msg = .item i ∧ ∃ P ∈ L.node.fg.tree, P.root = parentRoot ep.genesisRoot i.parent ∧
      i.slot ≤ P.slot := Iff.rfl

/-- Every queued item still misses a dependency or is refused by the store. -/
def PendOK (L : Local ep p) : Prop :=
  ∀ e ∈ L.pending, missingDependency L e.1 ∨ Harmless L e.1

theorem pendOK_iff {L : Local ep p} :
    PendOK L ↔ ∀ e ∈ L.pending, missingDependency L e.1 ∨ Harmless L e.1 := Iff.rfl

theorem Quietly.pendOK {L U : Local ep p} (h : Quietly L U) (hp : PendOK L) : PendOK U := by
  intro e he
  have hfg := h.2.2.2.2.2.2.1
  rcases hp e (h.2.2.2.2.2.2.2.2.1 he) with hm | ⟨i, hi, P, hP, hr, hs⟩
  · exact Or.inl ((h.missing e.1).mpr hm)
  · exact Or.inr ⟨i, hi, P, by rw [hfg]; exact hP, hr, hs⟩

/-- **The store refuses a block whose parent is held at a slot at least the block's.** -/
theorem onBlock_refused {sp : Goldilocks.AC.ACParams}
    {st : Goldilocks.Store sp.toParams (epbsAC sp).Payload}
    (hr : st.Reachable (epbsAC sp).genesisPayload) {P : Beacon sp.n} (hP : P ∈ st.tree)
    {B : Beacon sp.n} (hpar : B.parent = some P.root) (hs : B.slot ≤ P.slot) :
    st.onBlock B = none := by
  cases hB : st.onBlock B with
  | none => rfl
  | some fg' =>
    exfalso
    have hr' : fg'.Reachable (epbsAC sp).genesisPayload := hr.tail (Or.inl ⟨B, hB⟩)
    have hT' : fg'.tree = insert B st.tree := (Goldilocks.Store.tree_grows _ _ _ st hr).1 B fg' hB
    have hcoh := (Goldilocks.Store.accepted_tree _ _ _ fg' hr').2.1
    have := hcoh.2 P (by rw [hT']; exact Set.mem_insert_of_mem _ hP) B
      (by rw [hT']; exact Set.mem_insert _ _) hpar
    omega

/-- A transition whose cuts make no AC call queues nothing. -/
theorem transition_outbox_fg (L : Local ep p)
    (r : Goldilocks.NodeState (epbsAC (params L)) × List (Goldilocks.Cut (epbsAC (params L))))
    (h : ∀ q ∈ r.2, ∀ l, q ≠ .ac l) : (transition L r).outbox = L.outbox := by
  obtain ⟨new, hnew, hc⟩ := transition_outbox L r
  rw [hnew]
  cases new with
  | nil => rw [List.append_nil]
  | cons c _ =>
    obtain ⟨q, hq, l, rfl, -⟩ := hc c List.mem_cons_self
    exact absurd rfl (h _ hq l)

/-- **Ingesting a refused queued item changes nothing that matters.** -/
theorem ingest_harmless {L : Local ep p}
    (hr : L.node.fg.Reachable (epbsAC (params L)).genesisPayload) (hh : Headers L)
    (o : Object p.n) (ds : List (Item p.n × Nat)) (hH : Harmless L o)
    (hm : ¬ missingDependency L o) : Quietly L (ingest L o ds) := by
  classical
  obtain ⟨i, hi, P, hP, hPr, hPs⟩ := hH
  have seenQ : ∀ U : Local ep p, U.outbox = L.outbox → U.key = L.key → U.time = L.time →
      U.released = L.released → U.offered = L.offered → U.reservations = L.reservations →
      U.node = L.node → U.atTick = L.atTick → U.pending = L.pending → Quietly L U := by
    intro U ho hk ht hrl hof hres hn ha hp
    refine ⟨ho, hk, ht, hrl, hof, hres, by rw [hn], ha, by rw [hp], L.node.ac.declarations, ?_,
      fun _ _ => rfl⟩
    rw [hn]; rfl
  unfold ingest
  by_cases hF : Forwarding o
  · simp only [hF, ↓reduceIte]; exact Quietly.refl L
  by_cases hS : o ∈ L.seen
  · simp only [hF, hS, ↓reduceIte]; exact Quietly.refl L
  by_cases hU : futureSlot L o
  · simp only [hF, hS, hU, ↓reduceIte]; exact Quietly.refl L
  simp only [hF, hS, hU, hm, ↓reduceIte, hi]
  split
  · rename_i k s dg ha hd
    split
    · rename_i hguard
      let B := i.beacon ep.genesisRoot dg k
      have hroot : L.node.fg.blocks B.root = none := Option.isNone_iff_eq_none.mp hguard.1
      let held := i.header.heads.held.filter fun v => v.slot + 1 = s
      let dec := Function.update L.node.ac.declarations B.root
        (⟨held, i.header.heads.support ∩ held⟩ : Declaration p.n Node)
      let U₀ : Local ep p := { L with
        seen := o :: L.seen
        node := {L.node with ac := {L.node.ac with declarations := dec}} }
      have hq₀ : Quietly L U₀ := by
        refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => h, dec, rfl, fun e he => ?_⟩
        refine Function.update_of_ne (fun her => ?_) _ _
        obtain ⟨-, -, D, hD, -⟩ := (headers_iff L).mp hh e he
        rw [her, hroot] at hD
        cases hD
      have hrefuse : U₀.node.fg.onBlock B = none := onBlock_refused hr hP (by
        change some (parentRoot ep.genesisRoot i.parent) = some P.root; rw [hPr]) hPs
      have hob : ∃ cuts, Goldilocks.Node.onBlock U₀.key U₀.node U₀.time B = (U₀.node, cuts) ∧
          ∀ q ∈ cuts, ∀ l, q ≠ .ac l := by
        unfold Goldilocks.Node.onBlock
        split
        · exact ⟨[], rfl, fun _ h => by cases h⟩
        · rw [hrefuse]
          exact ⟨_, rfl, fun q hq l => by
            rw [List.mem_singleton.mp hq]; exact nofun⟩
      obtain ⟨cuts, hcut, hcq⟩ := hob
      let W := publish U₀ (some o) (Goldilocks.Node.onBlock U₀.key U₀.node U₀.time B)
      have hW : Quietly U₀ W := by
        have ho : W.outbox = U₀.outbox := by
          change (transition U₀ _).outbox = _
          rw [hcut]
          exact transition_outbox_fg U₀ (U₀.node, cuts) hcq
        refine ⟨ho, rfl, rfl, rfl, rfl, rfl, ?_, rfl, fun _ h => h, U₀.node.ac.declarations, ?_,
          fun _ _ => rfl⟩
        · change (Goldilocks.Node.onBlock U₀.key U₀.node U₀.time B).1.fg = _
          rw [hcut]
        · change (Goldilocks.Node.onBlock U₀.key U₀.node U₀.time B).1.ac = _
          rw [hcut]
      have hne : ¬ W.node.fg.blocks B.root = some B := by
        rw [hW.2.2.2.2.2.2.1]
        change ¬ L.node.fg.blocks B.root = some B
        rw [hroot]; exact nofun
      change Quietly L (if W.node.fg.blocks B.root = some B then _ else W)
      simp only [hne, ↓reduceIte]
      exact hq₀.trans hW
    · exact seenQ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · exact seenQ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-- **A retry of refused or still-blocked items changes nothing that matters.** -/
theorem retry_quietly (k : Nat) {L : Local ep p}
    (hr : L.node.fg.Reachable (epbsAC (params L)).genesisPayload) (hh : Headers L)
    (hq : QuietRelease L) (hp : PendOK L) :
    Quietly L (retry k L) ∧ QuietRelease (retry k L) ∧ PendOK (retry k L) := by
  classical
  induction k generalizing L with
  | zero => exact ⟨Quietly.refl L, hq, hp⟩
  | succ k ih =>
    simp only [retry]
    split
    · exact ⟨Quietly.refl L, hq, hp⟩
    · rename_i e he
      have hmem := List.mem_of_find?_eq_some he
      have hnm : ¬ missingDependency L e.1 := by
        simpa using List.find?_some he
      let L₀ : Local ep p := {L with pending := L.pending.erase e}
      have hq₀ : Quietly L L₀ := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        List.erase_subset, L.node.ac.declarations, rfl, fun _ _ => rfl⟩
      have hH : Harmless L₀ e.1 := (hp e hmem).resolve_left hnm
      have hq₁ := ingest_harmless (L := L₀) hr (hq₀.headers hh) e.1 e.2 hH
        ((hq₀.missing e.1).not.mpr hnm)
      have hq₀₁ := hq₀.trans hq₁
      obtain ⟨hq₂, hrel⟩ := Quietly.release_of_quiet (hq₀₁.quiet hq)
      have hq₀₂ := hq₀₁.trans hq₂
      obtain ⟨h1, h2, h3⟩ := ih (L := release (ingest L₀ e.1 e.2))
        (by rw [hq₀₂.2.2.2.2.2.2.1]; exact hr) (hq₀₂.headers hh) hrel (hq₀₂.pendOK hp)
      exact ⟨hq₀₂.trans h1, h2, h3⟩

/-! ## Calm steps -/

/-- Queued items are of a slot at most the clock's. -/
def PendSlot (L : Local ep p) : Prop :=
  ∀ e ∈ L.pending, ∀ i, e.1.msg = .item i → i.slot ≤ (params L).slot L.time

theorem pendSlot_iff {L : Local ep p} : PendSlot L ↔
    ∀ e ∈ L.pending, ∀ i, e.1.msg = .item i → i.slot ≤ (params L).slot L.time := Iff.rfl

/-- The heads pool, blocks and store stay; payload receipts grow only at roots satisfying `R`;
the envelopes stay unless the node released in the slot; the guard at the slot stays. -/
def Calm (R : Nat → Prop) (L U : Local ep p) : Prop :=
  U.outbox = L.outbox ∧ U.key = L.key ∧ U.time = L.time ∧ U.released = L.released ∧
    U.offered = L.offered ∧ U.reservations = L.reservations ∧ U.node.fg = L.node.fg ∧
    U.atTick = L.atTick ∧ U.pending ⊆ L.pending ∧ U.node.ac.heads = L.node.ac.heads ∧
    U.node.ac.blocks = L.node.ac.blocks ∧
    (∀ P, U.node.ac.holds P → L.node.ac.holds P ∨ R P.root) ∧
    (∀ P, U.node.ac.sampled P → L.node.ac.sampled P ∨ R P.root) ∧
    (U.node.ac.envelopes = L.node.ac.envelopes ∨ Fired L) ∧
    (L.node.ac.voted = (params L).slot L.time → U.node.ac.voted = (params L).slot L.time)

theorem calm_iff {R : Nat → Prop} {L U : Local ep p} : Calm R L U ↔
    U.outbox = L.outbox ∧ U.key = L.key ∧ U.time = L.time ∧ U.released = L.released ∧
    U.offered = L.offered ∧ U.reservations = L.reservations ∧ U.node.fg = L.node.fg ∧
    U.atTick = L.atTick ∧ U.pending ⊆ L.pending ∧ U.node.ac.heads = L.node.ac.heads ∧
    U.node.ac.blocks = L.node.ac.blocks ∧
    (∀ P, U.node.ac.holds P → L.node.ac.holds P ∨ R P.root) ∧
    (∀ P, U.node.ac.sampled P → L.node.ac.sampled P ∨ R P.root) ∧
    (U.node.ac.envelopes = L.node.ac.envelopes ∨ Fired L) ∧
    (L.node.ac.voted = (params L).slot L.time → U.node.ac.voted = (params L).slot L.time) :=
  Iff.rfl

theorem Quietly.calm {L U : Local ep p} (h : Quietly L U) (R : Nat → Prop) : Calm R L U := by
  obtain ⟨o, k, t, r, f, s, g, a, pd, d, hd, -⟩ := h
  refine ⟨o, k, t, r, f, s, g, a, pd, by rw [hd], by rw [hd], fun P hP => Or.inl ?_,
    fun P hP => Or.inl ?_, Or.inl (by rw [hd]), fun h => by rw [hd]; exact h⟩
  · rw [hd] at hP; exact hP
  · rw [hd] at hP; exact hP

theorem Calm.trans {R : Nat → Prop} {L U W : Local ep p} (h₁ : Calm R L U) (h₂ : Calm R U W) :
    Calm R L W := by
  obtain ⟨o1, k1, t1, r1, f1, s1, g1, a1, p1, he1, b1, ho1, hs1, ev1, v1⟩ := h₁
  obtain ⟨o2, k2, t2, r2, f2, s2, g2, a2, p2, he2, b2, ho2, hs2, ev2, v2⟩ := h₂
  refine ⟨o2.trans o1, k2.trans k1, t2.trans t1, r2.trans r1, f2.trans f1, s2.trans s1,
    g2.trans g1, a2.trans a1, List.Subset.trans p2 p1, he2.trans he1, b2.trans b1,
    fun P hP => (ho2 P hP).elim (ho1 P) Or.inr, fun P hP => (hs2 P hP).elim (hs1 P) Or.inr, ?_,
    fun h => ?_⟩
  · rcases ev1 with ev1 | ev1
    · rcases ev2 with ev2 | hf
      · exact Or.inl (ev2.trans ev1)
      · obtain ⟨b, hb, hbs⟩ := fired_iff.mp hf
        exact Or.inr (fired_iff.mpr ⟨b, r1 ▸ hb, by rw [← t1]; exact hbs⟩)
    · exact Or.inr ev1
  · have := v2 (by rw [t1]; exact v1 h)
    rw [t1] at this; exact this

theorem Calm.mono {R : Nat → Prop} {L U : Local ep p} (h : Calm R L U) : Mono L U := by
  obtain ⟨-, k, t, r, -, -, -, -, -, he, b, -, -, -, v⟩ := h
  exact mono_iff.mpr ⟨k, t, r ▸ fun _ h => h, by rw [b], ⟨[], by rw [he]; rfl⟩, v⟩

theorem Calm.headers {R : Nat → Prop} {L U : Local ep p} (h : Calm R L U) (hh : Headers L) :
    Headers U :=
  hh.of_eq h.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.1

theorem Calm.fired {R : Nat → Prop} {L U : Local ep p} (h : Calm R L U) (hf : Fired L) :
    Fired U := by
  obtain ⟨b, hb, hbs⟩ := fired_iff.mp hf
  exact fired_iff.mpr ⟨b, by rw [h.2.2.2.1]; exact hb, by rw [h.2.2.1]; exact hbs⟩

/-- The HEAD view reads the pool, the blocks and the envelopes. -/
theorem headView_eq_of {n : Nat} {A B : State n} (hh : A.heads = B.heads)
    (hb : A.blocks = B.blocks) (he : A.envelopes = B.envelopes) (Φ : Frame n) (s : Nat)
    (c : Goldilocks.AC.ETime) : A.headView Φ s c = B.headView Φ s c := by
  unfold State.headView State.headStamp State.targetStamp
  rw [hh, hb, he]

theorem Calm.quiet {R : Nat → Prop} {L U : Local ep p} (h : Calm R L U) (hq : QuietRelease L) :
    QuietRelease U := by
  obtain ⟨o, k, t, r, f, s, g, a, pd, he, b, -, -, ev, -⟩ := h
  rcases ev with ev | hf
  · refine QuietRelease.of_inputs hq k t r f s b ?_
    have hfr : Goldilocks.Node.frame U.node = Goldilocks.Node.frame L.node := by
      change U.node.fg.toFrame = L.node.fg.toFrame; rw [g]
    rw [hfr, t]
    exact headView_eq_of he b ev _ _ _
  · obtain ⟨b', hb, hbs⟩ := fired_iff.mp hf
    exact quiet_of_fired (fired_iff.mpr ⟨b', by rw [r]; exact hb, by rw [t]; exact hbs⟩)

theorem Calm.pendSlot {R : Nat → Prop} {L U : Local ep p} (h : Calm R L U) (hp : PendSlot L) :
    PendSlot U := by
  intro e he i hi
  rw [h.2.2.1]
  exact hp e (h.2.2.2.2.2.2.2.2.1 he) i hi

/-- **Queued items stay blocked or refused** when payload receipts grow only at roots naming no
held block below the clock's slot. -/
theorem Calm.pendOK {R : Nat → Prop} {L U : Local ep p} (h : Calm R L U)
    (hr : L.node.fg.Reachable (epbsAC (params L)).genesisPayload) (hp : PendOK L)
    (hs : PendSlot L)
    (hR : ∀ r, R r → ∀ P ∈ L.node.fg.tree, P.root = r → (params L).slot L.time ≤ P.slot) :
    PendOK U := by
  obtain ⟨-, -, -, -, -, -, g, -, pd, -, -, ho, hsm, -, -⟩ := h
  intro e he
  have heL := pd he
  rcases hp e heL with hm | ⟨i, hi, P, hP, hPr, hPs⟩
  · by_cases hmU : missingDependency U e.1
    · exact Or.inl hmU
    · right
      obtain ⟨i, hi, hmi⟩ := hm
      have hsl := hs e heL i hi
      unfold missingDependency at hmU
      rw [g] at hmU
      revert hmi hmU
      cases hb : L.node.fg.blocks (parentRoot ep.genesisRoot i.parent) with
      | none => intro hmU _; exact absurd ⟨i, hi, by rw [hb]; trivial⟩ hmU
      | some P =>
        intro hmU hmi
        have hready : ReadyPayload P U.node.ac.holds U.node.ac.sampled id := by
          by_contra hc; exact hmU ⟨i, hi, by rw [hb]; exact ⟨hmi.1, hc⟩⟩
        obtain ⟨Q, hQh, hQb, hQs⟩ := hready
        have hroot : R P.root := by
          rcases ho Q hQh with hQ | hQ
          · rcases hsm Q hQs with hQ' | hQ'
            · exact absurd ⟨Q, hQ, hQb, hQ'⟩ hmi.2
            · rw [← hQb.2.2.1]; exact hQ'
          · rw [← hQb.2.2.1]; exact hQ
        have hPr : P.root = parentRoot ep.genesisRoot i.parent :=
          Goldilocks.Store.Reachable.blocks_root hr hb
        have hPt : P ∈ L.node.fg.tree := by
          change L.node.fg.blocks P.root = some P; rw [hPr]; exact hb
        exact ⟨i, hi, P, by rw [g]; exact hPt, hPr, hsl.trans (hR _ hroot P hPt rfl)⟩
  · exact Or.inr ⟨i, hi, P, by rw [g]; exact hP, hPr, hPs⟩

end Consensus.EpbsGoldilocks.Family

end
