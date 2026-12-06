module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LocalPath
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LockWrite
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LockStep
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LockMove
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PoolSeats

/-! # Fast locks across events, with their writing reads

The run lift of `Compat.WriteStep` (LockWrite.lean), as `Compat.RMoved` (RefinedCounted.lean) lifts
`Compat.LockStep`: every fast lock of a node state `L` is a fast lock of an earlier state `P0`
moved to a refined ancestor in `L`'s store, or lies, in `L`'s store, below a node confirmed by a
tally appended since `P0` (`WMoved`). Keep steps preserve the tally suffix (LockRun.lean), so the
writing tally stays in the node's tallies. -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

namespace Compat

open Goldilocks Family

/-- Fast locks of `L` moved from `P0`, or below a confirmation of a tally appended since `P0`. -/
def WMoved (r : (epbsSystem ep V).Run) (P0 L : Local ep (Model.pubOf r.1)) : Prop :=
  ∃ qs, L.node.ac.tallies = qs ++ P0.node.ac.tallies ∧
    ∀ l ∈ L.node.ac.locks,
      (∃ l₀ ∈ P0.node.ac.locks, l₀.fast = l.fast ∧ l₀.slot = l.slot ∧
        LocalExtends L l.target l₀.target) ∨
      ∃ q ∈ qs, q.slot = l.slot ∧ (q.kind = .optimistic → l.fast = true) ∧
        (∃ x, Confirms (params L) q x ∧ LocalExtends L l.target x) ∧
        (q.kind = .regular → l.fast = true → ∃ f x, LocalExtends L l.target f ∧
          Extends q.frame f x ∧ Confirms (params L) q x ∧
          (params L).committeeSize ≤ 2 * q.heads.score (Extends q.frame f) ∧
          (∃ B ∈ q.frame.tree, B.root = f.root) ∧ f ≠ ⟨(params L).genesisRoot, .pending⟩) ∧
        ∀ b ∈ q.heads.held ∪ q.heads.support, b.slot = q.slot ∧ ∃ u, (b, u) ∈ L.node.ac.heads

theorem wMoved_iff {r : (epbsSystem ep V).Run} {P0 L : Local ep (Model.pubOf r.1)} :
    WMoved r P0 L ↔ ∃ qs, L.node.ac.tallies = qs ++ P0.node.ac.tallies ∧
      ∀ l ∈ L.node.ac.locks,
        (∃ l₀ ∈ P0.node.ac.locks, l₀.fast = l.fast ∧ l₀.slot = l.slot ∧
          LocalExtends L l.target l₀.target) ∨
        ∃ q ∈ qs, q.slot = l.slot ∧ (q.kind = .optimistic → l.fast = true) ∧
          (∃ x, Confirms (params L) q x ∧ LocalExtends L l.target x) ∧
          (q.kind = .regular → l.fast = true → ∃ f x, LocalExtends L l.target f ∧
            Extends q.frame f x ∧ Confirms (params L) q x ∧
            (params L).committeeSize ≤ 2 * q.heads.score (Extends q.frame f) ∧
          (∃ B ∈ q.frame.tree, B.root = f.root) ∧ f ≠ ⟨(params L).genesisRoot, .pending⟩) ∧
          ∀ b ∈ q.heads.held ∪ q.heads.support, b.slot = q.slot ∧
            ∃ u, (b, u) ∈ L.node.ac.heads := Iff.rfl

variable {r : (epbsSystem ep V).Run} {P0 : Local ep (Model.pubOf r.1)}

theorem wMoved_refl : WMoved r P0 P0 :=
  ⟨[], rfl, fun l hl => Or.inl ⟨l, hl, rfl, rfl, .refl _⟩⟩

theorem WMoved.grow {L U : Local ep (Model.pubOf r.1)} (h : WMoved r P0 L)
    (htal : ∃ qs, U.node.ac.tallies = qs ++ L.node.ac.tallies)
    (hl : U.node.ac.locks = L.node.ac.locks) (ht : L.node.fg.tree ⊆ U.node.fg.tree)
    (hh : L.node.ac.heads ⊆ U.node.ac.heads) : WMoved r P0 U := by
  obtain ⟨qs, hqs, hS⟩ := h
  obtain ⟨qs', hqs'⟩ := htal
  refine ⟨qs' ++ qs, by rw [hqs', hqs, List.append_assoc], fun l hlU => ?_⟩
  rcases hS l (hl ▸ hlU) with ⟨l₀, h₀, hf₀, hs₀, hx⟩ |
      ⟨q, hq, hqs, hko, ⟨x, hc, hx⟩, hfw, hheld⟩
  · exact Or.inl ⟨l₀, h₀, hf₀, hs₀, hx.mono ht⟩
  · refine Or.inr ⟨q, List.mem_append_right _ hq, hqs, hko, ⟨x, hc, hx.mono ht⟩,
      fun hk hf => ?_, fun b hb => ?_⟩
    · obtain ⟨f, x', hf', hfx, hc', hsc, hfB, hfg⟩ := hfw hk hf
      exact ⟨f, x', hf'.mono ht, hfx, hc', hsc, hfB, hfg⟩
    obtain ⟨hbs, u, hu⟩ := hheld b hb
    exact ⟨hbs, u, hh hu⟩

theorem WMoved.writeStep {L U : Local ep (Model.pubOf r.1)} (h : WMoved r P0 L)
    (hf : U.node.fg = L.node.fg)
    (hs : WriteStep (sp := params L) (eraseFrame (Goldilocks.Node.frame L.node)) L.node.ac
      U.node.ac) : WMoved r P0 U := by
  obtain ⟨qs, hqs, hS⟩ := h
  obtain ⟨hhs, qs', hqs', hstep⟩ := writeStep_iff.mp hs
  have conv : ∀ {x y : Node}, Extends (eraseFrame (Goldilocks.Node.frame L.node)) x y →
      LocalExtends U x y := fun hxy => (LocalExtends.of_erase hxy).congr hf
  have back : ∀ {x y : Node}, LocalExtends L x y → LocalExtends U x y := fun hxy => hxy.congr hf
  refine ⟨qs' ++ qs, by rw [hqs', hqs, List.append_assoc], fun l hl => ?_⟩
  rcases hstep l hl with ⟨l₁, h₁, hf₁, hs₁, hx₁, -⟩ | ⟨q, hq, hqΦ, hqs₁, hko, hw, hfw, hheld⟩
  · rcases hS l₁ h₁ with ⟨l₀, h₀, hf₀, hs₀, hx₀⟩ |
        ⟨q, hq, hqs₀, hko, ⟨x, hc, hx⟩, hfw, hheld⟩
    · exact Or.inl ⟨l₀, h₀, hf₀.trans hf₁, hs₀.trans hs₁, (conv hx₁).trans (back hx₀)⟩
    · refine Or.inr ⟨q, List.mem_append_right _ hq, hqs₀.trans hs₁,
        fun hk => hf₁ ▸ hko hk, ⟨x, hc, (conv hx₁).trans (back hx)⟩, fun hk hf => ?_,
        fun b hb => ?_⟩
      · obtain ⟨f, x', hf', hfx, hc', hsc, hfB, hfg⟩ := hfw hk (hf₁.trans hf)
        exact ⟨f, x', (conv hx₁).trans (back hf'), hfx, hc', hsc, hfB, hfg⟩
      obtain ⟨hbs, u, hu⟩ := hheld b hb
      exact ⟨hbs, u, hhs hu⟩
  · obtain ⟨x, hx, hc⟩ := writes_iff.mp hw
    refine Or.inr ⟨q, List.mem_append_left _ hq, hqs₁, hko, ⟨x, hc, conv (hqΦ ▸ hx)⟩,
      fun hk hf => ?_, hheld⟩
    obtain ⟨f, x', hf', hfx, hc', hsc, hfB, hfg⟩ := fastWrites_iff.mp (hfw hk hf)
    exact ⟨f, x', conv (hqΦ ▸ hf'), hfx, hc', hsc, hfB, hfg⟩

/-- **`WMoved` lifts through node events.** -/
theorem wMoved_step (r : (epbsSystem ep V).Run) (P0 : Local ep (Model.pubOf r.1))
    (ok : Wire.Object (Model.pubOf r.1).n → Prop) (G : Time → Prop) :
    NodeStepOn ok G (WMoved r P0) := by
  have acStep : ∀ (L : Local ep (Model.pubOf r.1)) (t : Time) (c : (epbsAC (params L)).Call),
      c ≠ .restart → AC.NodeChain (sp := params L) L.node → WMoved r P0 L →
      WMoved r P0 {L with node := (Goldilocks.Node.acCall L.key L.node t c).1} := by
    intro L t c hc hn hq
    obtain ⟨-, hb, -, -⟩ := AC.nodeChain_iff.mp hn
    exact hq.writeStep rfl (writeStep_step (AC.erase_anchored hb) rfl L.node.ac L.key c hc)
  refine ⟨fun L U _ _ hq _ hn => hq.grow ⟨[], by rw [hn]; rfl⟩ (by rw [hn]) (by rw [hn])
      (by rw [hn]),
    fun L U _ _ hq _ hf ⟨tal, dec, rcp, inp, blk, ha⟩ =>
      hq.grow ⟨_, by rw [ha]⟩ (by rw [ha]) (by rw [hf]) (by rw [ha]),
    fun L m hn _ hq _ _ => (acStep L L.time (.message m) nofun hn hq).grow ⟨[], rfl⟩ rfl
      (fun _ h => h) (fun _ h => h),
    fun L B hn _ hq _ hbind => ?_,
    fun L a hn _ hq _ => hq.grow ⟨[], rfl⟩ rfl
      (by
        change L.node.fg.tree ⊆ (L.node.fg.onAttestation a).tree
        rw [(Goldilocks.Store.tree_grows _ _ _ L.node.fg (AC.nodeChain_iff.mp hn).1).2 a])
      (fun _ h => h),
    fun L t hn _ hq _ => acStep L t .tick nofun hn hq⟩
  unfold Goldilocks.Node.onBlock
  split
  · exact hq
  split
  · exact hq
  rename_i fg' hfg
  have hr := (AC.nodeChain_iff.mp hn).1
  have hT : fg'.tree = insert B L.node.fg.tree :=
    (Goldilocks.Store.tree_grows _ _ _ L.node.fg hr).1 B fg' hfg
  let L' : Local ep (Model.pubOf r.1) := {L with node := {L.node with fg := fg'}}
  have hq' : WMoved r P0 L' :=
    hq.grow ⟨[], rfl⟩ rfl (by
      change L.node.fg.tree ⊆ fg'.tree
      rw [hT]
      exact Set.subset_insert _ _) (fun _ h => h)
  exact acStep L' L.time (.block B) nofun (AC.nodeChain_fgBlock hn hfg hbind) hq'

end Compat

variable {r : (epbsSystem ep V).Run}

/-- **One event's fast locks with their writing reads.** -/
theorem wMoved_atCut_succ (v : V) {j : Nat} :
    Compat.WMoved r (Reads.atCut r v j) (Reads.atCut r v (j + 1)) := by
  by_cases hr : ∃ t, r.2.events[j]? = some (.restart v t)
  · obtain ⟨t, he⟩ := hr
    obtain ⟨-, hn⟩ := Compat.atCut_succ_restart he
    refine ⟨[], by rw [hn]; rfl, fun l hl => ?_⟩
    rw [hn] at hl
    exact Or.inl ⟨l, hl, rfl, rfl, .refl _⟩
  · exact Family.nodeStepOn_succ r (Compat.wMoved_step r _ _ (fun _ => True)) v j
      (fun _ _ _ _ => ⟨trivial, trivial⟩) (fun t h => hr ⟨t, h⟩) Compat.wMoved_refl

/-- The store grows across an event. -/
theorem store_grows_atCut_succ (v : V) {j : Nat} :
    (Reads.atCut r v j).node.fg.tree ⊆ (Reads.atCut r v (j + 1)).node.fg.tree := by
  by_cases hr : ∃ t, r.2.events[j]? = some (.restart v t)
  · obtain ⟨t, he⟩ := hr
    obtain ⟨-, hn⟩ := Compat.atCut_succ_restart he
    rw [hn]
    exact fun _ h => h
  · exact (Compat.grows_iff.mp (Family.nodeStepOn_succ r (Compat.grows_step _ _ (fun _ => True))
      v j (fun _ _ _ _ => ⟨trivial, trivial⟩) (fun t h => hr ⟨t, h⟩)
      (Compat.grows_refl _))).2

/-- The tallies an event appends, as `talliesAt`. -/
theorem mem_talliesAt_of_append {v : V} {j : Nat} {qs}
    (h : (Reads.atCut r v (j + 1)).node.ac.tallies = qs ++ (Reads.atCut r v j).node.ac.tallies)
    {q : Tally (Fintype.card V)} : q ∈ Reads.talliesAt r v j ↔ q ∈ qs := by
  unfold Reads.talliesAt
  dsimp only
  rw [h, List.length_append, Nat.add_sub_cancel, List.take_left]
  exact List.mem_reverse

/-- The ballots a read recorded by `v` at event `j` holds or supports are of its slot and in
`v`'s pool after the event. -/
def ReadPooled (r : (epbsSystem ep V).Run) (v : V) (j : Nat) (q : Tally (Fintype.card V)) :
    Prop :=
  ∀ b ∈ q.heads.held ∪ q.heads.support, b.slot = q.slot ∧
    ∃ u, (b, u) ∈ (Reads.atCut r v (j + 1)).node.ac.heads

theorem readPooled_iff {v : V} {j : Nat} {q : Tally (Fintype.card V)} : ReadPooled r v j q ↔
    ∀ b ∈ q.heads.held ∪ q.heads.support, b.slot = q.slot ∧
      ∃ u, (b, u) ∈ (Reads.atCut r v (j + 1)).node.ac.heads := Iff.rfl

/-- A pooled read's ballots are seated. -/
theorem ReadPooled.seated (hv : (epbsSystem ep V).Valid r) {v : V} {j : Nat}
    {q : Tally (Fintype.card V)} (h : ReadPooled r v j q) :
    ∀ b ∈ q.heads.held ∪ q.heads.support, b.signer ∈ r.2.sel (.c1 q.slot) := by
  intro b hb
  obtain ⟨hbs, u, hu⟩ := h b hb
  exact hbs ▸ (Compat.seated_iff.mp (Compat.seated_atCut hv v (j + 1))).2 _ hu

/-- **Every lock at a cut lies below a read of its slot**, with the fast threshold of a
regular writer: `writer_atCut`, and when the read is regular and the lock fast, a node `f` above
the lock's target in the holder's store, below the read's confirmation in its frame, with at
least half the committee in the read's score at `f` (stock's counted supporters,
Goldilocks/Lemmas/Growing/AC/Transfer.lean:154-158). -/
theorem writer_atCut_fast (v : V) :
    ∀ i, ∀ l ∈ (Reads.atCut r v i).node.ac.locks,
    ∃ j < i, ∃ q ∈ Reads.talliesAt r v j, q.slot = l.slot ∧ ReadPooled r v j q ∧
      (q.kind = .optimistic → l.fast = true) ∧ (∃ x,
      Compat.Confirms (Family.params (Reads.atCut r v i)) q x ∧
      LocalExtends (Reads.atCut r v i) l.target x) ∧
      (q.kind = .regular → l.fast = true → ∃ f x,
        LocalExtends (Reads.atCut r v i) l.target f ∧ Extends q.frame f x ∧
        Compat.Confirms (Family.params (Reads.atCut r v i)) q x ∧
        (Family.params (Reads.atCut r v i)).committeeSize ≤
          2 * q.heads.score (Extends q.frame f) ∧
        (∃ B ∈ q.frame.tree, B.root = f.root) ∧
        f ≠ ⟨(Family.params (Reads.atCut r v i)).genesisRoot, .pending⟩) := by
  intro i
  induction i with
  | zero =>
    intro l hl
    change l ∈ ([] : List Lock) at hl
    cases hl
  | succ j ih =>
    intro l hl
    obtain ⟨qs, hqs, hS⟩ := wMoved_atCut_succ (r := r) v (j := j)
    have hgrow : (Reads.atCut r v j).node.fg.tree ⊆ (Reads.atCut r v (j + 1)).node.fg.tree :=
      store_grows_atCut_succ v
    rcases hS l hl with ⟨l₀, h₀, hf₀, hs₀, hx⟩ | ⟨q, hq, hqs', hko, ⟨x, hc, hx⟩, hfw, hheld⟩
    · obtain ⟨j', hj', q, hq, hqs'', hse, hko, ⟨x, hc, hx'⟩, hfw⟩ := ih l₀ h₀
      refine ⟨j', by omega, q, hq, hqs''.trans hs₀, hse, fun hk => hf₀ ▸ hko hk,
        ⟨x, hc, hx.trans (hx'.mono hgrow)⟩, fun hk hf => ?_⟩
      obtain ⟨f, x', hf', hfx, hc', hsc, hfB, hfg⟩ := hfw hk (hf₀.trans hf)
      exact ⟨f, x', hx.trans (hf'.mono hgrow), hfx, hc', hsc, hfB, hfg⟩
    · exact ⟨j, by omega, q, (mem_talliesAt_of_append hqs).mpr hq, hqs', hheld, hko,
        ⟨x, hc, hx⟩, hfw⟩

/-- **Every lock at a cut lies below a read of its slot** recorded by its holder at an
earlier event: the read's confirmation is above the lock's target in the holder's store, and the
read's ballots are seated. -/
theorem writer_atCut (v : V) :
    ∀ i, ∀ l ∈ (Reads.atCut r v i).node.ac.locks,
    ∃ j < i, ∃ q ∈ Reads.talliesAt r v j, q.slot = l.slot ∧ ReadPooled r v j q ∧
      (q.kind = .optimistic → l.fast = true) ∧ ∃ x,
      Compat.Confirms (Family.params (Reads.atCut r v i)) q x ∧
      LocalExtends (Reads.atCut r v i) l.target x := fun i l hl =>
  let ⟨j, hj, q, hq, h1, h2, h3, h4, _⟩ := writer_atCut_fast v i l hl
  ⟨j, hj, q, hq, h1, h2, h3, h4⟩

/-- **The same in the state an awake tick's duty prefix reaches**, with the fast threshold of
a regular writer (`writer_atCut_fast`). -/
theorem writer_tickPre_fast (v : V) {j : Nat} {t : Time}
    (he : r.2.events[j]? = some (.tick v t))
    (hw : r.1.awake v t = true) {pre post : List Duty}
    (hds : (Model.protoOf (epbsFamily ep) r.1).duties t = pre ++ post) :
    let L := (Family.tickPre r v j t pre).1.st
    ∀ l ∈ L.node.ac.locks,
      ∃ j' < j + 1, ∃ q ∈ Reads.talliesAt r v j', q.slot = l.slot ∧ ReadPooled r v j' q ∧
        (q.kind = .optimistic → l.fast = true) ∧ (∃ x,
        Compat.Confirms (Family.params L) q x ∧ LocalExtends L l.target x) ∧
        (q.kind = .regular → l.fast = true → ∃ f x, LocalExtends L l.target f ∧
          Extends q.frame f x ∧ Compat.Confirms (Family.params L) q x ∧
          (Family.params L).committeeSize ≤ 2 * q.heads.score (Extends q.frame f) ∧
          (∃ B ∈ q.frame.tree, B.root = f.root) ∧
            f ≠ ⟨(Family.params L).genesisRoot, .pending⟩) := by
  intro L l hl
  have hpre := (Family.nodeStepOn_tickPre r (Compat.wMoved_step r (Reads.atCut r v j) _
    (fun _ => True)) v he hw trivial hds Compat.wMoved_refl).1
  have hpost := Family.nodeStepOn_tickPost r (Compat.wMoved_step r L _ (fun _ => True)) v he hw
    trivial hds Compat.wMoved_refl
  have hgrow := (Compat.grows_iff.mp (Family.nodeStepOn_tickPre r
    (Compat.grows_step (Reads.atCut r v j) _ (fun _ => True)) v he hw trivial hds
    (Compat.grows_refl _)).1).2
  have hgrowH := (Compat.grows_iff.mp (Family.nodeStepOn_tickPost r
    (Compat.grows_step L _ (fun _ => True)) v he hw trivial hds (Compat.grows_refl _))).1
  obtain ⟨qs, hqs, hS⟩ := hpre
  obtain ⟨qs', hqs', -⟩ := hpost
  rcases hS l hl with ⟨l₀, h₀, hf₀, hs₀, hx⟩ | ⟨q, hq, hqs₁, hko, ⟨x, hc, hx⟩, hfw, hheld⟩
  · obtain ⟨j', hj', q, hq, hqs'', hse, hko, ⟨x, hc, hx'⟩, hfw⟩ := writer_atCut_fast v j l₀ h₀
    refine ⟨j', by omega, q, hq, hqs''.trans hs₀, hse, fun hk => hf₀ ▸ hko hk,
      ⟨x, hc, hx.trans (hx'.mono hgrow)⟩, fun hk hf => ?_⟩
    obtain ⟨f, x', hf', hfx, hc', hsc, hfB, hfg⟩ := hfw hk (hf₀.trans hf)
    exact ⟨f, x', hx.trans (hf'.mono hgrow), hfx, hc', hsc, hfB, hfg⟩
  · refine ⟨j, by omega, q, (mem_talliesAt_of_append (qs := qs' ++ qs) ?_).mpr
      (List.mem_append_right _ hq), hqs₁,
      fun b hb => ?_, hko, ⟨x, hc, hx⟩, hfw⟩
    · rw [hqs', hqs, List.append_assoc]
    · obtain ⟨hbs, u, hu⟩ := hheld b hb
      exact ⟨hbs, u, hgrowH hu⟩

/-- **The same in the state an awake tick's duty prefix reaches** (the state the `.attest` duty
reads): its locks lie below a read of their slot recorded by the holder at the tick's event
or before. -/
theorem writer_tickPre (v : V) {j : Nat} {t : Time}
    (he : r.2.events[j]? = some (.tick v t))
    (hw : r.1.awake v t = true) {pre post : List Duty}
    (hds : (Model.protoOf (epbsFamily ep) r.1).duties t = pre ++ post) :
    let L := (Family.tickPre r v j t pre).1.st
    ∀ l ∈ L.node.ac.locks,
      ∃ j' < j + 1, ∃ q ∈ Reads.talliesAt r v j', q.slot = l.slot ∧ ReadPooled r v j' q ∧
        (q.kind = .optimistic → l.fast = true) ∧ ∃ x,
        Compat.Confirms (Family.params L) q x ∧ LocalExtends L l.target x := fun l hl =>
  let ⟨j', hj', q, hq, h1, h2, h3, h4, _⟩ := writer_tickPre_fast v he hw hds l hl
  ⟨j', hj', q, hq, h1, h2, h3, h4⟩

end Consensus.EpbsGoldilocks

end
