module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Kernel
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LockStep
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LockMove
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PoolSeats
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Lemmas.Model.Laws

/-! # Refined provenance of honest fast locks (`RefinedCountedBefore`)

The refined form of the indexed fast-lock provenance of OnCarrier.lean (`countedBallot_atCut`,
`countedBallot_tickPre`), for the lock family `JointLock r σ` of Joint.lean: a fast lock held by
an honest node at a cut, or in the state its `.attest` duty reads, has an honest block at its
root and an honest counted ballot of its slot, emitted at an earlier event, whose target refines
the lock's target (`RunExtends`, statuses kept).

It mirrors C-AC's route with refined ancestry in the node's store tree (`StoreExtends`) in place
of store ancestry:

* `RMoved` (as `Compat.Moved`, LockMove.lean): every fast lock is an earlier one moved to a
  refined ancestor, or a new write counted by half of the committee with pool ballots whose
  targets refine it. Each AC step is a `Compat.LockStep`, already refined in the erased frame;
  erasure keeps roots, parents, slots and the payload binding, so the frame's refined paths are
  paths of the store tree (`extends_of_erase`);
* the counted step and the induction over cuts and tick prefixes, as `counted_step`,
  `countedIn_atCut` and `countedIn_tickPre`;
* emissions from `pool_ballot_emitted` (OnCarrier.lean) and the committee fault bound. -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

/-! ### Refined ancestry in a store -/

/-- Refined ancestry grows with the tree. -/
theorem extends_mono {n : Nat} {Φ Ψ : Frame n} (h : Φ.tree ⊆ Ψ.tree) {x y : Node}
    (hx : Extends Φ x y) : Extends Ψ x y := by
  induction hx with
  | refl => exact .refl
  | tail _ he ih =>
    obtain ⟨B, hB, hBr, he⟩ := he
    refine ih.tail ⟨B, h hB, hBr, ?_⟩
    rcases he with he | ⟨hp, C, hC, hCr, hb⟩
    · exact Or.inl he
    · exact Or.inr ⟨hp, C, h hC, hCr, hb⟩

/-- **Erasure keeps refined paths**: it changes only the payment evidence of a header, so a
refined path of an erased frame is a path of any tree holding the frame's blocks. -/
theorem extends_of_erase {n : Nat} {Ψ Φ : Frame n} (h : Ψ.tree ⊆ Φ.tree) {x y : Node}
    (hx : Extends (eraseFrame Ψ) x y) : Extends Φ x y := by
  induction hx with
  | refl => exact .refl
  | tail _ he ih =>
    obtain ⟨_, ⟨X, hX, rfl⟩, hBr, he⟩ := he
    refine ih.tail ⟨X, h hX, hBr, ?_⟩
    rcases he with he | ⟨hp, _, ⟨Y, hY, rfl⟩, hCr, hb⟩
    · exact Or.inl he
    · refine Or.inr ⟨hp, Y, h hY, hCr, ?_⟩
      obtain ⟨h1, h2, h3⟩ := hb
      exact ⟨h1, h2, h3⟩

/-- Refined ancestry in the store tree of a node state. -/
def LocalExtends {p : Model.Public} (L : Family.Local ep p) (x y : Node) : Prop :=
  Extends ⟨L.node.fg.tree, L.node.fg.F, ∅⟩ x y

theorem localExtends_iff {p : Model.Public} {L : Family.Local ep p} {x y : Node} :
    LocalExtends L x y ↔ Extends ⟨L.node.fg.tree, L.node.fg.F, ∅⟩ x y := Iff.rfl

theorem LocalExtends.mono {p : Model.Public} {L U : Family.Local ep p}
    (h : L.node.fg.tree ⊆ U.node.fg.tree) {x y : Node} (hx : LocalExtends L x y) :
    LocalExtends U x y :=
  extends_mono h hx

theorem LocalExtends.trans {p : Model.Public} {L : Family.Local ep p} {x y z : Node}
    (h₁ : LocalExtends L x y) (h₂ : LocalExtends L y z) : LocalExtends L x z :=
  Relation.ReflTransGen.trans h₁ h₂

/-- A refined path of the store of an honest node is a run path. -/
theorem runExtends_of_local {r : (epbsSystem ep V).Run} {L : Family.Local ep (Model.pubOf r.1)}
    (hsub : L.node.fg.tree ⊆ HonestBlocks r) {R : Beacon (Fintype.card V)} (hR : R ∈ HonestBlocks r)
    {x y : Node} (h : LocalExtends L x y) : RunExtends r x y :=
  ⟨R, hR, extends_mono (Ψ := ⟨HonestBlocks r, R, ∅⟩) hsub h⟩

/-! ### Fast locks across one event, refined -/

namespace Compat

open Goldilocks Family

/-- Fast locks of `L` moved from `P0` to a refined ancestor, or newly counted with slot start at
most `T`, with pool ballots refining them. -/
def RMoved (r : (epbsSystem ep V).Run) (P0 : Local ep (Model.pubOf r.1)) (T : Time)
    (L : Local ep (Model.pubOf r.1)) : Prop :=
  ∀ l ∈ L.node.ac.locks, l.fast = true →
    (∃ l₀ ∈ P0.node.ac.locks, l₀.fast = true ∧ l₀.slot = l.slot ∧
      LocalExtends L l.target l₀.target) ∨
    (4 * r.1.ΔAC * l.slot ≤ T ∧ ∃ S : Finset (Fin (Fintype.card V)),
      min (Fintype.card V) ep.headSeats ≤ 2 * S.card ∧
      ∀ k ∈ S, ∃ a : HeadVote (Fintype.card V), ∃ u, a.signer = k ∧ a.slot = l.slot ∧
        (a, u) ∈ L.node.ac.heads ∧ LocalExtends L l.target a.target)

theorem rMoved_iff {r : (epbsSystem ep V).Run} {P0 : Local ep (Model.pubOf r.1)} {T : Time}
    {L : Local ep (Model.pubOf r.1)} : RMoved r P0 T L ↔
    ∀ l ∈ L.node.ac.locks, l.fast = true →
      (∃ l₀ ∈ P0.node.ac.locks, l₀.fast = true ∧ l₀.slot = l.slot ∧
        LocalExtends L l.target l₀.target) ∨
      (4 * r.1.ΔAC * l.slot ≤ T ∧ ∃ S : Finset (Fin (Fintype.card V)),
        min (Fintype.card V) ep.headSeats ≤ 2 * S.card ∧
        ∀ k ∈ S, ∃ a : HeadVote (Fintype.card V), ∃ u, a.signer = k ∧ a.slot = l.slot ∧
          (a, u) ∈ L.node.ac.heads ∧ LocalExtends L l.target a.target) := Iff.rfl

variable {r : (epbsSystem ep V).Run} {P0 : Local ep (Model.pubOf r.1)} {T : Time}

theorem rMoved_refl : RMoved r P0 T P0 :=
  fun l hl hf => Or.inl ⟨l, hl, hf, rfl, .refl⟩

theorem RMoved.grow {L U : Local ep (Model.pubOf r.1)} (h : RMoved r P0 T L)
    (hl : U.node.ac.locks = L.node.ac.locks) (hh : L.node.ac.heads ⊆ U.node.ac.heads)
    (ht : L.node.fg.tree ⊆ U.node.fg.tree) : RMoved r P0 T U := by
  intro l hlU hf
  rcases h l (hl ▸ hlU) hf with ⟨l₀, h₀, hf₀, hs₀, hx⟩ | ⟨hT, S, hc, hS⟩
  · exact Or.inl ⟨l₀, h₀, hf₀, hs₀, hx.mono ht⟩
  · refine Or.inr ⟨hT, S, hc, fun k hk => ?_⟩
    obtain ⟨a, u, h1, h2, h3, h4⟩ := hS k hk
    exact ⟨a, u, h1, h2, hh h3, h4.mono ht⟩

theorem RMoved.lockStep {L U : Local ep (Model.pubOf r.1)} (h : RMoved r P0 T L)
    (hf : U.node.fg = L.node.fg) {t : Time} (ht : 0 ≤ t ∧ t ≤ T)
    (hs : LockStep (sp := params L) (eraseFrame (Goldilocks.Node.frame L.node)) t L.node.ac
      U.node.ac) : RMoved r P0 T U := by
  obtain ⟨hh, hstep⟩ := lockStep_iff.mp hs
  have conv : ∀ {x y : Node}, Extends (eraseFrame (Goldilocks.Node.frame L.node)) x y →
      LocalExtends U x y := by
    intro x y hxy
    have h' : LocalExtends L x y := extends_of_erase (Ψ := Goldilocks.Node.frame L.node)
      (Φ := ⟨L.node.fg.tree, L.node.fg.F, ∅⟩) (fun _ h => h.1) hxy
    unfold LocalExtends at h' ⊢
    rw [hf]; exact h'
  have back : ∀ {x y : Node}, LocalExtends L x y → LocalExtends U x y := by
    intro x y hxy
    unfold LocalExtends at hxy ⊢
    rw [hf]; exact hxy
  intro l hl hfl
  rcases hstep l hl hfl with ⟨l₁, h₁, hf₁, hs₁, hx₁⟩ | ⟨hslot, S, hc, hS⟩
  · rcases h l₁ h₁ hf₁ with ⟨l₀, h₀, hf₀, hs₀, hx₀⟩ | ⟨hT, S, hc, hS⟩
    · exact Or.inl ⟨l₀, h₀, hf₀, hs₀.trans hs₁, (conv hx₁).trans (back hx₀)⟩
    · refine Or.inr ⟨hs₁ ▸ hT, S, hc, fun k hk => ?_⟩
      obtain ⟨a, u, h1, h2, h3, h4⟩ := hS k hk
      exact ⟨a, u, h1, h2.trans hs₁, hh h3, (conv hx₁).trans (back h4)⟩
  · refine Or.inr ⟨?_, S, hc, fun k hk => ?_⟩
    · have hle : (l.slot : Int) ≤ (params L).slot t := by
        rcases hslot with h | h <;> omega
      have := (ProtocolBlocks.ts_le_iff_le_slot (params L) ht.1 l.slot).2 hle
      exact this.trans ht.2
    · obtain ⟨a, u, h1, h2, h3, h4⟩ := hS k hk
      exact ⟨a, u, h1, h2, h3, conv h4⟩

/-- **`RMoved` lifts through node events** whose clocks are in `[0, T]`. -/
theorem rMoved_step (r : (epbsSystem ep V).Run) (P0 : Local ep (Model.pubOf r.1)) (T : Time)
    (ok : Wire.Object (Model.pubOf r.1).n → Prop) :
    NodeStepOn ok (fun τ => 0 ≤ τ ∧ τ ≤ T) (RMoved r P0 T) := by
  have acStep : ∀ (L : Local ep (Model.pubOf r.1)) (t : Time) (c : (epbsAC (params L)).Call),
      c ≠ .restart → AC.NodeChain (sp := params L) L.node → RMoved r P0 T L → 0 ≤ t ∧ t ≤ T →
      RMoved r P0 T {L with node := (Goldilocks.Node.acCall L.key L.node t c).1} := by
    intro L t c hc hn hq ht
    obtain ⟨-, hb, -, -⟩ := AC.nodeChain_iff.mp hn
    exact hq.lockStep rfl ht (lockStep_step (AC.erase_anchored hb) rfl L.node.ac L.key c hc)
  refine ⟨fun L U _ _ hq _ hn => hq.grow (by rw [hn]) (by rw [hn]) (by rw [hn]),
    fun L U _ _ hq _ hf ⟨tal, dec, rcp, inp, blk, ha⟩ =>
      hq.grow (by rw [ha]) (by rw [ha]) (by rw [hf]),
    fun L m hn _ hq hG _ => acStep L L.time (.message m) nofun hn hq hG,
    fun L B hn _ hq hG hbind => ?_,
    fun L a hn _ hq _ => hq.grow rfl (fun _ h => h)
      (by
        change L.node.fg.tree ⊆ (L.node.fg.onAttestation a).tree
        rw [(Goldilocks.Store.tree_grows _ _ _ L.node.fg (AC.nodeChain_iff.mp hn).1).2 a]),
    fun L t hn _ hq hG => acStep L t .tick nofun hn hq hG⟩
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
  have hq' : RMoved r P0 T L' :=
    hq.grow rfl (fun _ h => h) (by
      change L.node.fg.tree ⊆ fg'.tree
      rw [hT]
      exact Set.subset_insert _ _)
  exact acStep L' L.time (.block B) nofun (AC.nodeChain_fgBlock hn hfg hbind) hq' hG

end Compat

/-! ### The counted step and the induction over cuts -/

variable {r : (epbsSystem ep V).Run}

private theorem cutTime_succ_mem' (hv : (epbsSystem ep V).Valid r) {j : Nat}
    (hj : j < r.2.events.length) :
    0 ≤ r.2.cutTime (j + 1) ∧ r.2.cutTime (j + 1) ≤ r.2.horizon := by
  have hv' : r.2.ExecutionValid := hv
  simp only [Model.Run.cutTime, List.getElem?_eq_getElem hj]
  exact hv'.in_horizon _ (List.getElem_mem hj)

private theorem rMoved_atCut_succ (hv : (epbsSystem ep V).Valid r) (v : V) {j : Nat}
    (hj : j < r.2.events.length) :
    Compat.RMoved r (Reads.atCut r v j) (r.2.cutTime (j + 1)) (Reads.atCut r v (j + 1)) := by
  by_cases hr : ∃ t, r.2.events[j]? = some (.restart v t)
  · obtain ⟨t, he⟩ := hr
    obtain ⟨-, hn⟩ := Compat.atCut_succ_restart he
    refine Compat.rMoved_iff.mpr fun l hl hf => ?_
    rw [hn] at hl
    exact Or.inl ⟨l, hl, hf, rfl, .refl⟩
  · refine Family.nodeStepOn_succ r (Compat.rMoved_step r _ _ _) v j ?_ (fun t h => hr ⟨t, h⟩)
      Compat.rMoved_refl
    intro e he _ _
    have hT := cutTime_succ_mem' hv hj
    have hte : r.2.cutTime (j + 1) = e.time := by simp only [Model.Run.cutTime, he]
    obtain ⟨-, h0, hle, -⟩ := Family.key_time_queuedHeads r hv v hj.le
    have hmono := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
      j (j + 1) (by omega) hj
    refine ⟨⟨hte ▸ hT.1, hte ▸ le_rfl⟩, h0, ?_⟩
    exact hle.trans hmono

/-- Refined counted provenance of a lock in the node state `L`, with emissions before `i`. -/
private def RCountedIn (r : (epbsSystem ep V).Run) (L : Family.Local ep (Model.pubOf r.1))
    (i : Nat) (l : Lock) : Prop :=
  ∃ τ, 4 * r.1.ΔAC * l.slot ≤ τ ∧ τ ≤ r.2.horizon ∧
    ∃ S : Finset (Fin (Fintype.card V)), S ⊆ r.2.sel (.c1 l.slot) ∧
      min (Fintype.card V) ep.headSeats ≤ 2 * S.card ∧
      ∀ k ∈ S, r.2.point.HonestAt (r.2.key k) τ →
        ∃ a : HeadVote (Fintype.card V), ∃ j', j' < i ∧ a.signer = k ∧ a.slot = l.slot ∧
          EmittedAt r a j' ∧ LocalExtends L l.target a.target

private theorem rcounted_step (hv : (epbsSystem ep V).Valid r) {v : V}
    {j : Nat} (hj : j < r.2.events.length) {L : Family.Local ep (Model.pubOf r.1)}
    (hM : Compat.RMoved r (Reads.atCut r v j) (r.2.cutTime (j + 1)) L) (hS : Compat.Seated r L)
    (htree : (Reads.atCut r v j).node.fg.tree ⊆ L.node.fg.tree)
    (hheads : L.node.ac.heads ⊆ (Reads.atCut r v (j + 1)).node.ac.heads)
    (ih : ∀ l₀ ∈ (Reads.atCut r v j).node.ac.locks, l₀.fast = true →
      RCountedIn r (Reads.atCut r v j) j l₀) :
    ∀ l ∈ L.node.ac.locks, l.fast = true → RCountedIn r L (j + 1) l := by
  intro l hl hf
  rcases Compat.rMoved_iff.mp hM l hl hf with ⟨l₀, hl₀, hf₀, hs₀, hx⟩ | ⟨hT, S, hc, hS'⟩
  · obtain ⟨τ, hτs, hτH, S, hSK, hc, hS'⟩ := ih l₀ hl₀ hf₀
    refine ⟨τ, hs₀ ▸ hτs, hτH, S, hs₀ ▸ hSK, hc, fun k hk hkh => ?_⟩
    obtain ⟨a, j', hj', has, hasl, ha, hext⟩ := hS' k hk hkh
    exact ⟨a, j', by omega, has, hasl.trans hs₀, ha, hx.trans (hext.mono htree)⟩
  · refine ⟨r.2.cutTime (j + 1), hT, (cutTime_succ_mem' hv hj).2, S, fun k hk => ?_, hc,
      fun k hk hkh => ?_⟩
    · obtain ⟨a, u, rfl, has, ha, -⟩ := hS' k hk
      exact has ▸ (Compat.seated_iff.mp hS).2 _ ha
    · obtain ⟨a, u, rfl, has, ha, hext⟩ := hS' k hk
      obtain ⟨j', hj', he⟩ := pool_ballot_emitted hv hj (hheads ha) hkh
      exact ⟨a, j', hj', rfl, has, he, hext⟩

private theorem rcountedIn_atCut (hv : (epbsSystem ep V).Valid r) (v : V) :
    ∀ i, i ≤ r.2.events.length → ∀ l ∈ (Reads.atCut r v i).node.ac.locks,
      l.fast = true → RCountedIn r (Reads.atCut r v i) i l := by
  intro i
  induction i with
  | zero =>
    intro _ l hl
    change l ∈ ([] : List Lock) at hl
    cases hl
  | succ j ih =>
    intro hj
    have hjl : j < r.2.events.length := hj
    exact rcounted_step hv hjl (rMoved_atCut_succ hv v hjl) (Compat.seated_atCut hv v (j + 1))
      (store_tree_mono_atCut r v hjl) (fun _ h => h) (ih hjl.le)

private theorem rcountedIn_tickPre (hv : (epbsSystem ep V).Valid r)
    {v : V} {j : Nat} {t : Time} (he : r.2.events[j]? = some (.tick v t))
    (hw : r.1.awake v t = true) {pre post : List Duty}
    (hds : (Model.protoOf (epbsFamily ep) r.1).duties t = pre ++ post) :
    ∀ l ∈ (Family.tickPre r v j t pre).1.st.node.ac.locks, l.fast = true →
      RCountedIn r (Family.tickPre r v j t pre).1.st (j + 1) l := by
  have hj : j < r.2.events.length := (List.getElem?_eq_some_iff.mp he).1
  have hte : r.2.cutTime (j + 1) = t := by simp only [Model.Run.cutTime, he]; rfl
  have h0 : 0 ≤ t := hte ▸ (cutTime_succ_mem' hv hj).1
  have hM := (Family.nodeStepOn_tickPre r (Compat.rMoved_step r _ t _) v he hw ⟨h0, le_rfl⟩
    hds Compat.rMoved_refl).1
  have hg₁ := (Family.nodeStepOn_tickPre r (Compat.grows_step _ _ fun _ => True) v he hw trivial
    hds (Compat.grows_refl _)).1
  have hg₂ := Family.nodeStepOn_tickPost r (Compat.grows_step _ _ fun _ => True) v he hw trivial
    hds (Compat.grows_refl _)
  exact rcounted_step hv hj (hte ▸ hM) (Compat.seated_tickPre hv v he hw hds)
    (Compat.grows_iff.mp hg₁).2 (Compat.grows_iff.mp hg₂).1 (rcountedIn_atCut hv v j hj.le)

/-- An honest counted signer under the committee fault bound (as OnCarrier's `counted_honest`). -/
private theorem counted_honest' {σ : Nat} (hF : CommitteeHonestHalf r σ) {l : Lock}
    (hσ : σ ≤ l.slot) {τ : Time} (hτs : 4 * r.1.ΔAC * l.slot ≤ τ) (hτH : τ ≤ r.2.horizon)
    {S : Finset (Fin (Fintype.card V))} (hSK : S ⊆ r.2.sel (.c1 l.slot))
    (hc : min (Fintype.card V) ep.headSeats ≤ 2 * S.card) :
    ∃ k ∈ S, r.2.point.HonestAt (r.2.key k) τ := by
  classical
  have hsub : (r.2.sel (.c1 l.slot)).filter (fun k => ¬ r.2.point.HonestAt (r.2.key k) τ) ⊆
      (r.2.sel (.c1 l.slot)).filter
        (fun k => ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon) := by
    intro k hk
    obtain ⟨hk, hkτ⟩ := Finset.mem_filter.mp hk
    exact Finset.mem_filter.mpr ⟨hk, fun hh => hkτ fun hf => hh (r.2.faultyAt_mono hτH hf)⟩
  have hF' : 2 * (r.2.sel (.c1 l.slot) ∩ (r.2.sel (.c1 l.slot)).filter
      (fun k => ¬ r.2.point.HonestAt (r.2.key k) τ)).card <
      min (Fintype.card V) ep.headSeats := by
    rw [Finset.inter_eq_right.mpr (Finset.filter_subset _ _)]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Finset.card_le_card hsub))
      (committeeHonestHalf_iff.mp hF l.slot hσ (hτs.trans hτH))
  obtain ⟨k₀, hk₀, hk₀F⟩ := Compat.half_quorum_honest hSK hc hF'
  refine ⟨k₀, hk₀, ?_⟩
  by_contra h
  exact hk₀F (Finset.mem_filter.mpr ⟨hSK hk₀, h⟩)

/-- From refined counted provenance in an honest node state to `RefinedCountedBefore`'s
conclusion. -/
private theorem refinedCounted_of_in {σ : Nat} (hF : CommitteeHonestHalf r σ)
    {L : Family.Local ep (Model.pubOf r.1)} (hsub : L.node.fg.tree ⊆ HonestBlocks r)
    (hheld : ∀ l ∈ L.node.ac.locks, ∃ X ∈ L.node.fg.tree, X.root = l.target.root)
    {n : Nat} {l : Lock} (hl : l ∈ L.node.ac.locks) (hσ : σ ≤ l.slot)
    (h : RCountedIn r L n l) :
    (∃ R ∈ HonestBlocks r, R.root = l.target.root) ∧
      ∃ a j, j < n ∧ EmittedAt r a j ∧ a.slot = l.slot ∧ RunExtends r l.target a.target := by
  obtain ⟨R, hR, hRr⟩ := hheld l hl
  obtain ⟨τ, hτs, hτH, S, hSK, hc, hS⟩ := h
  obtain ⟨k, hk, hkh⟩ := counted_honest' hF hσ hτs hτH hSK hc
  obtain ⟨a, j', hj', -, hasl, ha, hext⟩ := hS k hk hkh
  exact ⟨⟨R, hsub hR, hRr⟩, a, j', hj', ha, hasl, runExtends_of_local hsub (hsub hR) hext⟩

/-- **`RefinedCountedBefore` for the joint lock family**, from the committee fault bound. -/
theorem refinedCountedBefore_of_run (hv : (epbsSystem ep V).Valid r) {σ : Nat}
    (hF : CommitteeHonestHalf r σ) : RefinedCountedBefore r (JointLock r σ) := by
  rw [refinedCountedBefore_iff]
  intro l n hln
  rcases jointLock_iff.mp hln with h | ⟨v, j, t, pre, post, rfl, he, hw, hds, hvH, hl, hf, hσ⟩
  · obtain ⟨hn, v, hvn, hl, hf, hσ⟩ := honestFastLock_iff.mp h
    exact refinedCounted_of_in hF (store_subset_honestBlocks hv hn hvn)
      (AC.nodeChain_iff.mp (Family.nodeChain_atCut r v n)).2.2.1 hl hσ
      (rcountedIn_atCut hv v n hn l hl hf)
  · have hj : j < r.2.events.length := (List.getElem?_eq_some_iff.mp he).1
    have hte : r.2.cutTime (j + 1) = t := by simp only [Model.Run.cutTime, he]; rfl
    have hτH : t ≤ r.2.horizon := hte ▸ (cutTime_succ_mem' hv hj).2
    have hvt : r.2.point.HonestAt v (r.2.cutTime (j + 1)) :=
      hte ▸ fun hf' => hvH (r.2.faultyAt_mono hτH hf')
    have hc := (Family.nodeStepOn_tickPre r (Compat.grows_step _ _ fun _ => True) v he hw trivial
      (pre := pre) (post := .attest :: post) hds (Compat.grows_refl _)).2.1
    have hsub := (tickPre_store_sub hv he hw hds).trans (store_subset_honestBlocks hv hj hvt)
    exact refinedCounted_of_in hF hsub (AC.nodeChain_iff.mp hc).2.2.1 hl hσ
      (rcountedIn_tickPre hv he hw hds l hl hf)

end Consensus.EpbsGoldilocks

end
