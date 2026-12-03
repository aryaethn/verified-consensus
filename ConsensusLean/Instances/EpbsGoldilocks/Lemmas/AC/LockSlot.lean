module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.OwnHeadProvenance
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Lemmas.Model.Laws

/-! # Lock slots before a slot start

Before a node processes anything at or after the start of slot `c + 1`, every block it holds has
slot at most `c`, every lock it holds has slot at most `c`, and every refined (FULL or EMPTY)
lock target is named by a held block of slot below `c`. At the proposer's tick at the start of
slot `s + 1`, no lock targets a refined status child of a slot-`s` beacon. -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks

namespace AC

open Goldilocks.AC (ACParams)

variable {sp : ACParams}

/-- A refined node is named by a block of `T` of slot below `c`. -/
def RefinedBelow (T : Set (Beacon sp.n)) (c : Nat) (x : Node) : Prop :=
  x.status ≠ .pending → ∃ X ∈ T, X.root = x.root ∧ X.slot < c

theorem refinedBelow_iff {T : Set (Beacon sp.n)} {c : Nat} {x : Node} :
    RefinedBelow T c x ↔ (x.status ≠ .pending → ∃ X ∈ T, X.root = x.root ∧ X.slot < c) :=
  Iff.rfl

/-- **A refined path starts at least as low as it ends, strictly unless it stays refined.**
Along a refined path from a block `A` naming `x` to `y`, the block naming `y` has slot above
`A`'s, or at least `A`'s with `y` refined. -/
theorem slot_lt_of_extends_refined {n : Nat} {Φ : Frame n}
    (hRoot : Set.InjOn (fun B : Beacon n => B.root) Φ.tree) {x y : Node} (h : Extends Φ x y)
    (hx : x.status ≠ .pending) {A : Beacon n} (hA : A ∈ Φ.tree) (ha : A.root = x.root) :
    ∃ B ∈ Φ.tree, B.root = y.root ∧
      (A.slot < B.slot ∨ (A.slot ≤ B.slot ∧ y.status ≠ .pending)) := by
  induction h with
  | refl => exact ⟨A, hA, ha, Or.inr ⟨le_rfl, hx⟩⟩
  | @tail y z _ he ih =>
    obtain ⟨B, hB, hBy, hAB⟩ := ih
    obtain ⟨C, hC, hCy, he | ⟨hz, D, hD, hDz, hCD⟩⟩ := he
    · obtain rfl := hRoot hC hB (hCy.trans hBy.symm)
      refine ⟨C, hC, he.2.1.symm, Or.inl ?_⟩
      rcases hAB with h | h
      · exact h
      · exact (h.2 he.1).elim
    · obtain rfl := hRoot hC hB (hCy.trans hBy.symm)
      refine ⟨D, hD, hDz, Or.inl ?_⟩
      rcases hAB with h | h
      · exact h.trans hCD.2.1
      · exact lt_of_le_of_lt h.1 hCD.2.1

section Call

variable {A : State sp.n} {Φ : Frame sp.n} {t : Time} {T : Set (Beacon sp.n)} {c : Nat}
  (hsub : Φ.tree ⊆ T) (hRT : Set.InjOn (fun B : Beacon sp.n => B.root) T)
  (hTc : ∀ X ∈ T, X.slot ≤ c)
include hsub hRT hTc

/-- A lock target's slot bound: its slot is at most `c` and a refined target is named below
`c`. -/
def SlotOk (T : Set (Beacon sp.n)) (c : Nat) (l : Lock) : Prop :=
  l.slot ≤ c ∧ RefinedBelow T c l.target

omit hsub hRT hTc in
theorem slotOk_iff {l : Lock} : SlotOk T c l ↔ l.slot ≤ c ∧ RefinedBelow T c l.target := Iff.rfl

/-- A rooted ancestor of a target named below `c` is named below `c`. -/
theorem refinedBelow_of_extends {x y : Node} (hy : RefinedBelow T c y) (h : Extends Φ x y)
    (hx : ∃ X ∈ Φ.tree, X.root = x.root) : RefinedBelow T c x := by
  intro hs
  obtain ⟨X, hX, hXx⟩ := hx
  obtain ⟨B, hB, hBy, hXB⟩ :=
    slot_lt_of_extends_refined (hRT.mono hsub) h hs hX hXx
  refine ⟨X, hsub hX, hXx, ?_⟩
  rcases hXB with hlt | ⟨hle, hyp⟩
  · exact lt_of_lt_of_le hlt (hTc B (hsub hB))
  · obtain ⟨Y, hY, hYy, hYc⟩ := hy hyp
    obtain rfl := hRT (hsub hB) hY (hBy.trans hYy.symm)
    exact lt_of_le_of_lt hle hYc

/-- Live locks keep the bound. -/
theorem live_slotOk (hA : ∀ l ∈ A.locks, SlotOk T c l) {l : Lock} (hl : l ∈ live sp A Φ t) :
    SlotOk T c l := by
  obtain ⟨l₀, h₀, -, -, hs, -, -, -, hx⟩ := mem_live hl
  exact ⟨hs ▸ (hA l₀ h₀).1,
    refinedBelow_of_extends hsub hRT hTc (hA l₀ h₀).2 hx (live_root hl)⟩

/-- Unlocked locks keep the bound. -/
theorem unlock_slotOk (hFt : Φ.F ∈ Φ.tree) (hA : ∀ l ∈ A.locks, SlotOk T c l)
    {V : Declaration sp.n Node} {batch : Nat} {l : Lock}
    (hl : l ∈ (unlock sp A Φ t V batch).locks) : SlotOk T c l := by
  obtain ⟨l₀, hl₀, hs, -, -, hk, hd⟩ := unlock_locks hl
  have h₀ := live_slotOk hsub hRT hTc hA hl₀
  by_cases hb : l₀.slot < batch
  · refine ⟨hs ▸ h₀.1, ?_⟩
    rcases hd hb with h | ⟨x, hx, hFx, hxl, -⟩
    · rw [h]; intro hp; exact (hp rfl).elim
    · rw [hx]
      exact refinedBelow_of_extends hsub hRT hTc h₀.2 hxl
        (root_of_extends ⟨Φ.F, hFt, rfl⟩ hFx)
  · rw [hk (Nat.le_of_not_lt hb)]; exact h₀

omit hRT hTc in
/-- A candidate of a slot at most `c` is named below `c` when refined. -/
theorem candidate_refinedBelow {s : Nat} (hs : s ≤ c) {x : Node}
    (hx : Confirmation.Candidate Φ s x) : RefinedBelow T c x := by
  obtain ⟨B, hB, -, hr, h⟩ := hx
  intro hp
  exact ⟨B, hsub hB, hr, lt_of_lt_of_le (h.resolve_left hp) hs⟩

omit hRT hTc in
/-- An optimistic selection at a time of slot at most `c` is named below `c` when refined. -/
theorem select_refinedBelow (hct : sp.slot t ≤ c) {joined : Prop} {veto : Node → Prop}
    {V : Declaration sp.n Node} {x : Node}
    (hx : Confirmation.optimisticSelect sp Φ t joined veto V = some x) : RefinedBelow T c x := by
  unfold Confirmation.optimisticSelect at hx
  dsimp only at hx
  split at hx
  · exact candidate_refinedBelow hsub hct (Confirmation.deepest_spec hx).1.1
  · contradiction

/-- An optimistic step at a time of slot at most `c` keeps the bound. -/
theorem optimistic_slotOk (hct : sp.slot t ≤ c) (hA : ∀ l ∈ A.locks, SlotOk T c l) {l : Lock}
    (hl : l ∈ (optimistic sp A Φ t).locks) : SlotOk T c l := by
  rcases optimistic_locks hl with h | h | ⟨hs, h⟩
  · exact hA l h
  · exact live_slotOk hsub hRT hTc hA h
  · exact ⟨hs ▸ hct, select_refinedBelow hsub hct h⟩

/-- A regular confirmation of a batch at most `c` keeps the bound. -/
theorem regular_slotOk (hA : ∀ l ∈ A.locks, SlotOk T c l) {s : Nat} (hs : s ≤ c) {l : Lock}
    (hl : l ∈ (regular sp A Φ t s).locks) : SlotOk T c l := by
  classical
  unfold regular at hl
  dsimp only at hl
  split at hl
  · exact hA l hl
  · rcases List.mem_append.mp hl with hl | hl
    · rcases List.mem_append.mp hl with hl | hl <;>
      · simp only [Option.mem_toList, Option.map_eq_some_iff] at hl
        obtain ⟨y, hy, rfl⟩ := hl
        exact ⟨hs, candidate_refinedBelow hsub hs (Confirmation.deepest_spec hy).1.1.1⟩
    · exact live_slotOk hsub hRT hTc hA hl

/-- A HEAD attempt at a time of slot at most `c` keeps the bound. -/
theorem tryHead_slotOk (hFt : Φ.F ∈ Φ.tree) (hct : sp.slot t ≤ c)
    (hA : ∀ l ∈ A.locks, SlotOk T c l) (self : Fin sp.n) {l : Lock}
    (hl : l ∈ (tryHead sp A Φ t self).1.locks) : SlotOk T c l := by
  rcases tryHead_locks self hl with h | ⟨U, hU, h | h | ⟨hs, h⟩⟩
  · exact hA l h
  · exact unlock_slotOk hsub hRT hTc hFt hA (hU ▸ h)
  · exact live_slotOk hsub hRT hTc
      (fun l hl => unlock_slotOk hsub hRT hTc hFt hA (hU ▸ hl)) h
  · exact ⟨hs ▸ hct, select_refinedBelow hsub hct h⟩

/-- A tick at a time of slot at most `c` keeps the bound. -/
theorem tick_slotOk (hFt : Φ.F ∈ Φ.tree) (hct : sp.slot t ≤ c)
    (hA : ∀ l ∈ A.locks, SlotOk T c l) (self : Fin sp.n) {l : Lock}
    (hl : l ∈ (tick sp A Φ t self).1.locks) : SlotOk T c l := by
  rcases tick_locks self hl with h | h | ⟨-, -, h⟩
  · exact hA l h
  · exact tryHead_slotOk hsub hRT hTc hFt hct hA self h
  · exact regular_slotOk hsub hRT hTc hA (le_trans (Nat.sub_le _ _) hct) h

/-- The anchor is the root node or a live target, so a refined anchor is named below `c`. -/
theorem anchor_refinedBelow (hA : ∀ l ∈ A.locks, SlotOk T c l) :
    RefinedBelow T c (anchor sp A Φ t) := by
  rcases anchor_cases (sp := sp) (A := A) (Φ := Φ) (t := t) with h | ⟨l, hl, he⟩
  · rw [h]; intro hp; exact (hp rfl).elim
  · rw [← he]; exact (live_slotOk hsub hRT hTc hA hl).2

end Call

/-- **Every AC call at a time of slot at most `c` keeps the bound** in its erased frame. -/
theorem step_slotOk {A : State sp.n} {Φ : Frame sp.n} {t : Time} {T : Set (Beacon sp.n)}
    {c : Nat} (hsub : (eraseFrame Φ).tree ⊆ T)
    (hRT : Set.InjOn (fun B : Beacon sp.n => B.root) T) (hTc : ∀ X ∈ T, X.slot ≤ c)
    (hFt : (eraseFrame Φ).F ∈ (eraseFrame Φ).tree) (hct : sp.slot t ≤ c)
    (hA : ∀ l ∈ A.locks, SlotOk T c l) (self : Fin sp.n) (call : (epbsAC sp).Call) :
    ∀ l ∈ ((epbsAC sp).step self A Φ t call).1.locks, SlotOk T c l := by
  have hE : ∀ l ∈ (eraseState A).locks, SlotOk T c l := hA
  cases call with
  | tick => exact fun l hl => tick_slotOk hsub hRT hTc hFt hct hE self hl
  | proposal => exact fun l hl => hE l (proposal_locks ▸ hl)
  | toFG => exact hE
  | message m =>
    exact fun l hl => tryHead_slotOk hsub hRT hTc hFt hct
      (fun l hl => optimistic_slotOk hsub hRT hTc hct
        (fun l hl => hE l ((receive_locks m).1 ▸ hl)) hl) self hl
  | block B =>
    refine fun l hl => tryHead_slotOk hsub hRT hTc hFt hct
      (fun l hl => optimistic_slotOk hsub hRT hTc hct ?_ hl) self hl
    intro l hl
    split at hl
    · exact hE l hl
    · exact hE l hl
  | restart => exact hE

/-- **The node-level lock-slot bound.** Every held block has slot at most `c`, and every lock has
slot at most `c` with a refined target named by a held block of slot below `c`. -/
def LockSlot (c : Nat) (nd : Goldilocks.NodeState (epbsAC sp)) : Prop :=
  (∀ B ∈ nd.fg.tree, B.slot ≤ c) ∧ ∀ l ∈ nd.ac.locks, l.slot ≤ c ∧
    (l.target.status ≠ .pending → ∃ X ∈ nd.fg.tree, X.root = l.target.root ∧ X.slot < c)

theorem lockSlot_iff {c : Nat} {nd : Goldilocks.NodeState (epbsAC sp)} :
    LockSlot c nd ↔ (∀ B ∈ nd.fg.tree, B.slot ≤ c) ∧ ∀ l ∈ nd.ac.locks, l.slot ≤ c ∧
      (l.target.status ≠ .pending → ∃ X ∈ nd.fg.tree, X.root = l.target.root ∧ X.slot < c) :=
  Iff.rfl

/-- The bound reads only the held blocks and the locks. -/
theorem lockSlot_keep {c : Nat} {nd nd' : Goldilocks.NodeState (epbsAC sp)} (h : LockSlot c nd)
    (hf : nd'.fg.tree = nd.fg.tree) (hl : nd'.ac.locks = nd.ac.locks) : LockSlot c nd' := by
  obtain ⟨hT, hL⟩ := h
  refine ⟨hf ▸ hT, fun l hlk => ?_⟩
  rw [hl] at hlk
  rw [hf]
  exact hL l hlk

/-- The erased tree of a node with the bound, as the call-level setting of `SlotOk`. -/
private theorem erased_setting {c : Nat} {nd : Goldilocks.NodeState (epbsAC sp)} (hn : NodeChain nd)
    (h : LockSlot c nd) :
    (eraseFrame (Goldilocks.Node.frame nd)).tree ⊆ eraseBlock '' nd.fg.tree ∧
    Set.InjOn (fun B : Beacon sp.n => B.root) (eraseBlock '' nd.fg.tree) ∧
    (∀ X ∈ eraseBlock '' nd.fg.tree, X.slot ≤ c) ∧
    (eraseFrame (Goldilocks.Node.frame nd)).F ∈ (eraseFrame (Goldilocks.Node.frame nd)).tree ∧
    ∀ l ∈ nd.ac.locks, SlotOk (eraseBlock '' nd.fg.tree) c l := by
  obtain ⟨hr, -, -, -⟩ := nodeChain_iff.mp hn
  obtain ⟨hT, hL⟩ := h
  have hcoh := (Store.accepted_tree _ _ _ nd.fg hr).2.1
  refine ⟨?_, ?_, ?_, erase_F_mem hr, fun l hl => ⟨(hL l hl).1, fun hp => ?_⟩⟩
  · rintro _ ⟨X, hX, rfl⟩
    exact ⟨X, hX.1, rfl⟩
  · rintro _ ⟨X, hX, rfl⟩ _ ⟨Y, hY, rfl⟩ he
    rw [hcoh.1 hX hY he]
  · rintro _ ⟨X, hX, rfl⟩
    exact hT X hX
  · obtain ⟨X, hX, hr', hs⟩ := (hL l hl).2 hp
    exact ⟨eraseBlock X, ⟨X, hX, rfl⟩, hr', hs⟩

/-- **An AC call at a time of slot at most `c` keeps the node-level bound.** -/
theorem lockSlot_acCall {c : Nat} {nd : Goldilocks.NodeState (epbsAC sp)} (hn : NodeChain nd)
    (h : LockSlot c nd) (self : Fin sp.n) {t : Time} (hct : sp.slot t ≤ c)
    (call : (epbsAC sp).Call) : LockSlot c (Goldilocks.Node.acCall self nd t call).1 := by
  obtain ⟨hsub, hRT, hTc, hFt, hA⟩ := erased_setting hn h
  refine ⟨h.1, fun l hl => ?_⟩
  have h := step_slotOk hsub hRT hTc hFt hct hA self call l hl
  refine ⟨h.1, fun hp => ?_⟩
  obtain ⟨_, ⟨X, hX, rfl⟩, hr', hs⟩ := h.2 hp
  exact ⟨X, hX, hr', hs⟩

/-- **The tick at a slot start changes no lock.** At the first instant of a slot the AC tick
neither attempts a HEAD nor confirms. -/
theorem lockSlot_tick_start {c : Nat} {nd : Goldilocks.NodeState (epbsAC sp)} (h : LockSlot c nd)
    (self : Fin sp.n) {t : Time} (ht : t = sp.ts (sp.slot t)) :
    LockSlot c (Goldilocks.Node.acCall self nd t .tick).1 := by
  refine lockSlot_keep h rfl ?_
  change (tick sp (eraseState nd.ac) _ t self).1.locks = nd.ac.locks
  have hΔ : (0 : Int) < sp.Δ := sp.toParams.hΔ
  have h1 : ¬ t = sp.ts (sp.slot t) + sp.Δ := fun h => by
    exact absurd (ht.symm.trans h) (ne_of_lt (lt_add_of_pos_right _ hΔ))
  have h2 : ¬ t = sp.ts (sp.slot t) + 2 * sp.Δ := fun h => by
    exact absurd (ht.symm.trans h) (ne_of_lt (lt_add_of_pos_right _ (Int.mul_pos (by decide) hΔ)))
  unfold tick
  simp only [h1, h2, ↓reduceIte]
  split <;> rfl

/-- **A refined anchor after unlock is below `c`.** At a node with the bound, the anchor of any
unlock of its locks, when refined, has every frame block naming it of slot below `c`. -/
theorem anchor_unlock_slot_lt {c : Nat} {nd : Goldilocks.NodeState (epbsAC sp)}
    (hn : NodeChain nd) (h : LockSlot c nd) (t : Time) (V : Declaration sp.n Node) (batch : Nat)
    {B : Beacon sp.n}
    (hB : B ∈ (eraseFrame (Goldilocks.Node.frame nd)).tree)
    (hr : B.root = (anchor sp (unlock sp (eraseState nd.ac) (eraseFrame (Goldilocks.Node.frame nd))
      t V batch) (eraseFrame (Goldilocks.Node.frame nd)) t).root)
    (hs : (anchor sp (unlock sp (eraseState nd.ac) (eraseFrame (Goldilocks.Node.frame nd))
      t V batch) (eraseFrame (Goldilocks.Node.frame nd)) t).status ≠ .pending) :
    B.slot < c := by
  obtain ⟨hsub, hRT, hTc, hFt, hA⟩ := erased_setting hn h
  obtain ⟨X, hX, hXr, hXc⟩ := anchor_refinedBelow hsub hRT hTc
    (fun l hl => unlock_slotOk hsub hRT hTc hFt hA hl) hs
  obtain rfl := hRT (hsub hB) hX (hr.trans hXr.symm)
  exact hXc

/-- **No lock targets a refined child of a held block of slot `c`.** -/
theorem lockSlot_not_refined {c : Nat} {nd : Goldilocks.NodeState (epbsAC sp)} (hn : NodeChain nd)
    (h : LockSlot c nd) {l : Lock} (hl : l ∈ nd.ac.locks) {B : Beacon sp.n} (hB : B ∈ nd.fg.tree)
    (hBs : B.slot = c) {st : Status} (hst : st ≠ .pending) : l.target ≠ ⟨B.root, st⟩ := by
  intro he
  obtain ⟨hr, -, -, -⟩ := nodeChain_iff.mp hn
  obtain ⟨X, hX, hXr, hXc⟩ := (h.2 l hl).2 (by rw [he]; exact hst)
  rw [he] at hXr
  obtain rfl := (Store.accepted_tree _ _ _ nd.fg hr).2.1.1 hX hB hXr
  omega

/-- **A node block call at a time of slot at most `c` keeps the node-level bound.** -/
theorem lockSlot_onBlock {c : Nat} {nd : Goldilocks.NodeState (epbsAC sp)} (hn : NodeChain nd)
    (h : LockSlot c nd) (self : Fin sp.n) {t : Time} (hct : sp.slot t ≤ c) (B : Beacon sp.n)
    (hbind : ∀ Q ∈ nd.fg.tree, B.parent = some Q.root →
      B.acPayload.parentPayload = none ∨ B.acPayload.parentPayload = some Q.acPayload.bid.digest) :
    LockSlot c (Goldilocks.Node.onBlock self nd t B).1 := by
  unfold Goldilocks.Node.onBlock
  split
  · exact h
  rename_i hfut
  split
  · exact h
  · rename_i fg' hfg
    obtain ⟨hr, -, -, -⟩ := nodeChain_iff.mp hn
    have hT' : fg'.tree = insert B nd.fg.tree := (Store.tree_grows _ _ _ nd.fg hr).1 B fg' hfg
    have h' : LockSlot c { nd with fg := fg' } := by
      obtain ⟨hT, hL⟩ := h
      refine ⟨?_, fun l hl => ?_⟩
      · intro X hX
        change X ∈ fg'.tree at hX
        rw [hT'] at hX
        rcases hX with rfl | hX
        · exact le_trans (Nat.le_of_not_lt hfut) hct
        · exact hT X hX
      · refine ⟨(hL l hl).1, fun hp => ?_⟩
        obtain ⟨X, hX, hr', hs⟩ := (hL l hl).2 hp
        refine ⟨X, ?_, hr', hs⟩
        change X ∈ fg'.tree
        rw [hT']
        exact Set.mem_insert_of_mem _ hX
    exact lockSlot_acCall (nodeChain_fgBlock hn hfg hbind) h' self hct _

/-- An initial node satisfies the bound for every `c`. -/
theorem lockSlot_init (c : Nat) (a : State sp.n) (ha : a.locks = []) :
    LockSlot c (Goldilocks.Node.initWith (epbsAC sp) a) := by
  refine ⟨fun C hC => ?_, fun l hl => ?_⟩
  · have hC' : (Goldilocks.Store.init (P := sp.toParams) (epbsAC sp).genesisPayload).blocks
        C.root = some C := hC
    unfold Goldilocks.Store.init at hC'
    dsimp only at hC'
    split at hC'
    · obtain rfl := Option.some.inj hC'
      exact Nat.zero_le _
    · cases hC'
  · change l ∈ a.locks at hl
    rw [ha] at hl
    cases hl

end AC

namespace Family

open Goldilocks Model Wire

variable {ep : EpbsParams} {p : Public}

/-- The slot of a time before the start of slot `c + 1` is at most `c`. -/
theorem slot_le_of_lt (L : Local ep p) {c : Nat} {t : Time} (ht : t < 4 * p.ΔAC * (c + 1 : Nat)) :
    (params L).slot t ≤ c := by
  by_contra hc
  have hne : (params L).slot t ≠ 0 := by omega
  have hP := Nat.findGreatest_of_ne_zero (P := fun s => (params L).toParams.slotTime s ≤ t) rfl hne
  change 4 * p.ΔAC * ((params L).slot t : Int) ≤ t at hP
  have h4 : (0 : Int) < 4 * p.ΔAC := Int.mul_pos (by decide) p.ΔAC_pos
  have := Int.lt_of_mul_lt_mul_left (lt_of_le_of_lt hP ht) h4.le
  push_cast at this
  omega

/-- **The lock-slot bound lifts while the clock stays before the start of slot `c + 1`.** -/
theorem lockSlot_lift (ok : Object p.n → Prop) (c : Nat) :
    NodeLiftOn (ep := ep) (p := p) ok (fun t => t < 4 * p.ΔAC * (c + 1 : Nat))
      (fun L => AC.LockSlot (sp := params L) c L.node) := by
  refine ⟨fun k own => AC.lockSlot_init c _ rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro L U _ _ hq _ hn
    rw [hn]; exact hq
  · rintro L U _ _ hq _ hf ⟨tal, dec, rcp, inp, blk, ha⟩
    exact AC.lockSlot_keep hq (by rw [hf]) (by rw [ha])
  · intro L m hn _ hq hG _
    exact AC.lockSlot_acCall hn hq _ (slot_le_of_lt L hG) _
  · intro L B hn _ hq hG hbind
    exact AC.lockSlot_onBlock hn hq _ (slot_le_of_lt L hG) B hbind
  · intro L a hn _ hq _
    obtain ⟨hr, -, -, -⟩ := AC.nodeChain_iff.mp hn
    exact AC.lockSlot_keep hq ((Store.tree_grows _ _ _ L.node.fg hr).2 a) rfl
  · intro L t hn _ hq hG
    exact AC.lockSlot_acCall hn hq _ (slot_le_of_lt L hG) _
  · intro L _ _ _ _ hq
    exact AC.lockSlot_keep hq rfl rfl

section Run

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The guard hypothesis of `nodeLiftOn_atCut` for the clock bound `4ΔAC(c + 1)`: when every
tick and delivery of `v` before cut `i` is before the start of slot `c + 1`, so is the node's
clock just before each of them. -/
theorem slotGuard_atCut (r : (epbsSystem ep V).Run) (hv : (epbsSystem ep V).Valid r) (v : V)
    {i : Nat} (hi : i ≤ r.2.events.length) (c : Nat)
    (hT : ∀ j < i, ∀ e, r.2.events[j]? = some e → e.node = v → e.phase ≠ 0 →
      e.time < 4 * r.1.ΔAC * (c + 1 : Nat)) :
    ∀ j < i, ∀ e, r.2.events[j]? = some e → e.node = v → e.phase ≠ 0 →
      e.time < 4 * r.1.ΔAC * (c + 1 : Nat) ∧
        (Reads.atCut r v j).time < 4 * r.1.ΔAC * (c + 1 : Nat) := by
  intro j hj e he hn hp
  have hG := hT j hj e he hn hp
  refine ⟨hG, lt_of_le_of_lt ?_ hG⟩
  have hjl : j < r.2.events.length := lt_of_lt_of_le hj hi
  have hcut : r.2.cutTime (j + 1) = e.time := by simp only [Run.cutTime, he]
  have hle : r.2.cutTime j ≤ e.time := hcut ▸
    ((sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono j (j + 1) (by omega) hjl
  exact (key_time_queuedHeads r hv v hjl.le).2.2.1.trans hle

/-- **The lock-slot bound at a cut.** When every tick and delivery of node `v` before cut `i`
is before the start of slot `c + 1`, the node holds blocks of slot at most `c` and locks of slot
at most `c` whose refined targets are named by held blocks of slot below `c`. -/
theorem lockSlot_atCut (r : (epbsSystem ep V).Run) (hv : (epbsSystem ep V).Valid r) (v : V)
    {i : Nat} (hi : i ≤ r.2.events.length) (c : Nat)
    (hT : ∀ j < i, ∀ e, r.2.events[j]? = some e → e.node = v → e.phase ≠ 0 →
      e.time < 4 * r.1.ΔAC * (c + 1 : Nat)) :
    AC.LockSlot (sp := params (Reads.atCut r v i)) c (Reads.atCut r v i).node :=
  (nodeLiftOn_atCut r (lockSlot_lift _ c) v i (slotGuard_atCut r hv v hi c hT)).1

/-- Before node `v`'s tick at the start of slot `s + 1`, all of its ticks and deliveries are
before that start: events are ordered restarts, ticks, deliveries at one time, and the tick is
unique. -/
theorem events_before_slotStart (r : (epbsSystem ep V).Run) (hv : (epbsSystem ep V).Valid r)
    {v : V} {i s : Nat} {t : Time} (ht : t = 4 * r.1.ΔAC * (s + 1 : Nat))
    (he : r.2.events[i]? = some (Event.tick v t)) :
    ∀ j < i, ∀ e, r.2.events[j]? = some e → e.node = v → e.phase ≠ 0 →
      e.time < 4 * r.1.ΔAC * (s + 1 : Nat) := by
  have hil : i < r.2.events.length := (List.getElem?_eq_some_iff.mp he).1
  intro j hj e hje hn hp
  change r.2.ExecutionValid at hv
  have hjl : j < r.2.events.length := hj.trans hil
  have hk := List.pairwise_iff_getElem.mp hv.sorted j i hjl hil hj
  have hj' : r.2.events[j] = e :=
    Option.some.inj ((List.getElem?_eq_getElem hjl).symm.trans hje)
  have hi' : r.2.events[i] = Event.tick v t :=
    Option.some.inj ((List.getElem?_eq_getElem hil).symm.trans he)
  rw [hj', hi'] at hk
  rcases hk with hlt | ⟨heq, hph⟩
  · exact ht ▸ hlt
  · exfalso
    cases e with
    | restart w τ => exact hp rfl
    | deliver w o τ => simp [Event.phase] at hph
    | tick w τ =>
      change w = v at hn
      change τ = t at heq
      subst hn heq
      exact (Nat.ne_of_lt hj) ((hv.nodup.getElem_inj_iff).mp (hj'.trans hi'.symm))

/-- **The lock-slot bound before the tick at a slot start.** Before node `v`'s tick at the
start of slot `s + 1`, its held blocks and locks have slot at most `s` and its refined lock targets
are named by held blocks of slot below `s`. -/
theorem lockSlot_before_slotStart (r : (epbsSystem ep V).Run) (hv : (epbsSystem ep V).Valid r)
    {v : V} {i s : Nat} {t : Time} (ht : t = 4 * r.1.ΔAC * (s + 1 : Nat))
    (he : r.2.events[i]? = some (Event.tick v t)) :
    AC.LockSlot (sp := params (Reads.atCut r v i)) s (Reads.atCut r v i).node :=
  lockSlot_atCut r hv v (List.getElem?_eq_some_iff.mp he).1.le s
    (events_before_slotStart r hv ht he)

end Run

end Family

end Consensus.EpbsGoldilocks

end
