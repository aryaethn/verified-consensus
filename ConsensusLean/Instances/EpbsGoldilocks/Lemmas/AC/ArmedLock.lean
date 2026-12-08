module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.AC
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LiveStable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined

/-! # Retaining a protected lock through one AC step -/

public section

namespace Consensus.EpbsGoldilocks.AC

open Classical in
/-- Only opponents can contribute to the unlock count if each holder's held votes are
unique and each supported holder vote is compatible with the protected node. Holders
need not be represented in the declaration for this upper bound. -/
theorem unlock_count_lt_of_holders {sp : Goldilocks.AC.ACParams} {Φ : Frame sp.n}
    {D : Declaration sp.n Node} {a : Node} {opponents : Finset (Fin sp.n)}
    (hcount : 2 * opponents.card < sp.committeeSize)
    (held_unique : ∀ i ∈ D.participants, i ∉ opponents →
      ∀ v ∈ D.held, ∀ w ∈ D.held, v.signer = i → w.signer = i → v = w)
    (support_compatible : ∀ i ∈ D.participants, i ∉ opponents →
      ∀ v ∈ D.support, v.signer = i → Extends Φ a v.target ∨ Extends Φ v.target a) :
    2 * (D.participants.filter fun i =>
      1 < (D.held.filter fun v => v.signer = i).card ∨ ∃ v ∈ D.support, v.signer = i ∧
        ¬ Extends Φ a v.target ∧ ¬ Extends Φ v.target a).card < sp.committeeSize := by
  apply lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Finset.card_le_card ?_)) hcount
  intro i hi
  obtain ⟨hpart, hbad⟩ := Finset.mem_filter.mp hi
  by_contra hn
  rcases hbad with hdup | ⟨v, hv, hvi, hleft, hright⟩
  · rw [Finset.one_lt_card] at hdup
    obtain ⟨v, hv, w, hw, hne⟩ := hdup
    obtain ⟨hv, hvi⟩ := Finset.mem_filter.mp hv
    obtain ⟨hw, hwi⟩ := Finset.mem_filter.mp hw
    exact hne (held_unique i hpart hn v hv w hw hvi hwi)
  · exact (support_compatible i hpart hn v hv hvi).elim hleft hright

open Classical in
/-- A live lock stays above the protected node across unlock. Only locks older than the batch
need a bound on the votes counted against that node. The same lock label and expiry survive
even when the target is moved to a shallower ancestor. -/
theorem unlock_keeps_armed_lock {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} {batch : Nat} {D : Declaration sp.n Node} {a : Node} {l : Lock}
    (hTree : Φ.tree.Finite) (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree)
    (hl : l ∈ live sp A Φ t) (hF : Φ.F ∈ Φ.tree) (hFp : Extends Φ ⟨Φ.F.root, .pending⟩ a)
    (hap : Extends Φ a l.target)
    (hcount : l.slot < batch → 2 * (D.participants.filter fun i =>
      1 < (D.held.filter fun v => v.signer = i).card ∨ ∃ v ∈ D.support, v.signer = i ∧
        ¬ Extends Φ a v.target ∧ ¬ Extends Φ v.target a).card < sp.committeeSize) :
    ∃ y, Extends Φ a y ∧ {l with target := y} ∈ (unlock sp A Φ t D batch).locks := by
  by_cases hbatch : l.slot < batch
  swap
  · exact ⟨l.target, hap, List.mem_map.mpr ⟨l, hl, ite_eq_right hbatch⟩⟩
  let allowed := fun y => Extends Φ ⟨Φ.F.root,.pending⟩ y ∧ Extends Φ y l.target ∧
    2 * (D.participants.filter fun i =>
      1 < (D.held.filter fun v => v.signer = i).card ∨ ∃ v ∈ D.support, v.signer = i ∧
        ¬ Extends Φ y v.target ∧ ¬ Extends Φ v.target y).card < sp.committeeSize
  have ha : allowed a := ⟨hFp, hap, hcount hbatch⟩
  obtain ⟨y, hy⟩ := Confirmation.deepest_exists hTree ha (fun _ hy =>
    root_of_extends ⟨Φ.F, hF, rfl⟩ hy.1)
  have hyl := (Confirmation.deepest_spec hy).1.2.1
  refine ⟨y, Confirmation.extends_deepest hTree hRoot hy ha (extends_total hRoot hap hyl),
    List.mem_map.mpr ⟨l, hl, ?_⟩⟩
  rw [ite_eq_left hbatch]
  change {l with target := (Confirmation.deepest Φ allowed).getD ⟨Φ.F.root, .pending⟩} = _
  rw [hy, Option.getD_some]

open Classical in
/-- A new optimistic lock cannot evict the projection of an unexpired lock
whose protected prefix still belongs to the domain. -/
theorem optimistic_keeps_armed_lock {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} {a : Node} {l : Lock}
    (hTree : Φ.tree.Finite) (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree)
    (hr : ∃ B ∈ Φ.tree, B.root = a.root) (hDomain : domain sp A Φ Φ.tree a)
    (hl : l ∈ A.locks) (hExpiry : sp.slot t ≤ l.expiry) (hal : Extends Φ a l.target) :
    ∃ x, Extends Φ a x ∧ {l with target := x} ∈ (optimistic sp A Φ t).locks := by
  rw [optimistic_locks_eq]
  split
  · exact ⟨l.target, hal, by simpa using hl⟩
  · obtain ⟨m, hm, hs, hf, he, ham⟩ :=
      exists_live hTree hRoot hl hExpiry (root_of_extends hr hal) hDomain hal
    refine ⟨m.target, ham, List.mem_cons_of_mem _ ?_⟩
    have eq : {l with target := m.target} = m := by
      cases m; cases l; exact Lock.mk.injEq .. |>.mpr ⟨rfl, hs.symm, hf.symm, he.symm⟩
    exact eq.symm ▸ hm

open Classical in
/-- The post-cast optimistic update preserves an armed lock's label, kind and
expiry. If it writes a new lock, the old one is reprojected in the same frame;
the protected node's domain membership holds after pooling the local HEAD. -/
theorem tryHead_keeps_armed_lock {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} {a : Node} {l : Lock}
    (hTree : Φ.tree.Finite) (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree)
    (hF : Φ.F ∈ Φ.tree) (hFa : Extends Φ ⟨Φ.F.root, .pending⟩ a)
    (hDomain : domain sp A Φ Φ.tree a)
    (hl : l ∈ A.locks) (hExpiry : sp.slot t ≤ l.expiry) (hal : Extends Φ a l.target)
    (hcount : l.slot < sp.slot t - 1 → 2 * ((views sp A Φ t false).participants.filter fun i =>
      1 < ((views sp A Φ t false).held.filter fun v => v.signer = i).card ∨
        ∃ v ∈ (views sp A Φ t false).support, v.signer = i ∧
        ¬ Extends Φ a v.target ∧ ¬ Extends Φ v.target a).card < sp.committeeSize)
    (self : Fin sp.n) :
    ∃ x, Extends Φ a x ∧ {l with target := x} ∈ (tryHead sp A Φ t self).1.locks := by
  have ha := root_of_extends ⟨Φ.F, hF, rfl⟩ hFa
  obtain ⟨m, hm, hs, hf, he, ham⟩ :=
    exists_live hTree hRoot hl hExpiry (root_of_extends ha hal) hDomain hal
  obtain ⟨x, hax, hx⟩ := unlock_keeps_armed_lock (batch := sp.slot t - 1)
    hTree hRoot hm hF hFa ham (fun hb => hcount (hs ▸ hb))
  have hmx : {m with target := x} = {l with target := x} := by
    cases m; cases l; exact Lock.mk.injEq .. |>.mpr ⟨rfl, hs, hf, he⟩
  rw [hmx] at hx
  have hw : {l with target := x} ∈ (walk sp A Φ t false).1.locks := hx
  have hd : domain sp (walk sp A Φ t false).1 Φ Φ.tree a := hDomain
  unfold tryHead
  dsimp only
  split
  · exact ⟨l.target, hal, by simpa using hl⟩
  generalize walk sp A Φ t false = w at hw hd ⊢
  obtain ⟨U, H, d⟩ := w
  dsimp only at hw hd ⊢
  split
  · exact ⟨l.target, hal, by simpa using hl⟩
  split
  · exact ⟨x, hax, hw⟩
  · exact optimistic_keeps_armed_lock (l := {l with target := x}) hTree hRoot ha hd hw hExpiry hax

open Classical in
/-- The regular gate either leaves the lock alone or retains its live
projection alongside the new locks. No claim about the gate's result is needed. -/
theorem regular_keeps_armed_lock {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} {a : Node} {l : Lock} (s : Nat)
    (hTree : Φ.tree.Finite) (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree)
    (hF : Φ.F ∈ Φ.tree) (hFa : Extends Φ ⟨Φ.F.root, .pending⟩ a)
    (hDomain : domain sp A Φ Φ.tree a)
    (hl : l ∈ A.locks) (hExpiry : sp.slot t ≤ l.expiry) (hal : Extends Φ a l.target) :
    ∃ x, Extends Φ a x ∧ {l with target := x} ∈ (regular sp A Φ t s).locks := by
  have hr := root_of_extends (root_of_extends ⟨Φ.F, hF, rfl⟩ hFa) hal
  obtain ⟨m, hm, hs, hf, he, ham⟩ := exists_live hTree hRoot hl hExpiry hr hDomain hal
  have hml : {l with target := m.target} = m := by
    cases m; cases l; exact Lock.mk.injEq .. |>.mpr ⟨rfl, hs.symm, hf.symm, he.symm⟩
  unfold regular
  dsimp only
  split
  · exact ⟨l.target, hal, by simpa using hl⟩
  · exact ⟨m.target, ham, List.mem_append_right _ (hml.symm ▸ hm)⟩

open Classical in
/-- Only the HEAD timeout branch of a tick needs the unlock bound. The PTC
walk following the regular gate does not persist its scratch locks. -/
theorem tick_keeps_armed_lock {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} {a : Node} {l : Lock}
    (hTree : Φ.tree.Finite) (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree)
    (hF : Φ.F ∈ Φ.tree) (hFa : Extends Φ ⟨Φ.F.root, .pending⟩ a)
    (hDomain : domain sp A Φ Φ.tree a)
    (hl : l ∈ A.locks) (hExpiry : sp.slot t ≤ l.expiry) (hal : Extends Φ a l.target)
    (hcount : t = sp.ts (sp.slot t) + sp.Δ → l.slot < sp.slot t - 1 →
      2 * ((views sp A Φ t false).participants.filter fun i =>
        1 < ((views sp A Φ t false).held.filter fun v => v.signer = i).card ∨
          ∃ v ∈ (views sp A Φ t false).support, v.signer = i ∧
          ¬ Extends Φ a v.target ∧ ¬ Extends Φ v.target a).card < sp.committeeSize)
    (self : Fin sp.n) :
    ∃ x, Extends Φ a x ∧ {l with target := x} ∈ (tick sp A Φ t self).1.locks := by
  have unchanged : ∃ x, Extends Φ a x ∧ {l with target := x} ∈ A.locks :=
    ⟨l.target, hal, by simpa using hl⟩
  unfold tick
  dsimp only
  split
  · exact unchanged
  split
  · rename_i ht
    exact tryHead_keeps_armed_lock hTree hRoot hF hFa hDomain hl hExpiry hal (hcount ht) self
  split
  · generalize he : (if sp.slot t = 0 then A else regular sp A Φ t (sp.slot t - 1)) = U
    have hU : ∃ x, Extends Φ a x ∧ {l with target := x} ∈ U.locks := by
      rw [← he]
      split
      · exact unchanged
      · exact regular_keeps_armed_lock _ hTree hRoot hF hFa hDomain hl hExpiry hal
    split <;> exact hU
  · exact unchanged

open Classical in
/-- Carry an armed lock through one real AC step. The unlock test is on the
prepared voter state for inbound messages and blocks, and on the raw input
for a timeout tick. The two states can have different HEAD pools. -/
theorem step_keeps_armed_lock {sp : Goldilocks.AC.ACParams} {pre : State sp.n}
    {Ψ : Frame sp.n} {t : Time} {a : Node} {l : Lock}
    (self : Fin sp.n) (c : (epbsAC sp).Call) :
    let Φ := eraseFrame Ψ
    let A := eraseState pre
    let out := (epbsAC sp).step self pre Ψ t c
    Φ.tree.Finite → Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree →
    Φ.F ∈ Φ.tree → Extends Φ ⟨Φ.F.root, .pending⟩ a → domain sp A Φ Φ.tree a →
    l ∈ pre.locks → sp.slot t ≤ l.expiry → Extends Φ a l.target →
    (∀ U, ((U = A ∧ c = .tick ∧ t = sp.ts (sp.slot t) + sp.Δ) ∨
        AC.tryHead sp U Φ t self = out) → l.slot < sp.slot t - 1 →
      let D := views sp U Φ t false
      2 * (D.participants.filter fun i => 1 < (D.held.filter fun v => v.signer = i).card ∨
        ∃ v ∈ D.support, v.signer = i ∧ ¬ Extends Φ a v.target ∧ ¬ Extends Φ v.target a).card <
          sp.committeeSize) →
    ∃ x, Extends Φ a x ∧ {l with target := x} ∈ out.1.locks := by
  intro Φ A out hTree hRoot hF hFa hDomain hl hExpiry hal hcount
  have ha := root_of_extends ⟨Φ.F, hF, rfl⟩ hFa
  have inbound (U : State sp.n) (hL : U.locks = pre.locks)
      (hD : domain sp U Φ Φ.tree a) (h : AC.tryHead sp (optimistic sp U Φ t) Φ t self = out) :
      ∃ x, Extends Φ a x ∧ {l with target := x} ∈ out.1.locks := by
    let O := optimistic sp U Φ t
    obtain ⟨x, hax, hx⟩ := optimistic_keeps_armed_lock hTree hRoot ha hD (hL.symm ▸ hl) hExpiry hal
    have hO : domain sp O Φ Φ.tree a := by
      unfold O domain
      rw [(optimistic_holds U).1, (optimistic_holds U).2]
      exact hD
    rw [← h]
    obtain ⟨y, hay, hy⟩ := tryHead_keeps_armed_lock hTree hRoot hF hFa hO hx hExpiry hax
      (hcount O (Or.inr h)) self
    exact ⟨y, hay, hy⟩
  have unchanged (h : out.1.locks = pre.locks) :
      ∃ x, Extends Φ a x ∧ {l with target := x} ∈ out.1.locks :=
    ⟨l.target, hal, h.symm ▸ hl⟩
  cases c with
  | message m =>
    apply inbound (receive sp A t m) (receive_locks m).1 _ rfl
    obtain ⟨B, hB, hBr, ht⟩ := hDomain
    refine ⟨B, hB, hBr, ht.imp id (fun ⟨hr, hh⟩ => ⟨fun hs => ?_, hh⟩)⟩
    obtain ⟨P, ⟨u, hu⟩, hb, ⟨w, hw⟩⟩ := hr hs
    refine ⟨P, ⟨u, ?_⟩, hb, ⟨w, ?_⟩⟩
    · cases m <;> simp only [receive] <;> (try split_ifs) <;> first | exact hu |
        exact List.mem_cons_of_mem _ hu
    · cases m <;> simp only [receive] <;> (try split_ifs) <;> first | exact hw |
        exact List.mem_cons_of_mem _ hw
  | block B =>
    let C := eraseBlock B
    let U := if ∃ D u, (D,u) ∈ A.blocks ∧ D.root = C.root then A else
        {A with blocks := (C,t) :: A.blocks}
    apply inbound U _ _ rfl
    · unfold U; split <;> rfl
    · unfold U; split <;> exact hDomain
  | tick =>
    exact tick_keeps_armed_lock hTree hRoot hF hFa hDomain hl hExpiry hal
      (fun ht => hcount A (Or.inl ⟨rfl, rfl, ht⟩)) self
  | proposal =>
    apply unchanged
    change (proposal sp A Φ t).1.locks = pre.locks
    unfold proposal
    dsimp only
    split <;> rfl
  | toFG | restart => exact unchanged rfl

end Consensus.EpbsGoldilocks.AC

end
