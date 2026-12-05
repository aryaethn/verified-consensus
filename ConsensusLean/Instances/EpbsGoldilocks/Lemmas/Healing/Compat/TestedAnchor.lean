module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.Agree
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockChain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextComparable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined

/-! # Anchor order from a tested lock

When a proposer anchor comes from a tested lock, an opposing seat at the voter must
also oppose at the proposer. A voter lock pinned above the proposer anchor then
has an eligible trim destination at or above that anchor.
-/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks.AC (ACParams)

private theorem recorded_anchor {sp : ACParams} {q : Tally sp.n} {A : State sp.n}
    {proposer : Bool} (h : WalkInput sp q proposer A) {a : Node} {d : Node → Prop}
    (hd : q.walkDomain = some (a, d)) :
    a = AC.anchor sp (AC.unlock sp A q.frame q.time q.heads) q.frame q.time := by
  have hq := (List.cons.inj h).1
  have hv : q.heads = AC.views sp A q.frame q.time proposer :=
    (congrArg Tally.heads hq).symm
  have ha := congrArg Tally.walkDomain hq
  change some (_, _) = q.walkDomain at ha
  rw [hd] at ha
  exact (congrArg Prod.fst (Option.some.inj ha)).symm.trans
    (congrArg (fun V => AC.anchor sp (AC.unlock sp A q.frame q.time V) q.frame q.time) hv.symm)

/-- A pre-unlock live lock above `a` stays at or above `a` after unlocking, provided
`a` still resolves in the live domain and passes the opponent test. -/
private theorem anchor_above_live_of_test {sp : ACParams} {A : State sp.n} {Φ : Frame sp.n}
    {t : Time} {V : Declaration sp.n Node} (hFin : Φ.tree.Finite)
    (hRoot : Set.InjOn Goldilocks.Block.root Φ.tree)
    (hAnch : ∀ y : Node, (∃ B ∈ Φ.tree, B.root = y.root) → Extends Φ ⟨Φ.F.root, .pending⟩ y)
    (hChain : AC.LockChain Φ A) {a : Node}
    (hDom : AC.domain sp A Φ Φ.tree a)
    (hSafe : 2 * (opponents Φ V a).card < sp.committeeSize)
    {l : Lock} (hl : l ∈ AC.live sp A Φ t) (ha : Extends Φ a l.target) :
    Extends Φ a (AC.anchor sp (AC.unlock sp A Φ t V) Φ t) := by
  classical
  let U := AC.unlock sp A Φ t V
  have hr : ∃ B ∈ Φ.tree, B.root = a.root := by
    obtain ⟨B, hB, he, -⟩ := hDom
    exact ⟨B, hB.1, he⟩
  have hFa := hAnch a hr
  have hz : ∃ m ∈ U.locks, m.expiry = l.expiry ∧ Extends Φ a m.target := by
    by_cases hs : l.slot < sp.slot t - 1
    · let test (x : Node) := Extends Φ ⟨Φ.F.root, .pending⟩ x ∧
        Extends Φ x l.target ∧ 2 * (opponents Φ V x).card < sp.committeeSize
      have htest : test a := ⟨hFa, ha, hSafe⟩
      obtain ⟨m, hm⟩ := Confirmation.deepest_exists hFin htest
        (fun _ hx => root_of_extends_left (AC.live_root hl) hx.2.1)
      have ham := Confirmation.extends_deepest hFin hRoot hm htest
        (extends_total hRoot ha (Confirmation.deepest_spec hm).1.2.1)
      refine ⟨{l with target := m}, ?_, rfl, ham⟩
      apply List.mem_map.mpr
      refine ⟨l, hl, ?_⟩
      rw [ite_eq_left_of_eq_true _ _ (eq_true hs)]
      change {l with target := (Confirmation.deepest Φ test).getD _} = _
      rw [hm]; rfl
    · refine ⟨l, ?_, rfl, ha⟩
      exact List.mem_map.mpr ⟨l, hl, by rw [ite_eq_right_of_eq_false _ _ (eq_false hs)]⟩
  obtain ⟨m, hm, he, ham⟩ := hz
  have hExp : sp.slot t ≤ m.expiry := by
    obtain ⟨l₀, -, hExp, -, -, -, hEq, -, -⟩ := AC.mem_live hl
    exact (he.trans hEq).symm ▸ hExp
  have hrm : ∃ B ∈ Φ.tree, B.root = m.target.root := root_of_extends hr ham
  have hDomU : AC.domain sp U Φ Φ.tree a := hDom
  obtain ⟨z, hz, -, -, -, haz⟩ := AC.exists_live hFin hRoot hm hExp hrm hDomU ham
  exact haz.trans (AC.live_le_anchor hFin hRoot
    (AC.live_comparable_of_chain hRoot (AC.lockChain_unlock hRoot hAnch hChain V _)) hz)

private theorem opponents_of_ancestor {n : Nat} {Φ : Frame n} {V : Declaration n Node}
    (hRoot : Set.InjOn Goldilocks.Block.root Φ.tree) {a b : Node} (hab : Extends Φ a b) :
    opponents Φ V a ⊆ opponents Φ V b := by
  classical
  intro k hk
  obtain ⟨hk, hEq | ⟨v, hv, hkv, hav, hva⟩⟩ := Finset.mem_filter.mp hk
  · exact Finset.mem_filter.mpr ⟨hk, Or.inl hEq⟩
  · obtain ⟨hvb, hbv⟩ := incomparable_of_extends hRoot ⟨hav, hva⟩ hab
    exact Finset.mem_filter.mpr ⟨hk, Or.inr ⟨v, hv, hkv, hbv, hvb⟩⟩

/-- An anchor supplied by a tested proposer lock stays below the cast anchor. The
pin must still provide a live lock above `ap` at the cast, and the cast view cannot
add opponents at `ap` relative to the proposer view. -/
theorem anchorOrder_of_tested_lock {sp : ACParams} {p q : Tally sp.n} {P A : State sp.n}
    (hA : WalkInput sp q false A) {ap aq : Node} {dq : Node → Prop}
    (hq : q.walkDomain = some (aq, dq))
    (hPFin : p.frame.tree.Finite) (hPRoot : Set.InjOn Goldilocks.Block.root p.frame.tree)
    (hPAnch : ∀ y : Node, (∃ B ∈ p.frame.tree, B.root = y.root) →
      Extends p.frame ⟨p.frame.F.root, .pending⟩ y)
    (hFin : q.frame.tree.Finite) (hRoot : Set.InjOn Goldilocks.Block.root q.frame.tree)
    (hAnch : ∀ y : Node, (∃ B ∈ q.frame.tree, B.root = y.root) →
      Extends q.frame ⟨q.frame.F.root, .pending⟩ y)
    (hChain : AC.LockChain q.frame A) (hDom : AC.domain sp A q.frame q.frame.tree ap)
    (hPF : p.frame.F.root = q.frame.F.root) (hFq : q.frame.F ∈ q.frame.tree)
    (hTest : ∃ l ∈ AC.live sp (AC.unlock sp P p.frame p.time p.heads) p.frame p.time,
      l.target = ap ∧ l.slot < sp.slot p.time - 1)
    (hPin : ∃ l ∈ AC.live sp A q.frame q.time, Extends q.frame ap l.target)
    (hOpp : opponents q.frame q.heads ap ⊆ opponents p.frame p.heads ap) :
    Extends q.frame ap aq := by
  rw [recorded_anchor hA hq]
  obtain ⟨l, hl, hla, hslot⟩ := hTest
  obtain ⟨m, hm, -, -, hms, -, -, -, hlm⟩ := AC.mem_live hl
  obtain ⟨l₀, -, hs, -, -, -, ht⟩ := AC.unlock_locks hm
  have htested := ht (by omega)
  rcases htested with hfinal | ⟨x, hmx, -, -, hx⟩
  · rw [hfinal] at hlm
    have he : l.target = ⟨p.frame.F.root, .pending⟩ :=
      extends_antisymm hPFin hPRoot hlm (hPAnch _ (AC.live_root hl))
    rw [← hla, he, hPF]
    exact hAnch _ (AC.anchor_root hFq)
  · obtain ⟨z, hz, hpz⟩ := hPin
    have hSafe : 2 * (opponents p.frame p.heads ap).card < sp.committeeSize := by
      rw [hmx] at hlm
      rw [← hla]
      exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Finset.card_le_card
        (opponents_of_ancestor hPRoot hlm))) hx
    exact anchor_above_live_of_test hFin hRoot hAnch hChain hDom
      (lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Finset.card_le_card hOpp)) hSafe) hz hpz

end Consensus.EpbsGoldilocks

end
