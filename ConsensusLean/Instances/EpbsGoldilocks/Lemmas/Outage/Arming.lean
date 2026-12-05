module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.CallLog
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.ReadPoint
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockChain
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.Prefix
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.Timing
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Invariant
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LiveStable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Head
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Schedule
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Service
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LockLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Output
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Votes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.StoreFacts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.Trace
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.EmitOnce
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.SampleTiming
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Run
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.LineViable
import ConsensusLean.Lemmas.Tactic.Linarith

set_option linter.style.longFile 2800

public section

namespace Consensus.EpbsGoldilocks.AC

open Goldilocks.AC (ETime)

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
/-- Resolved, non-equivocating holders make the protected node eligible. Any
eligible result must share at least one supporting holder, hence is comparable. -/
theorem regular_result_above_of_holders {n : Nat} {Φ : Frame n} {D : Declaration n Node}
    {s : Nat} {a : Node} {H O : Finset (Fin n)}
    (hTree : Φ.tree.Finite) (hRoot : Set.InjOn (fun B : Beacon n => B.root) Φ.tree)
    (ha : Confirmation.Candidate Φ s a) (hcover : D.participants ⊆ H ∪ O)
    (hcount : O.card < H.card)
    (hVotes : ∀ i ∈ H, ∃ v ∈ D.held, v.signer = i ∧ v ∈ D.support ∧ Extends Φ a v.target ∧
      ∀ w ∈ D.held, w.signer = i → w = v) :
    ∃ x, Confirmation.getConfirmation Φ s D = some x ∧ Extends Φ a x ∧
      ∃ v ∈ D.held, v.signer ∈ H ∧ v ∈ D.support ∧ Extends Φ x v.target := by
  have hpart := (Finset.card_le_card hcover).trans (Finset.card_union_le H O)
  let positive := fun (x : Node) (i : Fin n) =>
    let own := D.held.filter fun v => v.signer = i
    if 1 < own.card then false = true else ∃ v ∈ own, v ∈ D.support ∧ Extends Φ x v.target
  have hs (x : Node) : D.score (Extends Φ x) = (D.participants.filter (positive x)).card := by
    unfold Declaration.score
    congr 1
    ext i
    simp only [Finset.mem_filter, positive]
  have own (i) (hi : i ∈ H) : ∃ v ∈ D.held, v.signer = i ∧ v ∈ D.support ∧
      Extends Φ a v.target ∧ D.held.filter (fun w => w.signer = i) = {v} := by
    obtain ⟨v, hv, hvi, hvs, hva, hu⟩ := hVotes i hi
    refine ⟨v, hv, hvi, hvs, hva, ?_⟩
    ext w
    simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun h => hu w h.1 h.2, fun h => h ▸ ⟨hv, hvi⟩⟩
  have hp (x i v) (hv : D.held.filter (fun w => w.signer = i) = {v}) :
      positive x i ↔ v ∈ D.support ∧ Extends Φ x v.target := by
    simp only [positive, hv, Finset.card_singleton, lt_irrefl, ite_false,
      Finset.mem_singleton, exists_eq_left]
  have hH : H ⊆ D.participants.filter (positive a) := by
    intro i hi
    obtain ⟨v, hv, hvi, hvs, hva, hown⟩ := own i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨v, hv, hvi⟩, (hp a i v hown).mpr ⟨hvs, hva⟩⟩
  have hscore := Finset.card_le_card hH
  let eligible := fun x =>
    Confirmation.Candidate Φ s x ∧ D.participants.card < 2 * D.score (Extends Φ x)
  have hae : eligible a := ⟨ha, by
    rw [hs]
    omega⟩
  obtain ⟨x, hx⟩ := Confirmation.deepest_exists hTree hae (fun _ hz => by
    obtain ⟨B, hB, _, hroot, _⟩ := hz.1
    exact ⟨B, hB, hroot⟩)
  have hxe := (Confirmation.deepest_spec hx).1
  by_cases hinter : ((D.participants.filter (positive x)) ∩ H).Nonempty
  · obtain ⟨i, hi⟩ := hinter
    obtain ⟨hi, hiH⟩ := Finset.mem_inter.mp hi
    obtain ⟨v, hv, hvi, hvs, hva, hown⟩ := own i hiH
    have hvx := ((hp x i v hown).mp (Finset.mem_filter.mp hi).2).2
    exact ⟨x, hx, Confirmation.extends_deepest hTree hRoot hx hae (extends_total hRoot hva hvx),
      v, hv, hvi ▸ hiH, hvs, hvx⟩
  · have hd : Disjoint H (D.participants.filter (positive x)) := Finset.disjoint_left.mpr
      fun i hiH hi => hinter ⟨i, Finset.mem_inter.mpr ⟨hi, hiH⟩⟩
    have hsub : D.participants.filter (positive x) ⊆ O := by
      intro i hi
      rcases Finset.mem_union.mp (hcover (Finset.mem_filter.mp hi).1) with hiH | hiO
      · exact (Finset.disjoint_left.mp hd hiH hi).elim
      · exact hiO
    have hle := Finset.card_le_card hsub
    have hsum := Finset.card_le_card (Finset.union_subset
      (hH.trans (Finset.filter_subset _ _)) (Finset.filter_subset (positive x) D.participants))
    rw [Finset.card_union_of_disjoint hd] at hsum
    have hmaj := hxe.2
    rw [hs] at hmaj
    omega

/-- A regular update arms a slow lock above `a` when its result and the preceding
saved confirmations extend `a`. Only `a` must pass the veto: the regular result
can be vetoed for the record without blocking the slow lock. -/
theorem regular_arms_slow_lock {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} {s : Nat} {a x : Node}
    (hTree : Φ.tree.Finite) (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree)
    (hresult : Confirmation.getConfirmation Φ s
      { A.headView Φ s ⊤ with
        support := (A.headView Φ s (ETime.of (sp.ts s + 2 * sp.Δ))).support } = some x)
    (hcan : Confirmation.Candidate Φ s a) (hgen : a.root ≠ sp.genesisRoot)
    (hax : Extends Φ a x) (hVeto : ¬ veto sp A Φ t a)
    (hSaved : ∀ j : Int, (s : Int) - sp.k < j → j < s →
      ∃ w, A.saved j = some w ∧ Extends Φ a w) :
    ∃ y, Extends Φ a y ∧ Extends Φ y x ∧
      (⟨y, s, false, s + sp.k⟩ : Lock) ∈ (regular sp A Φ t s).locks := by
  classical
  let slow := fun y => (Confirmation.Candidate Φ s y ∧ y.root ≠ sp.genesisRoot ∧
    Extends Φ y x ∧ ¬ veto sp A Φ t y) ∧ ∀ j : Int, (s : Int) - sp.k < j → j < s →
      ∃ w, Function.update A.saved (s : Int) (some x) j = some w ∧ Extends Φ y w
  have ha : slow a := by
    refine ⟨⟨hcan, hgen, hax, hVeto⟩, fun j h₁ h₂ => ?_⟩
    rw [Function.update_of_ne (ne_of_lt h₂)]
    exact hSaved j h₁ h₂
  obtain ⟨y, hy⟩ := Confirmation.deepest_exists hTree ha (fun _ hz => by
    obtain ⟨B, hB, _, hroot, _⟩ := hz.1.1
    exact ⟨B, hB, hroot⟩)
  have hyx := (Confirmation.deepest_spec hy).1.1.2.2.1
  refine ⟨y, Confirmation.extends_deepest hTree hRoot hy ha (extends_total hRoot hax hyx), hyx, ?_⟩
  unfold regular
  dsimp only
  rw [hresult]
  dsimp only
  change (⟨y, s, false, s + sp.k⟩ : Lock) ∈
    _ ++ ((Confirmation.deepest Φ slow).map _).toList ++ live sp A Φ t
  rw [hy]
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))

open Classical in
/-- A restored result above `a` covers the regular record even if it is vetoed.
In that case the anchor must be above `a` and backed by a rooted stored lock. -/
theorem regular_record_extends_of_cover {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} {s : Nat} {a x : Node}
    (hresult : Confirmation.getConfirmation Φ s
      { A.headView Φ s ⊤ with
        support := (A.headView Φ s (ETime.of (sp.ts s + 2 * sp.Δ))).support } = some x)
    (hax : Extends Φ a x) (hFa : Extends Φ ⟨Φ.F.root, .pending⟩ a)
    (hAnchor : Extends Φ a (anchor sp A Φ t) ∨ Extends Φ (anchor sp A Φ t) a)
    (recordCovers_atCut : ∀ l ∈ A.locks, (∃ B ∈ Φ.tree, B.root = l.target.root) →
      Extends Φ a l.target → Extends Φ a A.latestConfirmed) :
    Extends Φ a (regular sp A Φ t s).latestConfirmed := by
  unfold regular
  dsimp only
  rw [hresult]
  dsimp only
  by_cases hv : veto sp A Φ t x
  · simp only [hv, ↓reduceIte]
    have ha := hAnchor.resolve_right fun h => hv.2 (h.trans hax)
    have hlock : ∃ l ∈ live sp A Φ t, l.target = anchor sp A Φ t := by
      unfold anchor
      cases h : Confirmation.deepest Φ (fun z => ∃ l ∈ live sp A Φ t, l.target = z) with
      | some z => exact (Confirmation.deepest_spec h).1
      | none =>
        have he : anchor sp A Φ t = ⟨Φ.F.root, .pending⟩ := by unfold anchor; rw [h]; rfl
        exact (hv.2 (he.symm ▸ hFa.trans hax)).elim
    obtain ⟨l, hl, hla⟩ := hlock
    obtain ⟨m, hm, _, hr, _, _, _, _, hlm⟩ := mem_live hl
    exact recordCovers_atCut m hm hr ((hla ▸ ha).trans hlm)
  · simp only [hv, ↓reduceIte, record]
    split
    · exact hax.trans (by assumption)
    · exact hax

open Classical in
/-- A joined regular tick keeps the locks, saved rows and confirmation record of the update.
The subsequent PTC walk supplies a tally and a duty head, not a persistent unlock. -/
theorem tick_keeps_regular {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} {s : Nat} (self : Fin sp.n)
    (hjoin : joined sp A t) (hslot : sp.slot t = s + 1)
    (ht : t = sp.ts ↑(s + 1) + 2 * sp.Δ) :
    (tick sp A Φ t self).1.locks = (regular sp A Φ t s).locks ∧
      (tick sp A Φ t self).1.saved = (regular sp A Φ t s).saved ∧
      (tick sp A Φ t self).1.latestConfirmed = (regular sp A Φ t s).latestConfirmed := by
  have hnot : t ≠ sp.ts ↑(s + 1) + sp.Δ := by
    rw [ht]
    have hΔ := sp.toParams.hΔ
    intro he
    linarith
  unfold tick
  dsimp only
  rw [ite_eq_right (not_not_intro hjoin), hslot, ite_eq_right hnot, ite_eq_left ht,
    ite_eq_right (Nat.succ_ne_zero s), Nat.add_sub_cancel]
  split <;> exact ⟨rfl, rfl, rfl⟩

open Classical in
/-- The regular tally is present among the new rows even when the tick also
does a PTC walk, and even when regular selection returns no candidate. -/
theorem tick_reads_regular_head {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} {s : Nat} (self : Fin sp.n)
    (hjoin : joined sp A t) (hslot : sp.slot t = s + 1)
    (ht : t = sp.ts ↑(s + 1) + 2 * sp.Δ) :
    let rows := (tick sp A Φ t self).1.tallies
    ∃ q ∈ rows.take (rows.length - A.tallies.length), q.slot = s := by
  have hnot : t ≠ sp.ts ↑(s + 1) + sp.Δ := by
    rw [ht]
    have hΔ := sp.toParams.hΔ
    intro he
    linarith
  let U := regular sp A Φ t s
  let q : Tally sp.n := ⟨.regular, Φ, t, s, {A.headView Φ s ⊤ with
    support := (A.headView Φ s (ETime.of (sp.ts s + 2 * sp.Δ))).support}, none, none, none⟩
  have hU : U.tallies = q :: A.tallies := by
    unfold U regular
    dsimp only
    split
    · rfl
    · simp only [record]
      split_ifs <;> rfl
  dsimp only
  unfold tick
  dsimp only
  rw [ite_eq_right (not_not_intro hjoin), hslot, ite_eq_right hnot, ite_eq_left ht,
    ite_eq_right (Nat.succ_ne_zero s), Nat.add_sub_cancel]
  split
  · change ∃ w ∈ ((walk sp U Φ t false true).1.tallies.take
      ((walk sp U Φ t false true).1.tallies.length - A.tallies.length)), w.slot = s
    change ∃ w ∈ (_ :: U.tallies).take ((_ :: U.tallies).length - A.tallies.length), w.slot = s
    rw [hU]
    refine ⟨q, ?_, rfl⟩
    simp only [List.length_cons]
    rw [show A.tallies.length + 1 + 1 - A.tallies.length = 2 by omega]
    simp
  · change ∃ w ∈ U.tallies.take (U.tallies.length - A.tallies.length), w.slot = s
    rw [hU]
    exact ⟨q, by simp, rfl⟩

open Classical in
/-- A live lock stays above the protected node across unlock if the batch does not
have half a committee counted against that node. The same lock label and expiry
survive even when the target is moved to a shallower ancestor. -/
theorem unlock_keeps_armed_lock {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} {batch : Nat} {D : Declaration sp.n Node} {a : Node} {l : Lock}
    (hTree : Φ.tree.Finite) (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree)
    (hl : l ∈ live sp A Φ t) (hF : Φ.F ∈ Φ.tree) (hFp : Extends Φ ⟨Φ.F.root, .pending⟩ a)
    (hap : Extends Φ a l.target)
    (hcount : 2 * (D.participants.filter fun i =>
      1 < (D.held.filter fun v => v.signer = i).card ∨ ∃ v ∈ D.support, v.signer = i ∧
        ¬ Extends Φ a v.target ∧ ¬ Extends Φ v.target a).card < sp.committeeSize) :
    ∃ y, Extends Φ a y ∧ {l with target := y} ∈ (unlock sp A Φ t D batch).locks := by
  let allowed := fun y => Extends Φ ⟨Φ.F.root,.pending⟩ y ∧ Extends Φ y l.target ∧
    2 * (D.participants.filter fun i =>
      1 < (D.held.filter fun v => v.signer = i).card ∨ ∃ v ∈ D.support, v.signer = i ∧
        ¬ Extends Φ y v.target ∧ ¬ Extends Φ v.target y).card < sp.committeeSize
  have ha : allowed a := ⟨hFp, hap, hcount⟩
  obtain ⟨y, hy⟩ := Confirmation.deepest_exists hTree ha (fun _ hy =>
    root_of_extends ⟨Φ.F, hF, rfl⟩ hy.1)
  have hyl := (Confirmation.deepest_spec hy).1.2.1
  unfold unlock
  dsimp only
  by_cases hbatch : l.slot < batch
  · refine ⟨y, Confirmation.extends_deepest hTree hRoot hy ha (extends_total hRoot hap hyl),
      List.mem_map.mpr ⟨l, hl, ?_⟩⟩
    rw [ite_eq_left hbatch]
    change {l with target := (Confirmation.deepest Φ allowed).getD ⟨Φ.F.root, .pending⟩} = _
    rw [hy, Option.getD_some]
  · exact ⟨l.target, hap, List.mem_map.mpr ⟨l, hl, ite_eq_right hbatch⟩⟩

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
    (hcount : 2 * ((views sp A Φ t false).participants.filter fun i =>
      1 < ((views sp A Φ t false).held.filter fun v => v.signer = i).card ∨
        ∃ v ∈ (views sp A Φ t false).support, v.signer = i ∧
        ¬ Extends Φ a v.target ∧ ¬ Extends Φ v.target a).card < sp.committeeSize)
    (self : Fin sp.n) :
    ∃ x, Extends Φ a x ∧ {l with target := x} ∈ (tryHead sp A Φ t self).1.locks := by
  have ha := root_of_extends ⟨Φ.F, hF, rfl⟩ hFa
  obtain ⟨m, hm, hs, hf, he, ham⟩ :=
    exists_live hTree hRoot hl hExpiry (root_of_extends ha hal) hDomain hal
  obtain ⟨x, hax, hx⟩ := unlock_keeps_armed_lock (batch := sp.slot t - 1)
    hTree hRoot hm hF hFa ham hcount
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
    (hcount : t = sp.ts (sp.slot t) + sp.Δ →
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
        AC.tryHead sp U Φ t self = out) →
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
    · cases m <;> simp only [receive] <;> (try split) <;> first | exact hu |
        exact List.mem_cons_of_mem _ hu
    · cases m <;> simp only [receive] <;> (try split) <;> first | exact hw |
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

/-- A stored, unexpired lock above a protected node carries that node through the
output walk, provided the node is still in the live domain and the confirmation
record also covers it. There is no need to identify the deepest live lock. -/
theorem refinedTip_extends_of_armed_lock {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} {a : Node} {l : Lock}
    (hTree : Φ.tree.Finite) (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree)
    (hChain : LockChain Φ A) (hF : Φ.F ∈ Φ.tree) (hFa : Extends Φ ⟨Φ.F.root, .pending⟩ a)
    (hRecord : Extends Φ a A.latestConfirmed) (hDomain : domain sp A Φ Φ.tree a)
    (hl : l ∈ A.locks) (hExpiry : sp.slot t ≤ l.expiry) (hal : Extends Φ a l.target) :
    Extends Φ a (refinedTip sp A Φ t) := by
  have hr := root_of_extends (root_of_extends ⟨Φ.F, hF, rfl⟩ hFa) hal
  obtain ⟨m, hm, _, _, _, ham⟩ := exists_live hTree hRoot hl hExpiry hr hDomain hal
  exact extends_refinedTip_of_record_and_anchor hTree hRoot hF hFa hRecord
    (ham.trans (live_le_anchor hTree hRoot (live_comparable_of_chain hRoot hChain) hm))

open Classical in
/-- A holder whose stored lock survives live projection and the preceding
batch's unlock starts its actual voter walk at or above the protected node. -/
theorem outage_walk_extends_of_armed_lock {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} {a : Node} {l : Lock}
    (hTree : Φ.tree.Finite) (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree)
    (hChain : LockChain Φ A) (hF : Φ.F ∈ Φ.tree) (hFa : Extends Φ ⟨Φ.F.root, .pending⟩ a)
    (hAnch : ∀ x : Node, (∃ B ∈ Φ.tree, B.root = x.root) → Extends Φ ⟨Φ.F.root, .pending⟩ x)
    (hDomain : domain sp A Φ Φ.tree a)
    (hl : l ∈ A.locks) (hExpiry : sp.slot t ≤ l.expiry) (hal : Extends Φ a l.target)
    (hcount : 2 * ((views sp A Φ t false).participants.filter fun i =>
      1 < ((views sp A Φ t false).held.filter fun v => v.signer = i).card ∨
        ∃ v ∈ (views sp A Φ t false).support, v.signer = i ∧
        ¬ Extends Φ a v.target ∧ ¬ Extends Φ v.target a).card < sp.committeeSize) :
    Extends Φ a (walk sp A Φ t false).2.1 := by
  let D := views sp A Φ t false
  let U := unlock sp A Φ t D (sp.slot t - 1)
  have hr := root_of_extends ⟨Φ.F, hF, rfl⟩ hFa
  obtain ⟨k, hk, _, _, hke, hak⟩ :=
    exists_live hTree hRoot hl hExpiry (root_of_extends hr hal) hDomain hal
  obtain ⟨y, hay, hy⟩ := unlock_keeps_armed_lock hTree hRoot hk hF hFa hak hcount
  have hD : domain sp U Φ Φ.tree a := hDomain
  obtain ⟨m, hm, _, _, _, ham⟩ :=
    exists_live hTree hRoot (A := U) hy (hke.symm ▸ hExpiry) (root_of_extends hr hay) hD hay
  have hU : LockChain Φ U := lockChain_unlock hRoot hAnch hChain D (sp.slot t - 1)
  let anchorNode := anchor sp U Φ t
  have ha : Extends Φ a anchorNode :=
    ham.trans (live_le_anchor hTree hRoot (live_comparable_of_chain hRoot hU) hm)
  have hrA := root_of_extends ⟨Φ.F, hF, rfl⟩ (hFa.trans ha)
  have hBe : beacon sp Φ anchorNode ∈ Φ.tree ∧ (beacon sp Φ anchorNode).root = anchorNode.root := by
    unfold beacon
    rw [dite_eq_left hrA]
    exact hrA.choose_spec
  have he : (⟨(beacon sp Φ anchorNode).root, anchorNode.status⟩ : Node) = anchorNode := by
    rw [hBe.2]
  unfold walk
  dsimp only
  refine ha.trans ?_
  conv_lhs => rw [← he]
  exact headWalk_extends anchorNode _ _ _ _ _ _ _ _ _ hBe.1

open Classical in
/-- A walk above a protected node cannot retreat below it. An early emission
already proves the walk is ready; at timeout, supply the protected node's FULL
prefix samples from the consuming state. -/
theorem tryHead_extends_of_full_prefix_ready {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} {a : Node} {self : Fin sp.n}
    {e : Em sp} {v : HeadVote sp.n}
    (hTree : Φ.tree.Finite) (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree)
    (hF : Φ.F ∈ Φ.tree) (hFa : Extends Φ ⟨Φ.F.root, .pending⟩ a)
    (hwalk : Extends Φ a (walk sp A Φ t false).2.1)
    (readyOrEarly : t < sp.ts (sp.slot t) + sp.Δ ∨
      ∀ B ∈ Φ.tree, Extends Φ ⟨B.root, .full⟩ a →
      ReadyPayload B A.holds (fun p => ∃ u < sp.ts (sp.slot t) + sp.Δ,
        (⟨p.slot, p.root, p.payload⟩, u) ∈ A.observations) id)
    (he : e ∈ (tryHead sp A Φ t self).2) (hv : e.msg = .head v) : Extends Φ a v.target := by
  unfold tryHead at he
  dsimp only at he
  split at he
  · simp at he
  generalize hw : walk sp A Φ t false = w at he hwalk
  obtain ⟨U, H, d⟩ := w
  dsimp only at he hwalk
  split at he
  · simp at he
  rename_i hgate
  split at he
  · simp at he
  let ready := fun x => ∀ B ∈ Φ.tree, Extends Φ ⟨B.root, .full⟩ x →
    ReadyPayload B A.holds (fun p => ∃ u < sp.ts (sp.slot t) + sp.Δ,
      (⟨p.slot, p.root, p.payload⟩, u) ∈ A.observations) id
  let p := fun x => Extends Φ ⟨Φ.F.root, .pending⟩ x ∧ Extends Φ x H ∧ ready x
  let x := if ready H then H else (Confirmation.deepest Φ p).getD ⟨Φ.F.root, .pending⟩
  have hax : Extends Φ a x := by
    by_cases h : ready H
    · simpa only [x, ite_eq_left h] using hwalk
    rcases readyOrEarly with hearly | fullPrefixReady
    · exact (hgate ⟨hearly, Or.inr (Or.inr h)⟩).elim
    have ha : p a := ⟨hFa, hwalk, fullPrefixReady⟩
    obtain ⟨m, hm⟩ := Confirmation.deepest_exists hTree ha
      (fun _ hx => root_of_extends ⟨Φ.F, hF, rfl⟩ hx.1)
    have ham := extends_total hRoot hwalk (Confirmation.deepest_spec hm).1.2.1
    simpa only [x, ite_eq_right h, hm, Option.getD_some] using
      Confirmation.extends_deepest hTree hRoot hm ha ham
  have hvx : v.target = present x ((beacon sp Φ x).slot == sp.slot t) := by
    obtain rfl := List.mem_singleton.mp he
    exact congrArg Ballot.target (Message.head.inj hv).symm
  rw [hvx]
  unfold present
  split
  · rename_i h
    obtain ⟨B, hB, hBx⟩ := root_of_extends ⟨Φ.F, hF, rfl⟩ (hFa.trans hax)
    exact hax.tail ⟨B, hB, hBx, Or.inl ⟨h.1, hBx.symm, Status.noConfusion⟩⟩
  · exact hax.trans (by cases x; exact .refl)

open Classical in
/-- The emitted HEAD uses the armed lock from before the call. Inbound calls
first receive data and optimistically project the lock; a timeout uses the
stored state directly. The count and timed samples are for the actual input. -/
theorem step_head_extends_of_armed_lock {sp : Goldilocks.AC.ACParams} {pre : State sp.n}
    {Ψ : Frame sp.n} {t : Time} {a : Node} {l : Lock} {self : Fin sp.n}
    {c : (epbsAC sp).Call} {em : Em sp} {v : HeadVote sp.n}
    (hem : em ∈ ((epbsAC sp).step self pre Ψ t c).2) (hm : em.msg = .head v) :
    let Φ := eraseFrame Ψ
    let A := eraseState pre
    let out := (epbsAC sp).step self pre Ψ t c
    Φ.tree.Finite → Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree →
    LockChain Φ pre → Φ.F ∈ Φ.tree → Extends Φ ⟨Φ.F.root, .pending⟩ a →
    (∀ x : Node, (∃ B ∈ Φ.tree, B.root = x.root) → Extends Φ ⟨Φ.F.root, .pending⟩ x) →
    domain sp A Φ Φ.tree a → l ∈ pre.locks → sp.slot t ≤ l.expiry → Extends Φ a l.target →
    (∀ U, tryHead sp U Φ t self = out →
      let D := views sp U Φ t false
      2 * (D.participants.filter fun i => 1 < (D.held.filter fun v => v.signer = i).card ∨
        ∃ v ∈ D.support, v.signer = i ∧ ¬ Extends Φ a v.target ∧ ¬ Extends Φ v.target a).card <
          sp.committeeSize) →
    (t = sp.ts (sp.slot t) + sp.Δ →
      ∀ B ∈ Φ.tree, Extends Φ ⟨B.root, .full⟩ a →
      ReadyPayload B A.holds (fun p => ∃ u < t,
        (⟨p.slot, p.root, p.payload⟩, u) ∈ A.observations) id) →
    Extends Φ a v.target := by
  intro Φ A out hTree hRoot hChain hF hFa hAnch hDomain hl hExpiry hal hCount hReady
  change em ∈ out.2 at hem
  have emit (U : State sp.n) (h : tryHead sp U Φ t self = out) (hc : LockChain Φ U)
      (hd : domain sp U Φ Φ.tree a) (x : Node) (hx : {l with target := x} ∈ U.locks)
      (hax : Extends Φ a x) (hE : A.envelopes ⊆ U.envelopes)
      (hO : A.observations ⊆ U.observations) : Extends Φ a v.target := by
    have hmem : em ∈ (tryHead sp U Φ t self).2 := h.symm ▸ hem
    have htime : t ≤ sp.ts (sp.slot t) + sp.Δ := by
      by_contra! hlate
      unfold tryHead at hmem
      simp [hlate] at hmem
    refine tryHead_extends_of_full_prefix_ready hTree hRoot hF hFa
      (outage_walk_extends_of_armed_lock hTree hRoot hc hF hFa hAnch hd hx hExpiry hax
        (hCount U h)) ?_ hmem hm
    rcases htime.lt_or_eq with hearly | ht
    · exact Or.inl hearly
    · right
      intro B hB hBa
      obtain ⟨P, ⟨u, hu⟩, hb, τ, hτ, hp⟩ := hReady ht B hB hBa
      exact ⟨P, ⟨u, hE hu⟩, hb, τ, hτ.trans_eq ht, hO hp⟩
  have inbound (U : State sp.n) (hL : U.locks = pre.locks) (hD : domain sp U Φ Φ.tree a)
      (hE : A.envelopes ⊆ U.envelopes) (hO : A.observations ⊆ U.observations)
      (h : tryHead sp (optimistic sp U Φ t) Φ t self = out) : Extends Φ a v.target := by
    have ha := root_of_extends ⟨Φ.F, hF, rfl⟩ hFa
    obtain ⟨x, hax, hx⟩ := optimistic_keeps_armed_lock hTree hRoot ha hD (hL.symm ▸ hl) hExpiry hal
    obtain ⟨hOE, hOO⟩ := optimistic_holds (Φ := Φ) (t := t) U
    have hObs : (optimistic sp U Φ t).observations = U.observations := by
      unfold optimistic record
      dsimp only
      split_ifs <;> split <;> (try split_ifs) <;> rfl
    refine emit _ h (lockChain_optimistic hTree hRoot (lockChain_of_locks_eq hL hChain))
      ?_ x hx hax (fun _ hz => (optimistic_envelopes sp U Φ t).symm ▸ hE hz)
      (fun _ hz => hObs.symm ▸ hO hz)
    unfold domain
    rw [hOE, hOO]
    exact hD
  cases c with
  | message m =>
    have hE : A.envelopes ⊆ (receive sp A t m).envelopes := by
      intro p hp
      cases m <;> simp only [receive] <;> (try split) <;> first | exact hp |
        exact List.mem_cons_of_mem _ hp
    have hO : A.observations ⊆ (receive sp A t m).observations := by
      intro p hp
      cases m <;> simp only [receive] <;> (try split) <;> first | exact hp |
        exact List.mem_cons_of_mem _ hp
    apply inbound (receive sp A t m) (receive_locks m).1 _ hE hO rfl
    obtain ⟨B, hB, hBr, ht⟩ := hDomain
    refine ⟨B, hB, hBr, ht.imp id (fun ⟨hr, hh⟩ => ⟨fun hs => ?_, hh⟩)⟩
    obtain ⟨P, ⟨u, hu⟩, hb, ⟨w, hw⟩⟩ := hr hs
    refine ⟨P, ⟨u, ?_⟩, hb, ⟨w, ?_⟩⟩
    · exact hE hu
    · exact hO hw
  | block B =>
    let C := eraseBlock B
    let U := if ∃ D u, (D,u) ∈ A.blocks ∧ D.root = C.root then A else
        {A with blocks := (C,t) :: A.blocks}
    apply inbound U _ _ _ _ rfl
    · unfold U; split <;> rfl
    · unfold U; split <;> exact hDomain
    · unfold U; split <;> exact fun _ h => h
    · unfold U; split <;> exact fun _ h => h
  | proposal | toFG | restart => cases hem
  | tick =>
    change em ∈ (tick sp A Φ t self).2 at hem
    have hout : out = tick sp A Φ t self := rfl
    unfold tick at hem hout
    dsimp only at hem hout
    by_cases hj : ¬joined sp A t
    · rw [ite_eq_left hj] at hem
      cases hem
    rw [ite_eq_right hj] at hem hout
    by_cases ht : t = sp.ts (sp.slot t) + sp.Δ
    · rw [ite_eq_left ht] at hout
      have hkeep : {l with target := l.target} ∈ A.locks := by
        change {l with target := l.target} ∈ pre.locks
        cases l
        exact hl
      have hA := lockChain_of_locks_eq (A := pre) (B := A) rfl hChain
      exact emit A hout.symm hA hDomain l.target hkeep hal (fun _ h => h) (fun _ h => h)
    · rw [ite_eq_right ht] at hem
      split at hem
      · generalize (if sp.slot t = 0 then A else regular sp A Φ t (sp.slot t - 1)) = U at hem
        split at hem
        · obtain rfl := List.mem_singleton.mp hem
          cases hm
        · cases hem
      · cases hem

end Consensus.EpbsGoldilocks.AC

namespace Consensus.EpbsGoldilocks

open Model

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]
  {r : (epbsSystem ep V).Run}

private theorem restart_bounded (y : V) (b : Time) (i : Nat)
    (h : ∀ k < i, ∀ u, r.2.events[k]? = some (.restart y u) → u ≤ b) :
    (Reads.atCut r y i).node.ac.restartTime ≤ (b : WithBot Time) := by
  let Q := fun L : Family.Local ep (pubOf r.1) => L.node.ac.restartTime ≤ (b : WithBot Time)
  have ha (L : Family.Local ep (pubOf r.1)) d (hL : Q L) : Q (Family.act L d).1 := by
    unfold Q at hL ⊢
    rwa [act_restartTime]
  have hr (L : Family.Local ep (pubOf r.1)) o ds (hL : Q L) : Q (Family.recordOwn L o ds) := by
    unfold Q at hL ⊢
    rwa [recordOwn_restartTime]
  change Q (r.2.stateBefore i y).st
  induction i with
  | zero => exact bot_le
  | succ i ih =>
    specialize ih (fun k hk => h k (Nat.lt_succ_of_lt hk))
    cases he : r.2.events[i]? with
    | none =>
      have hlen := List.getElem?_eq_none_iff.mp he
      unfold Run.stateBefore at ih ⊢
      rwa [List.take_of_length_le (hlen.trans (Nat.le_succ i)), ← List.take_of_length_le hlen]
    | some e =>
      rw [r.2.stateBefore_succ he]
      by_cases hw : e.node = y
      · cases e with
        | tick w t =>
          change w = y at hw
          subst w
          rw [Run.step, Function.update_self]
          exact r.2.tick_invariant Q _ y t (fun L d _ => ha L d) (fun L o ds _ => hr L o ds) ih
        | deliver w o t =>
          change w = y at hw
          subst w
          rw [Run.step, Function.update_self]
          exact r.2.deliver_invariant Q _ y o t (fun L d _ => ha L d) (fun L x ds _ => hr L x ds) ih
        | restart w u =>
          change w = y at hw
          subst w
          rw [Run.step, Function.update_self]
          exact WithBot.coe_le_coe.mpr (h i (Nat.lt_succ_self i) u he)
      · cases e <;> simp only [Event.node] at hw <;>
          rw [Run.step, Function.update_of_ne (Ne.symm hw)] <;> exact ih

/-- At an actual tick, a closed awake interval rules out every restart after
its lower endpoint; a restart exactly at that endpoint is allowed. -/
theorem restart_le_of_awake_tick (hv : (epbsSystem ep V).Valid r) {y : V} {i : Nat}
    {a t : Time} (he : r.2.events[i]? = some (.tick y t)) (haw : r.2.point.AwakeOnClosed y a t) :
    (Reads.atCut r y i).node.ac.restartTime ≤ (a : WithBot Time) := by
  apply restart_bounded
  intro k hk u hrestart
  obtain ⟨hl, hget⟩ := List.getElem?_eq_some_iff.mp hrestart
  obtain ⟨hi, htick⟩ := List.getElem?_eq_some_iff.mp he
  have hsort := List.pairwise_iff_getElem.mp hv.sorted k i hl hi hk
  rw [hget, htick] at hsort
  have hut : u ≤ t := hsort.elim LT.lt.le fun h' => h'.1.le
  by_contra! hau
  have hpred : a ≤ u - 1 := by unfold Time at *; omega
  have hwake := (hv.restart_at_wake y u (List.mem_of_getElem? hrestart)).2.2
  change r.2.point.env.awake y (u - 1) = false at hwake
  rw [haw (u - 1) hpred (by unfold Time at *; omega)] at hwake
  cases hwake

open Classical in
/-- The first logged call of an awake tick is the tick duty, before proposal,
receive, or retry can update its saved rows or locks. -/
theorem eventLog_tick_first {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]
    (r : (epbsSystem ep V).Run) (y : V) (i : Nat) (t : Time)
    (he : r.2.events[i]? = some (.tick y t)) (haw : r.1.awake y t)
    (hsel : r.2.ownKey y ∈ r.2.sel .localDuty) :
    let nd := r.2.stateBefore i y
    let P := Model.protoOf (epbsFamily ep) r.1
    let L := P.clock nd.st t (Model.mempool r.2.inbox y t)
    let f := Goldilocks.Node.frame L.node
    let z := (epbsAC (Family.params L)).onTick L.key L.node.ac f t
    (eventLog r y i).head? = some ⟨.duty (.tick t), .ac ⟨.tick, f, z.2⟩, L.node.ac, z.1⟩ := by
  have fold {α β γ : Type} (f : β → α → β × List γ) (xs : List α) (b : β) (l : List γ) :
      ∃ tail, (xs.foldl (fun (u : β × List γ) a =>
        let w := f u.1 a; (w.1, u.2 ++ w.2)) (b, l)).2 = l ++ tail := by
    induction xs generalizing b l with
    | nil => exact ⟨[], (List.append_nil _).symm⟩
    | cons a xs ih =>
      obtain ⟨tail, htail⟩ := ih (f b a).1 (l ++ (f b a).2)
      exact ⟨(f b a).2 ++ tail, htail.trans (List.append_assoc _ _ _)⟩
  dsimp only
  simp only [eventLog, he, eq_self, ite_true, CallLog.tickLog, ite_eq_left haw]
  let P := Model.protoOf (epbsFamily ep) r.1
  let nd := r.2.stateBefore i y
  let start : CallLog.EngineNode ep r.1 :=
    ⟨P.clock nd.st t (Model.mempool r.2.inbox y t), nd.seen⟩
  obtain ⟨ds, hds⟩ : ∃ ds, P.duties t = .tick t :: ds := ⟨_, rfl⟩
  change (Model.protoOf (epbsFamily ep) r.1).duties t = _ at hds
  let f := fun (r₀ : CallLog.EngineNode ep r.1 × List P.Object) d =>
    let u := CallLog.dutyStepLog r.2 y r₀.1 d
    ((u.1.1, r₀.2 ++ u.1.2), u.2)
  generalize hsuffix : (CallLog.releaseAllLog r.2 y none _ _).2 = suffix
  change ((CallLog.foldLog f (start, []) ((Model.protoOf (epbsFamily ep) r.1).duties t)).2 ++
    suffix).head? = _
  rw [hds]
  unfold CallLog.foldLog
  rw (config := { transparency := .default }) [List.foldl_cons]
  obtain ⟨tail, htail⟩ := fold f ds (f (start, []) (.tick t)).1
    ([] ++ (f (start, []) (.tick t)).2)
  rw (config := { transparency := .default }) [htail]
  have hr : (Model.protoOf (epbsFamily ep) r.1).role (.tick t) = .localDuty := rfl
  simp [f, start, CallLog.dutyStepLog, hr, hsel, CallLog.actLog,
    Goldilocks.Node.acCall, Goldilocks.ACInterface.step, CallLog.entries]
  rfl

open Classical in
/-- An honest holder awake from the preceding slot reaches the actual joined
timeout call. Whether it has already cast is a separate question. -/
theorem outage_holder_timeout_logged (hv : (epbsSystem ep V).Valid r) {y : V} {s : Nat}
    (hs : 1 ≤ s)
    (horizon : 4 * r.1.ΔAC * s + r.1.ΔAC ≤ r.2.horizon)
    (honest : r.2.point.HonestAt y (4 * r.1.ΔAC * s + r.1.ΔAC))
    (awake : r.2.point.AwakeOnClosed y (4 * r.1.ΔAC * (s - 1 : Nat))
      (4 * r.1.ΔAC * s + r.1.ΔAC)) :
    let t : Time := 4 * r.1.ΔAC * s + r.1.ΔAC
    ∃ i e ℓ, r.2.events[i]? = some (.tick y t) ∧ (eventLog r y i)[0]? = some e ∧
      e.cut = .ac ℓ ∧ ℓ.call = .tick ∧
      let sp := Family.params (Reads.atCut r y i)
      sp.slot t = s ∧ AC.joined sp (eraseState e.acPre) t ∧
        (e.acPost, ℓ.emits) = AC.tryHead sp (eraseState e.acPre) (eraseFrame ℓ.frame) t
          (r.2.ownKey y) := by
  let t : Time := 4 * r.1.ΔAC * s + r.1.ΔAC
  have hΔ := r.1.ΔAC_pos
  have ht : 0 ≤ t := by dsimp only [t]; positivity
  have haw := awake t (by
    have hs' : ((s - 1 : Nat) : Time) ≤ s := by exact_mod_cast Nat.sub_le s 1
    have hm := mul_le_mul_of_nonneg_left hs' (show 0 ≤ 4 * r.1.ΔAC by positivity)
    exact hm.trans (le_add_of_nonneg_right hΔ.le)) le_rfl
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp (hv.tick_total y t ht horizon honest haw)
  have hsel : r.2.ownKey y ∈ r.2.sel .localDuty := by
    rw [show r.2.sel .localDuty = Finset.univ from hv.selValid .localDuty]
    exact Finset.mem_univ _
  let L := (protoOf (epbsFamily ep) r.1).clock (r.2.stateBefore i y).st t
    (mempool r.2.inbox y t)
  let sp := Family.params L
  let f := Goldilocks.Node.frame L.node
  let z := (epbsAC sp).onTick L.key L.node.ac f t
  have hlog : (eventLog r y i)[0]? =
      some ⟨.duty (.tick t), .ac ⟨.tick, f, z.2⟩, L.node.ac, z.1⟩ := by
    rw [← List.head?_eq_getElem?]
    exact eventLog_tick_first r y i t hi haw hsel
  have hphase : t = sp.ts s + sp.Δ := rfl
  have hslot : sp.slot t = s := by
    apply ProtocolBlocks.slot_of_mem sp s <;> rw [hphase]
    · have hp := sp.toParams.hΔ
      linarith
    · simp only [Goldilocks.AC.ACParams.ts]
      push_cast
      have hp := sp.toParams.hΔ
      linarith
  have hjoin : AC.joined sp (eraseState L.node.ac) t := by
    unfold AC.joined
    rw [hslot, show (s : Int) - 1 = ((s - 1 : Nat) : Int) by omega]
    exact restart_le_of_awake_tick hv hi awake
  have hkey : L.key = r.2.ownKey y := FGProjection.RunCuts.key_stateBefore r.2
    (Fintype.card_pos_iff.mpr ⟨y⟩) i y
  refine ⟨i, _, _, hi, hlog, rfl, rfl, hslot, hjoin, ?_⟩
  change (z.1, z.2) = AC.tryHead sp (eraseState L.node.ac) (eraseFrame f) t (r.2.ownKey y)
  rw [Prod.eta, ← hkey]
  change AC.tick sp (eraseState L.node.ac) (eraseFrame f) t L.key = _
  simp only [AC.tick, hslot, ite_eq_right (not_not_intro hjoin), ite_eq_left hphase]

open Classical in
/-- At the joined timeout, a permitted seat either used its slot already or emits
a HEAD. Sampling can change the target at this phase, not suppress emission. -/
theorem AC.timeout_voted_or_emits {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} (self : Fin sp.n) (joined : AC.joined sp A t)
    (timeout : t = sp.ts (sp.slot t) + sp.Δ) (seat : A.mayHead (sp.slot t) = true) :
    A.voted = (sp.slot t : Int) ∨ ∃ e ∈ (AC.tryHead sp A Φ t self).2,
      ∃ v : HeadVote sp.n, e.msg = .head v ∧ v.slot = sp.slot t ∧ v.signer = self := by
  by_cases hv : A.voted = (sp.slot t : Int)
  · exact Or.inl hv
  right
  have ht : ¬t < sp.ts (sp.slot t) + sp.Δ := not_lt.mpr timeout.ge
  have hd : ¬sp.ts (sp.slot t) + sp.Δ < t := not_lt.mpr timeout.le
  unfold AC.tryHead
  simp only [joined, hv, hd, ht, seat, not_true_eq_false, false_or, false_and, ite_false]
  exact ⟨_, List.mem_singleton_self _, _, rfl, rfl, rfl⟩

/-- A selected holder's cast by the timeout covers a pre-stop origin on any
later label whose voting phase still lies before the stop. -/
theorem outage_prefix_holder_cast (hv : (epbsSystem ep V).Valid r) {b : Time}
    (kernel : PrefixKernel r b) {σ s : Nat} {P a : Node} (origin : OriginBy r b σ P)
    (below : RunExtends r a P) (later : σ < s) {y : V} (hs : 1 ≤ s)
    (horizon : 4 * r.1.ΔAC * s + r.1.ΔAC ≤ r.2.horizon)
    (preStop : 4 * r.1.ΔAC * s + r.1.ΔAC ≤ b)
    (honest : r.2.point.HonestAt y (4 * r.1.ΔAC * s + r.1.ΔAC))
    (awake : r.2.point.AwakeOnClosed y (4 * r.1.ΔAC * (s - 1 : Nat))
      (4 * r.1.ΔAC * s + r.1.ΔAC)) (seat : r.2.ownKey y ∈ r.2.sel (.c1 s)) :
    ∃ (j : Nat) (v : HeadVote (Fintype.card V)) (q : Tally (Fintype.card V)),
      v.signer = r.2.ownKey y ∧ v.slot = s ∧ q ∈ Reads.talliesAt r y j ∧ q.emittedHead = some v ∧
      r.2.point.HonestAt y (evtTime r j) ∧ evtTime r j ≤ 4 * r.1.ΔAC * s + r.1.ΔAC ∧
      RunExtends r a v.target := by
  obtain ⟨k, _, _, hk, _, _, _, _⟩ := outage_holder_timeout_logged hv hs horizon honest awake
  have hr := restart_le_of_awake_tick hv hk awake
  rw [show (((s - 1 : Nat) : Time)) = ((s : Int) - 1 : Int) by
    exact_mod_cast (show ((s - 1 : Nat) : Int) = (s : Int) - 1 by omega)] at hr
  obtain ⟨v, j, _, hvj, hvk, hvs⟩ := seat_casts_by_deadline hv hk seat hr honest
  have hky : r.2.key v.signer = y := hvk ▸ r.2.key.apply_symm_apply y
  obtain ⟨q, hq, hvq, hh⟩ := emittedAt_iff.mp hvj
  rw [hky] at hq hh
  obtain ⟨_, ht, _, hd⟩ := head_cast_sends hv hq hvq
  rw [hvs] at hd
  have hjh : r.2.point.HonestAt y (evtTime r j) := ht.symm ▸ hh
  obtain ⟨⟨e, he, ℓ, hc, em, hem, hm⟩, _, _⟩ := Family.mem_talliesAt hv hq hvq
  obtain ⟨p, hp⟩ := List.mem_iff_getElem?.mp he
  obtain ⟨_, hev, _⟩ := cast_event r hv hq hvq
  have hhead := honestHeadAt_iff.mpr ⟨(List.getElem?_eq_some_iff.mp hev).1, hjh, e, hp, ℓ, hc,
    em, hem, hm⟩
  exact ⟨j, v, q, hvk, hvs, hq, hvq, hjh, hd,
    below.trans (kernel.voteLine σ P origin y j p v hhead (hd.trans preStop) (hvs ▸ later))⟩

open Classical in
/-- A gate within the horizon is an actual first AC call, not just a time. Its
post-state keeps the regular update of label `s`; later calls are not covered. -/
theorem regular_gate_logged (hv : (epbsSystem ep V).Valid r) {y : V} (s : Nat) {t : Time}
    (ht : 4 * r.1.ΔAC * s + 6 * r.1.ΔAC ≤ t) (horizon : t ≤ r.2.horizon)
    (honest : r.2.point.HonestAt y t)
    (awake : r.2.point.AwakeOnClosed y (4 * r.1.ΔAC * s) t) :
    let g : Time := 4 * r.1.ΔAC * s + 6 * r.1.ΔAC
    ∃ i e ℓ, i < ((epbsSystem ep V).trace r).endCut t ∧ evtTime r i = g ∧
      r.2.events[i]? = some (.tick y g) ∧ (eventLog r y i)[0]? = some e ∧
      e.cut = .ac ℓ ∧ ℓ.call = .tick ∧
      let sp := Family.params (Reads.atCut r y i)
      let A := eraseState e.acPre
      let Φ := eraseFrame ℓ.frame
      AC.joined sp A g ∧ sp.slot g = s + 1 ∧
        e.acPost.locks = (AC.regular sp A Φ g s).locks ∧
        e.acPost.saved = (AC.regular sp A Φ g s).saved ∧
        (∀ v : HeadVote (Fintype.card V), v.slot = s → Consumes e g (.head v)) ∧
        (∀ B ∈ ℓ.frame.tree, ∀ P : Envelope (Fintype.card V), P.Binds B id →
          Consumes e g (.envelope P)) ∧
        e.acPost.latestConfirmed = (AC.regular sp A Φ g s).latestConfirmed ∧
        e.acPre.locks = (Reads.atCut r y i).node.ac.locks ∧
        e.acPre.latestConfirmed = (Reads.atCut r y i).node.ac.latestConfirmed ∧
        ℓ.frame = Goldilocks.Node.frame (Reads.atCut r y i).node := by
  let a : Time := 4 * r.1.ΔAC * s
  let g : Time := a + 6 * r.1.ΔAC
  have hΔ := r.1.ΔAC_pos
  have ha₀ : 0 ≤ a := by dsimp only [a]; positivity
  have hag : a ≤ g := by dsimp only [g]; linarith
  have haw := awake g hag ht
  have hg := hv.tick_total y g (ha₀.trans hag) (ht.trans horizon)
    (fun hf => honest (r.2.point.faultyAt_mono ht hf)) haw
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hg
  have htick : evtTime r i = g := by simp only [evtTime, Run.cutTime, hi, Event.time]
  have hic : i + 1 ≤ ((epbsSystem ep V).trace r).endCut t := by
    apply Nat.le_findGreatest (List.getElem?_eq_some_iff.mp hi).1
    exact htick.trans_le ht
  have hsel : r.2.ownKey y ∈ r.2.sel .localDuty := by
    rw [show r.2.sel .localDuty = Finset.univ from hv.selValid .localDuty]
    exact Finset.mem_univ _
  let nd := r.2.stateBefore i y
  let L := (protoOf (epbsFamily ep) r.1).clock nd.st g (mempool r.2.inbox y g)
  let sp := Family.params L
  let f := Goldilocks.Node.frame L.node
  let z := (epbsAC sp).onTick L.key L.node.ac f g
  have hlog : (eventLog r y i)[0]? =
      some ⟨.duty (.tick g), .ac ⟨.tick, f, z.2⟩, L.node.ac, z.1⟩ := by
    rw [← List.head?_eq_getElem?]
    exact eventLog_tick_first r y i g hi haw hsel
  have hphase : g = sp.ts ↑(s + 1) + 2 * sp.Δ := by
    change 4 * r.1.ΔAC * s + 6 * r.1.ΔAC = 4 * r.1.ΔAC * ↑(s + 1) + 2 * r.1.ΔAC
    push_cast
    ring
  have hslot : sp.slot g = s + 1 := by
    apply ProtocolBlocks.slot_of_mem sp (s + 1) <;> rw [hphase]
    · have hp := sp.toParams.hΔ
      linarith
    · simp only [Goldilocks.AC.ACParams.ts]
      push_cast
      have hp := sp.toParams.hΔ
      linarith
  have hjoin : AC.joined sp (eraseState L.node.ac) g := by
    unfold AC.joined
    rw [hslot, show ((s + 1 : Nat) : Int) - 1 = s by omega]
    exact restart_le_of_awake_tick hv hi (fun u hu hg' => awake u hu (hg'.trans ht))
  obtain ⟨hl, hs, hr⟩ := AC.tick_keeps_regular L.key hjoin hslot hphase (Φ := eraseFrame f)
  obtain ⟨q, hq, hqs⟩ := AC.tick_reads_regular_head L.key hjoin hslot hphase (Φ := eraseFrame f)
  refine ⟨i, _, _, hic, htick, hi, hlog, rfl, rfl, hjoin, hslot, hl, hs, ?_, ?_, hr, rfl, rfl, rfl⟩
  · intro v hvslot
    exact ⟨_, rfl, hjoin, Or.inl ⟨q, hq, hqs.trans hvslot.symm⟩⟩
  · intro B hB P hP
    exact ⟨_, rfl, hjoin, Or.inl (List.ne_nil_of_mem hq), B, hB, hP⟩

/-- Pre-stop service supplies retained ballots in the gate's actual input.
The gate itself can occur after the stop; the delivery deadline cannot. -/
theorem regular_head_retained {b₀ : Time} (hv : (epbsSystem ep V).Valid r)
    (pre : ACServiceBefore r b₀)
    {x y : V} {i j : Nat} {v : HeadVote (Fintype.card V)}
    {e : LogEntry (Family.params (Reads.atCut r y j))}
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y j)))}
    (hx : r.2.point.HonestAt x (evtTime r i)) (hs : SendOrAdmitAt r x i (.head v))
    (hi : 0 ≤ evtTime r i) (hy : r.2.point.HonestAt y (evtTime r j))
    (he : (eventLog r y j)[0]? = some e) (hcut : e.cut = .ac ℓ)
    (hc : Consumes e (evtTime r j) (.head v))
    (hb : deadline r y j (evtTime r i) r.1.ΔAC ≤ b₀)
    (hj : deadline r y j (evtTime r i) r.1.ΔAC ≤ evtTime r j) :
    ∃ d ≤ deadline r y j (evtTime r i) r.1.ΔAC, RetainedBefore e.acPre (.head v) d := by
  obtain ⟨use, hu, k, _, _, hkj, _, _, _, hr⟩ :=
    pre.message x i (.head v) hx hs hi y j 0 e ℓ hy he hcut hb hj
  obtain rfl := Option.some.inj (hu.symm.trans he)
  have hle : k ≤ j := hkj.elim Nat.le_of_lt (fun h => h.1.le)
  exact ⟨_, Family.deadline_mono hv hle _ _, hr hc⟩

open Classical in
/-- The saved field of the first awake tick call is the saved field at the
next engine cut. Later duties of that tick do not perform a second write. -/
theorem saved_of_first_tick_call (hv : (epbsSystem ep V).Valid r) {y : V} {i : Nat}
    {t : Time} (he : r.2.events[i]? = some (.tick y t)) (haw : r.1.awake y t)
    {e : LogEntry (Family.params (Reads.atCut r y i))} (hlog : (eventLog r y i)[0]? = some e)
    (s : Int) : (Reads.atCut r y (i+1)).node.ac.saved s = e.acPost.saved s := by
  have hsel : r.2.ownKey y ∈ r.2.sel .localDuty := by
    rw [show r.2.sel .localDuty = Finset.univ from hv.selValid .localDuty]
    exact Finset.mem_univ _
  have hf := eventLog_tick_first r y i t he haw hsel
  rw [← List.head?_eq_getElem?, hf] at hlog
  obtain rfl := Option.some.inj hlog
  exact saved_after_tick_duty s hv y he haw

open Classical in
/-- A positive label's saved row at a later first tick call is exactly what
the label's regular gate wrote, even if the holder restarted in between. -/
theorem saved_between_logged_gates (hv : (epbsSystem ep V).Valid r) {y : V} {s i j : Nat}
    (hs : 0 < s) (hij : i < j) (hj : j ≤ r.2.events.length)
    (hi : r.2.events[i]? = some (.tick y (4 * r.1.ΔAC * s + 6 * r.1.ΔAC)))
    (hai : r.1.awake y (4 * r.1.ΔAC * s + 6 * r.1.ΔAC))
    {t : Time} (he : r.2.events[j]? = some (.tick y t)) (haj : r.1.awake y t)
    {e : LogEntry (Family.params (Reads.atCut r y i))} (hei : (eventLog r y i)[0]? = some e)
    {f : LogEntry (Family.params (Reads.atCut r y j))} (hej : (eventLog r y j)[0]? = some f) :
    f.acPre.saved s = e.acPost.saved s := by
  have hsel : r.2.ownKey y ∈ r.2.sel .localDuty := by
    rw [show r.2.sel .localDuty = Finset.univ from hv.selValid .localDuty]
    exact Finset.mem_univ _
  have hlog := eventLog_tick_first r y j t he haj hsel
  rw [List.head?_eq_getElem?, hej] at hlog
  cases Option.some.inj hlog
  exact (saved_eq_after_gate hv y hs hij hj hi).trans (saved_of_first_tick_call hv hi hai hei s)

open Classical in
/-- The successful tally, not the vetoed confirmation record, is the row
available to the next regular gate. -/
theorem regular_result_at_later_gate (hv : (epbsSystem ep V).Valid r) {y : V} {s i j : Nat}
    (hs : 0 < s) (hij : i < j) (hj : j ≤ r.2.events.length)
    (hi : r.2.events[i]? = some (.tick y (4 * r.1.ΔAC * s + 6 * r.1.ΔAC)))
    (hai : r.1.awake y (4 * r.1.ΔAC * s + 6 * r.1.ΔAC))
    {t : Time} (he : r.2.events[j]? = some (.tick y t)) (haj : r.1.awake y t)
    {e : LogEntry (Family.params (Reads.atCut r y i))} (hei : (eventLog r y i)[0]? = some e)
    {f : LogEntry (Family.params (Reads.atCut r y j))} (hej : (eventLog r y j)[0]? = some f)
    {Φ : Frame (Fintype.card V)} {a : Node}
    (hwrite : e.acPost.saved = (AC.regular (Family.params (Reads.atCut r y i))
      (eraseState e.acPre) Φ (4 * r.1.ΔAC * s + 6 * r.1.ΔAC) s).saved)
    (hresult : let sp := Family.params (Reads.atCut r y i)
      let A := eraseState e.acPre
      Confirmation.getConfirmation Φ s { A.headView Φ s ⊤ with
        support := (A.headView Φ s (.of (sp.ts s + 2 * sp.Δ))).support } = some a) :
    f.acPre.saved s = some a := by
  rw [saved_between_logged_gates hv hs hij hj hi hai he haj hei hej, hwrite]
  rw (config := { transparency := .default }) [AC.regular_saved, Function.update_self]
  exact hresult

open Classical Goldilocks.AC in
/-- Conditional arming at an actual joined gate: the read must either already
be covered by finality, or have the candidate, result, veto and saved-row
evidence in that call's erased frame. No protection is assumed in the post-state. -/
theorem regular_gate_arms (hv : (epbsSystem ep V).Valid r) {y : V} (s : Nat) (a : Node)
    (horizon : 4 * r.1.ΔAC * s + 6 * r.1.ΔAC ≤ r.2.horizon)
    (honest : r.2.point.HonestAt y (4 * r.1.ΔAC * s + 6 * r.1.ΔAC))
    (awake : r.2.point.AwakeOnClosed y (4 * r.1.ΔAC * s) (4 * r.1.ΔAC * s + 6 * r.1.ΔAC))
    (coverOrRows : ∀ i e ℓ, evtTime r i = 4 * r.1.ΔAC * s + 6 * r.1.ΔAC →
      (eventLog r y i)[0]? = some e → e.cut = .ac ℓ → ℓ.call = .tick →
      let sp := Family.params (Reads.atCut r y i)
      let A := eraseState e.acPre
      let Φ := eraseFrame ℓ.frame
      RunExtends r a ⟨Φ.F.root, .pending⟩ ∨
        (Φ.tree.Finite ∧ Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree ∧
          Confirmation.Candidate Φ s a ∧ a.root ≠ sp.genesisRoot ∧
          ¬ AC.veto sp A Φ (evtTime r i) a ∧
          (∃ x, Confirmation.getConfirmation Φ s
            { A.headView Φ s ⊤ with
              support := (A.headView Φ s (ETime.of (sp.ts s + 2 * sp.Δ))).support } = some x ∧
            Extends Φ a x) ∧
          ∀ j : Int, (s : Int) - sp.k < j → j < s →
            ∃ w, A.saved j = some w ∧ Extends Φ a w)) :
    ∃ i e ℓ, evtTime r i = 4 * r.1.ΔAC * s + 6 * r.1.ΔAC ∧
      (eventLog r y i)[0]? = some e ∧ e.cut = .ac ℓ ∧ ℓ.call = .tick ∧
      let Φ := eraseFrame ℓ.frame
      RunExtends r a ⟨Φ.F.root, .pending⟩ ∨
        ∃ x, Extends Φ a x ∧ (⟨x, s, false, s + ep.k⟩ : Lock) ∈ e.acPost.locks := by
  obtain ⟨i, e, ℓ, _, ht, _, he, hc, hk, _, _, hLocks, _, _, _, _, _, _, _⟩ :=
    regular_gate_logged hv s le_rfl horizon honest awake
  refine ⟨i, e, ℓ, ht, he, hc, hk, ?_⟩
  rcases coverOrRows i e ℓ ht he hc hk with hF | ⟨hTree, hRoot, hcan, hn, hVeto, hresult, hrows⟩
  · exact Or.inl hF
  obtain ⟨x, hx, hax⟩ := hresult
  rw [ht] at hVeto
  obtain ⟨w, haw, _, hw⟩ := AC.regular_arms_slow_lock hTree hRoot hx hcan hn hax hVeto hrows
  exact Or.inr ⟨w, haw, hLocks.symm ▸ hw⟩

/-- Apply pre-stop service to an envelope consumed by the chosen call. -/
theorem oldEnvelope_retained_before_deadline {x y : V} {i j q : Nat} {b₀ T w : Time}
    {P : Envelope (Fintype.card V)} {use : LogEntry (Family.params (Reads.atCut r y j))}
    (hv : (epbsSystem ep V).Valid r) (pre : ACServiceBefore r b₀)
    (source : r.2.point.HonestAt x (evtTime r i) ∧ SendOrAdmitAt r x i (.envelope P) ∧
      0 ≤ evtTime r i ∧ evtTime r i ≤ T)
    (huse : (eventLog r y j)[q]? = some use) (consumes : Consumes use (evtTime r j) (.envelope P))
    (honest : r.2.point.HonestAt y (evtTime r j))
    (restart : ∀ u, lastRestart r y j = some u → u ≤ w)
    (hstop : max T w + r.1.ΔAC ≤ b₀) (hcall : max T w + r.1.ΔAC ≤ evtTime r j) :
    ∃ e₀ < max T w + r.1.ΔAC, (P, e₀) ∈ use.acPre.envelopes := by
  obtain ⟨hx, hsrc, hi, hiT⟩ := source
  have hd : deadline r y j (evtTime r i) r.1.ΔAC ≤ max T w + r.1.ΔAC := by
    unfold deadline
    cases h : lastRestart r y j with
    | none => exact add_le_add_left (hiT.trans (le_max_left ..)) _
    | some u => exact add_le_add_left (max_le_max hiT (restart u h)) _
  obtain ⟨use', hu', k, _, _, hk, _, _, _, hretain⟩ := pre.message x i (.envelope P) hx hsrc hi
    y j q use consumes.choose honest huse consumes.choose_spec.1 (hd.trans hstop) (hd.trans hcall)
  obtain rfl : use' = use := Option.some.inj (hu'.symm.trans huse)
  obtain ⟨u, hu, hmem⟩ := hretain consumes
  have hkj : k ≤ j := hk.elim Nat.le_of_lt (fun h => h.1.le)
  exact ⟨u, hu.trans_le ((Family.deadline_mono hv hkj _ _).trans hd), hmem⟩

/-- At the first call, pre-stop block relay uses the actual pre-event finalized
tip. A deadline no later than the call puts the accepting event at a strictly
earlier time, not just at an earlier position of the same event, and leaves
the corresponding stamped AC block entry at the gate. -/
theorem oldBlock_accepted_before_first_call (hv : (epbsSystem ep V).Valid r)
    {x y : V} {i j : Nat} {b₀ T w : Time} {B : Beacon (Fintype.card V)}
    {use : LogEntry (Family.params (Reads.atCut r y j))} (pre : ACServiceBefore r b₀)
    (source : r.2.point.HonestAt x (evtTime r i) ∧ AcceptAt r x i B ∧
      0 ≤ evtTime r i ∧ evtTime r i ≤ T)
    (huse : (eventLog r y j)[0]? = some use) (honest : r.2.point.HonestAt y (evtTime r j))
    (restart : ∀ u, lastRestart r y j = some u → u ≤ w)
    (hstop : max T w + r.1.ΔAC ≤ b₀) (hcall : max T w + r.1.ΔAC ≤ evtTime r j)
    (ha : Goldilocks.Anc (HonestBlocks r) (Reads.atCut r y j).node.fg.F B) :
    ∃ k < j, AcceptAt r y k B ∧ evtTime r k < max T w + r.1.ΔAC ∧
      ∃ u < max T w + r.1.ΔAC, (eraseBlock B, u) ∈ (Reads.atCut r y j).node.ac.blocks := by
  obtain ⟨hx, hA, hi, hiT⟩ := source
  have hd : deadline r y j (evtTime r i) r.1.ΔAC ≤ max T w + r.1.ΔAC := by
    unfold deadline
    cases h : lastRestart r y j with
    | none => exact add_le_add_left (hiT.trans (le_max_left ..)) _
    | some u => exact add_le_add_left (max_le_max hiT (restart u h)) _
  have hq := (List.getElem?_eq_some_iff.mp huse).1
  have hF : (fgBeforeCall r y j 0).F = (Reads.atCut r y j).node.fg.F := by
    simp only [fgBeforeCall, List.take_zero, List.foldl_nil]
  obtain ⟨k, p, a, hk, hlog, hcut, htime⟩ := pre.relay x i B hx hA hi y j 0 honest hq
    (hd.trans hstop) (hd.trans hcall) (hF ▸ ha)
  have hkj : k < j := hk.elim id fun h => (Nat.not_lt_zero _ h.2).elim
  have hke : k < r.2.events.length := by
    by_contra! h
    simp [eventLog, List.getElem?_eq_none h] at hlog
  have hlt := htime.trans_le ((Family.deadline_mono hv (Nat.le_of_lt hkj) _ _).trans hd)
  have hA : AcceptAt r y k B := ⟨hke, a, List.mem_of_getElem? hlog, hcut⟩
  obtain ⟨u, hu, hut⟩ := Family.stored_block_entry hv y hke hkj (Family.accept_tree hv hA)
  exact ⟨k, hkj, hA, hlt, u, hut.trans_lt hlt, hu⟩

/-- At the restored gate's first call, post-stop relay puts a compatible
target in the reader's store with an AC stamp strictly before the gate. -/
theorem restored_block_at_first_call (hv : (epbsSystem ep V).Valid r)
    {x y : V} {i j : Nat} {b₁ : Time} {B : Beacon (Fintype.card V)}
    {use : LogEntry (Family.params (Reads.atCut r y j))} (post : PostStopService r b₁)
    (honestSource : r.2.point.HonestAt x (evtTime r i)) (source : AcceptAt r x i B)
    (huse : (eventLog r y j)[0]? = some use) (honest : r.2.point.HonestAt y (evtTime r j))
    (hd : deadline r y j (max (evtTime r i) b₁) r.1.ΔAC ≤ evtTime r j)
    (ha : Goldilocks.Anc (HonestBlocks r) (Reads.atCut r y j).node.fg.F B) :
    B ∈ (Reads.atCut r y j).node.fg.tree ∧
      ∃ u < deadline r y j (max (evtTime r i) b₁) r.1.ΔAC,
        (eraseBlock B, u) ∈ (Reads.atCut r y j).node.ac.blocks := by
  have hq := (List.getElem?_eq_some_iff.mp huse).1
  have hF : (fgBeforeCall r y j 0).F = (Reads.atCut r y j).node.fg.F := by
    simp only [fgBeforeCall, List.take_zero, List.foldl_nil]
  obtain ⟨k, p, a, hk, hlog, hcut, htime⟩ :=
    post.relay x i B honestSource source y j 0 honest hq hd (hF ▸ ha)
  have hkj : k < j := hk.elim id fun h => (Nat.not_lt_zero _ h.2).elim
  have hke : k < r.2.events.length := by
    by_contra! h
    simp [eventLog, List.getElem?_eq_none h] at hlog
  have hA : AcceptAt r y k B := ⟨hke, a, List.mem_of_getElem? hlog, hcut⟩
  have hB := Family.accept_tree hv hA
  obtain ⟨u, hu, hut⟩ := Family.stored_block_entry hv y hke hkj hB
  exact ⟨Family.fg_blocks_mono hv y hkj hB, u,
    (hut.trans_lt htime).trans_le (Family.deadline_mono hv hkj.le _ _), hu⟩

/-- Restored service gives an exact, pre-deadline HEAD stamp at a consuming
first call when the signer is still honest at the receiver's cut. -/
theorem restored_head_stamp_at_first_call (hv : (epbsSystem ep V).Valid r)
    {x y : V} {i j : Nat} {b₁ : Time} {v : HeadVote (Fintype.card V)}
    {use : LogEntry (Family.params (Reads.atCut r y j))} (post : PostStopService r b₁)
    (honestSource : r.2.point.HonestAt x (evtTime r i)) (source : SendOrAdmitAt r x i (.head v))
    (honestSigner : r.2.point.HonestAt (r.2.key v.signer) (r.2.cutTime j))
    (huse : (eventLog r y j)[0]? = some use) (honest : r.2.point.HonestAt y (evtTime r j))
    (heads : use.acPre.heads = (Reads.atCut r y j).node.ac.heads)
    (consumes : Consumes use (evtTime r j) (.head v))
    (hd : deadline r y j (max (evtTime r i) b₁) r.1.ΔAC ≤ evtTime r j) :
    ∃ u < deadline r y j (max (evtTime r i) b₁) r.1.ΔAC, (v, u) ∈ use.acPre.heads := by
  have hq := (List.getElem?_eq_some_iff.mp huse).1
  have hj : j < r.2.events.length := by
    by_contra! h
    simp [eventLog, List.getElem?_eq_none h] at huse
  obtain ⟨use', hu', k, _, _, hk, _, _, _, hretain⟩ :=
    post.message x i (.head v) honestSource source y j 0 honest hq hd
  obtain rfl : use' = use := Option.some.inj (hu'.symm.trans huse)
  have hk' : k < j := hk.elim id fun h => (Nat.not_lt_zero _ h.2).elim
  have hret := hretain consumes
  change Pool.counts (use'.acPre.heads.filter fun e =>
    e.2 < deadline r y k (max (evtTime r i) b₁) r.1.ΔAC) v at hret
  rw [heads] at hret ⊢
  obtain ⟨u, hu, hmem⟩ := stamped_head_atCut_of_honest hv hj.le honestSigner hret
  exact ⟨u, hu.trans_le (Family.deadline_mono hv hk'.le _ _), hmem⟩

/-- At the regular gate of a restored slot, a send by the vote deadline has
recipient deadline at most the early resolution cutoff. An awake reader may
have restarted at the slot start itself. -/
theorem restored_regular_deadline (hv : (epbsSystem ep V).Valid r)
    {y : V} {j s : Nat} {b₁ sent : Time}
    (he : r.2.events[j]? = some (.tick y (4 * r.1.ΔAC * s + 6 * r.1.ΔAC)))
    (haw : r.2.point.AwakeOnClosed y (4 * r.1.ΔAC * s) (4 * r.1.ΔAC * s + 6 * r.1.ΔAC))
    (hrestore : b₁ ≤ 4 * r.1.ΔAC * s + r.1.ΔAC)
    (hsent : sent ≤ 4 * r.1.ΔAC * s + r.1.ΔAC) :
    deadline r y j (max sent b₁) r.1.ΔAC ≤ 4 * r.1.ΔAC * s + 2 * r.1.ΔAC := by
  let a : Time := 4 * r.1.ΔAC * s
  have hr := Family.deadline_le (r := r) (y := y) (k := j) (τ := max sent b₁)
    (δ := r.1.ΔAC) (S := a) (fun k hkj hR => by
      obtain ⟨w, hw⟩ := Family.restart_event hv hR
      have hne : k ≠ j := by
        rintro rfl
        rw [he] at hw
        cases hw
      have hsort := List.pairwise_iff_getElem.mp hv.sorted k j
        (List.getElem?_eq_some_iff.mp hw).1 (List.getElem?_eq_some_iff.mp he).1
        (lt_of_le_of_ne hkj hne)
      rw [(List.getElem?_eq_some_iff.mp hw).2, (List.getElem?_eq_some_iff.mp he).2] at hsort
      have hwt : w ≤ a + 6 * r.1.ΔAC := hsort.elim LT.lt.le (fun h => h.1.le)
      rw [Family.evtTime_of hw]
      change w ≤ a
      by_contra! hwa
      have hpred : a ≤ w - 1 := by unfold Time at *; omega
      have hnot := (hv.restart_at_wake y w (List.mem_of_getElem? hw)).2.2
      change r.2.point.env.awake y (w - 1) = false at hnot
      rw [haw (w - 1) hpred (by unfold Time at *; omega)] at hnot
      cases hnot)
  apply hr.trans
  have hΔ := r.1.ΔAC_pos
  have hb : max (max sent b₁) a ≤ a + r.1.ΔAC :=
    max_le (max_le hsent hrestore) (le_add_of_nonneg_right hΔ.le)
  change _ ≤ a + 2 * r.1.ΔAC
  linarith

/-- At an awake tick's first call, a target above the finalized tip is in the
logged frame once it is in the receiver's store. Recover the local ancestry by
following the held child's parent, using clean-run root uniqueness. -/
private theorem mem_tick_frame_of_ancestor (hv : (epbsSystem ep V).Valid r)
    (clean : ¬ (epbsSystem ep V).Excuse r) {y : V} {j : Nat} {t : Time}
    {B : Beacon (Fintype.card V)} {use : LogEntry (Family.params (Reads.atCut r y j))}
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y j)))}
    (he : r.2.events[j]? = some (.tick y t)) (haw : r.1.awake y t)
    (huse : (eventLog r y j)[0]? = some use) (hcut : use.cut = .ac ℓ)
    (hB : B ∈ (Reads.atCut r y j).node.fg.tree)
    (ha : Goldilocks.Anc (HonestBlocks r) (Reads.atCut r y j).node.fg.F B) :
    B ∈ ℓ.frame.tree := by
  have hsel : r.2.ownKey y ∈ r.2.sel .localDuty := by
    rw [show r.2.sel .localDuty = Finset.univ from hv.selValid .localDuty]
    exact Finset.mem_univ _
  have hlog := eventLog_tick_first r y j t he haw hsel
  rw [List.head?_eq_getElem?, huse] at hlog
  rw [Option.some.inj hlog] at hcut
  cases hcut
  change B ∈ (Reads.atCut r y j).node.fg.toFrame.tree
  refine ⟨hB, ?_⟩
  let S := (Reads.atCut r y j).node.fg
  have hcoh := FGProjection.RunCuts.held_coherent r hv clean (fun _ h => h)
  have hlocal {X Y : Beacon (Fintype.card V)} (h : Goldilocks.Anc (HonestBlocks r) X Y)
      (hY : Y ∈ S.tree) : S.Anc X Y := by
    induction h with
    | refl => exact .refl
    | tail _ hYC ih =>
      have hreach := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y j)).1
      rcases ((Goldilocks.Store.accepted_tree _ _ _ _ hreach).2.2.2 _ hY).cases_tail with
        hg | ⟨Z, _, hZ⟩
      · exact absurd hYC.2.2 (by rw [hg]; simp [Goldilocks.Params.genesisBlock])
      · obtain ⟨z, k, _, _, _, _, _, hP⟩ := hYC.1
        obtain rfl : Z = _ := hcoh.1 (FGProjection.RunCuts.mem_heldBlocks.mpr ⟨y, j, hZ.1⟩)
          (FGProjection.RunCuts.mem_heldBlocks.mpr ⟨z, k, hP⟩)
          (Option.some.inj (hZ.2.2.symm.trans hYC.2.2))
        exact (ih hZ.1).tail hZ
  exact hlocal ha hB

private theorem initialBlock_at_cut (hv : (epbsSystem ep V).Valid r)
    {x y : V} {j : Nat} {B : Beacon (Fintype.card V)}
    (hg : B ∈ (Reads.atCut r x 0).node.fg.tree) :
    B ∈ (Reads.atCut r y j).node.fg.tree ∧
      (eraseBlock B, 0) ∈ (Reads.atCut r y j).node.ac.blocks := by
  have hy : B ∈ (Reads.atCut r y 0).node.fg.tree := hg
  obtain ⟨u, hu⟩ := (blockCorrespondence_iff.mp (blockCorrespondence_atCut r y 0)).1 B hy
  change (eraseBlock B, u) ∈ [((Family.params (Reads.atCut r y 0)).toParams.genesisBlock
    (epbsAC (Family.params (Reads.atCut r y 0))).genesisPayload, (0 : Time))] at hu
  obtain rfl : u = 0 := (Prod.mk.inj (List.mem_singleton.mp hu)).2
  exact ⟨Family.fg_blocks_mono hv y (Nat.zero_le j) hy,
    Family.blocks_persist hv y (Nat.zero_le j) hu⟩

/-- A genesis target is already stamped at initialization; any other honest
target enters the gate's store and AC pool by the pre-stop relay deadline. -/
private theorem oldBlock_at_first_call (hv : (epbsSystem ep V).Valid r)
    {x y : V} {j : Nat} {b₀ T w : Time} {B : Beacon (Fintype.card V)}
    {use : LogEntry (Family.params (Reads.atCut r y j))} (pre : ACServiceBefore r b₀)
    (source : B ∈ (Reads.atCut r x 0).node.fg.tree ∨ ∃ i,
      r.2.point.HonestAt x (evtTime r i) ∧ AcceptAt r x i B ∧ 0 ≤ evtTime r i ∧ evtTime r i ≤ T)
    (huse : (eventLog r y j)[0]? = some use) (honest : r.2.point.HonestAt y (evtTime r j))
    (restart : ∀ u, lastRestart r y j = some u → u ≤ w) (hw : 0 ≤ w)
    (stop : max T w + r.1.ΔAC ≤ b₀) (call : max T w + r.1.ΔAC ≤ evtTime r j)
    (ha : Goldilocks.Anc (HonestBlocks r) (Reads.atCut r y j).node.fg.F B) :
    B ∈ (Reads.atCut r y j).node.fg.tree ∧ ∃ u < max T w + r.1.ΔAC,
      (eraseBlock B, u) ∈ (Reads.atCut r y j).node.ac.blocks := by
  rcases source with hg | ⟨i, hi⟩
  · obtain ⟨hheld, hu⟩ := initialBlock_at_cut (y := y) (j := j) hv hg
    have hpos := add_pos_of_nonneg_of_pos (hw.trans (le_max_right T w)) r.1.ΔAC_pos
    exact ⟨hheld, 0, hpos, hu⟩
  · obtain ⟨k, hk, hA, _, u, hu, hb⟩ := oldBlock_accepted_before_first_call hv pre hi huse honest
      restart stop call ha
    exact ⟨Family.fg_blocks_mono hv y hk (Family.accept_tree hv hA), u, hu, hb⟩

open Classical in
/-- A binding envelope retained before the service deadline gives the strict
`tryHead` test for one FULL ancestor. The retained stamp bounds the earliest
final receipt; the sample cut lies strictly before the call. Only the exact
sample's retention into the call pre-state is needed, not any PTC vote. -/
theorem oldEnvelope_ready_of_service {avail : PayloadId → Time → Prop} (hS : ServiceR r avail)
    {y : V} {j : Nat} {B : Beacon (Fintype.card V)} {P : Envelope (Fintype.card V)}
    {use : LogEntry (Family.params (Reads.atCut r y j))} {T w e : Time}
    (binds : P.Binds B id) (available : avail (payloadId B) T) (hw : 0 ≤ w)
    (held : (P, e) ∈ use.acPre.envelopes)
    (envelopeFinal : (P, e) ∈ (Reads.atCut r y r.2.events.length).node.ac.envelopes)
    (horizon : max (max T w) e + r.1.ΔAC ≤ r.2.horizon)
    (honest : r.2.point.HonestAt y (max (max T w) e + r.1.ΔAC))
    (awake : r.2.point.AwakeOnClosed y w (max (max T w) e + r.1.ΔAC))
    (beforeCall : max (max T w) e + r.1.ΔAC ≤ evtTime r j)
    (beforeTimeout : max (max T w) e + r.1.ΔAC ≤
      let sp := Family.params (Reads.atCut r y j)
      sp.ts (sp.slot (evtTime r j)) + sp.Δ)
    (samplePre : ∀ k ≤ r.2.events.length, r.2.cutTime k < evtTime r j → ∀ u,
      (payloadId B, u) ∈ Reads.samples (Reads.atCut r y k).node.ac →
      (payloadId B, u) ∈ use.acPre.observations) :
    let sp := Family.params (Reads.atCut r y j)
    ReadyPayload B use.acPre.holds (fun p => ∃ u < sp.ts (sp.slot (evtTime r j)) + sp.Δ,
      (⟨p.slot, p.root, p.payload⟩, u) ∈ use.acPre.observations) id := by
  let es := (Reads.atCut r y r.2.events.length).node.ac.envelopes
  let stamps := (es.filterMap fun v => if v.1 = P then some v.2 else none).toFinset
  have mem_stamps u : u ∈ stamps ↔ (P, u) ∈ es := by
    simp only [stamps, List.mem_toFinset, List.mem_filterMap]
    constructor
    · rintro ⟨⟨p, t⟩, ht, hu⟩
      split at hu
      · simp_all
        exact ht
      · contradiction
    · intro hu
      exact ⟨(P, u), hu, by simp⟩
  have emem := (mem_stamps e).2 envelopeFinal
  let e₀ := stamps.min' ⟨e, emem⟩
  have hfirst u (hu : (P, u) ∈ es) : e₀ ≤ u := stamps.min'_le u ((mem_stamps u).2 hu)
  have hd : max (max T w) e₀ + r.1.ΔAC ≤ max (max T w) e + r.1.ΔAC :=
    add_le_add_left (max_le_max le_rfl (hfirst e envelopeFinal)) _
  obtain ⟨k, hk, _, htime, _, u, hu, hs⟩ := sample_before_max hS binds available hw
    ((mem_stamps e₀).1 (stamps.min'_mem _)) hfirst (hd.trans horizon)
    (fun hf => honest (r.2.point.faultyAt_mono hd hf))
    (fun t hw' ht => awake t hw' (ht.trans hd))
  refine ⟨P, ⟨e, held⟩, binds, u, (hu.trans_lt htime).trans_le (hd.trans beforeTimeout), ?_⟩
  rw [← envelopePayload_eq, ← payloadId_of_binds binds]
  exact samplePre k hk (htime.trans_le (hd.trans beforeCall)) u hs

/-- If every FULL ancestor has an old binding envelope with enough time left to
sample, the outage cast extends the protected refined node. -/
theorem outage_cast_extends_of_service {avail : PayloadId → Time → Prop} (hS : ServiceR r avail)
    {y : V} {j : Nat} {use : LogEntry (Family.params (Reads.atCut r y j))}
    {Φ : Frame (Fintype.card V)} {a : Node} {self : Fin (Fintype.card V)} {T w : Time}
    {em : AC.Em (Family.params (Reads.atCut r y j))} {v : HeadVote (Fintype.card V)}
    (hTree : Φ.tree.Finite) (hRoot : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) Φ.tree)
    (hF : Φ.F ∈ Φ.tree) (hFa : Extends Φ ⟨Φ.F.root, .pending⟩ a)
    (hwalk : Extends Φ a (AC.walk (Family.params (Reads.atCut r y j)) use.acPre Φ
      (evtTime r j) false).2.1)
    (hw : 0 ≤ w)
    (hPrefix : ∀ B ∈ Φ.tree, Extends Φ ⟨B.root, .full⟩ a → ∃ P e,
      P.Binds B id ∧ avail (payloadId B) T ∧ (P, e) ∈ use.acPre.envelopes ∧
      (P, e) ∈ (Reads.atCut r y r.2.events.length).node.ac.envelopes ∧
      let d := max (max T w) e + r.1.ΔAC
      let sp := Family.params (Reads.atCut r y j)
      d ≤ r.2.horizon ∧ r.2.point.HonestAt y d ∧ r.2.point.AwakeOnClosed y w d ∧
      d ≤ evtTime r j ∧ d ≤ sp.ts (sp.slot (evtTime r j)) + sp.Δ)
    (samplePre : ∀ k ≤ r.2.events.length, r.2.cutTime k < evtTime r j → ∀ p u,
      (p, u) ∈ Reads.samples (Reads.atCut r y k).node.ac → (p, u) ∈ use.acPre.observations)
    (he : em ∈ (AC.tryHead (Family.params (Reads.atCut r y j)) use.acPre Φ (evtTime r j) self).2)
    (hv : em.msg = .head v) : Extends Φ a v.target := by
  refine AC.tryHead_extends_of_full_prefix_ready hTree hRoot hF hFa hwalk (Or.inr ?_) he hv
  intro B hB ha
  obtain ⟨P, e, hb, hav, he', hf, hH, hh, haw, hc, ht⟩ := hPrefix B hB ha
  exact oldEnvelope_ready_of_service hS hb hav hw he' hf hH hh haw hc ht
    fun k hk ht u => samplePre k hk ht _ u

/-- The first awake tick call retains the previous cut's stamped input pools. -/
theorem tick_first_payload_state (hv : (epbsSystem ep V).Valid r)
    {y : V} {j : Nat} {t : Time} {use : LogEntry (Family.params (Reads.atCut r y j))}
    (he : r.2.events[j]? = some (.tick y t)) (haw : r.1.awake y t)
    (huse : (eventLog r y j)[0]? = some use) :
    use.acPre.envelopes = (Reads.atCut r y j).node.ac.envelopes ∧
    use.acPre.observations = (Reads.atCut r y j).node.ac.observations ∧
    use.acPre.blocks = (Reads.atCut r y j).node.ac.blocks ∧
    use.acPre.heads = (Reads.atCut r y j).node.ac.heads := by
  have hsel : r.2.ownKey y ∈ r.2.sel .localDuty := by
    rw [show r.2.sel .localDuty = Finset.univ from hv.selValid .localDuty]
    exact Finset.mem_univ _
  have hlog := eventLog_tick_first r y j t he haw hsel
  rw [List.head?_eq_getElem?, huse] at hlog
  cases Option.some.inj hlog
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Resolve a retained honest ballot at the early cutoff of a later call. -/
theorem head_in_early_view_of_outage_service (hv : (epbsSystem ep V).Valid r)
    (clean : ¬ (epbsSystem ep V).Excuse r)
    {b₀ : Time} (pre : ACServiceBefore r b₀) {x y : V} {j s : Nat} {t w c T : Time}
    {B : Beacon (Fintype.card V)} {v : HeadVote (Fintype.card V)}
    {use : LogEntry (Family.params (Reads.atCut r y j))}
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y j)))}
    (he : r.2.events[j]? = some (.tick y t)) (haw : r.1.awake y t)
    (huse : (eventLog r y j)[0]? = some use) (hcut : use.cut = .ac ℓ)
    (honest : r.2.point.HonestAt y (evtTime r j))
    (restart : ∀ u, lastRestart r y j = some u → u ≤ w) (hw : 0 ≤ w)
    (stop : max T w + r.1.ΔAC ≤ b₀) (early : max T w + r.1.ΔAC ≤ c) (call : c ≤ evtTime r j)
    (source : B ∈ (Reads.atCut r x 0).node.fg.tree ∨ ∃ i,
      r.2.point.HonestAt x (evtTime r i) ∧ AcceptAt r x i B ∧ 0 ≤ evtTime r i ∧ evtTime r i ≤ T)
    (ha : Goldilocks.Anc (HonestBlocks r) (Reads.atCut r y j).node.fg.F B)
    (hs : v.slot = s) (hroot : B.root = v.target.root)
    (hslot : B.slot ≤ s) (hpending : B.slot = s → v.target.status = .pending)
    (hsigner : r.2.point.HonestAt (r.2.key v.signer) (r.2.cutTime j))
    (hvote : ∃ d ≤ c, RetainedBefore use.acPre (.head v) d)
    (consume : ∀ P : Envelope (Fintype.card V), B ∈ ℓ.frame.tree → P.Binds B id →
      Consumes use (evtTime r j) (.envelope P))
    (full : v.target.status = .full → ∃ z k P, P.Binds B id ∧
      r.2.point.HonestAt z (evtTime r k) ∧ SendOrAdmitAt r z k (.envelope P) ∧
      0 ≤ evtTime r k ∧ evtTime r k ≤ T) :
    B ∈ (Reads.atCut r y j).node.fg.tree ∧
      v ∈ ((eraseState use.acPre).headView (eraseFrame ℓ.frame) s
        (Goldilocks.AC.ETime.of c)).support := by
  obtain ⟨hheld, u, hu, hb⟩ := oldBlock_at_first_call hv pre source huse honest
    restart hw stop (early.trans call) ha
  have hB := mem_tick_frame_of_ancestor hv clean he haw huse hcut hheld ha
  obtain ⟨_, _, hblocks, hheads⟩ := tick_first_payload_state hv he haw huse
  rw [← hblocks] at hb
  have hblock : (eraseBlock B, u) ∈ (eraseState use.acPre).blocks :=
    List.mem_map.mpr ⟨(eraseBlock B, u), hb, rfl⟩
  obtain ⟨d, hdc, hret⟩ := hvote
  obtain ⟨u', hu', hballot⟩ := stamped_head_atCut_of_honest hv
    (List.getElem?_eq_some_iff.mp he).1.le hsigner
    (by simpa only [RetainedBefore, hheads] using hret)
  refine ⟨hheld, honest_votes_in_early_view (A := eraseState use.acPre) hs
    ⟨u', hu'.trans_le hdc, hheads.symm ▸ hballot⟩ ?_ ?_ ?_⟩
  · exact ⟨eraseBlock B, ⟨B, hB, rfl⟩, hroot, hs ▸ hslot, fun h => hpending (h.trans hs)⟩
  · exact ⟨eraseBlock B, u, hblock, hroot, hu.trans_le early⟩
  · intro hf
    obtain ⟨z, k, P, hb, hsrc⟩ := full hf
    obtain ⟨p, hp, hP⟩ := oldEnvelope_retained_before_deadline hv pre hsrc huse (consume P hB hb)
      honest restart stop (early.trans call)
    exact ⟨P, p, eraseBlock B, u, hP, hp.trans_le early, hblock, hroot, hb⟩

/-- Resolve a restored HEAD in the actual early view using separate post-stop
service for its vote, target beacon and, for FULL only, binding envelope. -/
theorem head_in_early_view_of_post_stop_service (hv : (epbsSystem ep V).Valid r)
    (clean : ¬ (epbsSystem ep V).Excuse r) {b₁ : Time} (post : PostStopService r b₁)
    {x y : V} {i j s : Nat} {t c : Time} {B : Beacon (Fintype.card V)}
    {v : HeadVote (Fintype.card V)} {use : LogEntry (Family.params (Reads.atCut r y j))}
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y j)))}
    (he : r.2.events[j]? = some (.tick y t)) (haw : r.1.awake y t)
    (huse : (eventLog r y j)[0]? = some use) (hcut : use.cut = .ac ℓ)
    (honest : r.2.point.HonestAt y (evtTime r j)) (call : c ≤ evtTime r j)
    (honestVote : r.2.point.HonestAt x (evtTime r i)) (vote : SendOrAdmitAt r x i (.head v))
    (hdVote : deadline r y j (max (evtTime r i) b₁) r.1.ΔAC ≤ c)
    (source : (B ∈ (Reads.atCut r x 0).node.fg.tree ∧ 0 < c) ∨ ∃ z k,
      r.2.point.HonestAt z (evtTime r k) ∧ AcceptAt r z k B ∧
      deadline r y j (max (evtTime r k) b₁) r.1.ΔAC ≤ c)
    (ha : Goldilocks.Anc (HonestBlocks r) (Reads.atCut r y j).node.fg.F B)
    (hs : v.slot = s) (hroot : B.root = v.target.root)
    (hslot : B.slot ≤ s) (hpending : B.slot = s → v.target.status = .pending)
    (hsigner : r.2.point.HonestAt (r.2.key v.signer) (r.2.cutTime j))
    (consumeHead : Consumes use (evtTime r j) (.head v))
    (consume : ∀ P : Envelope (Fintype.card V), B ∈ ℓ.frame.tree → P.Binds B id →
      Consumes use (evtTime r j) (.envelope P))
    (full : v.target.status = .full → ∃ w m P, P.Binds B id ∧
      r.2.point.HonestAt w (evtTime r m) ∧ SendOrAdmitAt r w m (.envelope P) ∧
      deadline r y j (max (evtTime r m) b₁) r.1.ΔAC ≤ c) :
    B ∈ (Reads.atCut r y j).node.fg.tree ∧ B ∈ ℓ.frame.tree ∧
      v ∈ ((eraseState use.acPre).headView (eraseFrame ℓ.frame) s
        (Goldilocks.AC.ETime.of c)).support := by
  have stored : B ∈ (Reads.atCut r y j).node.fg.tree ∧
      ∃ u < c, (eraseBlock B, u) ∈ (Reads.atCut r y j).node.ac.blocks := by
    rcases source with ⟨hg, hc⟩ | ⟨z, k, hk, hA, hd⟩
    · obtain ⟨hheld, hu⟩ := initialBlock_at_cut (y := y) (j := j) hv hg
      exact ⟨hheld, 0, hc, hu⟩
    · obtain ⟨hheld, u, hu, hb⟩ := restored_block_at_first_call hv post hk hA
        huse honest (hd.trans call) ha
      exact ⟨hheld, u, hu.trans_le hd, hb⟩
  obtain ⟨hheld, u, hu, hb⟩ := stored
  have hB := mem_tick_frame_of_ancestor hv clean he haw huse hcut hheld ha
  obtain ⟨_, _, hblocks, hheads⟩ := tick_first_payload_state hv he haw huse
  obtain ⟨u', hu', hballot⟩ := restored_head_stamp_at_first_call hv post honestVote vote
    hsigner huse honest hheads consumeHead (hdVote.trans call)
  have hblock : (eraseBlock B, u) ∈ (eraseState use.acPre).blocks :=
    List.mem_map.mpr ⟨(eraseBlock B, u), hblocks.symm ▸ hb, rfl⟩
  refine ⟨hheld, hB, honest_votes_in_early_view (A := eraseState use.acPre) hs
    ⟨u', hu'.trans_le hdVote, hballot⟩ ?_ ⟨eraseBlock B, u, hblock, hroot, hu⟩ ?_⟩
  · exact ⟨eraseBlock B, ⟨B, hB, rfl⟩, hroot, hs ▸ hslot, fun h => hpending (h.trans hs)⟩
  · intro hf
    obtain ⟨w, m, P, hp, hw, hP, hd⟩ := full hf
    have hq := (List.getElem?_eq_some_iff.mp huse).1
    obtain ⟨use', hu', a, _, _, ha, _, _, _, hretain⟩ :=
      post.message w m (.envelope P) hw hP y j 0 honest hq (hd.trans call)
    obtain rfl : use' = use := Option.some.inj (hu'.symm.trans huse)
    have haj : a < j := ha.elim id fun h => (Nat.not_lt_zero _ h.2).elim
    obtain ⟨p, hpd, hmem⟩ := hretain (consume P hB hp)
    exact ⟨P, p, eraseBlock B, u, hmem,
      hpd.trans_le ((Family.deadline_mono hv haj.le _ _).trans hd), hblock, hroot, hp⟩

private theorem preCut_of_strict_time (hv : (epbsSystem ep V).Valid r)
    {j k : Nat} (hk : k ≤ r.2.events.length) (hkt : r.2.cutTime k < evtTime r j) : k ≤ j := by
  by_contra! h
  have trace := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  exact (not_le_of_gt hkt) (trace.cutTime_mono (j + 1) k h hk)

/-- A sample already present at an engine cut strictly before the tick reaches
the first logged call, including after an intervening restart. -/
theorem sample_pre_tick (hv : (epbsSystem ep V).Valid r)
    {y : V} {j k : Nat} {t : Time} {use : LogEntry (Family.params (Reads.atCut r y j))}
    (he : r.2.events[j]? = some (.tick y t)) (haw : r.1.awake y t)
    (huse : (eventLog r y j)[0]? = some use)
    (hk : k ≤ r.2.events.length) (hkt : r.2.cutTime k < evtTime r j) :
    Reads.samples (Reads.atCut r y k).node.ac ⊆ use.acPre.observations := by
  rw [(tick_first_payload_state hv he haw huse).2.1]
  exact samples_mono r.2 y (preCut_of_strict_time hv hk hkt)

/-- A binding envelope and sample retained strictly before a cast event are
inputs to the actual HEAD walk, even when the cast is not the first call. If
the raw walk covers the prefix, its actual HEAD does not retreat below it. -/
theorem head_extends_of_preCut (hv : (epbsSystem ep V).Valid r) {y : V} {j : Nat}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r y j)
    {v : HeadVote (Fintype.card V)} (hvq : q.emittedHead = some v)
    {a : Node} (hTree : q.frame.tree.Finite) (hFa : Extends q.frame ⟨q.frame.F.root, .pending⟩ a)
    (walk : let sp := Family.params (Reads.atCut r y j)
      ∀ A, WalkInput sp q false A → Extends q.frame a (AC.walk sp A q.frame q.time false).2.1)
    (ready : ∀ B ∈ q.frame.tree, Extends q.frame ⟨B.root, .full⟩ a →
      ∃ k ≤ r.2.events.length, r.2.cutTime k < evtTime r j ∧
        ReadyPayload B (Reads.atCut r y k).node.ac.holds (Reads.atCut r y k).node.ac.sampled id) :
    Extends q.frame a v.target := by
  obtain ⟨ev, hev, het⟩ := cast_event r hv hq hvq
  have hj := (List.getElem?_eq_some_iff.mp hev).1
  have htime := (Family.evtTime_of hev).trans het
  obtain ⟨A, ⟨-, -, henv, hobs⟩, -, -, htimeout, -, hRoot, hW, -, -, -, -,
    ⟨self, em, hem, hvote⟩, -⟩ := walkInput_of_head_cast_lower r hv hq hvq
  refine AC.tryHead_extends_of_full_prefix_ready hTree hRoot (cast_frame_F_mem r hv hq hvq)
    hFa (walk A hW) (Or.inr ?_) hem hvote
  intro B hB hpath
  obtain ⟨k, hk, hkt, P, ⟨e, he⟩, hb, u, hu⟩ := ready B hB hpath
  have hkj := preCut_of_strict_time hv hk hkt
  refine ⟨P, ⟨e, henv _ (envelope_mono r.2 hv y hkj hj.le he)⟩, hb, u, ?_, ?_⟩
  · exact (((sample_time_le_cut r.2 hv y hk hu).trans_lt hkt).trans_eq htime).trans_le htimeout
  · exact hobs _ (samples_mono r.2 y hkj hu)

open Classical in
/-- A durable receipt before the outage deadline lets sample service produce an
actual earlier cut with FULL readiness, independently of the cast's call index. -/
theorem full_ready_cut_of_early_envelope {avail : PayloadId → Time → Prop}
    (hS : ServiceR r avail) {y : V} {T w e : Time}
    {B : Beacon (Fintype.card V)} {P : Envelope (Fintype.card V)}
    (binds : P.Binds B id) (available : avail (payloadId B) T) (hw : 0 ≤ w)
    (held : (P, e) ∈ (Reads.atCut r y r.2.events.length).node.ac.envelopes)
    (early : e < max T w + r.1.ΔAC) (horizon : max T w + r.1.ΔAC ≤ r.2.horizon)
    (honest : r.2.point.HonestAt y (max T w + r.1.ΔAC))
    (awake : r.2.point.AwakeOnClosed y w (max T w + r.1.ΔAC)) :
    ∃ k ≤ r.2.events.length, r.2.cutTime k < max T w + r.1.ΔAC ∧
      ReadyPayload B (Reads.atCut r y k).node.ac.holds (Reads.atCut r y k).node.ac.sampled id := by
  let es := (Reads.atCut r y r.2.events.length).node.ac.envelopes.toFinset.filter
    fun p : Envelope (Fintype.card V) × Time => p.1 = P
  have emem : (P, e) ∈ es := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr held, rfl⟩
  obtain ⟨⟨P', e₀⟩, hmem, hmin⟩ := es.exists_min_image Prod.snd ⟨_, emem⟩
  obtain ⟨hheld, hEq⟩ := Finset.mem_filter.mp hmem
  change P' = P at hEq
  subst P'
  have hfirst : ∀ u, (P, u) ∈ (Reads.atCut r y r.2.events.length).node.ac.envelopes → e₀ ≤ u :=
    fun u hu => hmin (P, u) (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hu, rfl⟩)
  have he₀ : e₀ ≤ max T w + r.1.ΔAC - 1 := by
    have hlt := (hfirst e held).trans_lt early
    unfold Time at *
    omega
  obtain ⟨k, hk, _, hlt, hP, u, _, hu⟩ := sample_before_of_service hS binds available hw
    (List.mem_toFinset.mp hheld) hfirst he₀ horizon honest awake
  refine ⟨k, hk, hlt, P, ⟨e₀, hP⟩, binds, u, ?_⟩
  rw [← envelopePayload_eq, ← payloadId_of_binds binds]
  exact hu

open Classical in
/-- A pre-stop relay deadline at most `max T w + Δ` gives the early sample
branch. This leaves even a one-delay window sufficient, without needing slack
for a second full delay after the envelope arrives. -/
theorem full_ready_pre_tick_of_service {avail : PayloadId → Time → Prop}
    (hv : (epbsSystem ep V).Valid r) (hS : ServiceR r avail) {b₀ T w : Time}
    (pre : ACServiceBefore r b₀) {x y : V} {i j : Nat} {t : Time}
    {use : LogEntry (Family.params (Reads.atCut r y j))} {P : Envelope (Fintype.card V)}
    {B : Beacon (Fintype.card V)} (binds : P.Binds B id) (available : avail (payloadId B) T)
    (source : r.2.point.HonestAt x (evtTime r i) ∧ SendOrAdmitAt r x i (.envelope P) ∧
      0 ≤ evtTime r i ∧ evtTime r i ≤ T)
    (he : r.2.events[j]? = some (.tick y t)) (haw : r.1.awake y t)
    (huse : (eventLog r y j)[0]? = some use) (consumes : Consumes use (evtTime r j) (.envelope P))
    (hh : r.2.point.HonestAt y (evtTime r j)) (hw : 0 ≤ w)
    (restart : ∀ u, lastRestart r y j = some u → u ≤ w)
    (stop : max T w + r.1.ΔAC ≤ b₀) (call : max T w + r.1.ΔAC ≤ evtTime r j)
    (awake : r.2.point.AwakeOnClosed y w (evtTime r j)) :
    ReadyPayload B use.acPre.holds (fun p => ∃ u < evtTime r j,
      (⟨p.slot, p.root, p.payload⟩, u) ∈ use.acPre.observations) id := by
  have hj := (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨e, hearly, hP⟩ :=
    oldEnvelope_retained_before_deadline hv pre source huse consumes hh restart stop call
  have hPj := (tick_first_payload_state hv he haw huse).1 ▸ hP
  have hPf := envelope_mono r.2 hv y hj.le le_rfl hPj
  have htime : evtTime r j = t := by simp only [evtTime, Run.cutTime, he, Event.time]
  have hhorizon := (hv.in_horizon _ (List.mem_of_getElem? he)).2
  obtain ⟨k, hk, hlt, P', ⟨e', hP'⟩, hb, u, hu⟩ :=
    full_ready_cut_of_early_envelope hS binds available hw hPf hearly
    (call.trans (htime ▸ hhorizon))
    (fun hf => hh (r.2.point.faultyAt_mono call hf))
    (fun z hz hw' => awake z hz (hw'.trans call))
  have hkj := preCut_of_strict_time hv hk (hlt.trans_le call)
  refine ⟨P', ⟨e', ?_⟩, hb, u, ?_, sample_pre_tick hv he haw huse hk (hlt.trans_le call) hu⟩
  · rw [(tick_first_payload_state hv he haw huse).1]
    exact envelope_mono r.2 hv y hkj hj.le hP'
  · exact ((sample_time_le_cut r.2 hv y hk hu).trans_lt hlt).trans_le call

/-- A binding envelope and sample retained after an old honest event supply
both the pre-stop envelope admission and availability at the source time. -/
theorem full_source_of_ready {avail : PayloadId → Time → Prop}
    (hv : (epbsSystem ep V).Valid r) (adm : Admissible ep r avail) {x : V} {i : Nat} {T : Time}
    {C : Beacon (Fintype.card V)} (hi : i < r.2.events.length)
    (hx : r.2.point.HonestAt x (evtTime r i)) (hiT : evtTime r i ≤ T) (hT : T ≤ r.2.horizon)
    (ready : ReadyPayload C (Reads.atCut r x (i + 1)).node.ac.holds
      (Reads.atCut r x (i + 1)).node.ac.sampled id) :
    ∃ P j, P.Binds C id ∧ avail (payloadId C) T ∧
      r.2.point.HonestAt x (evtTime r j) ∧ SendOrAdmitAt r x j (.envelope P) ∧
      0 ≤ evtTime r j ∧ evtTime r j ≤ T := by
  obtain ⟨P, held, hb, u, hu⟩ := ready
  obtain ⟨j, hji, hs⟩ := Family.envelope_admitted hv x held
  have hjle := Family.evtTime_le_evtTime hv (Nat.lt_succ_iff.mp hji) hi
  have hj : j < r.2.events.length := hji.trans_le hi
  have hev := List.getElem?_eq_getElem hj
  have hj0 := (hv.in_horizon _ (List.mem_of_getElem? hev)).1
  rw [← Family.evtTime_of hev] at hj0
  have hu' : (payloadId C, u) ∈ Reads.samples (Reads.atCut r x (i + 1)).node.ac := by
    rw [payloadId_of_binds hb, envelopePayload_eq]
    exact hu
  have huT := (sample_time_le_cut r.2 hv x hi hu').trans hiT
  exact ⟨P, j, hb, adm.2.2.1.2.1 _ _ _ (adm.2.2.2 x (i + 1) hi hx _ _ hu') huT hT,
    fun h => hx (r.2.point.faultyAt_mono hjle h), hs, hj0, hjle.trans hiT⟩

/-- A FULL child accepted by `T` supplies the old binding envelope for its
parent and proves availability from its acceptance-time sample, without PTC. -/
theorem full_parent_source_of_accept {avail : PayloadId → Time → Prop}
    (hv : (epbsSystem ep V).Valid r) (adm : Admissible ep r avail) {x : V} {i : Nat} {T : Time}
    {D C : Beacon (Fintype.card V)} {ρ : Nat} (hA : AcceptAt r x i D)
    (hx : r.2.point.HonestAt x (evtTime r i)) (hiT : evtTime r i ≤ T) (hT : T ≤ r.2.horizon)
    (hp : D.parent = some ρ) (hC : (Reads.atCut r x (i + 1)).node.fg.blocks ρ = some C)
    (hf : D.acPayload.parentPayload = some C.acPayload.bid.digest) :
    ∃ P j, P.Binds C id ∧ avail (payloadId C) T ∧
      r.2.point.HonestAt x (evtTime r j) ∧ SendOrAdmitAt r x j (.envelope P) ∧
      0 ≤ evtTime r j ∧ evtTime r j ≤ T :=
  full_source_of_ready hv adm hA.1 hx hiT hT (full_parent_ready_of_accept hv hA hp hC hf)

/-- A strict FULL ancestor of an old honest tip has a binding beacon child.
That child's first acceptance supplies the envelope and sample for the ancestor,
including when the receiver's copy is identified only by its erased header. -/
theorem full_source_of_strict_ancestor {avail : PayloadId → Time → Prop}
    (hv : (epbsSystem ep V).Valid r) (clean : ¬ (epbsSystem ep V).Excuse r)
    (adm : Admissible ep r avail) {x : V} {m : Nat} {t T : Time}
    {C : Beacon (Fintype.card V)} {a : Node} {Φ : Frame (Fintype.card V)}
    (hm : m ≤ r.2.events.length) (ht : 0 ≤ t) (hx : r.2.point.HonestAt x t)
    (hbefore : ∀ i < m, evtTime r i ≤ t) (htT : t ≤ T) (hT : T ≤ r.2.horizon)
    (hC : C ∈ HonestBlocks r) (stored : Φ.tree ⊆ eraseBlock '' (Reads.atCut r x m).node.fg.tree)
    (hpath : Extends Φ ⟨C.root, .full⟩ a)
    (hne : (⟨C.root, .full⟩ : Node) ≠ a) :
    ∃ P j, P.Binds C id ∧ avail (payloadId C) T ∧
      r.2.point.HonestAt x (evtTime r j) ∧ SendOrAdmitAt r x j (.envelope P) ∧
      0 ≤ evtTime r j ∧ evtTime r j ≤ T := by
  rcases hpath.cases_head with he | ⟨_, ⟨A, hA, hroot, he | ⟨_, D, hD, _, hb⟩⟩, _⟩
  · exact (hne he).elim
  · exact Status.noConfusion he.1
  obtain ⟨A', hA', rfl⟩ := stored hA
  obtain ⟨D', hD', rfl⟩ := stored hD
  have hp : D'.parent = some A'.root := hb.1
  rcases Family.tree_first x hD' with h0 | ⟨i, hi, hnot, hnew⟩
  · rw [Family.tree_zero_parent h0] at hp
    cases hp
  obtain ⟨haccept, ρ, B, hp', hB, _⟩ := Family.new_block hv x hnot hnew
  obtain rfl : ρ = A'.root := Option.some.inj (hp'.symm.trans hp)
  have hBm := Family.fg_blocks_mono hv x (Nat.succ_le_of_lt hi) hB
  have hBA : B = A' := Option.some.inj (hBm.symm.trans hA')
  subst B
  have hAh : A' ∈ HonestBlocks r := ⟨x, m, t, hm, ht, hbefore, hx, hA'⟩
  have hAC := honestBlocks_same_header hv clean hAh hC hroot
  have hon : r.2.point.HonestAt x (evtTime r i) :=
    fun hf => hx (r.2.point.faultyAt_mono (hbefore i hi) hf)
  obtain ⟨P, j, hbind, hav, hsource⟩ := full_parent_source_of_accept hv adm haccept
    hon ((hbefore i hi).trans htT) hT hp' hB hb.2.2
  have hbind' : P.Binds (eraseBlock A') id := hbind
  rw [hAC] at hbind'
  have hpay := congrArg payloadId hAC
  exact ⟨P, j, hbind', hpay ▸ hav, hsource⟩

/-- When a FULL ancestor is the actual HEAD target, no child is needed:
the supporting cast's own readiness check gives its envelope and sample.
Only the stamped cast payload evidence needs to survive to the post-event cut. -/
theorem full_source_of_terminal_head {avail : PayloadId → Time → Prop}
    (hv : (epbsSystem ep V).Valid r) (adm : Admissible ep r avail) {x : V} {i : Nat} {T : Time}
    {C : Beacon (Fintype.card V)} {v : HeadVote (Fintype.card V)}
    (hi : i < r.2.events.length) (hx : r.2.point.HonestAt x (evtTime r i))
    (hiT : evtTime r i ≤ T) (hT : T ≤ r.2.horizon)
    (hfull : v.target = ⟨C.root, .full⟩)
    (replay : let sp := Family.params (Reads.atCut r x i)
      ∃ (A : State sp.n) (Φ : Frame sp.n) (self : Fin sp.n) (e : AC.Em sp),
        e ∈ (AC.tryHead sp A Φ (evtTime r i) self).2 ∧ e.msg = .head v ∧
        eraseBlock C ∈ Φ.tree ∧
        A.envelopes ⊆ (Reads.atCut r x (i + 1)).node.ac.envelopes ∧
        A.observations ⊆ (Reads.atCut r x (i + 1)).node.ac.observations) :
    ∃ P j, P.Binds C id ∧ avail (payloadId C) T ∧
      r.2.point.HonestAt x (evtTime r j) ∧ SendOrAdmitAt r x j (.envelope P) ∧
      0 ≤ evtTime r j ∧ evtTime r j ≤ T := by
  obtain ⟨A, Φ, self, e, he, hvote, hC, henv, hobs⟩ := replay
  obtain ⟨P, ⟨d, hP⟩, hb, u, _, hu⟩ :=
    tryHead_full_ready _ A Φ _ self e he hvote hC hfull
  exact full_source_of_ready hv adm hi hx hiT hT ⟨P, ⟨d, henv hP⟩, hb, u, hobs hu⟩

/-- Every FULL ancestor of an old honest supporting HEAD has a pre-stop
source. Strict ancestors use accepted children; the terminal target uses
the cast's own sample. Both cases return evidence for the receiver's header. -/
theorem full_source_of_supporting_head {avail : PayloadId → Time → Prop}
    (hv : (epbsSystem ep V).Valid r) (clean : ¬ (epbsSystem ep V).Excuse r)
    (adm : Admissible ep r avail) {x : V} {i : Nat} {T : Time}
    {C : Beacon (Fintype.card V)} {v : HeadVote (Fintype.card V)}
    (hi : i < r.2.events.length) (hx : r.2.point.HonestAt x (evtTime r i))
    (hiT : evtTime r i ≤ T) (hT : T ≤ r.2.horizon) (hC : C ∈ HonestBlocks r)
    (replay : let sp := Family.params (Reads.atCut r x i)
      ∃ (A : State sp.n) (Φ : Frame sp.n) (self : Fin sp.n) (e : AC.Em sp),
        e ∈ (AC.tryHead sp A Φ (evtTime r i) self).2 ∧ e.msg = .head v ∧
        Φ.tree ⊆ eraseBlock '' (Reads.atCut r x (i + 1)).node.fg.tree ∧
        Extends Φ ⟨C.root, .full⟩ v.target ∧
        A.envelopes ⊆ (Reads.atCut r x (i + 1)).node.ac.envelopes ∧
        A.observations ⊆ (Reads.atCut r x (i + 1)).node.ac.observations) :
    ∃ P j, P.Binds C id ∧ avail (payloadId C) T ∧
      r.2.point.HonestAt x (evtTime r j) ∧ SendOrAdmitAt r x j (.envelope P) ∧
      0 ≤ evtTime r j ∧ evtTime r j ≤ T := by
  obtain ⟨A, Φ, self, e, he, hvote, hstored, hpath, henv, hobs⟩ := replay
  have hlen := Nat.succ_le_of_lt hi
  have hl := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  have hnonneg : 0 ≤ evtTime r i := hl.cutTime_mono 0 (i + 1) (Nat.zero_le _) hlen
  have hbefore : ∀ k < i + 1, evtTime r k ≤ evtTime r i :=
    fun k hk => Family.evtTime_le_evtTime hv (Nat.lt_succ_iff.mp hk) hi
  by_cases heq : v.target = ⟨C.root, .full⟩
  · have hs : v.target.status = .full := congrArg Node.status heq
    obtain ⟨B, hB, htarget, -⟩ := tryHead_full_source _ A Φ _ self e he hvote hs
    obtain ⟨D, hD, rfl⟩ := hstored hB
    have hDh : D ∈ HonestBlocks r := ⟨x, i + 1, _, hlen, hnonneg, hbefore, hx, hD⟩
    have hr : D.root = C.root := congrArg Node.root (htarget.symm.trans heq)
    have hDC := honestBlocks_same_header hv clean hDh hC hr
    exact full_source_of_terminal_head hv adm hi hx hiT hT heq
      ⟨A, Φ, self, e, he, hvote, hDC ▸ hB, henv, hobs⟩
  · exact full_source_of_strict_ancestor hv clean adm hlen hnonneg hx hbefore hiT hT
      hC hstored hpath (Ne.symm heq)

/-- Clean run ancestry ending at a held root is present in the holder's
durable FG store. The proof goes backwards using the child's committed parent
and payload binding, and does not assume that whole wire headers are equal. -/
theorem run_extends_in_heldTree (hv : (epbsSystem ep V).Valid r)
    (clean : ¬ (epbsSystem ep V).Excuse r) {x : V} {i : Nat} (hi : HonestCut r x i)
    {a b : Node} (h : RunExtends r a b)
    (hb : ∃ B ∈ (Reads.atCut r x i).node.fg.tree, B.root = b.root) :
    Extends ⟨eraseBlock '' (Reads.atCut r x i).node.fg.tree,
      eraseBlock (Goldilocks.Node.frame (Reads.atCut r x i).node).F, ∅⟩ a b := by
  let L := Reads.atCut r x i
  let tree := eraseBlock '' L.node.fg.tree
  let Ψ : Frame (Fintype.card V) := ⟨tree, eraseBlock (Goldilocks.Node.frame L.node).F, ∅⟩
  have hacc := Goldilocks.Store.accepted_tree _ _ _ _
    ((AC.nodeChain_iff.mp (Family.nodeChain_atCut r x i)).1)
  have parent {C : Beacon (Fintype.card V)} (hC : C ∈ L.node.fg.tree) {pr : Nat}
      (hp : C.parent = some pr) : ∃ P ∈ L.node.fg.tree, P.root = pr := by
    rcases (hacc.2.2.2 C hC).cases_tail with hg | ⟨P, _, hP⟩
    · subst hg
      simp [Goldilocks.Params.genesisBlock] at hp
    · exact ⟨P, hP.1, Option.some.inj (hP.2.2.symm.trans hp)⟩
  obtain ⟨G, _, h⟩ := h
  change Extends Ψ a b
  suffices ∀ {a'}, Extends ⟨HonestBlocks r, G, ∅⟩ a' b →
      (∃ B ∈ L.node.fg.tree, B.root = b.root) →
      Extends Ψ a' b ∧ ∃ B ∈ L.node.fg.tree, B.root = a'.root by exact (this h hb).1
  intro a' h' hb'
  induction h' using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨.refl, hb'⟩
  | @head u v he _ ih =>
    obtain ⟨htail, D, hD, hDr⟩ := ih
    obtain ⟨B, hB, hBr, hs | ⟨hv', C, hC, hCr, hbind⟩⟩ := he
    · refine ⟨Relation.ReflTransGen.head ?_ htail, D, hD, hDr.trans (hs.2.1.trans hBr)⟩
      exact ⟨eraseBlock D, ⟨D, hD, rfl⟩, hDr.trans (hs.2.1.trans hBr),
        Or.inl ⟨hs.1, hDr.symm, hs.2.2⟩⟩
    · have hCD := honestBlocks_same_header hv clean hC (honestBlocks_of_cut hv hi hD)
        (hCr.trans hDr.symm)
      have hpar : D.parent = some B.root :=
        (congrArg (·.parent) hCD.symm).trans hbind.1
      obtain ⟨P, hP, hPr⟩ := parent hD hpar
      have hBP := honestBlocks_same_header hv clean hB (honestBlocks_of_cut hv hi hP) hPr.symm
      have hbind' : ChildBinds (eraseBlock B) (eraseBlock C) u.status := hbind
      rw [hBP, hCD] at hbind'
      refine ⟨Relation.ReflTransGen.head ?_ htail, P, hP, hPr.trans hBr⟩
      exact ⟨eraseBlock P, ⟨P, hP, rfl⟩, hPr.trans hBr,
        Or.inr ⟨hv', eraseBlock D, ⟨D, hD, rfl⟩, hDr, hbind'⟩⟩

private theorem held_anc_of_run_extends (clean : CleanRun r) {v : V} {i : Nat}
    (hi : HonestCut r v i) {A B : Beacon (Fintype.card V)}
    (hA : A ∈ (Reads.atCut r v i).node.fg.tree) (hB : B ∈ (Reads.atCut r v i).node.fg.tree)
    {a b : Node} (ha : A.root = a.root) (hb : B.root = b.root) (h : RunExtends r a b) :
    (Reads.atCut r v i).node.fg.Anc A B := by
  let st := (Reads.atCut r v i).node.fg
  let Φ : Frame (Fintype.card V) :=
    ⟨eraseBlock '' st.tree, eraseBlock (Goldilocks.Node.frame (Reads.atCut r v i).node).F, ∅⟩
  have hr := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r v i)).1
  have inj := (Goldilocks.Store.accepted_tree _ _ _ _ hr).2.1.1
  have path : Extends Φ a b := run_extends_in_heldTree clean.1 clean.2 hi h ⟨B, hB, hb⟩
  have go {c : Node} (path : Extends Φ a c) : ∃ C ∈ st.tree, C.root = c.root ∧ st.Anc A C := by
    induction path with
    | refl => exact ⟨A, hA, ha, .refl⟩
    | tail _ edge ih =>
      obtain ⟨C, hC, hCr, hAC⟩ := ih
      obtain ⟨_, ⟨P, hP, rfl⟩, hPr, hs | ⟨_, _, ⟨D, hD, rfl⟩, hDr, hd⟩⟩ := edge
      · exact ⟨C, hC, hCr.trans (hPr.symm.trans hs.2.1.symm), hAC⟩
      · obtain rfl := inj hP hC (hPr.trans hCr.symm)
        exact ⟨D, hD, hDr, hAC.tail ⟨hP, hD, hd.1⟩⟩
  obtain ⟨C, hC, hCr, hAC⟩ := go path
  exact (inj hC hB (hCr.trans hb.symm)) ▸ hAC

/-- At an honest outage cut, a held beacon on the protected line stays viable.
Refined source compatibility covers every honest progress
row, so the FG counting argument does not require the healthy reset. -/
theorem outage_fg_viable_of_live_fast (clean : CleanRun r) {T b₀ b₁ : Time}
    (hout : OutagePolicy r T b₀ b₁) {v : V} {i : Nat} (hi : HonestCut r v i)
    {p : Node} (locks : OutageLiveFastCompatible r p i) {P W : Beacon (Fintype.card V)} :
    let st := (Reads.atCut r v i).node.fg
    P ∈ st.tree → P.root = p.root → W ∈ st.tree → st.Anc st.F W → st.Anc W P →
    W ∈ st.toFrame.viableTree st.tree := by
  intro st hP hp hW hF hWP
  have hr := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r v i)).1
  have hl := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r clean.1
  let t := r.2.cutTime i
  let H : Set (Fin (Fintype.card V)) := {k | r.2.point.HonestAt (r.2.key k) t}
  have hq : Hᶜ.ncard < (Family.params (Reads.atCut r v i)).toParams.fg.q := by
    have he : Hᶜ = r.2.key ⁻¹' (↑(r.2.point.faultyAt t) : Set V) := by
      ext k
      simp [H, EnvPoint.HonestAt]
    rw [he, Set.ncard_preimage_of_injective_subset_range r.2.key.injective, Set.ncard_coe_finset]
    · exact outage_fg_faults_lt hout (hl.cutTime_mono 0 i (Nat.zero_le _) hi.1)
        (hl.cutTime_le_horizon i hi.1)
    · rw [r.2.key.surjective.range_eq]
      exact Set.subset_univ _
  refine ProtocolBlocks.mem_viableTree_of_line hr hq 0 (fun Y hY a ha hon _ E hE he => ?_)
    hW hF hWP (Goldilocks.Store.entry_input hr W.root).1
  rcases outage_held_row_pending_compatible clean hi.1 locks hY ha hon with h | h
  · exact Or.inr (held_anc_of_run_extends clean hi hP hE hp he h)
  · exact Or.inl (held_anc_of_run_extends clean hi hE hP he hp h)

/-- A sampled FULL node on the protected line survives the live projection if
it can stop as a viable head, or continue through a viable FULL-binding child. -/
theorem outage_full_live_domain (clean : CleanRun r) {T b₀ b₁ : Time}
    (hout : OutagePolicy r T b₀ b₁) {v : V} {i : Nat} (hi : HonestCut r v i)
    {p : Node} (locks : OutageLiveFastCompatible r p i) {P B : Beacon (Fintype.card V)} :
    let L := Reads.atCut r v i
    let st := L.node.fg
    let Φ := eraseFrame (Goldilocks.Node.frame L.node)
    P ∈ st.tree → P.root = p.root → B ∈ st.tree → st.Anc st.F B → st.Anc B P →
    (B ∈ st.toFrame.viableHeads ∨ ∃ C ∈ st.tree, ChildBinds B C .full ∧ st.Anc C P) →
    ReadyPayload (eraseBlock B) (eraseState L.node.ac).holds (eraseState L.node.ac).sampled id →
    AC.domain (Family.params L) (eraseState L.node.ac) Φ Φ.tree ⟨B.root, .full⟩ := by
  intro L st Φ hP hp hB hFB hBP hstop ready
  have mapPath {X Y : Beacon (Fintype.card V)} (hFX : st.Anc st.F X) (path : st.Anc X Y) :
      Φ.Anc (eraseBlock X) (eraseBlock Y) := by
    induction path with
    | refl => exact .refl
    | @tail M N hXM edge ih =>
      exact ih.tail ⟨⟨M, ⟨edge.1, hFX.trans hXM⟩, rfl⟩,
        ⟨N, ⟨edge.2.1, (hFX.trans hXM).tail edge⟩, rfl⟩, edge.2.2⟩
  have viable {X : Beacon (Fintype.card V)} (hX : X ∈ st.tree)
      (hFX : st.Anc st.F X) (hXP : st.Anc X P) : eraseBlock X ∈ Φ.viableTree Φ.tree := by
    obtain ⟨_, _, Y, _, hY, hXY⟩ := outage_fg_viable_of_live_fast clean hout hi locks
      hP hp hX hFX hXP
    exact ⟨⟨X, ⟨hX, hFX⟩, rfl⟩, mapPath .refl hFX,
      eraseBlock Y, ⟨Y, ⟨hY.1, hY.2.1⟩, rfl⟩, ⟨Y, hY, rfl⟩,
      mapPath hFX (Goldilocks.Anc.mono (fun _ h => h.1) hXY)⟩
  refine ⟨eraseBlock B, viable hB hFB hBP, rfl, Or.inr ⟨fun _ => ready, ?_⟩⟩
  rcases hstop with hhead | ⟨C, hC, hbind, hCP⟩
  · exact Or.inl ⟨B, hhead, rfl⟩
  · exact Or.inr ⟨eraseBlock C, viable hC (hFB.tail ⟨hB, hC, hbind.1⟩) hCP, hbind⟩

/-- Source a strict FULL ancestor along the prefix kernel's run-wide path. The
sender's durable store suffices even if its cast frame pruned that ancestor. -/
theorem full_source_of_run_ancestor {avail : PayloadId → Time → Prop}
    (hv : (epbsSystem ep V).Valid r) (clean : ¬ (epbsSystem ep V).Excuse r)
    (adm : Admissible ep r avail) {x : V} {i : Nat} {T : Time}
    {C : Beacon (Fintype.card V)} {a : Node}
    (hi : i < r.2.events.length) (hx : r.2.point.HonestAt x (evtTime r i))
    (hiT : evtTime r i ≤ T) (hT : T ≤ r.2.horizon) (hC : C ∈ HonestBlocks r)
    (hpath : RunExtends r ⟨C.root, .full⟩ a) (hne : (⟨C.root, .full⟩ : Node) ≠ a)
    (htip : ∃ B ∈ (Reads.atCut r x (i + 1)).node.fg.tree, B.root = a.root) :
    ∃ P j, P.Binds C id ∧ avail (payloadId C) T ∧
      r.2.point.HonestAt x (evtTime r j) ∧ SendOrAdmitAt r x j (.envelope P) ∧
      0 ≤ evtTime r j ∧ evtTime r j ≤ T := by
  have hlen := Nat.succ_le_of_lt hi
  have hl := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  exact full_source_of_strict_ancestor hv clean adm hlen
    (hl.cutTime_mono 0 (i + 1) (Nat.zero_le _) hlen) hx
    (fun k hk => Family.evtTime_le_evtTime hv (Nat.lt_succ_iff.mp hk) hi) hiT hT
    hC (fun _ h => h) (run_extends_in_heldTree hv clean ⟨hlen, hx⟩ hpath htip) hne

private theorem head_target_in_frame {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} {self : Fin sp.n} {e : AC.Em sp} {v : HeadVote sp.n}
    (hF : Φ.F ∈ Φ.tree) (he : e ∈ (AC.tryHead sp A Φ t self).2) (hv : e.msg = .head v) :
    ∃ B ∈ Φ.tree, B.root = v.target.root := by
  classical
  have hStart (x : Node) : AC.beacon sp Φ x ∈ Φ.tree := by
    unfold AC.beacon
    split
    · rename_i h
      exact h.choose_spec.1
    · exact hF
  have hw : ∃ B ∈ Φ.tree, B.root = (AC.walk sp A Φ t false).2.1.root := by
    unfold AC.walk
    dsimp only [Bool.false_eq_true, ite_false]
    refine root_of_extends ?_ (headWalk_extends _ _ _ _ _ _ _ _ _ _ (hStart _))
    exact ⟨_, hStart _, rfl⟩
  unfold AC.tryHead at he
  dsimp only at he
  split at he
  · cases he
  generalize AC.walk sp A Φ t false = w at hw he
  obtain ⟨U, H, d⟩ := w
  dsimp only at hw he
  split at he
  · cases he
  split at he
  · cases he
  obtain rfl := List.mem_singleton.mp he
  obtain rfl := Message.head.inj hv
  have present_root (a : Node) (b : Bool) : (AC.present a b).root = a.root := by
    unfold AC.present
    split <;> rfl
  rw [present_root]
  split
  · exact hw
  · cases h : Confirmation.deepest Φ _ with
    | none => exact ⟨Φ.F, hF, rfl⟩
    | some a =>
      exact root_of_extends ⟨Φ.F, hF, rfl⟩ (Confirmation.deepest_spec h).1.1

/-- The target of an honest HEAD is backed by the sender's genesis block or an
actual acceptance no later than its cast. -/
theorem head_tally_target_source (hv : (epbsSystem ep V).Valid r)
    {x : V} {i : Nat} {v : HeadVote (Fintype.card V)} {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r x i) (hvq : q.emittedHead = some v)
    (hx : r.2.point.HonestAt x (evtTime r i)) :
    ∃ B ∈ (Reads.atCut r x (i + 1)).node.fg.tree, B ∈ HonestBlocks r ∧
      eraseBlock B ∈ q.frame.tree ∧ B.root = v.target.root ∧
      (B ∈ (Reads.atCut r x 0).node.fg.tree ∨ ∃ k ≤ i,
        r.2.point.HonestAt x (evtTime r k) ∧ AcceptAt r x k B ∧
        0 ≤ evtTime r k ∧ evtTime r k ≤ evtTime r i) := by
  obtain ⟨ev, hev, _⟩ := cast_event r hv hq hvq
  have hi := (List.getElem?_eq_some_iff.mp hev).1
  obtain ⟨A, self, em, hem, hm, _, _⟩ := head_cast_payload_at_next_cut r hv hq hvq
  obtain ⟨C, hC, hCr⟩ := head_target_in_frame (cast_frame_F_mem r hv hq hvq) hem hm
  obtain ⟨B, hB, rfl⟩ := (tally_frame_retained r.2 hv x i hi q hq).2 hC
  refine ⟨B, hB, honestBlocks_of_cut hv ⟨hi, hx⟩ hB, hC, hCr, ?_⟩
  rcases Family.tree_first x hB with hg | ⟨k, hk, hnot, hnew⟩
  · exact Or.inl hg
  have hki : k ≤ i := Nat.le_of_lt_succ hk
  have hle := Family.evtTime_le_evtTime hv hki hi
  obtain ⟨haccept, _⟩ := Family.new_block hv x hnot hnew
  have he : r.2.events[k]? = some r.2.events[k] := List.getElem?_eq_some_iff.mpr ⟨haccept.1, rfl⟩
  exact Or.inr ⟨k, hki, fun hf => hx (r.2.point.faultyAt_mono hle hf), haccept,
    (Family.evtTime_of he).symm ▸ (hv.in_horizon _ (List.mem_of_getElem? he)).1, hle⟩

/-- Source a FULL ancestor from an actual sender tally. The sender's next cut
retains both the tally frame and the input to the HEAD readiness check. -/
theorem full_source_of_head_tally {avail : PayloadId → Time → Prop}
    (hv : (epbsSystem ep V).Valid r) (clean : ¬ (epbsSystem ep V).Excuse r)
    (adm : Admissible ep r avail) {x : V} {i : Nat} {T : Time}
    {C : Beacon (Fintype.card V)} {v : HeadVote (Fintype.card V)}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r x i)
    (hvq : q.emittedHead = some v) (hx : r.2.point.HonestAt x (evtTime r i))
    (hiT : evtTime r i ≤ T) (hT : T ≤ r.2.horizon) (hC : C ∈ HonestBlocks r)
    (hpath : Extends q.frame ⟨C.root, .full⟩ v.target) :
    ∃ P j, P.Binds C id ∧ avail (payloadId C) T ∧
      r.2.point.HonestAt x (evtTime r j) ∧ SendOrAdmitAt r x j (.envelope P) ∧
      0 ≤ evtTime r j ∧ evtTime r j ≤ T := by
  obtain ⟨ev, hev, _⟩ := cast_event r hv hq hvq
  have hi := (List.getElem?_eq_some_iff.mp hev).1
  obtain ⟨ht, hstored⟩ := tally_frame_retained r.2 hv x i hi q hq
  change q.time = evtTime r i at ht
  obtain ⟨A, self, em, hem, hm, henv, hobs⟩ := head_cast_payload_at_next_cut r hv hq hvq
  exact full_source_of_supporting_head hv clean adm hi hx hiT hT
    hC ⟨A, q.frame, self, em, ht ▸ hem, hm, hstored, hpath, henv, hobs⟩

/-- Source a FULL ancestor of an actual sender tally from a run-wide path.
Only the terminal case needs the cast's exact sampling evidence. -/
theorem full_source_of_head_tally_run {avail : PayloadId → Time → Prop}
    (hv : (epbsSystem ep V).Valid r) (clean : ¬ (epbsSystem ep V).Excuse r)
    (adm : Admissible ep r avail) {x : V} {i : Nat} {T : Time}
    {C : Beacon (Fintype.card V)} {v : HeadVote (Fintype.card V)}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r x i)
    (hvq : q.emittedHead = some v) (hx : r.2.point.HonestAt x (evtTime r i))
    (hiT : evtTime r i ≤ T) (hT : T ≤ r.2.horizon) (hC : C ∈ HonestBlocks r)
    (hpath : RunExtends r ⟨C.root, .full⟩ v.target) :
    ∃ P j, P.Binds C id ∧ avail (payloadId C) T ∧
      r.2.point.HonestAt x (evtTime r j) ∧ SendOrAdmitAt r x j (.envelope P) ∧
      0 ≤ evtTime r j ∧ evtTime r j ≤ T := by
  by_cases heq : v.target = ⟨C.root, .full⟩
  · exact full_source_of_head_tally hv clean adm hq hvq hx hiT hT hC (heq ▸ .refl)
  obtain ⟨ev, hev, _⟩ := cast_event r hv hq hvq
  have hi := (List.getElem?_eq_some_iff.mp hev).1
  obtain ⟨B, hB, _, _, hBr, _⟩ := head_tally_target_source hv hq hvq hx
  exact full_source_of_run_ancestor hv clean adm hi hx hiT hT hC hpath (Ne.symm heq) ⟨B, hB, hBr⟩

/-- Resolve a logged honest cast at an awake tick when FG has not pruned its
target. The cast itself supplies the target's block and any FULL binding. -/
theorem head_tally_in_early_view_of_outage_service {avail : PayloadId → Time → Prop}
    (hv : (epbsSystem ep V).Valid r) (clean : ¬ (epbsSystem ep V).Excuse r)
    (adm : Admissible ep r avail) {b₀ : Time} (pre : ACServiceBefore r b₀)
    {y : V} {i j : Nat} {t w c T : Time} {v : HeadVote (Fintype.card V)}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key v.signer) i)
    (hvq : q.emittedHead = some v) (hx : r.2.point.HonestAt (r.2.key v.signer) (evtTime r i))
    (hiT : evtTime r i ≤ T) (hT : T ≤ r.2.horizon)
    {use : LogEntry (Family.params (Reads.atCut r y j))}
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y j)))}
    (he : r.2.events[j]? = some (.tick y t)) (haw : r.1.awake y t)
    (huse : (eventLog r y j)[0]? = some use) (hcut : use.cut = .ac ℓ)
    (honest : r.2.point.HonestAt y (evtTime r j))
    (restart : ∀ u, lastRestart r y j = some u → u ≤ w) (hw : 0 ≤ w)
    (stop : max T w + r.1.ΔAC ≤ b₀) (early : max T w + r.1.ΔAC ≤ c) (call : c ≤ evtTime r j)
    (target : ∀ B : Beacon (Fintype.card V), B ∈ HonestBlocks r →
      eraseBlock B ∈ q.frame.tree → B.root = v.target.root →
      Goldilocks.Anc (HonestBlocks r) (Reads.atCut r y j).node.fg.F B)
    (emitted_target_slot_le : ∃ B ∈ (Reads.atCut r (r.2.key v.signer) (i + 1)).node.fg.tree,
      B.root = v.target.root ∧ B.slot ≤ v.slot)
    (emitted_target_pending : ∀ B ∈ (Reads.atCut r (r.2.key v.signer) (i + 1)).node.fg.tree,
      B.root = v.target.root → B.slot = v.slot → v.target.status = .pending)
    (hsigner : r.2.point.HonestAt (r.2.key v.signer) (r.2.cutTime j))
    (headCall : Consumes use (evtTime r j) (.head v))
    (consume : ∀ B ∈ ℓ.frame.tree, ∀ P : Envelope (Fintype.card V), P.Binds B id →
      Consumes use (evtTime r j) (.envelope P)) :
    (∃ B ∈ (Reads.atCut r y j).node.fg.tree, B.root = v.target.root) ∧
      v ∈ ((eraseState use.acPre).headView (eraseFrame ℓ.frame) v.slot
        (Goldilocks.AC.ETime.of c)).support := by
  let x := r.2.key v.signer
  obtain ⟨hsend, _, hn, _⟩ := head_cast_sends hv hq hvq
  have hΔ := r.1.ΔAC_pos
  have h₀ : 0 ≤ evtTime r i := (by positivity : 0 ≤ 4 * r.1.ΔAC * (v.slot : Time)).trans hn
  have hd : deadline r y j (evtTime r i) r.1.ΔAC ≤ max T w + r.1.ΔAC := by
    unfold deadline
    cases h : lastRestart r y j with
    | none => exact add_le_add_left (hiT.trans (le_max_left ..)) _
    | some u => exact add_le_add_left (max_le_max hiT (restart u h)) _
  obtain ⟨d, hdc, hret⟩ := regular_head_retained hv pre hx hsend h₀ honest huse hcut headCall
    (hd.trans stop) (hd.trans (early.trans call))
  obtain ⟨B, hheld, hB, hframe, hroot, hsrc⟩ := head_tally_target_source hv hq hvq hx
  have ha := target B hB hframe hroot
  obtain ⟨D, hD, hDr, hDs⟩ := emitted_target_slot_le
  have hTree := Goldilocks.Store.accepted_tree _ _ _ _
    ((AC.nodeChain_iff.mp (Family.nodeChain_atCut r x (i + 1))).1)
  have hBD : B = D := hTree.2.1.1 hheld hD (hroot.trans hDr.symm)
  have hslot := hBD.symm ▸ hDs
  have hpend := emitted_target_pending B hheld hroot
  have hsource : B ∈ (Reads.atCut r x 0).node.fg.tree ∨ ∃ k,
      r.2.point.HonestAt x (evtTime r k) ∧ AcceptAt r x k B ∧
        0 ≤ evtTime r k ∧ evtTime r k ≤ T := by
    rcases hsrc with hg | ⟨k, _, hh, hA, h₀, ht⟩
    · exact Or.inl hg
    · exact Or.inr ⟨k, hh, hA, h₀, ht.trans hiT⟩
  have hfull (hf : v.target.status = .full) : ∃ z k P, P.Binds B id ∧
      r.2.point.HonestAt z (evtTime r k) ∧ SendOrAdmitAt r z k (.envelope P) ∧
      0 ≤ evtTime r k ∧ evtTime r k ≤ T := by
    have ht : v.target = ⟨B.root, .full⟩ := by rw [hroot, ← hf]
    obtain ⟨P, k, hb, _, hs⟩ :=
      full_source_of_head_tally hv clean adm hq hvq hx hiT hT hB (ht ▸ .refl)
    exact ⟨x, k, P, hb, hs⟩
  obtain ⟨hBj, hv⟩ := head_in_early_view_of_outage_service hv clean pre he haw huse hcut honest
    restart hw stop early call hsource ha rfl hroot hslot hpend hsigner
    ⟨d, hdc.trans (hd.trans early), hret⟩ (fun P h => consume B h P) hfull
  exact ⟨⟨B, hBj, hroot⟩, hv⟩

/-- Compare FG with the protected node before asking for relay. If FG is
already above the protected node, use read cover; otherwise every honest
target on the protected line is a valid destination for pre-stop block relay. -/
theorem finalized_cover_or_target_ancestor (hv : (epbsSystem ep V).Valid r)
    (clean : ¬ (epbsSystem ep V).Excuse r) {y : V} {j : Nat} {a : Node}
    (hy : HonestCut r y j)
    (compare : CompatibleNodes r a ⟨(Reads.atCut r y j).node.fg.F.root, .pending⟩) :
    RunExtends r a ⟨(Reads.atCut r y j).node.fg.F.root, .pending⟩ ∨
      ∀ (B : Beacon (Fintype.card V)) (st : Status),
      B ∈ HonestBlocks r → RunExtends r a ⟨B.root, st⟩ →
        Goldilocks.Anc (HonestBlocks r) (Reads.atCut r y j).node.fg.F B := by
  rcases compare with h | h
  · exact Or.inl h
  right
  intro B st hB ha
  let F := (Reads.atCut r y j).node.fg.F
  have hr := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y j)).1
  have hF : F ∈ HonestBlocks r := honestBlocks_of_cut hv hy
    (Goldilocks.Store.cache_invariants _ _ _ _ hr).1
  have hcoh := FGProjection.RunCuts.held_coherent r hv clean (fun _ h => h)
  have inj : Set.InjOn (fun C : Beacon (Fintype.card V) => C.root) (HonestBlocks r) := by
    intro C hC D hD hCD
    obtain ⟨x, i, _, _, _, _, _, hC⟩ := hC
    obtain ⟨z, k, _, _, _, _, _, hD⟩ := hD
    exact hcoh.1 (FGProjection.RunCuts.mem_heldBlocks.mpr ⟨x, i, hC⟩)
      (FGProjection.RunCuts.mem_heldBlocks.mpr ⟨z, k, hD⟩) hCD
  obtain ⟨G, _, hpath⟩ := h.trans ha
  have reach {u : Node} (p : Extends ⟨HonestBlocks r, G, ∅⟩ ⟨F.root, .pending⟩ u) :
      ∃ C ∈ HonestBlocks r, C.root = u.root ∧ Goldilocks.Anc (HonestBlocks r) F C := by
    induction p with
    | refl => exact ⟨F, hF, rfl, .refl⟩
    | tail _ he ih =>
      obtain ⟨C, hC, hCr, hFC⟩ := ih
      obtain ⟨D, hD, hDr, hs | ⟨_, E, hE, hEr, hbind⟩⟩ := he
      · exact ⟨C, hC, hCr.trans (hDr.symm.trans hs.2.1.symm), hFC⟩
      · obtain rfl := inj hD hC (hDr.trans hCr.symm)
        exact ⟨E, hE, hEr, hFC.tail ⟨hC, hE, hbind.1⟩⟩
  obtain ⟨C, hC, hCr, hFC⟩ := reach hpath
  exact inj hC hB hCr ▸ hFC

private theorem run_extends_in_tick_frame (hv : (epbsSystem ep V).Valid r)
    (clean : ¬ (epbsSystem ep V).Excuse r) {y : V} {j : Nat} {t : Time} {a z : Node}
    {use : LogEntry (Family.params (Reads.atCut r y j))}
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y j)))}
    (he : r.2.events[j]? = some (.tick y t)) (haw : r.1.awake y t)
    (huse : (eventLog r y j)[0]? = some use) (hcut : use.cut = .ac ℓ) (hy : HonestCut r y j)
    (targets : ∀ B : Beacon (Fintype.card V), ∀ st : Status,
      B ∈ HonestBlocks r → RunExtends r a ⟨B.root, st⟩ →
        Goldilocks.Anc (HonestBlocks r) (Reads.atCut r y j).node.fg.F B)
    (haz : RunExtends r a z) (hb : ∃ B ∈ (Reads.atCut r y j).node.fg.tree, B.root = z.root) :
    Extends (eraseFrame ℓ.frame) a z := by
  have hlocal := run_extends_in_heldTree hv clean hy haz hb
  apply extends_transport_between ?_ hlocal
  rintro _ ⟨B, hB, rfl⟩ st ha _
  have hBH := honestBlocks_of_cut hv hy hB
  have hpath : RunExtends r a ⟨B.root, st⟩ := by
    refine ⟨B, hBH, (Relation.ReflTransGen.mono ?_ _ _ ha)⟩
    rintro u z ⟨D, ⟨D', hD', rfl⟩, hr, hstatus | ⟨hp, E, ⟨E', hE', rfl⟩, hEr, hbind⟩⟩
    · exact ⟨D', honestBlocks_of_cut hv hy hD', hr, Or.inl hstatus⟩
    · exact ⟨D', honestBlocks_of_cut hv hy hD', hr,
        Or.inr ⟨hp, E', honestBlocks_of_cut hv hy hE', hEr, hbind⟩⟩
  exact ⟨B, mem_tick_frame_of_ancestor hv clean he haw huse hcut hB (targets B st hBH hpath), rfl⟩

open Goldilocks.AC (ETime) in
open Classical in
/-- Count only actual resolved ballots in the gate's early view, against all
participants in its full view. Honest seats cannot equivocate in the full pool. -/
theorem regular_gate_result_of_resolved_holders (hv : (epbsSystem ep V).Valid r)
    {y : V} {j s : Nat} {t c : Time} {a : Node} {H O : Finset (Fin (Fintype.card V))}
    {use : LogEntry (Family.params (Reads.atCut r y j))} {Φ : Frame (Fintype.card V)}
    (he : r.2.events[j]? = some (.tick y t)) (haw : r.1.awake y t)
    (huse : (eventLog r y j)[0]? = some use)
    (hTree : Φ.tree.Finite) (hRoot : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) Φ.tree)
    (ha : Confirmation.Candidate Φ s a) (hcount : O.card < H.card)
    (honest : ∀ k ∈ H, r.2.point.HonestAt (r.2.key k) (r.2.cutTime j))
    (hcover : ((eraseState use.acPre).headView Φ s ⊤).participants ⊆ H ∪ O)
    (votes : ∀ k ∈ H, ∃ v, v.signer = k ∧
      v ∈ ((eraseState use.acPre).headView Φ s (ETime.of c)).support ∧ Extends Φ a v.target) :
    ∃ x, Confirmation.getConfirmation Φ s
      { (eraseState use.acPre).headView Φ s ⊤ with
        support := ((eraseState use.acPre).headView Φ s (ETime.of c)).support } = some x ∧
      Extends Φ a x ∧ ∃ v i, v.signer ∈ H ∧ v.slot = s ∧ EmittedAt r v i ∧
        Extends Φ x v.target := by
  let A := eraseState use.acPre
  let D := { A.headView Φ s ⊤ with support := (A.headView Φ s (ETime.of c)).support }
  have hj := (List.getElem?_eq_some_iff.mp he).1.le
  have hheads := (tick_first_payload_state hv he haw huse).2.2.2
  have pool (v : HeadVote (Fintype.card V)) (hm : v ∈ D.held) :
      ∃ u, (v, u) ∈ (Reads.atCut r y j).node.ac.heads ∧ v.slot = s := by
    obtain ⟨u, hu, hs⟩ := AC.mem_headView_held (A := A) (Φ := Φ) (cut := ⊤) hm
    exact ⟨u, hheads ▸ hu, hs⟩
  have hVotes : ∀ k ∈ H, ∃ v ∈ D.held, v.signer = k ∧ v ∈ D.support ∧ Extends Φ a v.target ∧
      ∀ w ∈ D.held, w.signer = k → w = v := by
    intro k hk
    obtain ⟨v, hvk, hvs, hva⟩ := votes k hk
    have hheld : v ∈ D.held := by
      change v ∈ (A.headView Φ s ⊤).held
      unfold State.headView Pool.read at hvs ⊢
      simp only [Finset.mem_filter, List.mem_toFinset, List.mem_map, List.mem_filter] at hvs ⊢
      obtain ⟨⟨⟨b, u⟩, ⟨hbu, hcut⟩, rfl⟩, _⟩ := hvs
      have h := of_decide_eq_true hcut
      exact ⟨(b, u), ⟨hbu, decide_eq_true ⟨h.1, h.2.trans_le le_top⟩⟩, rfl⟩
    refine ⟨v, hheld, hvk, hvs, hva, fun w hw hwk => ?_⟩
    obtain ⟨u, hu, hws⟩ := pool w hw
    obtain ⟨u', hu', hvs'⟩ := pool v hheld
    obtain ⟨i, _, hi⟩ := pool_ballot_emitted hv hj hu (hwk.symm ▸ honest k hk)
    obtain ⟨i', _, hi'⟩ := pool_ballot_emitted hv hj hu' (hvk.symm ▸ honest k hk)
    exact honestEmitsOnce_iff.mp (honestEmitsOnce_of_run hv) w v i i' hi hi'
      (hwk.trans hvk.symm) (hws.trans hvs'.symm)
  obtain ⟨x, hx, hax, v, hv', hvH, _, hxv⟩ :=
    AC.regular_result_above_of_holders (D := D) hTree hRoot ha hcover hcount hVotes
  obtain ⟨u, hu, hs⟩ := pool v hv'
  obtain ⟨i, _, hi⟩ := pool_ballot_emitted hv hj hu (honest _ hvH)
  exact ⟨x, hx, hax, v, i, hvH, hs, hi, hxv⟩

open Goldilocks.AC (ETime) in
open Classical in
/-- With comparable FG, either its finalized tip covers the prefix or the
actual holder casts give a regular result above it in the logged frame. -/
theorem regular_gate_cover_or_result_of_holder_casts {avail : PayloadId → Time → Prop}
    (hv : (epbsSystem ep V).Valid r) (clean : ¬ (epbsSystem ep V).Excuse r)
    (adm : Admissible ep r avail) {b₀ : Time} (pre : ACServiceBefore r b₀)
    {y : V} {j s : Nat} {t w c T : Time} {a : Node} {H O : Finset (Fin (Fintype.card V))}
    {use : LogEntry (Family.params (Reads.atCut r y j))}
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y j)))}
    (he : r.2.events[j]? = some (.tick y t)) (haw : r.1.awake y t)
    (huse : (eventLog r y j)[0]? = some use) (hcut : use.cut = .ac ℓ)
    (hy : HonestCut r y j) (honest : r.2.point.HonestAt y (evtTime r j))
    (restart : ∀ u, lastRestart r y j = some u → u ≤ w) (hw : 0 ≤ w)
    (hT : T ≤ r.2.horizon) (stop : max T w + r.1.ΔAC ≤ b₀)
    (early : max T w + r.1.ΔAC ≤ c) (call : c ≤ evtTime r j)
    (compare : CompatibleNodes r a ⟨(Reads.atCut r y j).node.fg.F.root, .pending⟩)
    (hTree : (eraseFrame ℓ.frame).tree.Finite)
    (hRoot : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (eraseFrame ℓ.frame).tree)
    (candidate : RunExtends r ⟨(Reads.atCut r y j).node.fg.F.root, .pending⟩ a →
      Confirmation.Candidate (eraseFrame ℓ.frame) s a)
    (hcount : O.card < H.card)
    (holders : ∀ k ∈ H, r.2.point.HonestAt (r.2.key k) (r.2.cutTime j))
    (participants : ((eraseState use.acPre).headView (eraseFrame ℓ.frame) s ⊤).participants ⊆ H ∪ O)
    (headCall : ∀ v : HeadVote (Fintype.card V), v.slot = s → Consumes use (evtTime r j) (.head v))
    (consume : ∀ B ∈ ℓ.frame.tree, ∀ P : Envelope (Fintype.card V), P.Binds B id →
      Consumes use (evtTime r j) (.envelope P))
    (casts : ∀ k ∈ H, ∃ (i : Nat) (v : HeadVote (Fintype.card V)) (q : Tally (Fintype.card V)),
      v.signer = k ∧ v.slot = s ∧ q ∈ Reads.talliesAt r (r.2.key v.signer) i ∧
      q.emittedHead = some v ∧ r.2.point.HonestAt (r.2.key v.signer) (evtTime r i) ∧
      evtTime r i ≤ T ∧ RunExtends r a v.target ∧
      (∃ B ∈ (Reads.atCut r (r.2.key v.signer) (i + 1)).node.fg.tree,
        B.root = v.target.root ∧ B.slot ≤ v.slot) ∧
      (∀ B ∈ (Reads.atCut r (r.2.key v.signer) (i + 1)).node.fg.tree,
        B.root = v.target.root → B.slot = v.slot → v.target.status = .pending)) :
    RunExtends r a ⟨(Reads.atCut r y j).node.fg.F.root, .pending⟩ ∨
      ∃ x, Confirmation.getConfirmation (eraseFrame ℓ.frame) s
        { (eraseState use.acPre).headView (eraseFrame ℓ.frame) s ⊤ with
          support := ((eraseState use.acPre).headView (eraseFrame ℓ.frame) s (ETime.of c)).support }
          = some x ∧ Extends (eraseFrame ℓ.frame) a x ∧
        ∃ v i, EmittedAt r v i ∧ evtTime r i ≤ T ∧ Extends (eraseFrame ℓ.frame) x v.target := by
  rcases compare with hf | hFa
  · exact Or.inl hf
  rcases finalized_cover_or_target_ancestor hv clean hy (Or.inr hFa) with hf | htargets
  · exact Or.inl hf
  have votes : ∀ k ∈ H, ∃ v, v.signer = k ∧
      v ∈ ((eraseState use.acPre).headView (eraseFrame ℓ.frame) s (ETime.of c)).support ∧
        Extends (eraseFrame ℓ.frame) a v.target := by
    intro k hk
    obtain ⟨i, v, q, hvk, hvs, hq, hvq, hx, hiT, hav, hslot, hpend⟩ := casts k hk
    obtain ⟨hb, hsup⟩ := head_tally_in_early_view_of_outage_service hv clean adm pre
      hq hvq hx hiT hT he haw huse hcut honest restart hw stop early call
      (fun B hB _ hr => htargets B v.target.status hB (hr.symm ▸ hav)) hslot hpend
      (hvk.symm ▸ holders k hk) (headCall v hvs) consume
    exact ⟨v, hvk, hvs ▸ hsup,
      run_extends_in_tick_frame hv clean he haw huse hcut hy htargets hav hb⟩
  obtain ⟨x, hx, hax, v, i, hvH, hvs, hEm, hxv⟩ := regular_gate_result_of_resolved_holders hv he
    haw huse hTree hRoot (candidate hFa) hcount holders participants votes
  obtain ⟨i', v', q, hv'k, hv's, hq, hqv, ho, hiT, _, _, _⟩ := casts v.signer hvH
  obtain ⟨ev, hev, het⟩ := cast_event r hv hq hqv
  have hv' := emittedAt_iff.mpr ⟨q, hq, hqv, (Family.evtTime_of hev).trans het ▸ ho⟩
  exact Or.inr ⟨x, hx, hax, v', i', hv', hiT, (honestEmitsOnce_iff.mp (honestEmitsOnce_of_run hv)
    v v' i i' hEm hv' hv'k.symm (hvs.trans hv's.symm)) ▸ hxv⟩

open Goldilocks.AC (ETime) in
open Classical in
/-- After restoration, actual holder casts give a regular result above the
protected node, unless the reader's finalized tip already covers it. -/
theorem restored_gate_cover_or_result_of_holder_casts {avail : PayloadId → Time → Prop}
    (hv : (epbsSystem ep V).Valid r) (clean : ¬ (epbsSystem ep V).Excuse r)
    (adm : Admissible ep r avail) {b₁ : Time} (post : PostStopService r b₁)
    {y : V} {j s : Nat} {a : Node} {H O : Finset (Fin (Fintype.card V))}
    {use : LogEntry (Family.params (Reads.atCut r y j))}
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y j)))}
    (he : r.2.events[j]? = some (.tick y (4 * r.1.ΔAC * s + 6 * r.1.ΔAC)))
    (haw : r.2.point.AwakeOnClosed y (4 * r.1.ΔAC * s) (4 * r.1.ΔAC * s + 6 * r.1.ΔAC))
    (hrestore : b₁ ≤ 4 * r.1.ΔAC * s + r.1.ΔAC)
    (huse : (eventLog r y j)[0]? = some use) (hcut : use.cut = .ac ℓ)
    (hy : HonestCut r y j) (honest : r.2.point.HonestAt y (evtTime r j))
    (compare : CompatibleNodes r a ⟨(Reads.atCut r y j).node.fg.F.root, .pending⟩)
    (hcount : O.card < H.card)
    (holders : ∀ k ∈ H, r.2.point.HonestAt (r.2.key k) (r.2.cutTime j))
    (participants : ((eraseState use.acPre).headView (eraseFrame ℓ.frame) s ⊤).participants ⊆ H ∪ O)
    (headCall : ∀ v : HeadVote (Fintype.card V), v.slot = s → Consumes use (evtTime r j) (.head v))
    (consume : ∀ B ∈ ℓ.frame.tree, ∀ P : Envelope (Fintype.card V), P.Binds B id →
      Consumes use (evtTime r j) (.envelope P))
    (casts : ∀ k ∈ H, ∃ (i : Nat) (v : HeadVote (Fintype.card V)) (q : Tally (Fintype.card V)),
      v.signer = k ∧ v.slot = s ∧ q ∈ Reads.talliesAt r (r.2.key v.signer) i ∧
      q.emittedHead = some v ∧ r.2.point.HonestAt (r.2.key v.signer) (evtTime r i) ∧
      RunExtends r a v.target ∧
      (∃ B ∈ (Reads.atCut r (r.2.key v.signer) (i + 1)).node.fg.tree,
        B.root = v.target.root ∧ B.slot ≤ v.slot) ∧
      (∀ B ∈ (Reads.atCut r (r.2.key v.signer) (i + 1)).node.fg.tree,
        B.root = v.target.root → B.slot = v.slot → v.target.status = .pending)) :
    let c := 4 * r.1.ΔAC * s + 2 * r.1.ΔAC
    RunExtends r a ⟨(Reads.atCut r y j).node.fg.F.root, .pending⟩ ∨
      ∃ x, Confirmation.getConfirmation (eraseFrame ℓ.frame) s
        { (eraseState use.acPre).headView (eraseFrame ℓ.frame) s ⊤ with
          support := ((eraseState use.acPre).headView (eraseFrame ℓ.frame) s (ETime.of c)).support }
          = some x ∧ Extends (eraseFrame ℓ.frame) a x := by
  rcases compare with hf | hFa
  · exact Or.inl hf
  rcases finalized_cover_or_target_ancestor hv clean hy (Or.inr hFa) with hf | htargets
  · exact Or.inl hf
  let t : Time := 4 * r.1.ΔAC * s + 6 * r.1.ΔAC
  let c : Time := 4 * r.1.ΔAC * s + 2 * r.1.ΔAC
  have hΔ := r.1.ΔAC_pos
  have ts₀ : 0 ≤ (4 * r.1.ΔAC * s : Time) := by positivity
  have hct : c ≤ t := by dsimp [c, t]; linarith
  have hc : 0 < c := by dsimp [c]; linarith
  have haw' := haw t (by dsimp [t]; linarith) le_rfl
  have htime := Family.evtTime_of he
  have hd {sent : Time} (ht : sent ≤ 4 * r.1.ΔAC * s + r.1.ΔAC) :=
    restored_regular_deadline hv he haw hrestore ht
  have hFrame : ℓ.frame = Goldilocks.Node.frame (Reads.atCut r y j).node := by
    have hsel : r.2.ownKey y ∈ r.2.sel .localDuty := by
      rw [show r.2.sel .localDuty = Finset.univ from hv.selValid .localDuty]
      exact Finset.mem_univ _
    have hlog := eventLog_tick_first r y j t he haw' hsel
    rw [List.head?_eq_getElem?, huse] at hlog
    rw [Option.some.inj hlog] at hcut
    cases hcut
    rfl
  have hreach := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y j)).1
  have hTree : (eraseFrame ℓ.frame).tree.Finite := hFrame ▸ AC.erase_finite hreach
  have hRoot : Set.InjOn (fun B => B.root) (eraseFrame ℓ.frame).tree :=
    hFrame ▸ AC.erase_injOn hreach
  suffices resolved : ∀ k ∈ H, ∃ v, v.signer = k ∧
      v ∈ ((eraseState use.acPre).headView (eraseFrame ℓ.frame) s (ETime.of c)).support ∧
      Extends (eraseFrame ℓ.frame) a v.target ∧ ∃ B ∈ ℓ.frame.tree, B.root = v.target.root ∧
        B.slot ≤ s ∧ (B.slot = s → v.target.status = .pending) by
    have hne : H.Nonempty := Finset.card_pos.mp (Nat.zero_le O.card |>.trans_lt hcount)
    obtain ⟨k, hk⟩ := hne
    obtain ⟨v, _, _, hav, B, hB, hBr, hBs, hpend⟩ := resolved k hk
    obtain ⟨C, hC, hCr⟩ := root_of_extends_left (Φ := eraseFrame ℓ.frame)
      ⟨eraseBlock B, ⟨B, hB, rfl⟩, hBr⟩ hav
    obtain ⟨D, hD, rfl⟩ := hC
    have slotBound {z : Node} (path : Extends (eraseFrame ℓ.frame) a z)
        {Y : Beacon (Fintype.card V)} (hY : Y ∈ (eraseFrame ℓ.frame).tree) (hYr : Y.root = z.root)
        (hYs : Y.slot ≤ s) (hYp : Y.slot = s → z.status = .pending) :
        a.status = .pending ∨ D.slot < s := by
      induction path generalizing Y with
      | refl =>
        have hDe : eraseBlock D ∈ (eraseFrame ℓ.frame).tree := ⟨D, hD, rfl⟩
        have hDY := hRoot hDe hY (hCr.trans hYr.symm)
        subst Y
        rcases lt_or_eq_of_le hYs with hlt | heq
        · exact Or.inr hlt
        · exact Or.inl (hYp heq)
      | tail _ edge ih =>
        obtain ⟨P, hP, hPr, split | ⟨_, X, hX, hXr, bind⟩⟩ := edge
        · obtain rfl := hRoot hY hP (hYr.trans split.2.1)
          exact ih hP hPr hYs (fun _ => split.1)
        · obtain rfl := hRoot hY hX (hYr.trans hXr.symm)
          have hlt := bind.2.1.trans_le hYs
          exact ih hP hPr hlt.le (fun eq => (hlt.ne eq).elim)
    have hDslot := slotBound hav (Y := eraseBlock B) ⟨B, hB, rfl⟩ hBr hBs hpend
    rw [hFrame] at hD
    have candidate : Confirmation.Candidate (eraseFrame ℓ.frame) s a := by
      rw [hFrame]
      exact ⟨eraseBlock D, ⟨D, hD, rfl⟩,
        anc_erase (Goldilocks.Anc.restrict .refl hD.2), hCr, hDslot⟩
    obtain ⟨x, hx, hax, _⟩ := regular_gate_result_of_resolved_holders hv he haw' huse hTree hRoot
      candidate hcount holders participants fun k hk => by
        obtain ⟨v, hv, hs, ha, _⟩ := resolved k hk
        exact ⟨v, hv, hs, ha⟩
    exact Or.inr ⟨x, hx, hax⟩
  intro k hk
  obtain ⟨i, v, q, hvk, hvs, hq, hvq, hx, hav, hslot, hpend⟩ := casts k hk
  obtain ⟨hsend, _, _, hi⟩ := head_cast_sends hv hq hvq
  rw [hvs] at hi
  obtain ⟨B, hBheld, hB, _, hBr, hsrc⟩ := head_tally_target_source hv hq hvq hx
  obtain ⟨D, hD, hDr, hDs⟩ := hslot
  have htree := Goldilocks.Store.accepted_tree _ _ _ _
    ((AC.nodeChain_iff.mp (Family.nodeChain_atCut r (r.2.key v.signer) (i + 1))).1)
  have hBD : B = D := htree.2.1.1 hBheld hD (hBr.trans hDr.symm)
  have hsrc' : (B ∈ (Reads.atCut r (r.2.key v.signer) 0).node.fg.tree ∧ 0 < c) ∨
      ∃ z m, r.2.point.HonestAt z (evtTime r m) ∧ AcceptAt r z m B ∧
        deadline r y j (max (evtTime r m) b₁) r.1.ΔAC ≤ c := by
    rcases hsrc with hg | ⟨m, _, hm, hA, _, hmi⟩
    · exact Or.inl ⟨hg, hc⟩
    · exact Or.inr ⟨_, m, hm, hA, hd (hmi.trans hi)⟩
  have hfull (hf : v.target.status = .full) : ∃ z m P, P.Binds B id ∧
      r.2.point.HonestAt z (evtTime r m) ∧ SendOrAdmitAt r z m (.envelope P) ∧
      deadline r y j (max (evtTime r m) b₁) r.1.ΔAC ≤ c := by
    have ht : v.target = ⟨B.root, .full⟩ := by rw [hBr, ← hf]
    obtain ⟨ev, hev, _⟩ := cast_event r hv hq hvq
    have hih : evtTime r i ≤ r.2.horizon :=
      (Family.evtTime_of hev).trans_le (hv.in_horizon _ (List.mem_of_getElem? hev)).2
    obtain ⟨P, m, hp, _, hm, hP, _, hmi⟩ :=
      full_source_of_head_tally hv clean adm hq hvq hx le_rfl hih hB (ht ▸ .refl)
    exact ⟨_, m, P, hp, hm, hP, hd (hmi.trans hi)⟩
  have ha := htargets B v.target.status hB (by rw [hBr]; exact hav)
  have hBs : B.slot ≤ s := hvs ▸ hBD.symm ▸ hDs
  have hBp (h : B.slot = s) : v.target.status = .pending :=
    hpend B hBheld hBr (h.trans hvs.symm)
  obtain ⟨hheld, hframe, hsup⟩ := head_in_early_view_of_post_stop_service hv clean post he haw'
    huse hcut honest (hct.trans htime.symm.le) hx hsend (hd hi) hsrc' ha hvs hBr hBs hBp
    (hvk.symm ▸ holders k hk) (headCall v hvs) (fun P h => consume B h P) hfull
  exact ⟨v, hvk, hsup, run_extends_in_tick_frame hv clean he haw' huse hcut hy htargets hav
    ⟨B, hheld, hBr⟩, B, hframe, hBr, hBs, hBp⟩

/-- Apply prefix safety to the logged emission of the same tally used to source
the FULL binding. The read can be a strict ancestor of its prefix origin. -/
theorem full_source_of_prefix_head {avail : PayloadId → Time → Prop} {b T : Time}
    (clean : CleanRun r) (adm : Admissible ep r avail) (kernel : PrefixKernel r b)
    {s : Nat} {a : Node} (origin : OriginBy r b s a) {x : V} {i : Nat}
    {C : Beacon (Fintype.card V)} {v : HeadVote (Fintype.card V)}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r x i)
    (hvq : q.emittedHead = some v) (hx : r.2.point.HonestAt x (evtTime r i))
    (hib : evtTime r i ≤ b) (hiT : evtTime r i ≤ T) (hT : T ≤ r.2.horizon) (hslot : s < v.slot)
    (hC : C ∈ HonestBlocks r) (ha : RunExtends r ⟨C.root, .full⟩ a) :
    ∃ P j, P.Binds C id ∧ avail (payloadId C) T ∧
      r.2.point.HonestAt x (evtTime r j) ∧ SendOrAdmitAt r x j (.envelope P) ∧
      0 ≤ evtTime r j ∧ evtTime r j ≤ T := by
  obtain ⟨⟨e, he, ℓ, hc, hm⟩, _, _⟩ := Family.mem_talliesAt clean.1 hq hvq
  obtain ⟨p, hp⟩ := List.mem_iff_getElem?.mp he
  obtain ⟨_, hev, _⟩ := cast_event r clean.1 hq hvq
  have hh := honestHeadAt_iff.mpr ⟨(List.getElem?_eq_some_iff.mp hev).1, hx, e, hp, ℓ, hc, hm⟩
  exact full_source_of_head_tally_run clean.1 clean.2 adm hq hvq hx hiT hT hC
    (ha.trans (kernel.voteLine s a origin x i p v hh hib hslot))

private theorem tryHead_readPoint_payload {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} {self : Fin sp.n} {em : AC.Em sp}
    (he : em ∈ (AC.tryHead sp A Φ t self).2) :
    em.readPoint.envelopes = A.envelopes ∧ em.readPoint.observations = A.observations := by
  classical
  unfold AC.tryHead at he
  dsimp only at he
  split at he
  · cases he
  split at he
  · cases he
  split at he
  · cases he
  obtain rfl := List.mem_singleton.mp he
  exact ⟨rfl, rfl⟩

/-- Source an ancestor from a logged HEAD, not just from a tally with an equal
message. Frame and payload retention are relative to the same event. -/
theorem full_source_of_logged_head {avail : PayloadId → Time → Prop}
    (hv : (epbsSystem ep V).Valid r) (clean : ¬ (epbsSystem ep V).Excuse r)
    (adm : Admissible ep r avail) {x : V} {i : Nat} {T : Time}
    {C : Beacon (Fintype.card V)} {v : HeadVote (Fintype.card V)}
    {use : LogEntry (Family.params (Reads.atCut r x i))}
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r x i)))}
    {em : AC.Em (Family.params (Reads.atCut r x i))}
    (huse : use ∈ eventLog r x i) (hcut : use.cut = .ac ℓ)
    (hem : em ∈ ℓ.emits) (hvote : em.msg = .head v)
    (hi : i < r.2.events.length) (hx : r.2.point.HonestAt x (evtTime r i))
    (hiT : evtTime r i ≤ T) (hT : T ≤ r.2.horizon) (hC : C ∈ HonestBlocks r)
    (hpath : Extends (eraseFrame ℓ.frame) ⟨C.root, .full⟩ v.target)
    (stored : (eraseFrame ℓ.frame).tree ⊆ eraseBlock '' (Reads.atCut r x (i + 1)).node.fg.tree)
    (henv : em.readPoint.envelopes ⊆ (Reads.atCut r x (i + 1)).node.ac.envelopes)
    (hobs : em.readPoint.observations ⊆ (Reads.atCut r x (i + 1)).node.ac.observations) :
    ∃ P j, P.Binds C id ∧ avail (payloadId C) T ∧
      r.2.point.HonestAt x (evtTime r j) ∧ SendOrAdmitAt r x j (.envelope P) ∧
      0 ≤ evtTime r j ∧ evtTime r j ≤ T := by
  obtain ⟨self, A, _, htry, _, _, _, _, _, _⟩ := eventLog_head_tally hv huse hcut hem hvote
  obtain ⟨he, ho⟩ := tryHead_readPoint_payload htry
  exact full_source_of_supporting_head hv clean adm hi hx hiT hT hC
    ⟨A, eraseFrame ℓ.frame, self, em, htry, hvote, stored, hpath, he ▸ henv, ho ▸ hobs⟩

/-- A FULL child already stored strictly before a timeout tick supplies its
parent's exact binding envelope and a sample strictly before that timeout. -/
theorem full_parent_ready_pre_tick (hv : (epbsSystem ep V).Valid r)
    {y : V} {j k : Nat} {t : Time} {use : LogEntry (Family.params (Reads.atCut r y j))}
    (he : r.2.events[j]? = some (.tick y t)) (haw : r.1.awake y t)
    (huse : (eventLog r y j)[0]? = some use)
    (hk : k ≤ j) (hkt : r.2.cutTime k < evtTime r j)
    {D C : Beacon (Fintype.card V)} {ρ : Nat}
    (hD : D ∈ (Reads.atCut r y k).node.fg.tree) (hp : D.parent = some ρ)
    (hC : (Reads.atCut r y k).node.fg.blocks ρ = some C)
    (hf : D.acPayload.parentPayload = some C.acPayload.bid.digest) :
    ReadyPayload C use.acPre.holds (fun p => ∃ u < evtTime r j,
      (⟨p.slot, p.root, p.payload⟩, u) ∈ use.acPre.observations) id := by
  have hj := (List.getElem?_eq_some_iff.mp he).1.le
  obtain ⟨P, ⟨e, hP⟩, hb, ⟨u, hu⟩⟩ := full_parent_ready hv (hk.trans hj) hD hp hC hf
  refine ⟨P, ⟨e, ?_⟩, hb, u, (sample_time_le_cut r.2 hv y (hk.trans hj) hu).trans_lt hkt,
    sample_pre_tick hv he haw huse (hk.trans hj) hkt hu⟩
  rw [(tick_first_payload_state hv he haw huse).1]
  exact envelope_mono r.2 hv y hk hj hP

/-- Relaying an old FULL child before the first timeout call is enough to
populate the parent's strict sample gate; no separate envelope service is needed. -/
theorem full_parent_ready_pre_tick_of_relay (hv : (epbsSystem ep V).Valid r)
    {x y : V} {i j : Nat} {b₀ T w t : Time} {D C : Beacon (Fintype.card V)} {ρ : Nat}
    {use : LogEntry (Family.params (Reads.atCut r y j))} (pre : ACServiceBefore r b₀)
    (source : r.2.point.HonestAt x (evtTime r i) ∧ AcceptAt r x i D ∧
      0 ≤ evtTime r i ∧ evtTime r i ≤ T)
    (he : r.2.events[j]? = some (.tick y t)) (haw : r.1.awake y t)
    (huse : (eventLog r y j)[0]? = some use) (honest : r.2.point.HonestAt y (evtTime r j))
    (restart : ∀ u, lastRestart r y j = some u → u ≤ w)
    (stop : max T w + r.1.ΔAC ≤ b₀) (call : max T w + r.1.ΔAC ≤ evtTime r j)
    (ha : Goldilocks.Anc (HonestBlocks r) (Reads.atCut r y j).node.fg.F D)
    (hp : D.parent = some ρ) (hC : (Reads.atCut r y j).node.fg.blocks ρ = some C)
    (hf : D.acPayload.parentPayload = some C.acPayload.bid.digest) :
    ReadyPayload C use.acPre.holds (fun p => ∃ u < evtTime r j,
      (⟨p.slot, p.root, p.payload⟩, u) ∈ use.acPre.observations) id := by
  obtain ⟨k, hkj, hA, ht, _⟩ :=
    oldBlock_accepted_before_first_call hv pre source huse honest restart stop call ha
  have hD := Family.accept_tree hv hA
  rcases Family.tree_first y hD with h0 | ⟨a, hak, hnot, hnew⟩
  · rw [Family.tree_zero_parent h0] at hp
    cases hp
  obtain ⟨_, ρ', C', hp', hC', _⟩ := Family.new_block hv y hnot hnew
  obtain rfl : ρ' = ρ := Option.some.inj (hp'.symm.trans hp)
  have hm := Nat.succ_le_of_lt hkj
  have hCk := Family.fg_blocks_mono hv y (Nat.succ_le_of_lt hak) hC'
  have hCj := Family.fg_blocks_mono hv y hm hCk
  rw [hC] at hCj
  obtain rfl : C' = C := Option.some.inj hCj.symm
  exact full_parent_ready_pre_tick hv he haw huse hm (ht.trans_le call) hD hp hCk hf

private theorem tryHead_grows_tallies {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} {k : Fin sp.n} {e : AC.Em sp}
    (he : e ∈ (AC.tryHead sp A Φ t k).2) :
    A.tallies.length < (AC.tryHead sp A Φ t k).1.tallies.length := by
  classical
  have hopt (R : State sp.n) : R.tallies.length ≤ (AC.optimistic sp R Φ t).tallies.length := by
    have hrec (U : State sp.n) (x : Node) : (AC.record sp U Φ x).tallies = U.tallies := by
      unfold AC.record
      split <;> rfl
    unfold AC.optimistic
    dsimp only
    split <;> split <;> (try simp only [hrec, List.length_cons]) <;> omega
  have hwalk : (AC.walk sp A Φ t false).1.tallies.length = A.tallies.length + 1 := rfl
  unfold AC.tryHead at he ⊢
  dsimp only at he ⊢
  split_ifs at he ⊢ <;> try exact False.elim (List.not_mem_nil he)
  all_goals
    apply lt_of_lt_of_le _ (hopt _)
    simp only [AC.receive, List.length_modifyHead, hwalk, Nat.lt_succ_self]

open Classical in
/-- Resolve a HEAD from the first logged timeout tick to the `tryHead` call
on that same pre-state and erased frame. Its new voter tally makes the call
consume every binding envelope for a block in that frame. -/
theorem timeout_tick_head_input (hv : (epbsSystem ep V).Valid r)
    {y : V} {j : Nat} {t : Time} {use : LogEntry (Family.params (Reads.atCut r y j))}
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y j)))}
    {e : AC.Em (Family.params (Reads.atCut r y j))}
    (he : r.2.events[j]? = some (.tick y t)) (haw : r.1.awake y t)
    (huse : (eventLog r y j)[0]? = some use) (hcut : use.cut = .ac ℓ)
    (hmem : e ∈ ℓ.emits)
    (ht : let sp := Family.params (Reads.atCut r y j)
      t = sp.ts (sp.slot t) + sp.Δ) :
    (let sp := Family.params (Reads.atCut r y j)
     e ∈ (AC.tryHead sp (eraseState use.acPre) (eraseFrame ℓ.frame) (evtTime r j)
       (r.2.ownKey y)).2) ∧
    ∀ B ∈ ℓ.frame.tree, ∀ P : Envelope (Fintype.card V), P.Binds B id →
      Consumes use (evtTime r j) (.envelope P) := by
  have hsel : r.2.ownKey y ∈ r.2.sel .localDuty := by
    rw [show r.2.sel .localDuty = Finset.univ from hv.selValid .localDuty]
    exact Finset.mem_univ _
  have hlog := eventLog_tick_first r y j t he haw hsel
  rw [List.head?_eq_getElem?, huse] at hlog
  dsimp only at hlog
  let L := (Model.protoOf (epbsFamily ep) r.1).clock (r.2.stateBefore j y).st t
    (Model.mempool r.2.inbox y t)
  let sp := Family.params L
  let f := Goldilocks.Node.frame L.node
  let z := (epbsAC sp).onTick L.key L.node.ac f t
  have hu : use = ⟨.duty (.tick t), .ac ⟨.tick, f, z.2⟩, L.node.ac, z.1⟩ :=
    Option.some.inj hlog
  rw [hu] at hcut ⊢
  have hℓ : ℓ = ⟨.tick, f, z.2⟩ := (Goldilocks.Cut.ac.inj hcut).symm
  rw [hℓ] at hmem ⊢
  let A := eraseState L.node.ac
  let Φ := eraseFrame f
  let U := AC.tryHead sp A Φ t L.key
  have htick : z = if ¬AC.joined sp A t then (A, []) else U := by
    change AC.tick sp A Φ t L.key = _
    simp only [U, AC.tick, ite_eq_left (show t = sp.ts (sp.slot t) + sp.Δ from ht)]
  change e ∈ z.2 at hmem
  rw [htick] at hmem
  by_cases hj : AC.joined sp A t
  swap
  · rw [ite_eq_left hj] at hmem
    cases hmem
  rw [ite_eq_right (not_not_intro hj)] at hmem
  rw [Family.evtTime_of he]
  constructor
  · have hkey : L.key = r.2.ownKey y := FGProjection.RunCuts.key_stateBefore r.2
      (Fintype.card_pos_iff.mpr ⟨y⟩) j y
    dsimp only [U] at hmem
    rwa [hkey] at hmem
  · intro B hB P hP
    refine ⟨_, rfl, hj, Or.inl ?_, B, hB, hP⟩
    change (z.1.tallies.take (z.1.tallies.length - A.tallies.length)) ≠ []
    rw [htick, ite_eq_right (not_not_intro hj)]
    change U.1.tallies.take (U.1.tallies.length - A.tallies.length) ≠ []
    have hlen : A.tallies.length < U.1.tallies.length := tryHead_grows_tallies hmem
    intro hempty
    have h := congrArg List.length hempty
    simp only [List.length_take, List.length_nil] at h
    omega

/-- A FULL vote at an old timeout provides an honest relay source for its
target's envelope. Its sample is already present before that event. -/
theorem full_source_of_timeout_head {avail : PayloadId → Time → Prop}
    (hv : (epbsSystem ep V).Valid r) (adm : Admissible ep r avail) {x : V} {i : Nat} {t T : Time}
    {use : LogEntry (Family.params (Reads.atCut r x i))}
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r x i)))}
    {e : AC.Em (Family.params (Reads.atCut r x i))} {v : HeadVote (Fintype.card V)}
    {C : Beacon (Fintype.card V)} (he : r.2.events[i]? = some (.tick x t)) (haw : r.1.awake x t)
    (huse : (eventLog r x i)[0]? = some use) (hcut : use.cut = .ac ℓ) (hmem : e ∈ ℓ.emits)
    (ht : let sp := Family.params (Reads.atCut r x i); t = sp.ts (sp.slot t) + sp.Δ)
    (hvote : e.msg = .head v) (hC : C ∈ ℓ.frame.tree) (hfull : v.target = ⟨C.root, .full⟩)
    (hx : r.2.point.HonestAt x (evtTime r i)) (hiT : evtTime r i ≤ T) (hT : T ≤ r.2.horizon) :
    ∃ P j, P.Binds C id ∧ avail (payloadId C) T ∧
      r.2.point.HonestAt x (evtTime r j) ∧ SendOrAdmitAt r x j (.envelope P) ∧
      0 ≤ evtTime r j ∧ evtTime r j ≤ T := by
  have htry := (timeout_tick_head_input hv he haw huse hcut hmem ht).1
  have hstate := tick_first_payload_state hv he haw huse
  have hi := (List.getElem?_eq_some_iff.mp he).1
  refine full_source_of_terminal_head hv adm hi hx hiT hT hfull
    ⟨eraseState use.acPre, eraseFrame ℓ.frame, _, e, htry, hvote, ⟨C, hC, rfl⟩, ?_, ?_⟩
  · intro p hp
    change p ∈ use.acPre.envelopes at hp
    rw [hstate.1] at hp
    exact envelope_mono r.2 hv x (Nat.le_succ i) (Nat.succ_le_of_lt hi) hp
  · intro p hp
    change p ∈ use.acPre.observations at hp
    rw [hstate.2.1] at hp
    exact samples_mono r.2 x (Nat.le_succ i) hp

/-- An actual timeout HEAD preserves the protected walk prefix if each FULL
ancestor has either a previously stored FULL child or a binding pre-stop source. -/
theorem timeout_tick_head_extends_of_outage_service {avail : PayloadId → Time → Prop}
    (hv : (epbsSystem ep V).Valid r) (adm : Admissible ep r avail) {b₀ T w : Time}
    (pre : ACServiceBefore r b₀) {y : V} {j : Nat} {t : Time}
    {use : LogEntry (Family.params (Reads.atCut r y j))} {a : Node}
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y j)))}
    {e : AC.Em (Family.params (Reads.atCut r y j))} {v : HeadVote (Fintype.card V)}
    (he : r.2.events[j]? = some (.tick y t)) (haw : r.1.awake y t)
    (huse : (eventLog r y j)[0]? = some use) (hcut : use.cut = .ac ℓ)
    (hmem : e ∈ ℓ.emits) (hvote : e.msg = .head v)
    (hh : r.2.point.HonestAt y (evtTime r j)) (hw : 0 ≤ w)
    (restart : ∀ u, lastRestart r y j = some u → u ≤ w)
    (stop : max T w + r.1.ΔAC ≤ b₀) (call : max T w + r.1.ΔAC ≤ evtTime r j)
    (awake : r.2.point.AwakeOnClosed y w (evtTime r j)) :
    let sp := Family.params (Reads.atCut r y j)
    let Φ := eraseFrame ℓ.frame
    Φ.tree.Finite → Set.InjOn (fun B => B.root) Φ.tree →
    Φ.F ∈ Φ.tree → Extends Φ ⟨Φ.F.root, .pending⟩ a →
    (∀ C ∈ ℓ.frame.tree, Extends Φ ⟨C.root, .full⟩ a →
      (∃ k ≤ j, r.2.cutTime k < evtTime r j ∧ ∃ D ρ,
        D ∈ (Reads.atCut r y k).node.fg.tree ∧ D.parent = some ρ ∧
        (Reads.atCut r y k).node.fg.blocks ρ = some C ∧
        D.acPayload.parentPayload = some C.acPayload.bid.digest) ∨
      ∃ x i P, P.Binds C id ∧ avail (payloadId C) T ∧
        r.2.point.HonestAt x (evtTime r i) ∧ SendOrAdmitAt r x i (.envelope P) ∧
        0 ≤ evtTime r i ∧ evtTime r i ≤ T) →
    t = sp.ts (sp.slot t) + sp.Δ →
    Extends Φ a (AC.walk sp (eraseState use.acPre) Φ (evtTime r j) false).2.1 →
    Extends Φ a v.target := by
  intro sp Φ hTree hRoot hF hFa hPrefix ht hwalk
  obtain ⟨htry, hconsumes⟩ := timeout_tick_head_input hv he haw huse hcut hmem ht
  have ht' : evtTime r j = sp.ts (sp.slot (evtTime r j)) + sp.Δ := by
    rw [Family.evtTime_of he]
    exact ht
  refine AC.tryHead_extends_of_full_prefix_ready hTree hRoot hF hFa hwalk (Or.inr ?_) htry hvote
  intro B hB hBa
  obtain ⟨C, hC, rfl⟩ := hB
  change Extends Φ ⟨C.root, .full⟩ a at hBa
  rw [← ht']
  change ReadyPayload C use.acPre.holds (fun p => ∃ u < evtTime r j,
    (⟨p.slot, p.root, p.payload⟩, u) ∈ use.acPre.observations) id
  rcases hPrefix C hC hBa with ⟨k, hk, hkt, D, ρ, hD, hp, hc, hf⟩ |
    ⟨x, i, P, hb, hav, hs⟩
  · exact full_parent_ready_pre_tick hv he haw huse hk hkt hD hp hc hf
  · exact full_ready_pre_tick_of_service hv adm.2.2.1 pre hb hav hs he haw huse
      (hconsumes C hC P hb) hh hw restart stop call awake

end Consensus.EpbsGoldilocks

end
