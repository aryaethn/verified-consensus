module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.CallLog
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.RegularSupport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun

/-! # Fast locks at the regular close

Regular confirmation tests a majority of held participants, while the subsequent
fast-lock threshold counts against the entire committee.
-/

public section

namespace Consensus.EpbsGoldilocks.AC

open Goldilocks.AC

open Classical in
/-- Unanimous retained honest votes install a fast lock under a strict
committee half, provided the target is a candidate comparable with the anchor. -/
theorem regular_fast_lock_of_unanimous {sp : ACParams} {A : State sp.n} {Φ : Frame sp.n}
    {t : Time} {s : Nat} {b : Node} (hTree : Φ.tree.Finite)
    (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree)
    (hb : Confirmation.Candidate Φ s b) (hgen : b.root ≠ sp.genesisRoot)
    (seats H : Finset (Fin sp.n)) (hHs : H ⊆ seats) (hseats : seats.card = sp.committeeSize)
    (hFault : 2 * (seats \ H).card < seats.card)
    (hPart : (A.headView Φ s ⊤).participants ⊆ seats)
    (hVotes : ∀ k ∈ H, ∃ a ∈ (A.headView Φ s ⊤).held, a.signer = k ∧
      a ∈ (A.headView Φ s (ETime.of (sp.ts s + 2 * sp.Δ))).support ∧ a.target = b ∧
      ∀ a' ∈ (A.headView Φ s ⊤).held, a'.signer = k → a' = a)
    (hAnchor : Extends Φ b (anchor sp A Φ t) ∨ Extends Φ (anchor sp A Φ t) b) :
    (⟨b, s, true, fastExpiry sp A Φ t s⟩ : Lock) ∈ (regular sp A Φ t s).locks := by
  classical
  let D : Declaration sp.n Node := {A.headView Φ s ⊤ with
    support := (A.headView Φ s (ETime.of (sp.ts s + 2 * sp.Δ))).support}
  have hHD : H ⊆ D.participants := by
    intro k hk
    obtain ⟨a, ha, rfl, _⟩ := hVotes k hk
    exact Finset.mem_image.mpr ⟨a, ha, rfl⟩
  have hDS : D.participants ⊆ seats := hPart
  have hheld := Finset.card_sdiff_add_card_inter D.participants H
  rw [Finset.inter_eq_right.mpr hHD] at hheld
  have hseatsSplit := Finset.card_sdiff_add_card_inter seats H
  rw [Finset.inter_eq_right.mpr hHs] at hseatsSplit
  have hle := Finset.card_le_card hDS
  have hscore := (score_bounds (Φ := Φ) (D := D) (x := b) D.participants H
    (fun _ h => h) hVotes).1 Relation.ReflTransGen.refl
  let p := fun y => Confirmation.Candidate Φ s y ∧ D.participants.card < 2 * D.score (Extends Φ y)
  have hp : p b := ⟨hb, by omega⟩
  have hroots : ∀ y, Confirmation.Candidate Φ s y → ∃ B ∈ Φ.tree, B.root = y.root := by
    rintro y ⟨B, hB, -, hr, -⟩
    exact ⟨B, hB, hr⟩
  obtain ⟨m, hm⟩ := Confirmation.deepest_exists hTree hp (fun y hy => hroots y hy.1)
  have hmp := (Confirmation.deepest_spec hm).1
  have hmb : Extends Φ m b := by
    by_contra hn
    have hbad := (score_bounds (Φ := Φ) (D := D) D.participants H (fun _ h => h) hVotes).2 hn
    have := hmp.2
    omega
  have hbm := Confirmation.extends_deepest hTree hRoot hm hp (Or.inr hmb)
  have hc : Confirmation.getConfirmation Φ s D = some b := by
    change Confirmation.deepest Φ p = _
    rw [hm, extends_antisymm hTree hRoot hmb hbm]
  have hveto : ¬ veto sp A Φ t b := fun h => hAnchor.elim h.1 h.2
  unfold regular
  dsimp only
  rw [hc]
  dsimp only
  apply List.mem_append_left
  apply List.mem_append_left
  rw [Confirmation.deepest_eq_of_top hTree hRoot
    ⟨⟨hb, fun h => hgen (congrArg Node.root h), .refl, hveto⟩, by
    rw [← hseats]; change seats.card ≤ 2 * D.score (Extends Φ b); omega⟩
    (fun y hy => hy.1.2.2.1) (fun y hy => hroots y hy.1.1)]
  exact List.mem_singleton_self _

/-- At the regular close the optional PTC emission leaves the newly written locks intact. -/
theorem tick_regular_locks {sp : ACParams} {A : State sp.n} {Φ : Frame sp.n}
    {t : Time} {s : Nat} (self : Fin sp.n) (hjoin : joined sp A t)
    (hslot : sp.slot t = s + 1) (ht : t = sp.ts (sp.slot t) + 2 * sp.Δ) :
    (tick sp A Φ t self).1.locks = (regular sp A Φ t s).locks := by
  classical
  have hhead : t ≠ sp.ts (sp.slot t) + sp.Δ := by
    intro he
    have hΔ : 0 < sp.Δ := sp.toParams.hΔ
    have he' : sp.Δ + sp.Δ = sp.Δ := by
      simpa only [two_mul] using add_left_cancel (ht.symm.trans he)
    exact (ne_of_gt (lt_add_of_pos_right _ hΔ)) he'
  unfold tick
  rw [ite_eq_right (not_not_intro hjoin), ite_eq_right hhead, ite_eq_left ht, hslot]
  simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
  split <;> rfl

end Consensus.EpbsGoldilocks.AC

namespace Consensus.EpbsGoldilocks

open Family Compat in
/-- The honest seat's actual cast is the unique held vote of that seat and is
retained as early support. Target geometry is supplied at the reader's cut. -/
theorem healthy_regular_support_of_seat {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} {g z : Time} {y : V} {i s : Nat}
    {q : Tally (Fintype.card V)} (hh : HealthyRun r g) (hnet : NetService r g z)
    (hz : z ≤ r.2.horizon) (hs : 1 ≤ s) (hg : g ≤ slotStart r (s - 1))
    (hf : slotStart r s + 3 * r.1.ΔAC ≤ z)
    (hq : q ∈ Reads.talliesAt r y i) (hk : q.kind = .regular) (hqs : q.slot = s)
    (hy : r.2.point.HonestAt y (evtTime r i)) {k : Fin (Fintype.card V)}
    (hseat : k ∈ r.2.sel (.c1 s)) (hhseat : r.2.point.HonestAt (r.2.key k) r.2.horizon)
    (htarget : ∀ a j, EmittedAt r a j → a.signer = k → a.slot = s →
      ∀ B ∈ HonestBlocks r, B.root = a.target.root →
        Goldilocks.Anc (HonestBlocks r) (Reads.atCut r y (i + 1)).node.fg.F B ∧
        B.slot ≤ a.slot ∧ (B.slot = a.slot → a.target.status = .pending)) :
    ∃ a ∈ q.heads.held, a.signer = k ∧ a ∈ q.heads.support ∧
      (∀ a' ∈ q.heads.held, a'.signer = k → a' = a) ∧ ∃ j, EmittedAt r a j ∧ a.slot = s := by
  have hv := hh.1.1
  obtain ⟨a, j, ha, hak, has⟩ := honest_seat_casts hv hz hh.2.2.2.1.2 s hs hg hf k hseat hhseat
  obtain ⟨q₁, hq₁, hqa, hqh⟩ := emittedAt_iff.mp ha
  obtain ⟨hi, -, -, -, A, hR, -, hAU, -, -⟩ := regular_event hv y hq hk
  have hiH : evtTime r i ≤ r.2.horizon := by
    rw [evtTime_of (List.getElem?_eq_getElem hi)]
    exact (hv.in_horizon _ (List.getElem_mem hi)).2
  have uniq : ∀ b ∈ q.heads.held, b.signer = k → b = a := by
    intro b hb hbk
    obtain ⟨w, hw, hbs⟩ := (AC.regTally_iff.mp hR).2.2.2.2.1 b hb
    obtain ⟨j', -, he⟩ := pool_ballot_emitted hv (i := i + 1) hi (hAU _ hw) (by
      rw [hbk]; exact fun hf' => hhseat (r.2.point.faultyAt_mono hiH hf'))
    exact honestEmitsOnce_iff.mp (honestEmitsOnce_of_run hv) b a j' j he ha
      (hbk.trans hak.symm) (hbs.trans (hqs.trans has.symm))
  have hgs : g ≤ slotStart r s := hg.trans
    (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (Nat.sub_le s 1))
      (Int.mul_nonneg (by decide) r.1.ΔAC_pos.le))
  rcases regular_read_supports_honest_cast hv hh.1.2 hnet hq₁ hqa hqh has hgs hq hk hqs hy hf
      (fun B hB hr => (htarget a j ha hak has B hB hr).1)
      (fun B hB hr => (htarget a j ha hak has B hB hr).2) with
      ⟨hhld, hsup⟩ | ⟨b, hb, c, hc, hne, -, -, hbk, hck, -, -⟩
  · exact ⟨a, hhld, hak, hsup, uniq, j, ha, has⟩
  · exact (hne ((uniq b hb (hbk.trans hak)).trans (uniq c hc (hck.trans hak)).symm)).elim

end Consensus.EpbsGoldilocks

namespace Consensus.EpbsGoldilocks.CallLog

open Family

/-- The tick duty logs a single AC call. Its post-state locks are the native
regular update's locks in the tick's own FG frame. -/
theorem actLog_tick_regular_locks {ep : EpbsParams} {p : Model.Public}
    (L : Local ep p) {t : Time} {s : Nat}
    (hjoin : AC.joined (params L) (eraseState L.node.ac) t)
    (hslot : (params L).slot t = s + 1)
    (ht : t = (params L).ts ((params L).slot t) + 2 * (params L).Δ) :
    ∃ e, (actLog L (.tick t)).2 = [e] ∧ e.origin = .duty (.tick t) ∧
      e.acPre = L.node.ac ∧
      e.acPost.locks = (AC.regular (params L) (eraseState L.node.ac)
        (eraseFrame L.node.fg.toFrame) t s).locks := by
  refine ⟨_, rfl, rfl, rfl, ?_⟩
  change (AC.tick (params L) (eraseState L.node.ac)
    (eraseFrame L.node.fg.toFrame) t L.key).1.locks = _
  exact AC.tick_regular_locks (sp := params L) (A := eraseState L.node.ac)
    (Φ := eraseFrame L.node.fg.toFrame) (t := t) (s := s) L.key hjoin hslot ht

end Consensus.EpbsGoldilocks.CallLog
