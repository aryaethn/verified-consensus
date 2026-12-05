module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Service
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Reductions.FinalHeight
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Common.Tree
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.Store.Handlers
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.Agree
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockChain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AvailablePrefix
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextComparable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Walk
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.StoreFacts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.Ancestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Viability
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Tree
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Order
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.CutStore
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.SeedCandidacy
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.StoreCache

/-! # FG viability of a healed line

A held descendant above the reset snapshot supplies viability to the line below
it. The crossed-entry and low-finality bounds belong to the same pre-call store
as the held witness. No increase of the justified height is needed. -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks (Store)

section Seed

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
  (r : (epbsSystem ep V).Run)

/-- Every actual honest HEAD emission of the opening slot, through `z`, names the
opening proposal's PENDING node. This does not assert agreement on FULL or EMPTY. -/
def OpeningHeadUnanimous (Q : Beacon (Fintype.card V)) (z : Time) : Prop :=
  ∀ x k e ℓ em v, r.2.point.HonestAt x (evtTime r k) →
    e ∈ eventLog r x k → e.cut = .ac ℓ → em ∈ ℓ.emits → em.msg = .head v →
    v.slot = Q.slot → evtTime r k ≤ z → v.target = ⟨Q.root, .pending⟩

theorem openingHeadUnanimous_iff (Q : Beacon (Fintype.card V)) (z : Time) :
    OpeningHeadUnanimous r Q z ↔
      ∀ x k e ℓ em v, r.2.point.HonestAt x (evtTime r k) →
        e ∈ eventLog r x k → e.cut = .ac ℓ → em ∈ ℓ.emits → em.msg = .head v →
        v.slot = Q.slot → evtTime r k ≤ z → v.target = ⟨Q.root, .pending⟩ := Iff.rfl

/-- The post-drain operational proposal determines the HEAD target of its slot. -/
def OperationalUnanimousAt (g a z : Time) : Prop :=
  ∀ i Q, HealthyRun r g → DrainedAt ep r g a Q.slot z → HonestProposal r i Q →
    max g 0 + 4 * r.1.ΔAC ≤ slotStart r Q.slot → slotStart r Q.slot ≤ z →
    OpeningHeadUnanimous r Q z

theorem operationalUnanimousAt_iff (g a z : Time) : OperationalUnanimousAt r g a z ↔
    ∀ i Q, HealthyRun r g → DrainedAt ep r g a Q.slot z → HonestProposal r i Q →
      max g 0 + 4 * r.1.ΔAC ≤ slotStart r Q.slot → slotStart r Q.slot ≤ z →
      OpeningHeadUnanimous r Q z := Iff.rfl

/-- The old reset origin is the actual entry at height `resetHeight + 1` named by the
first reset signature. It precedes the opening, lies on the unanimous opening's line,
and supplies the height bound in each honest store holding that opening. -/
def OldOriginBelowUnanimousAt (g a z : Time) : Prop :=
  ∀ i Q, HealthyRun r g → DrainedAt ep r g a Q.slot z → HonestProposal r i Q →
    Q ∈ HonestBlocks r → OpeningHeadUnanimous r Q z →
    max g 0 + 4 * r.1.ΔAC ≤ slotStart r Q.slot → slotStart r Q.slot + r.1.ΔAC ≤ z →
    ∀ x k att O, r.2.point.HonestAt x (max (resetCut r g) (evtTime r k)) →
      SignAt r x k att → evtTime r k = a → evtTime r k < slotStart r Q.slot →
      O ∈ (Reads.atCut r x (k + 1)).node.fg.tree → O.root = att.T →
      ((Reads.atCut r x (k + 1)).node.fg.σ O.root).h = resetHeight r g + 1 →
      Goldilocks.Anc (HonestBlocks r) O Q ∧
      ∀ y j, HonestCut r y j → r.2.cutTime j ≤ z → Q ∈ (Reads.atCut r y j).node.fg.tree →
        resetHeight r g + 1 ≤ ((Reads.atCut r y j).node.fg.σ Q.root).h

theorem oldOriginBelowUnanimousAt_iff (g a z : Time) : OldOriginBelowUnanimousAt r g a z ↔
    ∀ i Q, HealthyRun r g → DrainedAt ep r g a Q.slot z → HonestProposal r i Q →
      Q ∈ HonestBlocks r → OpeningHeadUnanimous r Q z →
      max g 0 + 4 * r.1.ΔAC ≤ slotStart r Q.slot → slotStart r Q.slot + r.1.ΔAC ≤ z →
      ∀ x k att O, r.2.point.HonestAt x (max (resetCut r g) (evtTime r k)) →
        SignAt r x k att → evtTime r k = a → evtTime r k < slotStart r Q.slot →
        O ∈ (Reads.atCut r x (k + 1)).node.fg.tree → O.root = att.T →
        ((Reads.atCut r x (k + 1)).node.fg.σ O.root).h = resetHeight r g + 1 →
        Goldilocks.Anc (HonestBlocks r) O Q ∧
        ∀ y j, HonestCut r y j → r.2.cutTime j ≤ z → Q ∈ (Reads.atCut r y j).node.fg.tree →
          resetHeight r g + 1 ≤ ((Reads.atCut r y j).node.fg.σ Q.root).h := Iff.rfl

end Seed

/-- A comparable opening anchor cannot be above the opening unless it is the very
same PENDING node: no later beacon is held and no same-slot anchor is refined. -/
theorem opening_anchor_le_of_comparable {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} {Q : Beacon sp.n}
    (hroot : Set.InjOn Goldilocks.Block.root Φ.tree) (hQ : Q ∈ Φ.tree)
    (hslots : ∀ B ∈ Φ.tree, B.slot ≤ Q.slot)
    (hrefined : (AC.anchor sp A Φ t).status ≠ .pending →
      ∃ B ∈ Φ.tree, B.root = (AC.anchor sp A Φ t).root ∧ B.slot < Q.slot)
    (hcomp : Extends Φ ⟨Q.root, .pending⟩ (AC.anchor sp A Φ t) ∨
      Extends Φ (AC.anchor sp A Φ t) ⟨Q.root, .pending⟩) :
    Extends Φ (AC.anchor sp A Φ t) ⟨Q.root, .pending⟩ := by
  rcases hcomp with h | h
  · let a := AC.anchor sp A Φ t
    have hr : a.root = Q.root := by
      by_contra hne
      obtain ⟨_, D, hD, hQD, _, hDa⟩ := extends_child hroot hQ h hne
      obtain ⟨B, hB, _, hDB⟩ := slot_le_of_extends hroot hDa hD rfl
      exact (hQD.2.1.trans_le hDB).not_ge (hslots B hB)
    have hs : a.status = .pending := by
      by_contra hne
      obtain ⟨B, hB, hBr, hlt⟩ := hrefined hne
      exact hlt.ne (congrArg Goldilocks.Block.slot (hroot hB hQ (hBr.trans hr)))
    have he : a = ⟨Q.root, .pending⟩ := Node.mk.injEq .. |>.mpr ⟨hr, hs⟩
    exact he ▸ .refl
  · exact h

/-- Restrict a global refined comparison to the reader's actual erased FG frame.
Only the path between the two held endpoints is imported; an earlier suffix or
an unrelated branch of the global tree need not be held. -/
theorem extends_in_held_frame {P : Goldilocks.Params} {genesis : Header P.n}
    {fg : Store P (Header P.n)} {U : Frame P.n} (hfg : fg.Reachable genesis)
    (hU : Goldilocks.Coherent U.tree) (hsub : fg.tree ⊆ U.tree)
    {x y : Node} {B C : Beacon P.n} (hB : B ∈ fg.toFrame.tree) (hC : C ∈ fg.toFrame.tree)
    (hBx : B.root = x.root) (hCy : C.root = y.root) (h : Extends (eraseFrame U) x y) :
    Extends (eraseFrame fg.toFrame) x y := by
  have hB' := hsub hB.1
  have hC' := hsub hC.1
  apply extends_transport_between (h := h)
  intro Z hZ s hx hz
  obtain ⟨D, hD, rfl⟩ := hZ
  have hBD := anc_of_erased_extends hU.1 hB' hD hBx rfl hx
  have hDC := anc_of_erased_extends hU.1 hD hC' rfl hCy hz
  have hDC' := ProtocolBlocks.anc_of_anc_universe hfg hU hsub hDC hC.1
  have hDt : D ∈ fg.tree := by
    by_cases h : D = C
    · exact h ▸ hC.1
    · exact (hDC'.mem h).1
  have hBD' := ProtocolBlocks.anc_of_anc_universe hfg hU hsub hBD hDt
  exact ⟨D, ⟨hDt, hB.2.trans hBD'⟩, rfl⟩

/-- A global comparison for the actual post-unlock anchor supplies the local
direction required by the opening walk. A raw beacon comparison would not suffice:
it would not determine which status of an ancestor the proposal binds. -/
theorem opening_walk_anchor_of_global_comparison {sp : Goldilocks.AC.ACParams}
    {fg : Store sp.toParams (Header sp.n)} {A : State sp.n} {t : Time}
    {Q : Beacon sp.n} {U : Frame sp.n} (hfg : fg.Reachable (epbsAC sp).genesisPayload)
    (hU : Goldilocks.Coherent U.tree) (hsub : fg.tree ⊆ U.tree)
    (hQ : Q ∈ fg.toFrame.tree) (hslots : ∀ B ∈ fg.toFrame.tree, B.slot ≤ Q.slot)
    (hroot : Set.InjOn Goldilocks.Block.root (eraseFrame fg.toFrame).tree)
    (hF : (eraseFrame fg.toFrame).F ∈ (eraseFrame fg.toFrame).tree)
    (hrefined : let Φ := eraseFrame fg.toFrame
      let a := AC.anchor sp (AC.unlock sp A Φ t (AC.views sp A Φ t false)) Φ t
      a.status ≠ .pending → ∃ B ∈ Φ.tree, B.root = a.root ∧ B.slot < Q.slot)
    (hcomp : let Φ := eraseFrame fg.toFrame
      let a := AC.anchor sp (AC.unlock sp A Φ t (AC.views sp A Φ t false)) Φ t
      Extends (eraseFrame U) ⟨Q.root, .pending⟩ a ∨ Extends (eraseFrame U) a ⟨Q.root, .pending⟩) :
    ∀ a d, (AC.walk sp A (eraseFrame fg.toFrame) t false).1.tallies.head?.bind Tally.walkDomain =
      some (a, d) → Extends (eraseFrame fg.toFrame) a ⟨Q.root, .pending⟩ := by
  classical
  intro a d ha
  unfold AC.walk at ha
  dsimp only at ha
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ha).symm
  obtain ⟨_, ⟨B, hB, rfl⟩, hBa⟩ := AC.anchor_root hF
  exact opening_anchor_le_of_comparable (Q := eraseBlock Q) hroot ⟨Q, hQ, rfl⟩
    (fun _ ⟨C, hC, h⟩ => h ▸ hslots C hC) hrefined
    (hcomp.imp (extends_in_held_frame hfg hU hsub hQ hB rfl hBa)
      (extends_in_held_frame hfg hU hsub hB hQ hBa rfl))

/-- Trace the voter anchor through re-clipping, unlock and the initial clipping
to its actual stored lock. Unlock can also move the lock to the finalized floor. -/
theorem opening_anchor_floor_or_source {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time}
    (hfloor : ∀ x : Node, (∃ B ∈ Φ.tree, B.root = x.root) →
      Extends Φ ⟨Φ.F.root, .pending⟩ x) :
    let a := AC.anchor sp (AC.unlock sp A Φ t (AC.views sp A Φ t false)) Φ t
    a = ⟨Φ.F.root, .pending⟩ ∨ ∃ l ∈ A.locks, sp.slot t ≤ l.expiry ∧ Extends Φ a l.target := by
  intro a
  rcases AC.anchor_cases (A := AC.unlock sp A Φ t (AC.views sp A Φ t false)) with ha | ⟨l, hl, ha⟩
  · exact Or.inl ha
  obtain ⟨m, hm, -, -, -, -, -, -, hlm⟩ := AC.mem_live hl
  obtain ⟨k, hk, hmk⟩ := AC.unlock_target hm
  obtain ⟨l₀, hl₀, hle, -, -, -, -, -, hkl⟩ := AC.mem_live hk
  rw [ha] at hlm
  refine Or.inr ⟨l₀, hl₀, hle, hlm.trans (?_ : Extends Φ m.target k.target) |>.trans hkl⟩
  exact hmk.elim (fun h => h ▸ hfloor k.target (AC.live_root hk)) id

/-- A resolved, honest ballot counted by optimism can compare a new pre-cast
lock with the opening without requiring the lock to survive to a cut. -/
theorem optimistic_target_le_of_counted_opening {sp : Goldilocks.AC.ACParams}
    {Φ : Frame sp.n} {t : Time} {D : Declaration sp.n Node}
    {joined : Prop} {veto : Node → Prop} {x : Node} {Q : Beacon sp.n}
    (seats faulty : Finset (Fin sp.n)) (hseats : seats.card = sp.committeeSize)
    (hfault : 4 * (seats ∩ faulty).card < 3 * seats.card)
    (hassigned : ∀ a ∈ D.support, a.signer ∈ seats)
    (hprior : ∀ a ∈ D.support, a.signer ∉ faulty → (∃ B ∈ Φ.tree, B.root = a.target.root) →
      a.target = ⟨Q.root, .pending⟩)
    (hselect : Confirmation.optimisticSelect sp Φ t joined veto D = some x) :
    Extends Φ x ⟨Q.root, .pending⟩ := by
  classical
  have hq := Confirmation.actual_quorum_of_optimisticSelect hselect (Relation.ReflTransGen.refl)
  by_contra hx
  have hsub : Confirmation.actual Φ {D with held := D.support} x ⊆ seats ∩ faulty := by
    intro k hk
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨ha, he, hr⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_inter.mpr ⟨hassigned a ha, not_not.mp (fun hn => hx (hprior a ha hn hr ▸ he))⟩
  have := Finset.card_le_card hsub
  omega

/-- Receipt and admission can introduce a current-slot optimistic lock before the
HEAD attempt. Every other lock in that input is inherited, possibly clipped. -/
private theorem optimistic_locks_before_head {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} {ls : List Lock} (hls : A.locks = ls) {l : Lock}
    (hl : l ∈ (AC.optimistic sp A Φ t).locks) :
    (∃ k ∈ ls, k.slot = l.slot ∧ Extends Φ l.target k.target) ∨
      (l.slot = sp.slot t ∧ Confirmation.optimisticSelect sp Φ t
        (AC.joined sp A t) (AC.veto sp A Φ t) (A.headView Φ (sp.slot t) ⊤) = some l.target) := by
  rcases AC.optimistic_locks hl with h | h | h
  · exact Or.inl ⟨l, hls ▸ h, rfl, .refl⟩
  · obtain ⟨k, hk, _, _, hs, _, _, _, he⟩ := AC.mem_live h
    exact Or.inl ⟨k, hls ▸ hk, hs.symm, he⟩
  · exact Or.inr h

/-- The emitted HEAD itself carries the tally of its actual pre-cast walk. -/
private theorem head_tally_of_tryHead {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} {self : Fin sp.n} {em : AC.Em sp} {v : HeadVote sp.n}
    (hem : em ∈ (AC.tryHead sp A Φ t self).2) (hv : em.msg = .head v) :
    ∃ q, em.readPoint.tallies.head? = some q ∧ q.emittedHead = some v ∧ q.frame = Φ ∧
      q.time = t ∧ WalkInput sp q false A := by
  classical
  unfold AC.tryHead at hem
  dsimp only at hem
  split at hem
  · cases hem
  generalize hw : AC.walk sp A Φ t false = w at hem
  obtain ⟨U, H, d⟩ := w
  dsimp only at hem
  split at hem
  · cases hem
  split at hem
  · cases hem
  obtain rfl := List.mem_singleton.mp hem
  cases hv
  have hT := congrArg (fun w : State sp.n × Node × _ => w.1.tallies) hw
  have hshape : ∃ q, U.tallies = q :: A.tallies ∧ q.frame = Φ ∧ q.time = t ∧
      q.emittedHead = none := by
    rw [← hT]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  obtain ⟨q, hU, hframe, ht, hno⟩ := hshape
  refine ⟨{q with emittedHead := some _}, ?_, rfl, hframe, ht, ?_⟩
  · change (U.tallies.modifyHead _).head? = _
    rw [hU]
    rfl
  · have hq : {q with emittedHead := none} = q := by cases q; simp_all
    unfold WalkInput
    dsimp only
    rw [hq, hframe, ht]
    exact hT.trans hU

/-- Replay a stepped AC call to locate the exact HEAD input and tally. For receipt
and admission this includes the optimistic update before the walk. -/
theorem head_tally_of_step {sp : Goldilocks.AC.ACParams} {pre : State sp.n}
    {Ψ : Frame sp.n} {t : Time} {self : Fin sp.n} {c : (epbsAC sp).Call}
    {em : AC.Em sp} {v : HeadVote sp.n}
    (hem : em ∈ ((epbsAC sp).step self pre Ψ t c).2) (hv : em.msg = .head v) :
    ∃ A q, em ∈ (AC.tryHead sp A (eraseFrame Ψ) t self).2 ∧
      em.readPoint.tallies.head? = some q ∧ q.emittedHead = some v ∧ q.frame = eraseFrame Ψ ∧
      q.time = t ∧ WalkInput sp q false A ∧
      (∀ l ∈ A.locks,
        (∃ k ∈ pre.locks, k.slot = l.slot ∧ Extends (eraseFrame Ψ) l.target k.target) ∨
        (∃ S : State sp.n, A = AC.optimistic sp S (eraseFrame Ψ) t ∧ l.slot = sp.slot t ∧
          Confirmation.optimisticSelect sp (eraseFrame Ψ) t (AC.joined sp S t)
            (AC.veto sp S (eraseFrame Ψ) t) (S.headView (eraseFrame Ψ) (sp.slot t) ⊤) =
            some l.target)) := by
  let Φ := eraseFrame Ψ
  suffices h : ∃ A, em ∈ (AC.tryHead sp A Φ t self).2 ∧
      (∀ l ∈ A.locks, (∃ k ∈ pre.locks, k.slot = l.slot ∧ Extends Φ l.target k.target) ∨
        (∃ S : State sp.n, A = AC.optimistic sp S Φ t ∧ l.slot = sp.slot t ∧
          Confirmation.optimisticSelect sp Φ t (AC.joined sp S t) (AC.veto sp S Φ t)
            (S.headView Φ (sp.slot t) ⊤) = some l.target)) by
    obtain ⟨A, hA, hl⟩ := h
    obtain ⟨q, hq⟩ := head_tally_of_tryHead hA hv
    exact ⟨A, q, hA, hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2, hl⟩
  have opt (S : State sp.n) (hS : S.locks = pre.locks)
      (hem' : em ∈ (AC.tryHead sp (AC.optimistic sp S Φ t) Φ t self).2) :
      ∃ A, em ∈ (AC.tryHead sp A Φ t self).2 ∧
        (∀ l ∈ A.locks, (∃ k ∈ pre.locks, k.slot = l.slot ∧ Extends Φ l.target k.target) ∨
          (∃ W : State sp.n, A = AC.optimistic sp W Φ t ∧ l.slot = sp.slot t ∧
            Confirmation.optimisticSelect sp Φ t (AC.joined sp W t) (AC.veto sp W Φ t)
              (W.headView Φ (sp.slot t) ⊤) = some l.target)) :=
    ⟨AC.optimistic sp S Φ t, hem', fun _ hl =>
      (optimistic_locks_before_head hS hl).imp id (fun h => ⟨S, rfl, h⟩)⟩
  cases c with
  | message m => exact opt (AC.receive sp (eraseState pre) t m) (AC.receive_locks m).1 hem
  | block B =>
    classical
    let S := eraseState pre
    let B' := eraseBlock B
    let U := if ∃ C u, (C,u) ∈ S.blocks ∧ C.root = B'.root then S else
        {S with blocks := (B',t) :: S.blocks}
    have hU : U.locks = pre.locks := by unfold U; split <;> rfl
    exact opt U hU hem
  | proposal | toFG | restart => cases hem
  | tick =>
    classical
    change em ∈ (AC.tick sp (eraseState pre) (eraseFrame Ψ) t self).2 at hem
    unfold AC.tick at hem
    dsimp only at hem
    split at hem
    · cases hem
    split at hem
    · exact ⟨_, hem, fun l hl => Or.inl ⟨l, hl, rfl, .refl⟩⟩
    split at hem
    · generalize (if sp.slot t = 0 then eraseState pre else
        AC.regular sp (eraseState pre) (eraseFrame Ψ) t (sp.slot t - 1)) = U at hem
      split at hem
      · obtain rfl := List.mem_singleton.mp hem
        cases hv
      · cases hem
    · cases hem

private theorem emitted_head_of_ready_walk {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} {self : Fin sp.n} {Q : Beacon sp.n}
    (hroot : Set.InjOn Goldilocks.Block.root Φ.tree) (hQ : Q ∈ Φ.tree)
    (hslot : Q.slot = sp.slot t) (hwalk : (AC.walk sp A Φ t false).2.1 = ⟨Q.root, .pending⟩)
    (hready : ∀ C ∈ Φ.tree, Extends Φ ⟨C.root, .full⟩ ⟨Q.root, .pending⟩ →
      ReadyPayload C A.holds (fun p => ∃ u < sp.ts (sp.slot t) + sp.Δ,
        (⟨p.slot, p.root, p.payload⟩, u) ∈ A.observations) id)
    {em : AC.Em sp} (hem : em ∈ (AC.tryHead sp A Φ t self).2) {v : HeadVote sp.n}
    (hv : em.msg = .head v) : v.target = ⟨Q.root, .pending⟩ := by
  classical
  unfold AC.tryHead at hem
  dsimp only at hem
  split at hem
  · cases hem
  rcases hw : AC.walk sp A Φ t false with ⟨U, H, d⟩
  rw [hw] at hwalk hem
  dsimp only at hwalk hem
  subst H
  split at hem
  · cases hem
  split at hem
  · cases hem
  rw [List.mem_singleton] at hem
  subst em
  cases hv
  simp [AC.present, beacon_of_root sp (x := ⟨Q.root, .pending⟩) hroot hQ rfl, hslot]

/-- A logged HEAD supplies the tally and walk input of that exact emission. -/
theorem eventLog_head_tally {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {y : V} {j : Nat} {e : LogEntry (Family.params (Reads.atCut r y j))}
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y j)))}
    (he : e ∈ eventLog r y j) (hcut : e.cut = .ac ℓ)
    {em : AC.Em (Family.params (Reads.atCut r y j))} {v : HeadVote (Fintype.card V)}
    (hem : em ∈ ℓ.emits) (hm : em.msg = .head v) :
    let sp := Family.params (Reads.atCut r y j)
    let Φ := eraseFrame ℓ.frame
    let t := evtTime r j
    ∃ self A q, em ∈ (AC.tryHead sp A Φ t self).2 ∧
      em.readPoint.tallies.head? = some q ∧ q.emittedHead = some v ∧ q.frame = Φ ∧
      q.time = t ∧ WalkInput sp q false A ∧
      (∀ l ∈ A.locks, (∃ k ∈ e.acPre.locks, k.slot = l.slot ∧ Extends Φ l.target k.target) ∨
        (∃ S : State sp.n, A = AC.optimistic sp S Φ t ∧ l.slot = sp.slot t ∧
          Confirmation.optimisticSelect sp Φ t (AC.joined sp S t) (AC.veto sp S Φ t)
            (S.headView Φ (sp.slot t) ⊤) = some l.target)) := by
  obtain ⟨self, hs⟩ := eventLog_ac_step r hv he hcut
  have h : em ∈ ((epbsAC (Family.params (Reads.atCut r y j))).step self e.acPre ℓ.frame
      (evtTime r j) ℓ.call).2 := by rw [hs]; exact hem
  obtain ⟨A, q, ht⟩ := head_tally_of_step h hm
  exact ⟨self, A, q, ht⟩

/-- Finish opening unanimity at the real pre-cast input. Run-level replay and the
walk and sampling transfers must all refer to the same call, not the post-event state.
Only strictly earlier opening HEADs may be used to justify the current optimistic anchor. -/
theorem openingHeadUnanimous_of_ready_walk {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} {Q : Beacon (Fintype.card V)} {z : Time}
    (castInput : ∀ k, (∀ j < k, ∀ x e ℓ em v, r.2.point.HonestAt x (evtTime r j) →
        e ∈ eventLog r x j → e.cut = .ac ℓ → em ∈ ℓ.emits → em.msg = .head v →
        v.slot = Q.slot → evtTime r j ≤ z → v.target = ⟨Q.root, .pending⟩) →
      ∀ x e ℓ em v, r.2.point.HonestAt x (evtTime r k) →
      e ∈ eventLog r x k → e.cut = .ac ℓ → em ∈ ℓ.emits → em.msg = .head v →
      v.slot = Q.slot → evtTime r k ≤ z →
      let sp := Family.params (Reads.atCut r x k)
      let Φ := eraseFrame ℓ.frame
      let t := evtTime r k
      ∃ A self, em ∈ (AC.tryHead sp A Φ t self).2 ∧
        Set.InjOn Goldilocks.Block.root Φ.tree ∧ eraseBlock Q ∈ Φ.tree ∧ Q.slot = sp.slot t ∧
        (AC.walk sp A Φ t false).2.1 = ⟨Q.root, .pending⟩ ∧
        ∀ C ∈ Φ.tree, Extends Φ ⟨C.root, .full⟩ ⟨Q.root, .pending⟩ →
          ReadyPayload C A.holds (fun p => ∃ u < sp.ts (sp.slot t) + sp.Δ,
            (⟨p.slot, p.root, p.payload⟩, u) ∈ A.observations) id) :
    OpeningHeadUnanimous r Q z := by
  apply (openingHeadUnanimous_iff r Q z).mpr
  intro x k
  induction k using Nat.strong_induction_on generalizing x with
  | _ k ih =>
    intro e ℓ em v hx he hc hem hv hs hz
    obtain ⟨A, _, hcast, hroot, hQ, hslot, hw, hr⟩ :=
      castInput k (fun j hj y => ih j hj y) x e ℓ em v hx he hc hem hv hs hz
    exact emitted_head_of_ready_walk (A := A) (t := evtTime r k)
      (Q := eraseBlock (n := Fintype.card V) Q) hroot hQ hslot hw hr hcast hv

/-- If a consumer holds a descendant of the designated carrier, the carrier and
the protected source are in its own tree. The carrier keeps its height even if
the consumer has a different finalized block, justification or frame key. -/
theorem heldDescendantAboveReset_of_served_carrier {P : Goldilocks.Params} {ACP : Type}
    {genesis : ACP} {writer reader : Store P ACP} {U : Set (Goldilocks.NodeBlock P ACP)}
    (hw : writer.Reachable genesis) (hr : reader.Reachable genesis)
    (hU : Goldilocks.Coherent U) (hwriter : writer.tree ⊆ U) (hreader : reader.tree ⊆ U)
    {H : Nat} {B W D : Goldilocks.NodeBlock P ACP}
    (hBW : Goldilocks.Anc U B W) (hWD : Goldilocks.Anc U W D)
    (hW : W ∈ writer.tree) (hhigh : H < (writer.σ W.root).h) (hD : D ∈ reader.tree) :
    B ∈ reader.tree ∧ D ∈ reader.tree ∧ reader.Anc B D ∧ H < (reader.σ D.root).h := by
  have hWD' := ProtocolBlocks.anc_of_anc_universe hr hU hreader hWD hD
  have hW' : W ∈ reader.tree := by
    by_cases h : W = D
    · exact h ▸ hD
    · exact (hWD'.mem h).1
  have hBD := ProtocolBlocks.anc_of_anc_universe hr hU hreader (hBW.trans hWD) hD
  have hB : B ∈ reader.tree := by
    by_cases h : B = D
    · exact h ▸ hD
    · exact (hBD.mem h).1
  have hstate := ProtocolBlocks.σ_eq_of_mem hw hr hU.1 hwriter hreader hW hW'
  have hhigh' : H < (reader.σ W.root).h := hstate ▸ hhigh
  exact ⟨hB, hD, hBD, hhigh'.trans_le (Goldilocks.Healing.h_le_of_store_anc hr hWD')⟩

/-- Advance a protected raw source to a new store. A finalized source uses the
floor extension; an unfinalized source keeps its identity and uses a held
descendant of the old carrier instead of a new maximum from another branch. -/
theorem protected_line_step {P : Goldilocks.Params} {ACP : Type} {genesis : ACP}
    {prev next : Store P ACP} {U : Set (Goldilocks.NodeBlock P ACP)}
    (hp : prev.Reachable genesis) (hn : next.Reachable genesis)
    (hU : Goldilocks.Coherent U) (hprev : prev.tree ⊆ U) (hnext : next.tree ⊆ U)
    {H : Nat} {B : Goldilocks.NodeBlock P ACP}
    (hline : Goldilocks.Anc U B prev.F ∨
      ∃ W ∈ prev.tree, Goldilocks.Anc U B W ∧ H < (prev.σ W.root).h)
    (hfloor : Goldilocks.Anc U prev.F next.F)
    (hcarry : ∀ W ∈ prev.tree, Goldilocks.Anc U B W → H < (prev.σ W.root).h →
      Goldilocks.Anc U B next.F ∨ ∃ D ∈ next.tree, Goldilocks.Anc U W D) :
    Goldilocks.Anc U B next.F ∨
      (B ∈ next.tree ∧ ∃ D ∈ next.tree, next.Anc B D ∧ H < (next.σ D.root).h) := by
  rcases hline with hBF | ⟨W, hW, hBW, hhigh⟩
  · exact Or.inl (hBF.trans hfloor)
  rcases hcarry W hW hBW hhigh with hBF | ⟨D, hD, hWD⟩
  · exact Or.inl hBF
  obtain ⟨hB, hD, hBD, hheight⟩ :=
    heldDescendantAboveReset_of_served_carrier hp hn hU hprev hnext hBW hWD hW hhigh hD
  exact Or.inr ⟨hB, D, hD, hBD, hheight⟩

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
  {r : (epbsSystem ep V).Run} {g : Time} {y : V} {i p : Nat}

open FGProjection.RunCuts in
private theorem reachable_at_held_cut (w : V) {k : Nat} (hk : k ≤ r.2.events.length) :
    (Reads.atCut r w k).node.fg.Reachable
      (epbsAC (Family.params (Reads.atCut r w k))).genesisPayload := by
  have hn : 0 < (Model.pubOf r.1).n := Fintype.card_pos_iff.mpr ⟨w⟩
  have hs := congrArg Prod.fst (state_offs r.2 hn hk (r.2.ownKey w))
  rw [show r.2.key (r.2.ownKey w) = w from r.2.key.apply_symm_apply w] at hs
  have hr := fg_reachable r.2 hn (r.2.ownKey w) (offs r.2 hn k)
  change ((runTrace r.2 hn).projFG.state (r.2.ownKey w) (offs r.2 hn k)).1.Reachable _ at hr
  rwa [hs] at hr

open FGProjection.RunCuts in
/-- The report's strict height bound passes to an honest holder of its descendant.
Only the report store needs an internal-call replay; the holder is at an engine cut. -/
theorem height_lt_at_cut_of_report_anc (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {C P : Beacon (Fintype.card V)} {H : Nat}
    (hi : i < r.2.events.length) (hy : r.2.point.HonestAt y (evtTime r i))
    (reportReachable : (fgBeforeCall r y i p).Reachable
      (epbsAC (Family.params (Reads.atCut r y i))).genesisPayload)
    (reportTreeBound : (fgBeforeCall r y i p).tree ⊆ (Reads.atCut r y (i + 1)).node.fg.tree)
    (hC : C ∈ (fgBeforeCall r y i p).tree) (hH : H < ((fgBeforeCall r y i p).σ C.root).h)
    (hCP : Goldilocks.Anc (HonestBlocks r) C P)
    {w : V} {k : Nat} {t : Time} (hk : k ≤ r.2.events.length) (ht : 0 ≤ t)
    (hbefore : ∀ n < k, evtTime r n ≤ t) (hw : r.2.point.HonestAt w t)
    (hP : P ∈ (Reads.atCut r w k).node.fg.tree) : H < ((Reads.atCut r w k).node.fg.σ P.root).h := by
  have hrsub : (fgBeforeCall r y i p).tree ⊆ HonestBlocks r := by
    intro B hB
    have htime : 0 ≤ evtTime r i := by
      simp only [evtTime, Model.Run.cutTime, List.getElem?_eq_getElem hi]
      exact (hv.in_horizon _ (List.getElem_mem hi)).1
    exact ⟨y, i + 1, evtTime r i, hi, htime, fun n hn =>
      ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
        (n + 1) (i + 1) (by omega) hi, hy, reportTreeBound hB⟩
  have hwsub : (Reads.atCut r w k).node.fg.tree ⊆ HonestBlocks r :=
    fun B hB => ⟨w, k, t, hk, ht, hbefore, hw, hB⟩
  have hcoh := held_coherent r hv hnc (S := HonestBlocks r)
    (fun B ⟨x, j, _, _, _, _, _, hB⟩ => mem_heldBlocks.mpr ⟨x, j, hB⟩)
  exact (heldDescendantAboveReset_of_served_carrier reportReachable (reachable_at_held_cut w hk)
    hcoh hrsub hwsub
    .refl hCP hC hH hP).2.2.2

open FGProjection.RunCuts in
/-- From the actual opening HEAD that carries the reset origin, identify its target with
the unanimous proposal and transfer the origin's height to each honest holder. The
existence and ancestry of the carrying HEAD are separate run-level obligations. -/
theorem oldOriginBelowUnanimousAt_of_carry {a z : Time}
    (originCast : ∀ i Q, HealthyRun r g → DrainedAt ep r g a Q.slot z → HonestProposal r i Q →
      max g 0 + 4 * r.1.ΔAC ≤ slotStart r Q.slot → slotStart r Q.slot + r.1.ΔAC ≤ z →
      ∀ x k att O, r.2.point.HonestAt x (max (resetCut r g) (evtTime r k)) →
        SignAt r x k att → evtTime r k = a → evtTime r k < slotStart r Q.slot →
        O ∈ (Reads.atCut r x (k + 1)).node.fg.tree → O.root = att.T →
        ((Reads.atCut r x (k + 1)).node.fg.σ O.root).h = resetHeight r g + 1 →
        ∃ y j e ℓ em v D, r.2.point.HonestAt y (evtTime r j) ∧
          e ∈ eventLog r y j ∧ e.cut = .ac ℓ ∧ em ∈ ℓ.emits ∧ em.msg = .head v ∧
          v.slot = Q.slot ∧ evtTime r j ≤ z ∧ D ∈ HonestBlocks r ∧ D.root = v.target.root ∧
          Goldilocks.Anc (HonestBlocks r) O D) : OldOriginBelowUnanimousAt r g a z := by
  apply (oldOriginBelowUnanimousAt_iff r g a z).mpr
  intro i Q hrun hdr hQ hQm hun hGST hz x k att O hx hs hka hkt hO hOr hOh
  obtain ⟨y, j, e, ℓ, em, v, D, hy, he, hc, hem, hv, hslot, hjz, hD, hDr, hOD⟩ :=
    originCast i Q hrun hdr hQ hGST hz x k att O hx hs hka hkt hO hOr hOh
  have hcoh := held_coherent r hrun.1.1 hrun.1.2 (S := HonestBlocks r)
    (fun B ⟨w, n, _, _, _, _, _, hB⟩ => mem_heldBlocks.mpr ⟨w, n, hB⟩)
  have hvQ := (openingHeadUnanimous_iff r Q z).mp hun y j e ℓ em v hy he hc hem hv hslot hjz
  have hDQ := hcoh.1 hD hQm (hDr.trans (congrArg Node.root hvQ))
  subst D
  refine ⟨hOD, ?_⟩
  intro w n hn _ hheld
  obtain ⟨_, hk, _⟩ := hs
  have hvalid := hrun.1.1
  have hmono := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hvalid).cutTime_mono
  have hnonneg : 0 ≤ r.2.cutTime n := hmono 0 n (Nat.zero_le _) hn.1
  have hbefore : ∀ m < n, evtTime r m ≤ r.2.cutTime n :=
    fun m hm => hmono (m + 1) n hm hn.1
  -- The origin is held after its event; use this engine cut directly, including the case
  -- that there is no event at the next index.
  have htime : 0 ≤ evtTime r k := by
    simp only [evtTime, Model.Run.cutTime, List.getElem?_eq_getElem hk]
    exact (hvalid.in_horizon _ (List.getElem_mem hk)).1
  have hx' : r.2.point.HonestAt x (evtTime r k) :=
    fun hf => hx (r.2.faultyAt_mono (le_max_right _ _) hf)
  have hsrc : (Reads.atCut r x (k + 1)).node.fg.tree ⊆ HonestBlocks r :=
    fun B hB => ⟨x, k + 1, evtTime r k, hk, htime, fun m hm => hmono (m + 1) (k + 1) hm hk,
      hx', hB⟩
  have hdst : (Reads.atCut r w n).node.fg.tree ⊆ HonestBlocks r :=
    fun B hB => ⟨w, n, r.2.cutTime n, hn.1, hnonneg, hbefore, hn.2, hB⟩
  have hhigh : resetHeight r g < ((Reads.atCut r x (k + 1)).node.fg.σ O.root).h :=
    hOh.symm ▸ Nat.lt_succ_self _
  exact (heldDescendantAboveReset_of_served_carrier (reachable_at_held_cut x hk)
    (reachable_at_held_cut w hn.1) hcoh hsrc hdst
    .refl hOD hO hhigh hheld).2.2.2

/-- Separate replay of the report store and the actual report-to-signed-parent
transfer from the height conclusion at every holder. -/
theorem finalCrossedParent_of_transfer {g a z : Time}
    (reportReachable : ∀ x j q, (fgBeforeCall r x j q).Reachable
      (epbsAC (Family.params (Reads.atCut r x j))).genesisPayload)
    (reportTreeBound : ∀ x j q,
      (fgBeforeCall r x j q).tree ⊆ (Reads.atCut r x (j + 1)).node.fg.tree)
    (reportParent : ∀ u x j q Φ E C h i B, HealthyRun r g → DrainedAt ep r g a u z →
      r.2.point.HonestAt x (evtTime r j) → ReportEntry r x j q Φ E →
      C ∈ Φ.tree → eraseBlock C = E → C ∈ (fgBeforeCall r x j q).tree →
      slotStart r u ≤ evtTime r j → h < ((fgBeforeCall r x j q).σ C.root).h →
      HonestProposal r i B → evtTime r j + r.1.ΔAC ≤ slotStart r B.slot →
      slotStart r B.slot ≤ z →
      ∃ P ∈ HonestBlocks r, B.parent = some P.root ∧ Goldilocks.Anc (HonestBlocks r) C P) :
    FinalCrossedParent r g a z := by
  apply (finalCrossedParent_iff r g a z).mpr
  intro u x j q Φ E C h i B hrun hdr hx hreport hCΦ hE hC hu hh hB hdelay hz
  obtain ⟨P, hP, hparent, hCP⟩ :=
    reportParent u x j q Φ E C h i B hrun hdr hx hreport hCΦ hE hC hu hh hB hdelay hz
  have hj : j < r.2.events.length := by
    by_contra! hlen
    obtain ⟨e, he, _⟩ := hreport
    simp only [eventLog, List.getElem?_eq_none hlen] at he
    cases he
  exact ⟨P, hP, hparent, hCP, fun y k t hk ht hbefore hy hheld =>
    height_lt_at_cut_of_report_anc hrun.1.1 hrun.1.2 hj hx (reportReachable x j q)
      (reportTreeBound x j q) hC hh hCP hk ht hbefore hy hheld⟩

/-- A line already below a held, viable descendant is either finalized or in
the pre-call viable tree. Ancestry and viability here are store-local. -/
theorem finalized_or_viable_of_held_line {P : Goldilocks.Params} {ACP : Type} {genesis : ACP}
    {fg : Store P ACP} {B W : Goldilocks.NodeBlock P ACP}
    (hr : fg.Reachable genesis) (hB : B ∈ fg.tree)
    (hW : W ∈ fg.tree) (hBW : fg.Anc B W) (hFW : fg.Anc fg.F W) (hv : fg.IsViable W) :
    fg.Anc B fg.F ∨ B ∈ fg.toFrame.viableTree fg.toFrame.tree := by
  rcases hBW.total (Store.accepted_tree _ _ _ _ hr).2.1 hFW with hBF | hFB
  · exact Or.inl hBF
  · exact Or.inr ⟨⟨hB, hFB⟩, Goldilocks.Anc.restrict .refl hFB,
      W, ⟨hW, hFW⟩, ⟨hW, hFW, hv⟩, Goldilocks.Anc.restrict hFB hBW⟩

/-- Supply the finalized-or-viable line at the actual consuming cut. The held
descendant on this line can be `B` itself; a bound on `fg.hmax` alone is not enough. -/
theorem finalized_or_viable_of_crossed_entries {genesis : Header (Fintype.card V)}
    {B W : Beacon (Fintype.card V)} :
    let fg := fgBeforeCall r y i p
    let resetH := resetHeight r g
    fg.Reachable genesis → B ∈ fg.tree →
    (heldDescendantAboveReset : W ∈ fg.tree ∧ fg.Anc B W ∧ resetH < (fg.σ W.root).h) →
    (fg.hj ≤ resetH → fg.Anc fg.F W) →
    (∀ E ∈ fg.tree, ∀ C, (fg.σ E.root).Th = E.root → resetH < (fg.σ E.root).h →
      fg.Anc E C → (fg.σ E.root).h < (fg.σ C.root).h → fg.Anc E W) →
    fg.Anc B fg.F ∨ B ∈ fg.toFrame.viableTree fg.toFrame.tree := by
  intro fg resetH hr hB heldDescendantAboveReset hlow hcross
  obtain ⟨hW, hBW, hhigh⟩ := heldDescendantAboveReset
  exact finalized_or_viable_of_held_line hr hB hW hBW
    (reset_finalized_anc_of_crossed_entries hr hlow hcross)
    (reset_viable_of_crossed_entries hr hW hhigh hcross)

/-- Choose the FG route separately at each actual proposal call: the opening
block is the adjacent source, whereas the gap-two and later sources can be
reported blocks. A direct carrier need not cross the reset height. -/
theorem finalized_or_viable_at_call {genesis : Header (Fintype.card V)}
    {B : Beacon (Fintype.card V)} {honest : Set (Fin (Fintype.card V))} :
    let fg := fgBeforeCall r y i p
    let H := resetHeight r g
    let directionalCover (W : Beacon (Fintype.card V)) :=
      ∀ E ∈ fg.tree, ∀ C, (fg.σ E.root).Th = E.root → H < (fg.σ E.root).h →
        fg.Anc E C → (fg.σ E.root).h < (fg.σ C.root).h → fg.Anc E W
    fg.Reachable genesis → Goldilocks.Coherent (HonestBlocks r) → fg.tree ⊆ HonestBlocks r →
    honestᶜ.ncard < 2 * (Family.params (Reads.atCut r y i)).toParams.fg.q - Fintype.card V →
    (∀ a b, (∃ X ∈ fg.tree, a ∈ X.fgPayload) → (∃ X ∈ fg.tree, b ∈ X.fgPayload) →
      a.val ∈ honest → ¬ Goldilocks.FG.slashable a b) →
    (Goldilocks.Anc (HonestBlocks r) B fg.F ∨
      B ∈ fg.tree ∧ ∃ W ∈ fg.tree, fg.Anc B W ∧
        ((fg.Anc fg.F W ∧ fg.IsViable W) ∨ (H < (fg.σ W.root).h ∧ directionalCover W))) →
    Goldilocks.Anc (HonestBlocks r) B fg.F ∨ B ∈ fg.toFrame.viableTree fg.toFrame.tree := by
  intro fg H directionalCover hr hcoh hsub hmargin hsafe hsource
  rcases hsource with hBF | ⟨hB, W, hW, hBW, hdirect | ⟨hhigh, hcover⟩⟩
  · exact Or.inl hBF
  · exact (finalized_or_viable_of_held_line hr hB hW hBW hdirect.1 hdirect.2).imp
      (Goldilocks.Anc.mono hsub) id
  · have hlow : fg.hj ≤ H → fg.Anc fg.F W := fun hlo =>
      ProtocolBlocks.F_anc_of_hj_lt_of_safe hr hr hcoh hsub hsub hmargin hsafe hW
        (hlo.trans_lt hhigh)
    exact (finalized_or_viable_of_crossed_entries hr hB ⟨hW, hBW, hhigh⟩ hlow
      hcover).imp (Goldilocks.Anc.mono hsub) id

end Consensus.EpbsGoldilocks

end
