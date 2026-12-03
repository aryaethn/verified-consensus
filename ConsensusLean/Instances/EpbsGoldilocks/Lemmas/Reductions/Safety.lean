module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Sleepy
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Reductions.Read
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Common.Tree
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Retained
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AttestDuty
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Output
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.BuilderRelease
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FullParentSample
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ProposerTally
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Model.Objects

/-! # Sleepy safety on the restricted system -/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

section FullParents

open Goldilocks Model in
private def HeldFullParents {p : Public} (L : Family.Local ep p) : Prop :=
  ∀ r C, L.node.fg.blocks r = some C → ∀ u, C.parent = some u →
    ∃ B, L.node.fg.blocks u = some B ∧
      (C.acPayload.parentPayload = some B.acPayload.bid.digest →
        ∃ e, L.node.ac.holds e ∧ e.Binds B id)

open Goldilocks Model

variable {p : Public}

private theorem HeldFullParents.keep {L U : Family.Local ep p} (h : HeldFullParents L)
    (hb : U.node.fg.blocks = L.node.fg.blocks)
    (he : L.node.ac.envelopes ⊆ U.node.ac.envelopes) : HeldFullParents U := by
  intro r C hc u hp
  obtain ⟨B, hB, hf⟩ := h r C (hb ▸ hc) u hp
  refine ⟨B, hb ▸ hB, fun hd => ?_⟩
  obtain ⟨e, ⟨t, ht⟩, hbind⟩ := hf hd
  exact ⟨e, ⟨t, he ht⟩, hbind⟩

private theorem onBlock_store (L : Family.Local ep p) (B : Beacon p.n) :
    let f := (Node.onBlock L.key L.node L.time B).1.fg.blocks
    f = L.node.fg.blocks ∨ f = Function.update L.node.fg.blocks B.root (some B) := by
  dsimp only
  unfold Node.onBlock
  split
  · exact Or.inl rfl
  split
  · exact Or.inl rfl
  · rename_i fg hfg
    exact Or.inr (store_onBlock_blocks hfg).2

set_option backward.isDefEq.respectTransparency false in
private theorem HeldFullParents.ingest {L : Family.Local ep p} (h : HeldFullParents L)
    (o : Wire.Object p.n) (ds : List (Wire.Item p.n × Nat)) :
    HeldFullParents (Family.ingest L o ds) := by
  classical
  have obs (U : Family.Local ep p) (m : Message p.n) :
      U.node.ac.envelopes ⊆ (Node.onMessage U.key U.node U.time m).1.ac.envelopes := by
    rw [onMessage_envelopes]
    cases m <;> simp only [AC.receive] <;> (try split) <;>
      first | exact List.Subset.refl _ | exact List.subset_cons_self _ _
  unfold Family.ingest
  dsimp only
  split
  · exact h
  split
  · exact h
  split
  · split <;> exact h
  rename_i hdep
  split
  next m _ =>
    split
    · exact h.keep rfl (obs _ m)
    · exact h
  next a _ =>
    split
    · have eq : (Store.onAttestation L.node.fg a).blocks = L.node.fg.blocks := by
        unfold Store.onAttestation
        split <;> rfl
      exact h.keep eq (List.Subset.refl _)
    · exact h
  next => exact h
  next item hitem =>
    split
    next k slot digest _ _ =>
      split
      next hadm =>
        let B := item.beacon ep.genesisRoot digest k
        let held := item.header.heads.held.filter fun v => v.slot + 1 = slot
        let decl := Function.update L.node.ac.declarations B.root
          ⟨held, item.header.heads.support ∩ held⟩
        let U : Family.Local ep p := {L with
          seen := o :: L.seen
          relay := if o.auth = .none then L.relay else o :: L.relay
          node := {L.node with ac := {L.node.ac with declarations := decl}}}
        let W := Family.transition U (Node.onBlock U.key U.node U.time B)
        have hr : W.node.ac.envelopes = L.node.ac.envelopes := by
          change (Node.onBlock U.key U.node U.time B).1.ac.envelopes = U.node.ac.envelopes
          unfold Node.onBlock
          split
          · rfl
          split
          · rfl
          · change (AC.tryHead (Family.params U) (AC.optimistic (Family.params U) _ _ U.time)
                _ U.time U.key).1.envelopes = _
            rw [tryHead_envelopes, optimistic_envelopes]
            split <;> rfl
        have hW : W.node.fg.blocks = L.node.fg.blocks ∨
            W.node.fg.blocks = Function.update L.node.fg.blocks B.root (some B) := onBlock_store U B
        have build (Y : Family.Local ep p) (hy : Y.node.fg.blocks = W.node.fg.blocks)
            (he : L.node.ac.envelopes ⊆ Y.node.ac.envelopes) : HeldFullParents Y := by
          rcases hW with hb | hb
          · exact h.keep (hy.trans hb) he
          have hn : L.node.fg.blocks B.root = none := Option.isNone_iff_eq_none.mp hadm.1
          have old {a : Nat} {C} (hc : L.node.fg.blocks a = some C) :
              Y.node.fg.blocks a = some C := by
            have ha : a ≠ B.root := by rintro rfl; rw [hn] at hc; cases hc
            rw [hy, hb, Function.update_of_ne ha, hc]
          intro r C hc u hp
          by_cases hroot : r = B.root
          · subst r
            rw [hy, hb, Function.update_self] at hc
            cases hc
            have hu : u = Wire.parentRoot ep.genesisRoot item.parent := Option.some.inj hp.symm
            subst u
            obtain ⟨P, hP, _⟩ := hadm.2.2.2.1
            refine ⟨P, old hP, fun hd => ?_⟩
            have hready : ReadyPayload P L.node.ac.holds L.node.ac.sampled id := by
              by_contra hn'
              apply hdep
              exact ⟨item, hitem, by rw [hP]; exact ⟨hd, hn'⟩⟩
            obtain ⟨e, ⟨t, ht⟩, hbind, _⟩ := hready
            exact ⟨e, ⟨t, he ht⟩, hbind⟩
          · rw [hy, hb, Function.update_of_ne hroot] at hc
            obtain ⟨P, hP, hf⟩ := h r C hc u hp
            refine ⟨P, old hP, fun hd => ?_⟩
            obtain ⟨e, ⟨t, ht⟩, hbind⟩ := hf hd
            exact ⟨e, ⟨t, he ht⟩, hbind⟩
        by_cases he : W.node.fg.blocks B.root = some B
        · erw [ite_eq_left he]
          exact build _ rfl (fun _ hx => hr.symm ▸ hx)
        · erw [ite_eq_right he]
          exact build W rfl (fun _ hx => hr.symm ▸ hx)
      next => exact h
    next => exact h

private theorem HeldFullParents.release {L : Family.Local ep p} (h : HeldFullParents L) :
    HeldFullParents (Family.release L) := by
  simp only [Family.release]
  split <;> exact h

private theorem HeldFullParents.retry {L : Family.Local ep p} (h : HeldFullParents L) (n : Nat) :
    HeldFullParents (Family.retry n L) := by
  classical
  induction n generalizing L with
  | zero => exact h
  | succ n ih =>
    simp only [Family.retry]
    split
    · exact h
    · rename_i e _
      exact ih ((ingest (L := {L with pending := L.pending.erase e}) h e.1 e.2).release)

private theorem HeldFullParents.process {L : Family.Local ep p} (h : HeldFullParents L)
    (o : Wire.Object p.n) (ds : List (Wire.Item p.n × Nat)) :
    HeldFullParents (Family.process L o ds) := by
  unfold Family.process
  refine List.foldlRecOn (motive := HeldFullParents) _ _ h ?_
  intro U hu x _
  exact ((ingest hu x ds).release).retry _

private theorem HeldFullParents.observe {L : Family.Local ep p} (h : HeldFullParents L)
    (o : SampleObs) : HeldFullParents
      (Family.transition L (Node.onMessage L.key L.node L.time (.observation o))) := by
  have he : (Node.onMessage L.key L.node L.time (.observation o)).1.ac.envelopes =
      L.node.ac.envelopes := by
    erw [onMessage_envelopes L (.observation o)]
    simp only [AC.receive]
    split <;> rfl
  exact h.keep rfl (fun _ hm => he.symm ▸ hm)

private theorem HeldFullParents.recordOwn {L : Family.Local ep p} (h : HeldFullParents L)
    (o : Wire.Object p.n) (ds : List (Wire.Item p.n × Nat)) :
    HeldFullParents (Family.recordOwn L o ds) := by
  let R := Family.noteProposals L [o] ds
  let U := Family.release (Family.ingest R o ds)
  have hr : HeldFullParents R := h
  have hp := ((ingest hr o ds).release).retry (if L.atTick then 0 else U.pending.length)
  simp only [Family.recordOwn]
  split
  · generalize Family.retry (if L.atTick then 0 else U.pending.length) U = W at hp ⊢
    split
    · rename_i e _ _
      let Z := Family.transition W (Node.onMessage W.key W.node W.time
        (.observation ⟨e.slot, e.root, e.payload⟩))
      have hZ : HeldFullParents Z := hp.observe _
      exact hZ.retry (if L.atTick then 0 else Z.pending.length)
    · exact hp
  · exact hp

private theorem HeldFullParents.act {L : Family.Local ep p} (h : HeldFullParents L) (d : Duty) :
    HeldFullParents (Family.act L d).1 := by
  have he := (receipts_act L d).2.1
  cases d with
  | receive t =>
    have go (xs : List (Wire.Object p.n × List (Wire.Item p.n × Nat))) (U : Family.Local ep p)
        (hU : HeldFullParents U) :
        HeldFullParents (xs.foldl (fun u (o, ds) => Family.process u o ds) U) := by
      induction xs generalizing U with
      | nil => exact hU
      | cons x xs ih => exact ih _ (process hU x.1 x.2)
    exact go L.inbox {L with time := t, inbox := []} h
  | tick t => exact h.keep rfl he
  | propose s =>
    refine h.keep ?_ he
    simp only [Family.act]; split <;> rfl
  | offer s =>
    refine h.keep ?_ he
    simp only [Family.act]
    by_cases hc : ep.bidValue L.key.val ≤ ep.collateral L.key.val
    · erw [ite_eq_left hc]
    · erw [ite_eq_right hc]
  | release => exact h.release
  | retry => exact h.retry _
  | attest =>
    refine h.keep ?_ he
    by_cases hp : (Family.params L).toParams.IsPublic L.time
    · rw [Family.act_attest_of_public L hp]
      dsimp only
      split
      · rfl
      · dsimp only
        split <;> rfl
    · rw [Family.act_attest_of_not_public L hp]

private theorem HeldFullParents.atCut (r : (epbsSystem ep V).Run) (v : V) (i : Nat) :
    HeldFullParents (Reads.atCut r v i) := by
  let ρ := r.2
  change HeldFullParents (ρ.stateBefore i v).st
  induction i with
  | zero =>
    intro a C hC u hp
    change (if a = ep.genesisRoot then some _ else none) = some C at hC
    split at hC <;> cases hC
    cases hp
  | succ i ih =>
    cases he : ρ.events[i]? with
    | none =>
      have h := List.getElem?_eq_none_iff.mp he
      simp only [Run.stateBefore, List.take_of_length_le h, List.take_of_length_le (by omega :
        ρ.events.length ≤ i + 1)] at ih ⊢
      exact ih
    | some e =>
      rw [ρ.stateBefore_succ he]
      cases e with
      | tick w t =>
        by_cases h : v = w
        · subst w
          simp only [Run.step, Function.update_self]
          exact ρ.tick_invariant HeldFullParents _ _ _
            (fun _ d _ h => h.act d) (fun _ o ds _ h => h.recordOwn o ds) ih
        · simpa only [Run.step, Function.update_of_ne h] using ih
      | deliver w o t =>
        by_cases h : v = w
        · subst w
          simp only [Run.step, Function.update_self]
          exact ρ.deliver_invariant HeldFullParents _ _ _ _
            (fun _ d _ h => h.act d) (fun _ o ds _ h => h.recordOwn o ds) ih
        · simpa only [Run.step, Function.update_of_ne h] using ih
      | restart w t =>
        by_cases h : v = w
        · subst w
          simp only [Run.step, Function.update_self]
          exact ih
        · simpa only [Run.step, Function.update_of_ne h] using ih

/-- Admission of a FULL-binding child requires and durably retains a binding envelope. -/
theorem full_parent_envelope_atCut (r : (epbsSystem ep V).Run) (v : V) (i : Nat)
    {B C : Beacon (Fintype.card V)}
    (hB : (Reads.atCut r v i).node.fg.blocks B.root = some B)
    (hC : (Reads.atCut r v i).node.fg.blocks C.root = some C)
    (hbind : ChildBinds B C .full) :
    ∃ e, (Reads.atCut r v i).node.ac.holds e ∧ e.Binds B id := by
  obtain ⟨P, hP, he⟩ := HeldFullParents.atCut r v i C.root C hC B.root hbind.1
  obtain rfl := Option.some.inj (hP.symm.trans hB)
  exact he hbind.2.2

end FullParents

theorem honestBlocks_of_cut {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {v : V} {i : Nat} (hi : HonestCut r v i) {B : Beacon (Fintype.card V)}
    (hB : B ∈ (Reads.atCut r v i).node.fg.tree) : B ∈ HonestBlocks r := by
  have hl := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  refine ⟨v, i, r.2.cutTime i, hi.1, ?_, ?_, hi.2, hB⟩
  · exact hl.cutTime_mono 0 i (Nat.zero_le i) hi.1
  · intro j hj
    exact hl.cutTime_mono (j+1) i (Nat.succ_le_of_lt hj) hi.1

theorem honestBlocks_same_header {r : (epbsSystem ep V).Run}
    (hv : (epbsSystem ep V).Valid r) (hc : ¬ (epbsSystem ep V).Excuse r)
    {B C : Beacon (Fintype.card V)} (hB : B ∈ HonestBlocks r) (hC : C ∈ HonestBlocks r)
    (hr : B.root = C.root) : eraseBlock B = eraseBlock C := by
  obtain ⟨v, j, _, _, _, _, _, hB⟩ := hB
  obtain ⟨w, k, _, _, _, _, _, hC⟩ := hC
  by_cases hg : B.root = ep.genesisRoot
  · have eq_genesis (v : V) (j : Nat) (D : Beacon (Fintype.card V))
        (hD : D ∈ (Reads.atCut r v j).node.fg.tree) (hDg : D.root = ep.genesisRoot) :
        D = (Family.params (Reads.atCut r v j)).toParams.genesisBlock
          (epbsAC (Family.params (Reads.atCut r v j))).genesisPayload := by
      have h := Goldilocks.Store.accepted_tree _ _ _ _
        (AC.nodeChain_iff.mp (Family.nodeChain_atCut r v j)).1
      exact h.2.1.1 hD h.2.2.1 hDg
    rw [eq_genesis v j B hB hg, eq_genesis w k C hC (hr.symm.trans hg)]
  · exact Family.wire_proposal_unique r hv hc (fg_wireProposal r v j ⟨B, hB, rfl⟩ hg)
      (fg_wireProposal r w k ⟨C, hC, rfl⟩ (fun he => hg (hr.trans he))) hr

private theorem genesis_extends_of_held {r : (epbsSystem ep V).Run}
    (hv : (epbsSystem ep V).Valid r) {v : V} {i : Nat} (hi : HonestCut r v i)
    {x : Node} (hx : ∃ B ∈ (Reads.atCut r v i).node.fg.tree, B.root = x.root) :
    RunExtends r ⟨ep.genesisRoot, .pending⟩ x := by
  let L := Reads.atCut r v i
  let G := (Family.params L).toParams.genesisBlock (epbsAC (Family.params L)).genesisPayload
  obtain ⟨hr, hBound, _, _⟩ := AC.nodeChain_iff.mp (Family.nodeChain_atCut r v i)
  obtain ⟨_, _, hG, hAnc⟩ := Goldilocks.Store.accepted_tree _ _ _ _ hr
  have he : Extends ⟨L.node.fg.tree, G, ∅⟩ ⟨G.root, .pending⟩ x :=
    anchored_of_bound hAnc hBound hx
  refine ⟨G, honestBlocks_of_cut hv hi hG, ?_⟩
  clear hx
  induction he with
  | refl => exact .refl
  | tail _ edge ih =>
    obtain ⟨B, hB, hBr, h | ⟨hs, C, hC, hCr, hb⟩⟩ := edge
    · exact ih.tail ⟨B, honestBlocks_of_cut hv hi hB, hBr, Or.inl h⟩
    · exact ih.tail ⟨B, honestBlocks_of_cut hv hi hB, hBr,
        Or.inr ⟨hs, C, honestBlocks_of_cut hv hi hC, hCr, hb⟩⟩

private theorem run_extends_trans {r : (epbsSystem ep V).Run} {a b c : Node}
    (hab : RunExtends r a b) (hbc : RunExtends r b c) : RunExtends r a c := by
  obtain ⟨B, hB, hab⟩ := hab
  obtain ⟨C, _, hbc⟩ := hbc
  exact ⟨B, hB, hab.trans (show Extends ⟨HonestBlocks r, B, ∅⟩ b c from hbc)⟩

private theorem run_extends_total {r : (epbsSystem ep V).Run} {a b c : Node}
    (clean : CleanRun r)
    (ha : RunExtends r a c) (hb : RunExtends r b c) : CompatibleNodes r a b := by
  obtain ⟨B, hB, ha⟩ := ha
  obtain ⟨C, _, hb⟩ := hb
  let Φ : Frame (Fintype.card V) := ⟨HonestBlocks r, B, ∅⟩
  have unique : Relator.RightUnique (Function.swap (RefinedEdge Φ)) := by
    intro x u v hu hv
    obtain ⟨U, hU, hUr, hu | hu⟩ := hu
    · obtain ⟨W, _, hWr, hv | hv⟩ := hv
      · exact (Node.mk.injEq ..).mpr ⟨hUr.symm.trans (hu.2.1.symm.trans (hv.2.1.trans hWr)),
          hu.1.trans hv.1.symm⟩
      · exact (hu.2.2 hv.1).elim
    · obtain ⟨W, hW, hWr, hv | hv⟩ := hv
      · exact (hv.2.2 hu.1).elim
      · obtain ⟨_, X, hX, hXr, hUX⟩ := hu
        obtain ⟨_, Y, hY, hYr, hWY⟩ := hv
        have hpar : X.parent = Y.parent := congrArg (·.parent)
          (honestBlocks_same_header clean.1 clean.2 hX hY (hXr.trans hYr.symm))
        have hpay : X.acPayload.parentPayload = Y.acPayload.parentPayload := congrArg
          (fun D => D.acPayload.parentPayload)
          (honestBlocks_same_header clean.1 clean.2 hX hY (hXr.trans hYr.symm))
        have hr := Option.some.inj (hUX.1.symm.trans (hpar.trans hWY.1))
        have hs : u.status = v.status := by
          have hu := hUX.2.2
          have hv := hWY.2.2
          cases hsu : u.status <;> cases hsv : v.status <;> simp_all
        cases u; cases v
        exact (Node.mk.injEq ..).mpr ⟨hUr.symm.trans (hr.trans hWr), hs⟩
  have ht := (Relation.reflTransGen_swap.mpr (show Extends Φ a c from ha)).total_of_right_unique
    unique (Relation.reflTransGen_swap.mpr (show Extends Φ b c from hb))
  exact ht.elim (fun h => Or.inr ⟨B, hB, Relation.reflTransGen_swap.mp h⟩)
    (fun h => Or.inl ⟨B, hB, Relation.reflTransGen_swap.mp h⟩)

/-- Compare two confirmed reads through the events anchoring them, not through the
order of the read times. A genesis-anchored read also compares with every read. -/
theorem sleepy_read_agreement {r : (epbsSystem ep V).Run} (sleepy : SleepyLayer1 ep V)
    (clean : CleanRun r) (frames : AnchoredFrames r)
    (events : ∀ i x y, i ≤ r.2.events.length →
      EventWithin r i x → EventWithin r i y → CompatibleNodes r x y)
    {v w : V} {j k : Nat} (hv : HonestCut r v j) (hw : HonestCut r w k) :
    CompatibleNodes r (confirmedReadAtCut r v j) (confirmedReadAtCut r w k) := by
  have genesis (y : V) (i : Nat) (hy : HonestCut r y i) :
      RunExtends r ⟨ep.genesisRoot, .pending⟩ (confirmedReadAtCut r y i) :=
    genesis_extends_of_held clean.1 hy (sleepy.OutputProvenance r clean y i hy).1
  have anchor (y : V) (i : Nat) (hy : HonestCut r y i) :
      confirmedReadAtCut r y i = ⟨ep.genesisRoot, .pending⟩ ∨
      RunExtends r (confirmedReadAtCut r y i) ⟨ep.genesisRoot, .pending⟩ ∨
      ∃ x, EventWithin r r.2.events.length x ∧ RunExtends r (confirmedReadAtCut r y i) x := by
    have lift {x : Node} (hx : EventWithin r i x) : EventWithin r r.2.events.length x := by
      obtain ⟨z, n, p, hn, hh, he⟩ := hx
      exact ⟨z, n, p, hn.trans_le hy.1, hh, he⟩
    rcases (sleepy.OutputProvenance r clean y i hy).2 with (he | ⟨x, hx, he⟩) | he
    · exact Or.inl he
    · exact Or.inr (Or.inr ⟨x, lift hx, he⟩)
    · rcases (frames y i hy).1 with hF | ⟨x, hx, hF⟩
      · exact Or.inr (Or.inl (hF ▸ he))
      · exact Or.inr (Or.inr ⟨x, lift hx, run_extends_trans he hF⟩)
  rcases anchor v j hv with he | he | ⟨x, hx, hxe⟩
  · rw [he]; exact Or.inl (genesis w k hw)
  · exact Or.inl (run_extends_trans he (genesis w k hw))
  rcases anchor w k hw with he | he | ⟨y, hy, hye⟩
  · rw [he]; exact Or.inr (genesis v j hv)
  · exact Or.inr (run_extends_trans he (genesis v j hv))
  rcases events _ x y le_rfl hx hy with h | h
  · exact run_extends_total clean (run_extends_trans hxe h) hye
  · exact run_extends_total clean hxe (run_extends_trans hye h)

set_option backward.isDefEq.respectTransparency false in
/-- A run-wide refined ancestor of a held tip is also an ancestor in the reader's retained
headers. Follow the path backwards: a held child names a held parent, whose erased header
is identified in the collision-free run. -/
private theorem restrict_extends_to_retained {r : (epbsSystem ep V).Run} (clean : CleanRun r)
    {v : V} {i : Nat} (hi : HonestCut r v i) {a b : Node}
    (hb : ∃ B ∈ (Reads.atCut r v i).node.fg.tree, B.root = b.root)
    (h : RunExtends r a b) :
    let L := Reads.atCut r v i
    let Φ : Frame (Fintype.card V) := ⟨eraseBlock '' L.node.fg.tree, eraseBlock L.node.fg.F, ∅⟩
    Extends Φ a b ∧ ∃ A ∈ Φ.tree, A.root = a.root := by
  intro L Φ
  obtain ⟨W, _, h⟩ := h
  have hr := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r v i)).1
  have go : Extends Φ a b ∧ ∃ A ∈ L.node.fg.tree, A.root = a.root := by
    induction h with
    | refl => exact ⟨.refl, hb⟩
    | @tail x y _ edge ih =>
      obtain ⟨B, hB, hBr⟩ := hb
      obtain ⟨U, hU, hUr, hs | ⟨hp, X, hX, hXr, hUX⟩⟩ := edge
      · have hroot := hBr.trans (hs.2.1.trans hUr)
        obtain ⟨he, ha⟩ := ih ⟨B, hB, hroot⟩
        exact ⟨he.tail ⟨eraseBlock B, ⟨B, hB, rfl⟩, hroot,
          Or.inl ⟨hs.1, hBr.symm, hs.2.2⟩⟩, ha⟩
      · have hXeq := honestBlocks_same_header clean.1 clean.2 hX
          (honestBlocks_of_cut clean.1 hi hB) (hXr.trans hBr.symm)
        have hpar : B.parent = some U.root :=
          (congrArg (fun D => D.parent) hXeq).symm.trans hUX.1
        obtain ⟨P, hP, hPr⟩ := Store.parent_held hr hB hpar
        obtain ⟨he, ha⟩ := ih ⟨P, hP, hPr.trans hUr⟩
        have hUeq := honestBlocks_same_header clean.1 clean.2 hU
          (honestBlocks_of_cut clean.1 hi hP) hPr.symm
        have hbind : ChildBinds (eraseBlock P) (eraseBlock B) x.status := by
          rw [← hUeq, ← hXeq]
          exact hUX
        exact ⟨he.tail ⟨eraseBlock P, ⟨P, hP, rfl⟩, hPr.trans hUr,
          Or.inr ⟨hp, eraseBlock B, ⟨B, hB, rfl⟩, hBr, hbind⟩⟩, ha⟩
  obtain ⟨he, A, hA, hroot⟩ := go
  exact ⟨he, eraseBlock A, ⟨A, hA, rfl⟩, hroot⟩

/-- A proposal covered by the refined tip is in the actual confirmed read. -/
theorem confirmed_proposal_onChain (localRead : LocalReadPoint ep V)
    {r : (epbsSystem ep V).Run} (clean : CleanRun r) {i : Nat}
    {B : Beacon (Fintype.card V)} (proposal : Proposed ep r i B)
    {v : V} {t : Time} (ready : ReadyRead ep r v t)
    (he : RunExtends r ⟨B.root, .pending⟩ (confirmedRead r v t)) :
    ∃ status, OnChain ep r .confirmed v t B status := by
  let j := ((epbsSystem ep V).trace r).endCut t
  let L := Reads.atCut r v j
  let Φ : Frame (Fintype.card V) := ⟨eraseBlock '' L.node.fg.tree, eraseBlock L.node.fg.F, ∅⟩
  have hi := ready.honestEndCut
  obtain ⟨he, A, ⟨D, hD, rfl⟩, hDB⟩ := restrict_extends_to_retained clean hi
    (localRead.held r clean.1 v j hi) he
  obtain ⟨o, ho, item, hm, ha, heq⟩ := proposal.2
  have hg : B.root ≠ ep.genesisRoot := by
    rw [heq]
    change Wire.taggedRoot ep.genesisRoot (r.2.hash item) ≠ ep.genesisRoot
    unfold Wire.taggedRoot
    split <;> omega
  have hsend : r.2.releases (r.2.key B.proposer) o (evtTime r i) := by
    rw [proposed_time proposal]
    exact ⟨i, Or.inl proposal.1, ho⟩
  have hwire : WireProposal ep r B :=
    ⟨r.2.key B.proposer, evtTime r i, o, Or.inl hsend, o,
      by rw [Model.Obj.parts_eq]; exact List.mem_cons_self, item, hm, ha, heq⟩
  change (eraseBlock D).root = B.root at hDB
  have hident := Family.wire_proposal_unique r clean.1 clean.2
    (fg_wireProposal r v j ⟨D, hD, rfl⟩ (fun hg' => hg (hDB.symm.trans hg'))) hwire hDB
  have hhold : ∀ C ∈ Φ.tree, C ∈ L.node.ac.blocks.map Prod.fst := by
    rintro _ ⟨C, hC, rfl⟩
    exact eraseBlock_mem_retained r v j hC
  have he' : Extends Φ ⟨(eraseBlock D).root, .pending⟩ (confirmedReadAtCut r v j) := by
    rw [hDB]; exact he
  have hE := mem_refinedPath_of_extends hhold (Family.retained_headers r v j).2
    (show eraseBlock D ∈ Φ.tree from ⟨D, hD, rfl⟩) he'
  obtain ⟨status, _, hm⟩ := hE
  exact ⟨status, hident ▸ hm⟩

section LedgerPrefix
variable {n : Nat}

private theorem find_retained {xs : List (Beacon n)}
    (unique : ∀ B ∈ xs, ∀ C ∈ xs, B.root = C.root → B = C)
    {B : Beacon n} (hB : B ∈ xs) {test : Beacon n → Bool}
    (ht : test B = true) (hr : ∀ C, test C = true → C.root = B.root) : xs.find? test = some B := by
  cases he : xs.find? test with
  | none => exact (List.find?_eq_none.mp he B hB ht).elim
  | some C => exact congrArg some (unique _ (List.mem_of_find?_eq_some he) _ hB
      (hr _ (List.find?_some he)))

private abbrev smaller (xs : List (Beacon n)) (B : Beacon n) :=
  (xs.filter fun C => decide (C.slot ≤ B.slot)).length

private theorem smaller_lt {xs : List (Beacon n)} {B C : Beacon n} (hB : B ∈ xs)
    (hlt : C.slot < B.slot) : smaller xs C < smaller xs B := by
  have eq : ((xs.filter fun D => decide (D.slot ≤ B.slot)).filter
      fun D => decide (D.slot ≤ C.slot)) = xs.filter (fun D => decide (D.slot ≤ C.slot)) := by
    rw [List.filter_filter]
    congr 1
    funext D
    by_cases h : D.slot ≤ C.slot
    · simp [h, h.trans hlt.le]
    · simp [h]
  change (xs.filter _).length < (xs.filter _).length
  rw [← eq]
  exact List.length_filter_lt_length_iff_exists.mpr
    ⟨B, List.mem_filter.mpr ⟨hB, by simp⟩, by simp [Nat.not_le_of_lt hlt]⟩

/-- At a header held in both stores, parent lookup and its decoded status agree.
Only the status supplied at the tip itself may differ. -/
private theorem collect_common {xs ys : List (Beacon n)}
    (ux : ∀ B ∈ xs, ∀ C ∈ xs, B.root = C.root → B = C)
    (uy : ∀ B ∈ ys, ∀ C ∈ ys, B.root = C.root → B = C)
    (parents : ∀ B ∈ xs, B ∈ ys → ∀ p, B.parent = some p →
      ∃ C ∈ xs, C ∈ ys ∧ C.root = p ∧ C.slot < B.slot)
    {B : Beacon n} (hx : B ∈ xs) (hy : B ∈ ys)
    (i j : Nat) (hi : smaller xs B ≤ i) (hj : smaller ys B ≤ j) (s t : Status) :
    ∃ front, refinedPath.collect xs i ⟨B.root, s⟩ = front ++ [(B, s)] ∧
      refinedPath.collect ys j ⟨B.root, t⟩ = front ++ [(B, t)] := by
  induction i generalizing B j s t with
  | zero =>
    have hp : 0 < smaller xs B := List.length_pos_of_mem (by simp [hx] :
      B ∈ xs.filter (fun D => decide (D.slot ≤ B.slot)))
    omega
  | succ i ih =>
    cases j with
    | zero =>
      have hp : 0 < smaller ys B := List.length_pos_of_mem (by simp [hy] :
        B ∈ ys.filter (fun D => decide (D.slot ≤ B.slot)))
      omega
    | succ j =>
      have fx : xs.find? (fun D => D.root == B.root) = some B :=
        find_retained ux hx (by simp) (fun _ => beq_iff_eq.mp)
      have fy : ys.find? (fun D => D.root == B.root) = some B :=
        find_retained uy hy (by simp) (fun _ => beq_iff_eq.mp)
      simp only [refinedPath.collect, fx, fy]
      cases hp : B.parent with
      | none => exact ⟨[], by simp, by simp⟩
      | some p =>
        obtain ⟨C, hCx, hCy, hr, hlt⟩ := parents B hx hy p hp
        have findP (zs : List (Beacon n)) (uz : ∀ D ∈ zs, ∀ E ∈ zs, D.root = E.root → D = E)
            (hz : C ∈ zs) : zs.find? (fun D => D.root == p && decide (D.slot < B.slot)) = some C :=
          find_retained uz hz (by simp [hr, hlt]) (fun _ h => by
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
            exact h.1.trans hr.symm)
        simp only [Option.bind_some, findP xs ux hCx, findP ys uy hCy]
        have hix := smaller_lt hx hlt
        have hjy := smaller_lt hy hlt
        let u := if B.acPayload.parentPayload = some C.acPayload.bid.digest then
          Status.full else .empty
        obtain ⟨front, hfront, hfront'⟩ := ih hCx hCy j (by omega) (by omega) u u
        exact ⟨front ++ [(C, u)], by rw [hfront], by rw [hfront']⟩

private theorem flatMap_path_step {xs : List (Beacon n)} {Φ : Frame n}
    (unique : ∀ B ∈ xs, ∀ C ∈ xs, B.root = C.root → B = C)
    (parents : ∀ B ∈ xs, ∀ p, B.parent = some p →
      ∃ C ∈ xs, C.root = p ∧ C.slot < B.slot)
    (held : ∀ B ∈ Φ.tree, B ∈ xs)
    (txs : Beacon n × Status → List Tx)
    (pending : ∀ B s, txs (B, .pending) <+: txs (B, s))
    {a b : Node} (edge : RefinedEdge Φ a b) :
    (refinedPath xs a).flatMap txs <+: (refinedPath xs b).flatMap txs := by
  have par : ∀ B ∈ xs, B ∈ xs → ∀ p, B.parent = some p →
      ∃ C ∈ xs, C ∈ xs ∧ C.root = p ∧ C.slot < B.slot := by
    intro B hB _ p hp
    obtain ⟨C, hC, hr, hl⟩ := parents B hB p hp
    exact ⟨C, hC, hC, hr, hl⟩
  have count (B : Beacon n) : smaller xs B ≤ xs.length := List.filter_sublist.length_le
  obtain ⟨B, hB, hr, hsplit | ⟨_, C, hC, hc, hbind⟩⟩ := edge
  · have ea : a = ⟨B.root, .pending⟩ := Node.mk.injEq .. |>.mpr ⟨hr.symm, hsplit.1⟩
    have eb : b = ⟨B.root, b.status⟩ := Node.mk.injEq .. |>.mpr ⟨hsplit.2.1, rfl⟩
    obtain ⟨front, hleft, hright⟩ := collect_common unique unique par (held B hB) (held B hB)
      xs.length xs.length (count B) (count B) .pending b.status
    rw [ea, eb, refinedPath, refinedPath, hleft, hright, List.flatMap_append, List.flatMap_append]
    obtain ⟨suffix, h⟩ := pending B b.status
    refine ⟨suffix, ?_⟩
    simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
      using congrArg (front.flatMap txs ++ ·) h
  · have ea : a = ⟨B.root, a.status⟩ := Node.mk.injEq .. |>.mpr ⟨hr.symm, rfl⟩
    have eb : b = ⟨C.root, b.status⟩ := Node.mk.injEq .. |>.mpr ⟨hc.symm, rfl⟩
    have hpos := List.length_pos_of_mem (held C hC)
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    have hlt := smaller_lt (held C hC) hbind.2.1
    have hck := count C
    obtain ⟨front, hl, hr'⟩ := collect_common unique unique par (held B hB) (held B hB)
      xs.length k (count B) (by omega) a.status a.status
    have fC : xs.find? (fun D => D.root == C.root) = some C :=
      find_retained unique (held C hC) (by simp) (fun _ => beq_iff_eq.mp)
    have fB : xs.find? (fun D => D.root == B.root && decide (D.slot < C.slot)) = some B :=
      find_retained unique (held B hB) (by simp [hbind.2.1]) (fun _ h => by
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
        exact h.1)
    have hs : (if C.acPayload.parentPayload = some B.acPayload.bid.digest then
        Status.full else Status.empty) = a.status := by
      have h := hbind.2.2
      cases ht : a.status with
      | pending => simp only [ht] at h
      | full => simp only [ht] at h; simp [h]
      | empty => simp only [ht] at h; simp [h]
    change (refinedPath.collect xs xs.length a).flatMap txs <+:
      (refinedPath.collect xs xs.length b).flatMap txs
    rw [ea, hl, eb, hk, refinedPath.collect, fC]
    simp only [hbind.1, Option.bind_some, fB, hs]
    rw [hr']
    conv => rhs; rw [List.flatMap_append]
    exact List.prefix_append _ _

private theorem retained_parent (r : (epbsSystem ep V).Run) (v : V) (i : Nat)
    {B : Beacon (Fintype.card V)}
    (hB : B ∈ (Reads.atCut r v i).node.ac.blocks.map Prod.fst) {p : Nat}
    (hp : B.parent = some p) :
    ∃ C ∈ (Reads.atCut r v i).node.fg.tree, C.root = p ∧ C.slot < B.slot := by
  obtain ⟨D, hD, rfl⟩ := Family.retained_header_in_store r v i hB
  have hD' : D ∈ (Reads.atCut r v i).node.fg.tree := hD
  obtain ⟨hr, hb, -⟩ := AC.nodeChain_iff.mp (Family.nodeChain_atCut r v i)
  obtain ⟨P, hP, hPr⟩ := Store.parent_held hr hD' hp
  obtain ⟨_, hbind⟩ := boundTree_iff.mp hb D hD' P hP (hp.trans (congrArg some hPr).symm)
  exact ⟨P, hP, hPr, hbind.2.1⟩

private theorem retained_parent_common {r : (epbsSystem ep V).Run} (clean : CleanRun r)
    {v w : V} {j k : Nat} (hj : HonestCut r v j) (hk : HonestCut r w k) :
    let xs := (Reads.atCut r v j).node.ac.blocks.map Prod.fst
    let ys := (Reads.atCut r w k).node.ac.blocks.map Prod.fst
    ∀ B ∈ xs, B ∈ ys → ∀ p, B.parent = some p →
      ∃ C ∈ xs, C ∈ ys ∧ C.root = p ∧ C.slot < B.slot := by
  intro xs ys B hB hBw p hp
  obtain ⟨P, hP, hPr, hPlt⟩ := retained_parent r v j hB hp
  obtain ⟨Q, hQ, hQr, _⟩ := retained_parent r w k hBw hp
  have he := honestBlocks_same_header clean.1 clean.2 (honestBlocks_of_cut clean.1 hj hP)
    (honestBlocks_of_cut clean.1 hk hQ) (hPr.trans hQr.symm)
  exact ⟨eraseBlock P, eraseBlock_mem_retained r v j hP,
    he.symm ▸ eraseBlock_mem_retained r w k hQ, hPr, hPlt⟩

private theorem envelope_of_full_tip (r : (epbsSystem ep V).Run) (v : V) (i : Nat)
    {B : Beacon (Fintype.card V)}
    (hB : (Reads.atCut r v i).node.fg.blocks B.root = some B)
    (htip : confirmedReadAtCut r v i = ⟨B.root, .full⟩) :
    ∃ e, (Reads.atCut r v i).node.ac.holds e ∧ e.Binds B id := by
  let L := Reads.atCut r v i
  let Φ := Goldilocks.Node.frame L.node
  let H := AC.outputHead (Family.params L) L.node.ac Φ L.time
  have hext : Extends Φ ⟨B.root, .full⟩ H := by
    simp only [confirmedReadAtCut, AC.refinedTip, Confirmation.deepest] at htip
    split at htip
    · rename_i hex
      exact htip ▸ hex.choose_spec.1.2.2
    · have hstatus : Status.pending = Status.full := congrArg Node.status htip
      cases hstatus
  rcases hext.cases_head with he | ⟨_, ⟨D, hD, hr, hsplit | ⟨_, C, hC, _, hbind⟩⟩, -⟩
  · have hs : H.status = .full := (congrArg Node.status he).symm
    obtain ⟨D, hD, hr, hdom⟩ := outputHead_full_in_domain _ _ _ _ hs
    have hDs : L.node.fg.blocks D.root = some D := hD.1.1
    rw [show D.root = B.root from hr.trans (congrArg Node.root he).symm] at hDs
    obtain rfl := Option.some.inj (hDs.symm.trans hB)
    have hn (hp : H.status = .pending) : False := Status.noConfusion (hs.symm.trans hp)
    obtain ⟨E, hE, hEb, _⟩ := (hdom.resolve_left hn).1 hs
    exact ⟨E, hE, hEb⟩
  · cases hsplit.1
  · have hDs : L.node.fg.blocks D.root = some D := hD.1
    rw [show D.root = B.root from hr] at hDs
    obtain rfl := Option.some.inj (hDs.symm.trans hB)
    exact full_parent_envelope_atCut r v i hB hC.1 hbind

private theorem full_on_path {blocks : List (Beacon n)} {tip : Node} {B : Beacon n}
    (unique : ∀ D ∈ blocks, ∀ C ∈ blocks, D.root = C.root → D = C)
    (h : (B, .full) ∈ refinedPath blocks tip) :
    B ∈ blocks ∧ (tip = ⟨B.root, .full⟩ ∨ ∃ C ∈ blocks, ChildBinds B C .full) := by
  classical
  unfold refinedPath at h
  generalize blocks.length = k at h
  induction k generalizing tip with
  | zero => simp [refinedPath.collect] at h
  | succ k ih =>
    simp only [refinedPath.collect] at h
    split at h
    · simp at h
    rename_i C hC
    have last (he : (B, Status.full) = (C, tip.status)) :
        B ∈ blocks ∧ (tip = ⟨B.root, .full⟩ ∨ ∃ D ∈ blocks, ChildBinds B D .full) := by
      obtain ⟨rfl, hs⟩ := Prod.mk.inj he
      have hr : B.root = tip.root := by simpa using List.find?_some hC
      refine ⟨List.mem_of_find?_eq_some hC, Or.inl ?_⟩
      cases tip
      exact Node.mk.injEq .. |>.mpr ⟨hr.symm, hs.symm⟩
    cases hp : C.parent with
    | none =>
      simp only [hp, Option.bind_none, List.nil_append, List.mem_singleton] at h
      exact last h
    | some p =>
      simp only [hp, Option.bind_some] at h
      split at h
      · simp only [List.nil_append, List.mem_singleton] at h
        exact last h
      rename_i D hD
      simp only [List.mem_append, List.mem_singleton] at h
      rcases h with h | h
      · obtain ⟨hB, he | hbind⟩ := ih h
        · have hm := List.mem_of_find?_eq_some hD
          have hr : D.root = B.root := congrArg Node.root he
          obtain rfl := unique D hm B hB hr
          have htest := List.find?_some hD
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at htest
          have hs := congrArg Node.status he
          change (if _ then Status.full else Status.empty) = Status.full at hs
          split at hs
          · exact ⟨hB, Or.inr ⟨C, List.mem_of_find?_eq_some hC,
              hp.trans (congrArg some htest.1.symm), htest.2, by assumption⟩⟩
          · cases hs
        · exact ⟨hB, Or.inr hbind⟩
      · exact last h

private theorem envelope_of_path_full (r : (epbsSystem ep V).Run) (v : V) (i : Nat)
    {tip : Node} {B : Beacon (Fintype.card V)}
    (hB : (B, .full) ∈ refinedPath ((Reads.atCut r v i).node.ac.blocks.map Prod.fst) tip)
    (last : B ∈ (Reads.atCut r v i).node.ac.blocks.map Prod.fst → tip = ⟨B.root, .full⟩ →
      ∃ e, (Reads.atCut r v i).node.ac.holds e ∧ e.Binds B id) :
    ∃ e, (Reads.atCut r v i).node.ac.holds e ∧ e.Binds B id := by
  obtain ⟨hm, ht | ⟨C, hC, hbind⟩⟩ := full_on_path (Family.retained_headers r v i).2 hB
  · exact last hm ht
  · obtain ⟨D, hD, rfl⟩ := Family.retained_header_in_store r v i hm
    obtain ⟨E, hE, rfl⟩ := Family.retained_header_in_store r v i hC
    exact full_parent_envelope_atCut r v i (B := D) (C := E) hD hE hbind

private def canonicalTxs (x : Beacon n × Status) : List Tx :=
  if x.1.slot = 0 then [] else Blocks.decodeTxs x.1.input ++
    (if x.2 = .full then Blocks.decodeTxs x.1.acPayload.bid.digest else [])

private theorem out_eq_canonical (r : (epbsSystem ep V).Run) (v : V) (i : Nat) (o : Output)
    (last : ∀ B ∈ (Reads.atCut r v i).node.ac.blocks.map Prod.fst,
      (match o with
      | .confirmed => confirmedReadAtCut r v i
      | .finalized => ⟨(Reads.atCut r v i).node.fg.F.root, .pending⟩) = ⟨B.root, .full⟩ →
      ∃ e, (Reads.atCut r v i).node.ac.holds e ∧ e.Binds B id) :
    Family.out (Reads.atCut r v i) o =
      ((Family.chain (Reads.atCut r v i) o).flatMap canonicalTxs).eraseDups := by
  classical
  let L := Reads.atCut r v i
  rw [Family.out]
  congr 1
  apply List.flatMap_congr
  rintro ⟨B, s⟩ hm
  by_cases hs : s = .full
  · subst s
    let tip : Node := match o with
      | .confirmed => confirmedReadAtCut r v i
      | .finalized => ⟨L.node.fg.F.root, .pending⟩
    have hp : (B, .full) ∈ refinedPath (L.node.ac.blocks.map Prod.fst) tip := by
      cases o <;> exact hm
    obtain ⟨E, ⟨t, hE⟩, hb⟩ := envelope_of_path_full r v i hp (fun hm ht => by
      apply last B hm
      cases o <;> exact ht)
    have hsome : ∃ d, L.node.ac.envelopes.find? (fun e => decide (e.1.Binds B id)) = some d := by
      cases h : L.node.ac.envelopes.find? (fun e => decide (e.1.Binds B id)) with
      | some d => exact ⟨d, rfl⟩
      | none => exact (List.find?_eq_none.mp h (E, t) hE (by simp [hb])).elim
    obtain ⟨d, hd⟩ := hsome
    have htest := List.find?_some hd
    have hBd : d.1.Binds B id := of_decide_eq_true htest
    have hpay : d.1.payload = B.acPayload.bid.digest := hBd.2.2.2
    simp [L, canonicalTxs, hd, hpay]
  · simp [canonicalTxs, hs]

private theorem out_confirmed_eq (r : (epbsSystem ep V).Run) (v : V) (i : Nat) :
    Family.out (Reads.atCut r v i) .confirmed =
      ((Family.chain (Reads.atCut r v i) .confirmed).flatMap canonicalTxs).eraseDups := by
  apply out_eq_canonical
  intro B hB ht
  obtain ⟨D, hD, rfl⟩ := Family.retained_header_in_store r v i hB
  exact envelope_of_full_tip r v i (B := D) hD ht

private theorem out_finalized_eq (r : (epbsSystem ep V).Run) (v : V) (i : Nat) :
    Family.out (Reads.atCut r v i) .finalized =
      ((Family.chain (Reads.atCut r v i) .finalized).flatMap canonicalTxs).eraseDups := by
  apply out_eq_canonical
  intro B _ ht
  have hs : Status.pending = Status.full := congrArg Node.status ht
  cases hs

private theorem compare_retained_ledgers (r : (epbsSystem ep V).Run) (v w : V) (j k : Nat)
    {a b : Node} {A : Beacon (Fintype.card V)}
    (hx : A ∈ (Reads.atCut r v j).node.ac.blocks.map Prod.fst)
    (hy : A ∈ (Reads.atCut r w k).node.ac.blocks.map Prod.fst) (ha : A.root = a.root)
    (common : ∀ B ∈ (Reads.atCut r v j).node.ac.blocks.map Prod.fst,
      B ∈ (Reads.atCut r w k).node.ac.blocks.map Prod.fst → ∀ p, B.parent = some p →
      ∃ C ∈ (Reads.atCut r v j).node.ac.blocks.map Prod.fst,
        C ∈ (Reads.atCut r w k).node.ac.blocks.map Prod.fst ∧ C.root = p ∧ C.slot < B.slot)
    (he : Extends ⟨eraseBlock '' (Reads.atCut r w k).node.fg.tree,
      eraseBlock (Reads.atCut r w k).node.fg.F, ∅⟩ a b) :
    ((refinedPath ((Reads.atCut r v j).node.ac.blocks.map Prod.fst) a).flatMap
      canonicalTxs).eraseDups <+:
    ((refinedPath ((Reads.atCut r w k).node.ac.blocks.map Prod.fst) b).flatMap
      canonicalTxs).eraseDups := by
  let xs := (Reads.atCut r v j).node.ac.blocks.map Prod.fst
  let ys := (Reads.atCut r w k).node.ac.blocks.map Prod.fst
  let Φ : Frame (Fintype.card V) := ⟨eraseBlock '' (Reads.atCut r w k).node.fg.tree,
    eraseBlock (Reads.atCut r w k).node.fg.F, ∅⟩
  have ux := (Family.retained_headers r v j).2
  have uy := (Family.retained_headers r w k).2
  obtain ⟨front, hl, hr⟩ := collect_common ux uy common hx hy
    xs.length ys.length List.filter_sublist.length_le List.filter_sublist.length_le
    a.status a.status
  have eq : refinedPath xs a = refinedPath ys a := by
    have ea : a = ⟨A.root, a.status⟩ := (Node.mk.injEq ..).mpr ⟨ha.symm, rfl⟩
    rw [ea, refinedPath, refinedPath, hl, hr]
  have parents (B : Beacon (Fintype.card V)) (hB : B ∈ ys) (p : Nat) (hp : B.parent = some p) :
      ∃ Q ∈ ys, Q.root = p ∧ Q.slot < B.slot := by
    obtain ⟨Q, hQ, hQr, hlt⟩ := retained_parent r w k hB hp
    exact ⟨eraseBlock Q, eraseBlock_mem_retained r w k hQ, hQr, hlt⟩
  have held : ∀ B ∈ Φ.tree, B ∈ ys := by
    rintro _ ⟨Q, hQ, rfl⟩
    exact eraseBlock_mem_retained r w k hQ
  have pending (B : Beacon (Fintype.card V)) (s : Status) :
      canonicalTxs (B, .pending) <+: canonicalTxs (B, s) := by
    by_cases hz : B.slot = 0
    · simp [canonicalTxs, hz]
    · simp only [canonicalTxs, hz, ite_false, reduceCtorEq, List.append_nil]
      exact List.prefix_append _ _
  have step {x y : Node} (h : RefinedEdge Φ x y) :=
    flatMap_path_step uy parents held canonicalTxs pending h
  have extend {y : Node} (h : Extends Φ a y) :
      (refinedPath ys a).flatMap canonicalTxs <+: (refinedPath ys y).flatMap canonicalTxs := by
    induction h with
    | refl => exact List.prefix_rfl
    | tail _ h ih => exact ih.trans (step h)
  change ((refinedPath xs a).flatMap canonicalTxs).eraseDups <+:
    ((refinedPath ys b).flatMap canonicalTxs).eraseDups
  rw [eq]
  obtain ⟨suffix, hs⟩ := extend (show Extends Φ a b from he)
  rw [← hs, List.eraseDups_append]
  exact List.prefix_append _ _

/-- A refined extension of confirmed tips gives a prefix of actual ledger reads.
Readers may have different retained stores and different envelope receipt orders. -/
theorem confirmed_ledger_prefix (localRead : LocalReadPoint ep V) : ConfirmedLedgerPrefix ep V := by
  constructor
  intro r hv hc v w j k hj hk he
  have clean : CleanRun r := ⟨hv, hc⟩
  obtain ⟨he, _, ⟨D, hD, rfl⟩, hDa⟩ :=
    restrict_extends_to_retained clean hk (localRead.held r hv w k hk) he
  obtain ⟨C, hC, hCa⟩ := localRead.held r hv v j hj
  have same := honestBlocks_same_header hv hc (honestBlocks_of_cut hv hj hC)
    (honestBlocks_of_cut hv hk hD) (hCa.trans hDa.symm)
  rw [out_confirmed_eq, out_confirmed_eq]
  exact compare_retained_ledgers r v w j k (eraseBlock_mem_retained r v j hC)
    (same.symm ▸ eraseBlock_mem_retained r w k hD) hCa (retained_parent_common clean hj hk) he

theorem confirmed_ledger_prefix_at_times (localRead : LocalReadPoint ep V)
    (r : (epbsSystem ep V).Run) (x : V) (T : Time) (y : V) (t : Time)
    (hv : (epbsSystem ep V).Valid r) (hc : ¬ (epbsSystem ep V).Excuse r)
    (hx : ReadyRead ep r x T) (hy : ReadyRead ep r y t)
    (he : RunExtends r (confirmedRead r x T) (confirmedRead r y t)) :
    ((epbsSystem ep V).trace r).readAt .confirmed x T <+:
      ((epbsSystem ep V).trace r).readAt .confirmed y t :=
  (confirmed_ledger_prefix localRead).prefix r hv hc x y _ _ hx.honestEndCut hy.honestEndCut he

/-- Finalized reads use PENDING tips. A coherent super-tree identifies shared parents
without requiring a collision-free run or a confirmed read point. -/
theorem finalized_ledger_prefix (r : (epbsSystem ep V).Run) (v w : V) (i j : Nat)
    {T : Set (Beacon (Fintype.card V))} (coherent : Goldilocks.Coherent T)
    (left : (Reads.atCut r v i).node.fg.tree ⊆ T)
    (right : (Reads.atCut r w j).node.fg.tree ⊆ T)
    (held : (Reads.atCut r v i).node.fg.F ∈ (Reads.atCut r w j).node.fg.tree)
    (anc : Goldilocks.Anc (Reads.atCut r w j).node.fg.tree (Reads.atCut r v i).node.fg.F
      (Reads.atCut r w j).node.fg.F) :
    Family.out (Reads.atCut r v i) .finalized <+: Family.out (Reads.atCut r w j) .finalized := by
  let F := (Reads.atCut r v i).node.fg.F
  let S := (Reads.atCut r w j).node.fg
  let Φ : Frame (Fintype.card V) := ⟨eraseBlock '' S.tree, eraseBlock S.F, ∅⟩
  have hr := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r v i)).1
  have hF : F ∈ (Reads.atCut r v i).node.fg.tree :=
    (Goldilocks.Store.cache_invariants _ _ _ _ hr).1
  have hb := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r w j)).2.1
  have extend {B : Beacon (Fintype.card V)} (h : Goldilocks.Anc S.tree F B) :
      Extends Φ ⟨F.root, .pending⟩ ⟨B.root, .pending⟩ := by
    induction h with
    | refl => exact .refl
    | tail _ edge ih =>
      obtain ⟨hP, hC, hpar⟩ := edge
      obtain ⟨s, hs⟩ := boundTree_iff.mp hb _ hC _ hP hpar
      have hn : s ≠ .pending := by rintro rfl; exact hs.2.2
      have e₁ : RefinedEdge Φ ⟨_, .pending⟩ ⟨_, s⟩ :=
        ⟨eraseBlock _, ⟨_, hP, rfl⟩, rfl, Or.inl ⟨rfl, rfl, hn⟩⟩
      have e₂ : RefinedEdge Φ ⟨_, s⟩ ⟨_, .pending⟩ :=
        ⟨eraseBlock _, ⟨_, hP, rfl⟩, rfl,
          Or.inr ⟨rfl, eraseBlock _, ⟨_, hC, rfl⟩, rfl, hs⟩⟩
      exact (ih.tail e₁).tail e₂
  rw [out_finalized_eq, out_finalized_eq]
  apply compare_retained_ledgers r v w i j (eraseBlock_mem_retained r v i hF)
    (eraseBlock_mem_retained r w j held) rfl _ (extend anc)
  intro B hB hBw p hp
  obtain ⟨P, hP, hPr, hPlt⟩ := retained_parent r v i hB hp
  obtain ⟨Q, hQ, hQr, _⟩ := retained_parent r w j hBw hp
  obtain rfl := coherent.1 (left hP) (right hQ) (hPr.trans hQr.symm)
  exact ⟨eraseBlock P, eraseBlock_mem_retained r v i hP,
    eraseBlock_mem_retained r w j hQ, hPr, hPlt⟩

end LedgerPrefix

namespace Correct

set_option backward.isDefEq.respectTransparency false in
theorem sleepySafe_of_readPoint (service : RegimeService ep V) (sleepy : SleepyLayer1 ep V)
    (localRead : LocalReadPoint ep V) : SleepySafe ep V := by
  intro cap out hcap hout r hv hs
  have prefix_of_extends := confirmed_ledger_prefix localRead
  by_cases hc : (epbsSystem ep V).Excuse r
  · exact Or.inr hc
  left
  have ho : out = .confirmed := by
    rcases hcap with rfl | rfl <;> exact (Option.some.inj hout).symm
  subst out
  have run : SleepyRun r := ⟨⟨hv.1, hc⟩, hv.2, hs⟩
  have frames := sleepy.frames r run
  have sync := service.sleepy r hv.1 hc hv.2 hs
  constructor
  · intro v w j k hj hk hv' hw'
    exact (sleepy_read_agreement sleepy run.1 frames (sleepy.EventSafety r run sync frames)
      ⟨hj.1, hv'.1⟩ ⟨hk.1, hw'.1⟩).imp
      (prefix_of_extends.prefix r hv.1 hc v w j k ⟨hj.1, hv'.1⟩ ⟨hk.1, hw'.1⟩)
      (prefix_of_extends.prefix r hv.1 hc w v k j ⟨hk.1, hw'.1⟩ ⟨hj.1, hv'.1⟩)
  · intro v j k hj hjk hk hv' hw'
    exact prefix_of_extends.prefix r hv.1 hc v v j k ⟨hj.1, hv'.1⟩ ⟨hk.1, hw'.1⟩
      (sleepy.Extension r run sync frames v j k hjk ⟨hj.1, hv'⟩ ⟨hk.1, hw'⟩)

end Correct
end Consensus.EpbsGoldilocks

end
