module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.MergedSplit
public import ConsensusLeanTest.EpbsGoldilocks.Singleton.Frames
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.AC.Interface

public section

namespace Consensus.EpbsGoldilocks.Singleton

open Goldilocks

noncomputable abbrev fullChild : Blk :=
  {G1 with root := 1, parent := some 0, slot := 1, acPayload := {G1.acPayload with
    parentPayload := some G1.acPayload.bid.digest, bid := {G1.acPayload.bid with slot := 1}}}

noncomputable abbrev oneFrame : Frame sp1.n := ⟨{fullChild,G1}, G1, {fullChild}⟩

private theorem singleton_frame_ok (B : Blk) (hp : B.parent ≠ some B.root) :
    FrameOK (⟨{B}, B, {B}⟩ : Frame sp1.n) := by
  refine ⟨Set.finite_singleton _, ⟨?_, ?_⟩, ⟨by simp, ?_⟩, Set.Subset.rfl⟩
  · intro X hX Y hY _
    rw [Set.mem_singleton_iff.mp hX, Set.mem_singleton_iff.mp hY]
  · intro X hX Y hY h
    rw [Set.mem_singleton_iff.mp hX, Set.mem_singleton_iff.mp hY] at h
    exact (hp h).elim
  · intro X hX
    rw [Set.mem_singleton_iff.mp hX]
    exact .refl

private theorem reachable_after_block {P : Goldilocks.Params} {FGP : Type}
    (a : ACInterface P FGP)
    (i : Fin P.n) (U : Set a.Blk) (Φ₀ Φ : a.Frm) (B : a.Blk) (t : Time)
    (hi : a.InitialFrame Φ₀) (hin : a.FrameIn U Φ₀) (ht : 0 ≤ t)
    (hc : a.CallOK U Φ₀ t (.block B) Φ) :
    a.ReachableAt i U (a.step i a.initial Φ t (.block B)).1 Φ t :=
  .step (.block B) (.init Φ₀ hi hin) ht hc

private theorem lawful_child (t : Time) (ht : fullChild.slot ≤ sp1.toParams.slotOf t) :
    let Φ₀ : Frame sp1.n := ⟨{G1},G1,{G1}⟩
    Coherent oneFrame.tree ∧ ac1.InitialFrame Φ₀ ∧ ac1.FrameIn oneFrame.tree Φ₀ ∧
      ac1.CallOK oneFrame.tree Φ₀ t (.block fullChild) oneFrame := by
  classical
  let B := fullChild
  let U : Set Blk := {B, G1}
  let Φ₀ : Frame sp1.n := ⟨{G1}, G1, {G1}⟩
  let Φ : Frame sp1.n := ⟨U, G1, {B}⟩
  have hr : B.root ≠ G1.root := by decide
  have hb : B ≠ G1 := fun e => hr (congrArg Block.root e)
  have hp : B.parent = some G1.root := rfl
  have hpg : G1.parent = none := rfl
  have hpb : B.parent ≠ some B.root := by decide
  have hs : G1.slot < B.slot := by decide
  have mem {X : Blk} (h : X ∈ U) : X = B ∨ X = G1 := by simpa [U] using h
  have hU : Coherent U := by
    refine ⟨?_, ?_⟩
    · intro X hX Y hY h
      rcases mem hX with rfl | rfl <;> rcases mem hY with rfl | rfl
      · rfl
      · exact (hr h).elim
      · exact (hr h.symm).elim
      · rfl
    · intro X hX Y hY h
      rcases mem hX with rfl | rfl <;> rcases mem hY with rfl | rfl
      · exact (hpb h).elim
      · simp [hpg] at h
      · exact hs
      · simp [hpg] at h
  have hG : G1 ∈ U := Set.mem_insert_of_mem _ (Set.mem_singleton _)
  have hB : B ∈ U := Set.mem_insert _ _
  have hGB : Φ.Anc G1 B := .single ⟨hG, hB, hp⟩
  have rooted (X : Blk) (hx : X ∈ U) : Φ.Anc G1 X := by
    rcases mem hx with rfl | rfl
    · exact hGB
    · exact .refl
  have hinit : ac1.InitialFrame Φ₀ := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hinitIn : ac1.FrameIn U Φ₀ := ⟨singleton_frame_ok _ (by simp [hpg]), fun _ h =>
    (Set.mem_singleton_iff.mp h).symm ▸ hG⟩
  have hstep : FrameStep Φ₀ B Φ := by
    refine ⟨fun h => hb (Set.mem_singleton_iff.mp h), ⟨G1, Set.mem_singleton _, hp⟩,
      .refl, hGB, ?_⟩
    exact Set.Subset.antisymm (fun X h => ⟨h, rooted X h⟩) (fun _ h => h.1)
  exact ⟨hU,hinit,hinitIn,
    ⟨⟨⟨(Set.finite_singleton G1).insert B, hU, ⟨hG, rooted⟩, fun _ h =>
      (Set.mem_singleton_iff.mp h).symm ▸ hB⟩, Set.Subset.rfl⟩, hstep, ⟨rfl, rfl⟩, ht⟩⟩

/-- A clean FULL-binding header without its parent envelope can leave the proposal at a
nonviable head. This call is reachable only at the abstract interface: Family defers it. -/
theorem reqHeads_clean_rejection : ¬ ac1.ReqHeads := by
  classical
  let B := fullChild
  let U := oneFrame.tree
  let Φ₀ : Frame sp1.n := ⟨{G1}, G1, {G1}⟩
  let Φ := oneFrame
  have hr : B.root ≠ G1.root := by decide
  have hb : B ≠ G1 := fun e => hr (congrArg Block.root e)
  have mem {X : Blk} (h : X ∈ U) : X = B ∨ X = G1 := by simpa [U, oneFrame] using h
  have hG : G1 ∈ U := Set.mem_insert_of_mem _ (Set.mem_singleton _)
  have hB : B ∈ U := Set.mem_insert _ _
  have hGB : Φ.Anc G1 B := .single ⟨hG, hB, rfl⟩
  obtain ⟨hU,hinit,hinitIn,hcall⟩ := lawful_child 7 (by decide)
  have herase : eraseFrame Φ = Φ := by
    have htree : eraseBlock '' U = U := by
      change eraseBlock '' insert B {G1} = _
      rw [Set.image_insert_eq, Set.image_singleton]; rfl
    change (⟨eraseBlock '' U, eraseBlock G1, eraseBlock '' {B}⟩ : Frame sp1.n) = _
    rw [htree, Set.image_singleton]; rfl
  let i : Fin sp1.n := ⟨0, sp1.toParams.hn⟩
  let s := (ac1.step i ac1.initial Φ 7 (.block B)).1
  have hreach : ac1.ReachableAt i U s Φ 7 :=
    reachable_after_block ac1 i U Φ₀ Φ B 7 hinit hinitIn (by decide) hcall
  have hread : (eraseState s).locks = [] ∧ (eraseState s).envelopes = [] ∧
      (eraseState s).restartTime = ⊥ := by
    change let A := eraseState ac1.initial
      let U' := if ∃ C u, (C,u) ∈ A.blocks ∧ C.root = (eraseBlock B).root then A else
        {A with blocks := (eraseBlock B, (7 : Time)) :: A.blocks}
      let T := (AC.tryHead sp1 (AC.optimistic sp1 U' (eraseFrame Φ) 7) (eraseFrame Φ) 7 i).1
      T.locks = [] ∧ T.envelopes = [] ∧ T.restartTime = ⊥
    dsimp only
    rw [show ∀ A Ψ, AC.tryHead sp1 A Ψ 7 i = (A, []) by
      intro A Ψ; unfold AC.tryHead; dsimp only
      exact ite_eq_left (Or.inr (Or.inr (by decide)))]
    rw [show ∀ A Ψ, AC.optimistic sp1 A Ψ 7 = A by
      intro A Ψ; unfold AC.optimistic Confirmation.optimisticSelect; dsimp only
      have h : ¬ (AC.joined sp1 A 7 ∧ 0 < sp1.slot 7 ∧ 7 < sp1.ts (sp1.slot 7) + 2 * sp1.Δ) :=
        fun h => (by decide : ¬ (7 < sp1.ts (sp1.slot 7) + 2 * sp1.Δ)) h.2.2
      rw [ite_eq_right h, ite_eq_right h]]
    split <;> exact ⟨rfl, rfl, rfl⟩
  let A := eraseState s
  have ha : AC.anchor sp1 (AC.unlock sp1 A Φ 8 (AC.views sp1 A Φ 8 true) 1) Φ 8 =
      ⟨G1.root, .pending⟩ := by
    have live_empty (T : State sp1.n) (hl : T.locks = []) : AC.live sp1 T Φ 8 = [] := by
      unfold AC.live; rw [hl]; rfl
    unfold AC.anchor Confirmation.deepest
    rw [live_empty _ (by unfold AC.unlock; dsimp only; rw [live_empty A hread.1]; rfl)]
    simp [Φ]
  have hlookup (x : Node) (hx : x.root = G1.root) : AC.beacon sp1 Φ x = G1 := by
    unfold AC.beacon
    split
    next h =>
      rcases mem h.choose_spec.1 with hB' | hG'
      · exact (hr ((congrArg Block.root hB').symm.trans (h.choose_spec.2.trans hx))).elim
      · exact hG'
    next => rfl
  have hwalk : (AC.walk sp1 A Φ 8 true).2.2 = ⟨G1, G1, U⟩ := by
    unfold AC.walk
    dsimp only
    simp only [Bool.false_eq_true, ite_false, true_or, ite_true]
    rw [show sp1.slot 8 - 1 = 1 by decide, ha]
    rw [hlookup ⟨G1.root, .pending⟩ rfl]
    congr 1
    apply hlookup
    generalize AC.views sp1 A Φ 8 true = V
    generalize Φ.tree.ncard = fuel
    have hn (D : Blk) (hm : D ∈ Φ.tree) {st : Status} (hs : st ≠ .full) : ¬ ChildBinds G1 D st := by
      rcases mem hm with rfl | rfl
      · cases st <;> simp_all [ChildBinds, B, fullChild]
      · exact fun h => (lt_irrefl _) h.2.1
    have hc : chooseStatus Φ ⟨G1.root, .pending⟩ (sp1.slot 8) G1 V
        (AC.splitCount sp1 A Φ (sp1.slot 8) true G1)
        (fun x => (AC.domain sp1 A Φ Φ.tree x ∧ True ∨ x.root = G1.root ∧ x.status ≠ .pending ∧
          G1 ∉ Goldilocks.Frame.viableTree Φ Φ.tree ∧ AC.domain sp1 A Φ Φ.tree x) ∧ True)
        A.holds id ≠ .full := by
      intro h
      obtain ⟨C, _, hc⟩ := (chooseStatus_full_mem_domain h).1.elim (·.1) (·.2.2.2)
      obtain ⟨E, ⟨t, ht⟩, _, _⟩ := (hc.2.resolve_left (by decide)).1 rfl
      rw [show A.envelopes = [] from hread.2.1] at ht
      exact List.not_mem_nil ht
    cases fuel <;> simp only [headWalk, ↓reduceIte]
    rw [dite_eq_right]
    rintro ⟨D, ⟨hm, _, hb, _⟩, _⟩
    exact hn D hm hc hb
  have hj : AC.joined sp1 A 8 := by unfold AC.joined; rw [hread.2.2]; exact bot_le
  have hproposal : ∃ p, (ac1.proposal s Φ (sp1.toParams.slotTime 2)).2 = some (⟨G1, G1, U⟩, p) := by
    change ∃ p, (AC.proposal sp1 A (eraseFrame Φ) 8).2 = _
    rw [herase]; unfold AC.proposal; rw [ite_eq_right (not_not_intro hj)]
    dsimp only; rw [hwalk]; exact ⟨_, rfl⟩
  obtain ⟨p, hp⟩ := hproposal
  intro ho
  have hok := (ho i U hU s Φ 7 hreach).1 2 (by decide) _ p hp
  exact hb.symm (Set.mem_singleton_iff.mp (hok.2 ⟨hG, .refl, B, hB, Set.mem_singleton _, hGB⟩))

noncomputable abbrev genesisEnv : Envelope sp1.n :=
  ⟨G1.acPayload.bid.builder, G1.slot, G1.root, G1.acPayload.bid.digest⟩

/-- Genesis has no payload: a delivered envelope for the genesis root, even one signed by
genesis's builder, is not held, and receipt leaves the state unchanged. -/
theorem genesisEnv_not_held (A : State sp1.n) (t : Time) :
    AC.receive sp1 A t (.envelope genesisEnv) = A ∧
      ¬ (AC.receive sp1 (eraseState ac1.initial) t (.envelope genesisEnv)).holds genesisEnv := by
  have hr : ∀ B : State sp1.n, AC.receive sp1 B t (.envelope genesisEnv) = B := fun B => by
    simp only [AC.receive]
    exact ite_eq_left (Or.inr rfl)
  refine ⟨hr A, ?_⟩
  rw [hr]
  rintro ⟨_, h⟩
  cases h

/-! The FULL-binding tie below a non-genesis parent: `midBlk` (slot `1`) binds genesis EMPTY,
its envelope `midEnv` is delivered, and `fullGrand` (slot `2`) binds `midBlk` FULL. -/

noncomputable abbrev midBlk : Blk :=
  {G1 with root := 1, parent := some 0, slot := 1, acPayload := {G1.acPayload with
    bid := {G1.acPayload.bid with slot := 1}}}

noncomputable abbrev fullGrand : Blk :=
  {G1 with root := 2, parent := some 1, slot := 2, acPayload := {G1.acPayload with
    parentPayload := some midBlk.acPayload.bid.digest, bid := {G1.acPayload.bid with slot := 2}}}

noncomputable abbrev midFrame : Frame sp1.n := ⟨{midBlk, G1}, G1, {midBlk}⟩

noncomputable abbrev twoFrame : Frame sp1.n := ⟨{fullGrand, midBlk, G1}, G1, {fullGrand}⟩

noncomputable abbrev midEnv : Envelope sp1.n :=
  ⟨midBlk.acPayload.bid.builder, midBlk.slot, midBlk.root, midBlk.acPayload.bid.digest⟩

private theorem ne_of_root {B C : Blk} (h : B.root ≠ C.root) : B ≠ C :=
  fun e => h (congrArg Block.root e)

private theorem mem2G : G1 ∈ twoFrame.tree :=
  Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
private theorem mem2M : midBlk ∈ twoFrame.tree := Set.mem_insert_of_mem _ (Set.mem_insert _ _)
private theorem mem2F : fullGrand ∈ twoFrame.tree := Set.mem_insert _ _
private theorem memMG : G1 ∈ midFrame.tree := Set.mem_insert_of_mem _ (Set.mem_singleton _)
private theorem memMM : midBlk ∈ midFrame.tree := Set.mem_insert _ _

private theorem member_mid {B : Blk} (h : B ∈ midFrame.tree) : B = midBlk ∨ B = G1 := by
  simpa [midFrame] using h

private theorem member_two {B : Blk} (h : B ∈ twoFrame.tree) :
    B = fullGrand ∨ B = midBlk ∨ B = G1 := by
  simpa [twoFrame] using h

private theorem erase_two : eraseFrame twoFrame = twoFrame := by
  unfold twoFrame eraseFrame
  rw [Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton, Set.image_singleton]; rfl

private theorem coherent_mid : Coherent midFrame.tree := by
  refine ⟨fun X hX Y hY h => ?_, fun X hX Y hY h => ?_⟩
  · rcases member_mid hX with rfl | rfl <;> rcases member_mid hY with rfl | rfl <;>
      first | rfl | exact absurd h (by decide)
  · rcases member_mid hX with rfl | rfl <;> rcases member_mid hY with rfl | rfl <;>
      first | decide | exact absurd h (by decide)

private theorem coherent_two : Coherent twoFrame.tree := by
  refine ⟨fun X hX Y hY h => ?_, fun X hX Y hY h => ?_⟩
  · rcases member_two hX with rfl | rfl | rfl <;> rcases member_two hY with rfl | rfl | rfl <;>
      first | rfl | exact absurd h (by decide)
  · rcases member_two hX with rfl | rfl | rfl <;> rcases member_two hY with rfl | rfl | rfl <;>
      first | decide | exact absurd h (by decide)

private theorem lawful_mid (t : Time) (ht : 2 ≤ sp1.toParams.slotOf t) :
    let Φ₀ : Frame sp1.n := ⟨{G1}, G1, {G1}⟩
    ac1.InitialFrame Φ₀ ∧ ac1.FrameIn twoFrame.tree Φ₀ ∧
      ac1.CallOK twoFrame.tree Φ₀ t (.block midBlk) midFrame ∧
      ac1.CallOK twoFrame.tree midFrame t (.message (.envelope midEnv)) midFrame ∧
      ac1.CallOK twoFrame.tree midFrame t (.block fullGrand) twoFrame := by
  classical
  intro Φ₀
  have hpg : G1.parent = none := rfl
  have h1 : midBlk.slot ≤ sp1.toParams.slotOf t := le_trans (by decide) ht
  have hG2 : G1 ∈ twoFrame.tree := mem2G
  have hM2 : midBlk ∈ twoFrame.tree := mem2M
  have hF2 : fullGrand ∈ twoFrame.tree := mem2F
  have hGM : midFrame.Anc G1 midBlk := .single ⟨memMG, memMM, rfl⟩
  have rootedM (X : Blk) (hx : X ∈ midFrame.tree) : midFrame.Anc G1 X := by
    rcases member_mid hx with rfl | rfl
    · exact hGM
    · exact .refl
  have hGM2 : twoFrame.Anc G1 midBlk := .single ⟨hG2, hM2, rfl⟩
  have hGF2 : twoFrame.Anc G1 fullGrand := hGM2.tail ⟨hM2, hF2, rfl⟩
  have rooted2 (X : Blk) (hx : X ∈ twoFrame.tree) : twoFrame.Anc G1 X := by
    rcases member_two hx with rfl | rfl | rfl
    · exact hGF2
    · exact hGM2
    · exact .refl
  have hinit : ac1.InitialFrame Φ₀ := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hinitIn : ac1.FrameIn twoFrame.tree Φ₀ := ⟨singleton_frame_ok _ (by simp [hpg]),
    fun _ h => (Set.mem_singleton_iff.mp h).symm ▸ hG2⟩
  have hmidOK : ac1.FrameIn twoFrame.tree midFrame :=
    ⟨⟨(Set.finite_singleton G1).insert midBlk, coherent_mid, ⟨memMG, rootedM⟩,
      fun _ h => (Set.mem_singleton_iff.mp h).symm ▸ memMM⟩,
      fun X h => by rcases member_mid h with rfl | rfl; exacts [mem2M, mem2G]⟩
  have htwoOK : ac1.FrameIn twoFrame.tree twoFrame :=
    ⟨⟨((Set.finite_singleton G1).insert midBlk).insert fullGrand, coherent_two,
      ⟨hG2, rooted2⟩, fun _ h => (Set.mem_singleton_iff.mp h).symm ▸ hF2⟩, Set.Subset.rfl⟩
  have hstep1 : FrameStep Φ₀ midBlk midFrame := by
    refine ⟨fun h => ne_of_root (by decide) (Set.mem_singleton_iff.mp h),
      ⟨G1, Set.mem_singleton _, rfl⟩, .refl, hGM, ?_⟩
    exact Set.Subset.antisymm (fun X h => ⟨h, rootedM X h⟩) (fun _ h => h.1)
  have hstep2 : FrameStep midFrame fullGrand twoFrame := by
    refine ⟨fun h => by rcases member_mid h with h | h <;> exact ne_of_root (by decide) h,
      ⟨midBlk, memMM, rfl⟩, .refl, hGF2, ?_⟩
    exact Set.Subset.antisymm (fun X h => ⟨h, rooted2 X h⟩) (fun _ h => h.1)
  exact ⟨hinit, hinitIn, ⟨hmidOK, hstep1, ⟨rfl, rfl⟩, h1⟩, ⟨hmidOK, rfl, trivial⟩,
    ⟨htwoOK, hstep2, ⟨rfl, rfl⟩, ht⟩⟩

private theorem tryHead_late (A : State sp1.n) (Ψ : Frame sp1.n) (i : Fin sp1.n) :
    AC.tryHead sp1 A Ψ 10 i = (A, []) := by
  unfold AC.tryHead; dsimp only
  exact ite_eq_left (Or.inr (Or.inr (by decide)))

private theorem optimistic_late (A : State sp1.n) (Ψ : Frame sp1.n) :
    AC.optimistic sp1 A Ψ 10 = A := by
  unfold AC.optimistic Confirmation.optimisticSelect; dsimp only
  have h : ¬ (AC.joined sp1 A 10 ∧ 0 < sp1.slot 10 ∧ 10 < sp1.ts (sp1.slot 10) + 2 * sp1.Δ) :=
    fun h => (by decide : ¬ (10 < sp1.ts (sp1.slot 10) + 2 * sp1.Δ)) h.2.2
  rw [ite_eq_right h, ite_eq_right h]

/-- Even after delivery of the exact parent envelope, a same-time proposal cannot traverse the
only viable child's FULL binding: the walk crosses genesis EMPTY to the slot-`1` parent, which
stops PENDING without a sample, and its header binds EMPTY. -/
theorem fullHeld_direct_tie_nonviable :
    let i := G1.proposer
    let M₁ := (ac1.step i ac1.initial midFrame 10 (.block midBlk)).1
    let M₂ := (ac1.step i M₁ midFrame 10 (.message (.envelope midEnv))).1
    let S := (ac1.step i M₂ twoFrame 10 (.block fullGrand)).1
    ac1.ReachableAt i twoFrame.tree S twoFrame 10 ∧ FullHeld S.holds id midBlk ∧ S.heads = [] ∧
      ∃ d p, (ac1.proposal S twoFrame 10).2 = some (d,p) ∧
      d.head = midBlk ∧ p.parentPayload = none ∧ d.start ∈ twoFrame.viableTree d.dom ∧
      d.head ∉ twoFrame.viableHeads := by
  classical
  intro i M₁ M₂ S
  obtain ⟨hi, hin, hc1, hc2, hc3⟩ := lawful_mid 10 (by decide)
  have hr1 : ac1.ReachableAt i twoFrame.tree M₁ midFrame 10 :=
    ACInterface.ReachableAtFrom.step (A := ac1) (.block midBlk)
      (.init (⟨{G1}, G1, {G1}⟩ : Frame sp1.n) hi hin) (by decide) hc1
  have hr2 : ac1.ReachableAt i twoFrame.tree M₂ midFrame 10 :=
    ACInterface.ReachableAtFrom.step (A := ac1) (.message (Message.envelope midEnv)) hr1 le_rfl
      hc2
  refine ⟨ACInterface.ReachableAtFrom.step (A := ac1) (.block fullGrand) hr2 le_rfl hc3, ?_⟩
  -- each call at time `10` is past the voting deadline and the optimistic window
  have blockCall (A : ac1.State) (Ψ : ac1.Frm) (B : ac1.Blk) :
      (ac1.step i A Ψ 10 (.block B)).1 =
        if ∃ C u, (C,u) ∈ (eraseState A).blocks ∧ C.root = (eraseBlock B).root then eraseState A
        else {eraseState A with blocks := (eraseBlock B, 10) :: (eraseState A).blocks} := by
    change (AC.tryHead sp1 (AC.optimistic sp1 _ (eraseFrame Ψ) 10) (eraseFrame Ψ) 10 i).1 = _
    rw [tryHead_late, optimistic_late]
  have msgCall (A : ac1.State) (Ψ : ac1.Frm) (m : Message sp1.n) :
      (ac1.step i A Ψ 10 (.message m)).1 = AC.receive sp1 (eraseState A) 10 m := by
    change (AC.tryHead sp1 (AC.optimistic sp1 _ (eraseFrame Ψ) 10) (eraseFrame Ψ) 10 i).1 = _
    rw [tryHead_late, optimistic_late]
  have h1 : M₁.locks = [] ∧ M₁.heads = [] ∧ M₁.envelopes = [] ∧ M₁.observations = [] ∧
      M₁.restartTime = ⊥ := by
    rw [show M₁ = _ from blockCall ac1.initial midFrame midBlk]
    split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have h2 : M₂.locks = [] ∧ M₂.heads = [] ∧ M₂.envelopes = [(midEnv, 10)] ∧
      M₂.observations = [] ∧ M₂.restartTime = ⊥ := by
    rw [show M₂ = _ from msgCall M₁ midFrame (.envelope midEnv)]
    have hn : ¬ ((eraseState M₁).holds midEnv ∨ midEnv.root = sp1.genesisRoot) := by
      rintro (⟨_, h⟩ | h)
      · change _ ∈ M₁.envelopes at h; rw [h1.2.2.1] at h; cases h
      · exact absurd h (by decide)
    simp only [AC.receive, hn, ite_false]
    exact ⟨h1.1, h1.2.1, by change (midEnv, (10 : Time)) :: M₁.envelopes = _; rw [h1.2.2.1],
      h1.2.2.2.1, h1.2.2.2.2⟩
  have hs : S.locks = [] ∧ S.heads = [] ∧ S.envelopes = [(midEnv, 10)] ∧
      S.observations = [] ∧ S.restartTime = ⊥ := by
    rw [show S = _ from blockCall M₂ twoFrame fullGrand]
    split <;> exact h2
  refine ⟨⟨midEnv, ⟨10, hs.2.2.1 ▸ List.mem_cons_self⟩, rfl, rfl, rfl, rfl⟩, hs.2.1, ?_⟩
  let T := eraseState S
  have hl : T.locks = [] := hs.1
  have ho : T.observations = [] := hs.2.2.2.1
  have hj : AC.joined sp1 T 10 := by
    have ht : T.restartTime = ⊥ := hs.2.2.2.2
    unfold AC.joined; rw [ht]; exact bot_le
  let V := AC.views sp1 T twoFrame 10 true
  have ha : AC.anchor sp1 (AC.unlock sp1 T twoFrame 10 V 1) twoFrame 10 =
      ⟨G1.root,.pending⟩ := by
    simp [AC.anchor, AC.live, AC.unlock, hl, Confirmation.deepest, twoFrame]
  have hg (x : Node) (hx : x.root = G1.root) : AC.beacon sp1 twoFrame x = G1 := by
    unfold AC.beacon; split
    next h => rcases member_two h.choose_spec.1 with h' | h' | h'
              · exact absurd ((congrArg Block.root h').symm.trans (h.choose_spec.2.trans hx))
                  (by decide)
              · exact absurd ((congrArg Block.root h').symm.trans (h.choose_spec.2.trans hx))
                  (by decide)
              · exact h'
    next => rfl
  have hm (x : Node) (hx : x.root = midBlk.root) : AC.beacon sp1 twoFrame x = midBlk := by
    unfold AC.beacon; split
    next h => rcases member_two h.choose_spec.1 with h' | h' | h'
              · exact absurd ((congrArg Block.root h').symm.trans (h.choose_spec.2.trans hx))
                  (by decide)
              · exact h'
              · exact absurd ((congrArg Block.root h').symm.trans (h.choose_spec.2.trans hx))
                  (by decide)
    next h => exact absurd ⟨midBlk, mem2M, hx.symm⟩ h
  have hG2 : G1 ∈ twoFrame.tree := mem2G
  have hM2 : midBlk ∈ twoFrame.tree := mem2M
  have hF2 : fullGrand ∈ twoFrame.tree := mem2F
  have aMF : twoFrame.Anc midBlk fullGrand := .single ⟨hM2, hF2, rfl⟩
  have aGM : twoFrame.Anc G1 midBlk := .single ⟨hG2, hM2, rfl⟩
  have vG : G1 ∈ twoFrame.viableTree twoFrame.tree :=
    ⟨hG2, .refl, fullGrand, hF2, rfl, aGM.trans aMF⟩
  have vM : midBlk ∈ twoFrame.viableTree twoFrame.tree :=
    ⟨hM2, aGM, fullGrand, hF2, rfl, aMF⟩
  let dom := fun x => (AC.domain sp1 T twoFrame twoFrame.tree x ∧ True ∨ x.root = G1.root ∧
    x.status ≠ .pending ∧ G1 ∉ Goldilocks.Frame.viableTree twoFrame twoFrame.tree ∧
    AC.domain sp1 T twoFrame twoFrame.tree x) ∧ True
  have noFull (r : Nat) : ¬ dom ⟨r, .full⟩ := by
    intro h
    obtain ⟨C, _, _, hor⟩ := h.1.elim (·.1) (·.2.2.2)
    obtain ⟨P, _, _, τ, hτ⟩ := (hor.resolve_left (fun h => by cases h)).1 rfl
    rw [ho] at hτ; cases hτ
  have eG : dom ⟨G1.root, .empty⟩ :=
    ⟨Or.inl ⟨⟨G1, vG, rfl, Or.inr ⟨fun h => absurd h (by decide), Or.inr ⟨midBlk, vM, rfl,
      by decide, rfl⟩⟩⟩, trivial⟩, trivial⟩
  have pM : dom ⟨midBlk.root, .pending⟩ :=
    ⟨Or.inl ⟨⟨midBlk, vM, rfl, Or.inl rfl⟩, trivial⟩, trivial⟩
  have neM : ¬ dom ⟨midBlk.root, .empty⟩ := by
    intro h
    obtain ⟨C, hC, hr, hor⟩ := h.1.elim (·.1) (·.2.2.2)
    have hCm : C = midBlk := by
      rcases member_two hC.1 with rfl | rfl | rfl
      · exact absurd hr (by decide)
      · rfl
      · exact absurd hr (by decide)
    subst hCm
    rcases (hor.resolve_left (by decide)).2 with h | ⟨D, hD, bind⟩
    · exact ne_of_root (by decide) (Set.mem_singleton_iff.mp h)
    · rcases member_two hD.1 with rfl | rfl | rfl
      · exact absurd bind.2.2 (by decide)
      · exact (lt_irrefl _) bind.2.1
      · exact absurd bind.1 (by decide)
  have csG : chooseStatus twoFrame ⟨G1.root,.pending⟩ (sp1.slot 10) G1 V
      (AC.splitCount sp1 T twoFrame (sp1.slot 10) true G1) dom T.holds id = .empty := by
    simp [chooseStatus, ForkChoice.olderStatus, noFull, eG, show sp1.slot 10 = 2 from rfl,
      show G1.slot = 0 from rfl]
  have csM : chooseStatus twoFrame ⟨G1.root,.pending⟩ (sp1.slot 10) midBlk V
      (AC.splitCount sp1 T twoFrame (sp1.slot 10) true midBlk) dom T.holds id = .pending := by
    simp [chooseStatus, noFull, neM, show sp1.slot 10 = 2 from rfl]
  have elig (C : Blk) : (C ∈ twoFrame.tree ∧ dom ⟨C.root, .pending⟩ ∧ ChildBinds G1 C .empty ∧
      (G1 ∉ twoFrame.viableHeads ∨ C.slot = sp1.slot 10 ∨
        V.participants.card < 2 * V.score (Extends twoFrame ⟨C.root, .pending⟩) true)) ↔
      C = midBlk := by
    constructor
    · rintro ⟨hC, -, hb, -⟩
      rcases member_two hC with rfl | rfl | rfl
      · exact absurd hb.1 (by decide)
      · rfl
      · exact absurd hb.1 (by decide)
    · rintro rfl
      exact ⟨hM2, pM, ⟨rfl, by decide, rfl⟩,
        Or.inl (fun h => ne_of_root (by decide) (Set.mem_singleton_iff.mp h))⟩
  have hncard : twoFrame.tree.ncard = 3 :=
    Set.ncard_eq_three.mpr ⟨fullGrand, midBlk, G1, ne_of_root (by decide), ne_of_root (by decide),
      ne_of_root (by decide), rfl⟩
  have hw : (AC.walk sp1 T twoFrame 10 true).2 =
      (⟨midBlk.root,.pending⟩,⟨midBlk,G1,twoFrame.tree⟩) := by
    have hhw : headWalk twoFrame ⟨G1.root, .pending⟩ (sp1.slot 10) V
        (AC.splitCount sp1 T twoFrame (sp1.slot 10) true) V dom T.holds id 3 G1 .pending =
        ⟨midBlk.root, .pending⟩ := by
      conv_lhs => unfold headWalk
      dsimp only
      rw [ite_eq_left_of_eq_true _ _ (eq_self _), csG]
      split
      next h =>
        rw [(elig _).mp h.choose_spec.1]
        conv_lhs => unfold headWalk
        dsimp only
        rw [ite_eq_left_of_eq_true _ _ (eq_self _), csM,
          dite_eq_right_of_eq_false (eq_false (by rintro ⟨C, ⟨_, _, hb, _⟩, _⟩; exact hb.2.2))]
      next h =>
        exact absurd ⟨midBlk, (elig midBlk).mpr rfl, fun D hD => by
          rw [(elig D).mp hD]; exact Or.inr ⟨rfl, le_rfl⟩⟩ h
    unfold AC.walk; dsimp only
    simp only [Bool.false_eq_true, ite_false, true_or, ite_true]
    rw [show sp1.slot 10 - 1 = 1 from rfl, ha, hg ⟨G1.root, .pending⟩ rfl, hncard]
    change (headWalk twoFrame ⟨G1.root, .pending⟩ (sp1.slot 10) V
        (AC.splitCount sp1 T twoFrame (sp1.slot 10) true) V dom T.holds id 3 G1 .pending, _) = _
    rw [hhw, hm _ rfl]
  change ∃ d p, (AC.proposal sp1 T (eraseFrame twoFrame) 10).2 = _ ∧ _
  rw [erase_two]; unfold AC.proposal; rw [ite_eq_right (not_not_intro hj)]
  dsimp only; rw [show (AC.walk sp1 T twoFrame 10 true).2.2 = _ from congrArg Prod.snd hw,
    show (AC.walk sp1 T twoFrame 10 true).2.1 = _ from congrArg Prod.fst hw]; dsimp only
  refine ⟨_, _, rfl, rfl, rfl, vG, ?_⟩
  exact fun h => ne_of_root (by decide) (Set.mem_singleton_iff.mp h)

end Consensus.EpbsGoldilocks.Singleton

end
