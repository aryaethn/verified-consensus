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

private theorem erase_one : eraseFrame oneFrame = oneFrame := by
  unfold oneFrame eraseFrame
  rw [Set.image_insert_eq, Set.image_singleton, Set.image_singleton]; rfl

private theorem member_one {B : Blk} (h : B ∈ oneFrame.tree) : B = fullChild ∨ B = G1 := by
  simpa [oneFrame] using h

private theorem noVoteFields (A : State sp1.n) (Φ : Frame sp1.n) (hh : A.heads = []) :
    let T := AC.optimistic sp1 A Φ 4
    T.locks = A.locks ∧ T.heads = [] ∧ T.envelopes = A.envelopes ∧
      T.observations = A.observations ∧ T.restartTime = A.restartTime := by
  classical
  have hv : A.headView Φ (sp1.slot 4) ⊤ = ⟨∅,∅⟩ := by simp [State.headView, Pool.read, hh]
  unfold AC.optimistic Confirmation.optimisticSelect
  dsimp only
  rw [hv]
  have hc : sp1.committeeSize = 1 := rfl
  split_ifs <;> simp_all [Confirmation.deepest, Confirmation.actual]

private theorem noSampleWait (A : State sp1.n) (Φ : Frame sp1.n) (i : Fin sp1.n)
    (ho : A.observations = []) (hl : A.locks = []) (hf : Φ.F = G1)
    (hm : ∀ C ∈ Φ.tree, C = fullChild ∨ C = G1) : AC.tryHead sp1 A Φ 4 i = (A, []) := by
  classical
  unfold AC.tryHead
  dsimp only
  split
  · rfl
  · apply ite_eq_left
    refine ⟨by decide, Or.inr (Or.inl ?_)⟩
    have hg (x : Node) (hx : x.root = G1.root) : AC.beacon sp1 Φ x = G1 := by
      unfold AC.beacon; split
      next h => rcases hm _ h.choose_spec.1 with h' | h'
                · exact False.elim ((by decide : fullChild.root ≠ G1.root)
                    ((congrArg Block.root h').symm.trans (h.choose_spec.2.trans hx)))
                · exact h'
      next => exact hf
    unfold AC.walk; dsimp only
    simp only [AC.anchor, AC.live, AC.unlock, hl, List.filterMap_nil, List.map_nil,
      List.not_mem_nil, false_and, exists_false, Confirmation.deepest, hf]
    simp only [dite_false, Option.getD_none, hg ⟨G1.root, .pending⟩ rfl]
    generalize Φ.tree.ncard = fuel
    have hsplit {S S' : Set Blk} {p r₁ r₂ r₃ t : Node → Prop} {V P votes} :
        chooseStatus Φ ⟨G1.root,.pending⟩ (sp1.slot 4) G1 V P
          (fun x => (AC.domain sp1 A Φ S x ∧ p x ∨
            r₁ x ∧ r₂ x ∧ r₃ x ∧ AC.domain sp1 A Φ S' x) ∧ t x)
          A.holds id votes ≠ .full := by
      intro hsel
      obtain ⟨_, C, _, _, h⟩ : ∃ S, AC.domain sp1 A Φ S _ :=
        (chooseStatus_full_mem_domain hsel).1.elim (fun h => ⟨_, h.1⟩) (fun h => ⟨_, h.2.2.2⟩)
      obtain ⟨P, _, _, u, hu⟩ := (h.resolve_left (by decide)).1 rfl
      rw [show A.observations = [] from ho] at hu; cases hu
    have hn (C : Blk) (hc : C ∈ Φ.tree) {st : Status} (hs : st ≠ .full) : ¬ ChildBinds G1 C st := by
      rcases hm C hc with rfl | rfl
      · cases st <;> simp_all [ChildBinds, fullChild]
      · intro h; exact (lt_irrefl _) h.2.1
    cases fuel <;> simp only [headWalk, ↓reduceIte]
    · rw [hg _ rfl]; decide
    · rw [dite_eq_right (by rintro ⟨C, ⟨hc, _, hb, _⟩, _⟩; exact hn C hc hsplit hb),
        hg _ rfl]; decide

/-- Even after delivery of the exact parent envelope, a same-time proposal cannot traverse the
only viable child's FULL binding: the raw genesis tip stops PENDING and its header binds EMPTY. -/
theorem fullHeld_direct_tie_nonviable :
    let Φ₀ : Frame sp1.n := ⟨{G1}, G1, {G1}⟩
    let i := G1.proposer
    let M := (ac1.step i ac1.initial Φ₀ 4 (.message (.envelope genesisEnv))).1
    let S := (ac1.step i M oneFrame 4 (.block fullChild)).1
    ac1.ReachableAt i oneFrame.tree S oneFrame 4 ∧ FullHeld S.holds id G1 ∧ S.heads = [] ∧
      ∃ d p, (ac1.proposal S oneFrame 4).2 = some (d,p) ∧
      d.head = G1 ∧ p.parentPayload = none ∧ d.start ∈ oneFrame.viableTree d.dom ∧
      d.head ∉ oneFrame.viableHeads := by
  classical
  intro Φ₀ i M S
  obtain ⟨_,hi,hin,hc⟩ := lawful_child 4 (by decide)
  have hmCall : ac1.CallOK oneFrame.tree Φ₀ 4 (.message (.envelope genesisEnv)) Φ₀ :=
    ⟨hin, rfl, trivial⟩
  have hmr : ac1.ReachableAt i oneFrame.tree M Φ₀ 4 :=
    ACInterface.ReachableAtFrom.step (A := ac1) (.message (Message.envelope genesisEnv))
      (.init Φ₀ hi hin) (by decide) hmCall
  refine ⟨ACInterface.ReachableAtFrom.step (A := ac1) (.block fullChild) hmr le_rfl hc, ?_⟩
  let R := AC.receive sp1 (eraseState ac1.initial) 4 (.envelope genesisEnv)
  have hr : R.envelopes = [(genesisEnv,4)] := by
    change (if ac1.initial.holds genesisEnv then _ else _ : State sp1.n).envelopes = _
    rw [ite_eq_right (by rintro ⟨_, h⟩; cases h)]; rfl
  have rfields : R.heads = [] ∧ R.observations = [] ∧ R.locks = [] ∧ R.restartTime = ⊥ := by
    simp only [R, AC.receive]; split <;> exact ⟨rfl,rfl,rfl,rfl⟩
  have hm := noVoteFields R (eraseFrame Φ₀) rfields.1
  have hM : M = AC.optimistic sp1 R (eraseFrame Φ₀) 4 := congrArg Prod.fst
    (noSampleWait _ (eraseFrame Φ₀) i (hm.2.2.2.1.trans rfields.2.1) (hm.1.trans rfields.2.2.1)
      rfl (fun C h => Or.inr (by simpa [Φ₀, eraseFrame, show eraseBlock G1 = G1 from rfl] using h)))
  let A := eraseState M
  let U := if ∃ C u, (C,u) ∈ A.blocks ∧ C.root = (eraseBlock fullChild).root then A else
    {A with blocks := (eraseBlock fullChild,4) :: A.blocks}
  have hu : U.locks = [] ∧ U.heads = [] ∧ U.envelopes = [(genesisEnv,4)] ∧
      U.observations = [] ∧ U.restartTime = ⊥ := by
    unfold U; split <;> change M.locks = [] ∧ M.heads = [] ∧ M.envelopes = _ ∧
      M.observations = [] ∧ M.restartTime = ⊥ <;> rw [hM] <;> exact
      ⟨hm.1.trans rfields.2.2.1, hm.2.1, hm.2.2.1.trans hr,
        hm.2.2.2.1.trans rfields.2.1, hm.2.2.2.2.trans rfields.2.2.2⟩
  have hs := noVoteFields U (eraseFrame oneFrame) hu.2.1
  have hS : S = AC.optimistic sp1 U (eraseFrame oneFrame) 4 := congrArg Prod.fst
    (noSampleWait _ (eraseFrame oneFrame) i (hs.2.2.2.1.trans hu.2.2.2.1) (hs.1.trans hu.1)
      rfl (fun C h => member_one (erase_one ▸ h)))
  have he : S.envelopes = [(genesisEnv,4)] := hS ▸ hs.2.2.1.trans hu.2.2.1
  have hh : S.heads = [] := hS ▸ hs.2.1
  refine ⟨⟨genesisEnv, ⟨4, he ▸ List.mem_cons_self⟩, rfl, rfl, rfl, rfl⟩, hh, ?_⟩
  let T := eraseState S
  have hl : T.locks = [] := by change S.locks = _; rw [hS, hs.1, hu.1]
  have hj : AC.joined sp1 T 4 := by
    have ht : T.restartTime = ⊥ := by change S.restartTime = _; rw [hS, hs.2.2.2.2, hu.2.2.2.2]
    unfold AC.joined; rw [ht]; exact bot_le
  let V := AC.views sp1 T oneFrame 4 true
  have ha : AC.anchor sp1 (AC.unlock sp1 T oneFrame 4 V 0) oneFrame 4 =
      ⟨G1.root,.pending⟩ := by
    simp [AC.anchor, AC.live, AC.unlock, hl, Confirmation.deepest, oneFrame]
  have hg (x : Node) (hx : x.root = G1.root) : AC.beacon sp1 oneFrame x = G1 := by
    unfold AC.beacon; split
    next h => rcases member_one h.choose_spec.1 with h' | h'
              · exact False.elim ((by decide : fullChild.root ≠ G1.root)
                  ((congrArg Block.root h').symm.trans (h.choose_spec.2.trans hx)))
              · exact h'
    next => rfl
  have hw : (AC.walk sp1 T oneFrame 4 true).2 =
      (⟨G1.root,.pending⟩,⟨G1,G1,oneFrame.tree⟩) := by
    unfold AC.walk; dsimp only
    simp only [Bool.false_eq_true, ite_false, true_or, ite_true]
    rw [show sp1.slot 4 - 1 = 0 from rfl, ha, hg ⟨G1.root, .pending⟩ rfl]
    generalize oneFrame.tree.ncard = fuel
    let dom := fun x => (AC.domain sp1 T oneFrame oneFrame.tree x ∧ True ∨ x.root = G1.root ∧
      x.status ≠ .pending ∧ G1 ∉ Goldilocks.Frame.viableTree oneFrame oneFrame.tree ∧
      AC.domain sp1 T oneFrame oneFrame.tree x) ∧ True
    have nf : ¬ dom ⟨G1.root, .full⟩ := by
      intro h
      obtain ⟨C, _, _, hor⟩ := h.1.elim (·.1) (·.2.2.2)
      obtain ⟨P, _, _, τ, hm⟩ := (hor.resolve_left (by decide)).1 rfl
      have ho : T.observations = [] := by
        change S.observations = []; rw [hS]; exact hs.2.2.2.1.trans hu.2.2.2.1
      rw [ho] at hm; cases hm
    have ne : ¬ dom ⟨G1.root, .empty⟩ := by
      intro h
      obtain ⟨C, hC, hr, hor⟩ := h.1.elim (·.1) (·.2.2.2)
      rcases member_one hC.1 with rfl | rfl
      · exact (by decide : fullChild.root ≠ G1.root) hr
      rcases (hor.resolve_left (by decide)).2 with h | ⟨D, hD, bind⟩
      · exact (by decide : G1.root ≠ fullChild.root)
          (congrArg Block.root (Set.mem_singleton_iff.mp h))
      · rcases member_one hD.1 with rfl | rfl
        · cases bind.2.2
        · exact (lt_irrefl _) bind.2.1
    have hc : chooseStatus oneFrame ⟨G1.root,.pending⟩ (sp1.slot 4) G1
        V (AC.splitCount sp1 T oneFrame (sp1.slot 4) true G1) dom T.holds id = .pending := by
      simp [chooseStatus, nf, ne, show sp1.slot 4 = 1 from rfl, show G1.slot = 0 from rfl]
    have noChild {C : Blk} : ¬ ChildBinds G1 C .pending := fun h => h.2.2
    dsimp only [V, dom, oneFrame] at hc
    cases fuel <;> simp only [headWalk, ↓reduceIte, hc]
    · rw [hg ⟨G1.root,.pending⟩ rfl]
    · rw [dite_eq_right (by rintro ⟨C, ⟨_, _, hb, _⟩, _⟩; exact noChild hb),
        hg ⟨G1.root,.pending⟩ rfl]
  change ∃ d p, (AC.proposal sp1 T (eraseFrame oneFrame) 4).2 = _ ∧ _
  rw [erase_one]; unfold AC.proposal; rw [ite_eq_right (not_not_intro hj)]
  dsimp only; rw [show (AC.walk sp1 T oneFrame 4 true).2.2 = _ from congrArg Prod.snd hw,
    show (AC.walk sp1 T oneFrame 4 true).2.1 = _ from congrArg Prod.fst hw]; dsimp only
  refine ⟨_, _, rfl, rfl, rfl, ⟨by simp, .refl, fullChild, by simp,
    by simp, .single ⟨by simp, by simp, rfl⟩⟩, ?_⟩
  exact fun h => (by decide : G1.root ≠ fullChild.root)
    (congrArg Block.root (Set.mem_singleton_iff.mp h))

end Consensus.EpbsGoldilocks.Singleton

end
