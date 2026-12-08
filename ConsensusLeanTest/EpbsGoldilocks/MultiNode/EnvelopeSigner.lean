module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.MergedSplit
public import ConsensusLeanTest.EpbsGoldilocks.MultiNode.Frames
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.AC.Interface

public section

/-! # A held envelope makes its payload ready only if it binds

The FULL-binding tie below a non-genesis parent, on the two-key parameters: `midBlk` (slot `1`)
binds genesis EMPTY, an envelope for `midBlk`'s slot, root and data is delivered, and `fullGrand`
(slot `2`) binds `midBlk` FULL. All three calls are at time `10`, past the voting deadline.

* `foreignEnvelope_nonviable`: the envelope is signed by `k1`, not the bid's builder `k0`. Its
  receipt stamps `midBlk`'s payload (`sampled` holds for its slot, root and data) but it does not
  bind `midBlk`, so `ReadyPayload midBlk` fails, the walk stops PENDING at `midBlk` and the
  proposal header binds EMPTY. The stamp is keyed on the payload, not on the signer; readiness
  still needs a binding envelope.
* `bindingEnvelope_viable`: with the exact envelope `midEnv` the walk crosses `midBlk` FULL to the
  viable head `fullGrand`. -/

namespace Consensus.EpbsGoldilocks.MultiNode

open Goldilocks

noncomputable abbrev midBlk : Blk :=
  {Gen with root := 1, parent := some 0, slot := 1, acPayload := {Gen.acPayload with
    bid := {Gen.acPayload.bid with slot := 1}}}

noncomputable abbrev fullGrand : Blk :=
  {Gen with root := 2, parent := some 1, slot := 2, acPayload := {Gen.acPayload with
    parentPayload := some midBlk.acPayload.bid.digest, bid := {Gen.acPayload.bid with slot := 2}}}

noncomputable abbrev midFrame : Frame sp2.n := ⟨{midBlk, Gen}, Gen, {midBlk}⟩

noncomputable abbrev twoFrame : Frame sp2.n := ⟨{fullGrand, midBlk, Gen}, Gen, {fullGrand}⟩

/-- The envelope binding `midBlk`, signed by its bid's builder `k0`. -/
noncomputable abbrev midEnv : Envelope sp2.n :=
  ⟨midBlk.acPayload.bid.builder, midBlk.slot, midBlk.root, midBlk.acPayload.bid.digest⟩

/-- The same slot, root and data, signed by `k1`: it does not bind `midBlk`. -/
noncomputable abbrev foreignEnv : Envelope sp2.n := {midEnv with signer := k1}

private theorem ne_of_root {B C : Blk} (h : B.root ≠ C.root) : B ≠ C :=
  fun e => h (congrArg Block.root e)

private theorem mem2G : Gen ∈ twoFrame.tree :=
  Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
private theorem mem2M : midBlk ∈ twoFrame.tree := Set.mem_insert_of_mem _ (Set.mem_insert _ _)
private theorem mem2F : fullGrand ∈ twoFrame.tree := Set.mem_insert _ _
private theorem memMG : Gen ∈ midFrame.tree := Set.mem_insert_of_mem _ (Set.mem_singleton _)
private theorem memMM : midBlk ∈ midFrame.tree := Set.mem_insert _ _

private theorem member_mid {B : Blk} (h : B ∈ midFrame.tree) : B = midBlk ∨ B = Gen := by
  simpa [midFrame] using h

private theorem member_two {B : Blk} (h : B ∈ twoFrame.tree) :
    B = fullGrand ∨ B = midBlk ∨ B = Gen := by
  simpa [twoFrame] using h

private theorem erase_two : eraseFrame twoFrame = twoFrame := by
  unfold twoFrame eraseFrame
  rw [Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton, Set.image_singleton]; rfl

private theorem singleton_frame_ok (B : Blk) (hp : B.parent ≠ some B.root) :
    FrameOK (⟨{B}, B, {B}⟩ : Frame sp2.n) := by
  refine ⟨Set.finite_singleton _, ⟨?_, ?_⟩, ⟨by simp, ?_⟩, Set.Subset.rfl⟩
  · intro X hX Y hY _
    rw [Set.mem_singleton_iff.mp hX, Set.mem_singleton_iff.mp hY]
  · intro X hX Y hY h
    rw [Set.mem_singleton_iff.mp hX, Set.mem_singleton_iff.mp hY] at h
    exact (hp h).elim
  · intro X hX
    rw [Set.mem_singleton_iff.mp hX]
    exact .refl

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

/-- The three calls are lawful for any delivered envelope message. -/
private theorem lawful_mid (E : Envelope sp2.n) :
    let Φ₀ : Frame sp2.n := ⟨{Gen}, Gen, {Gen}⟩
    ac2.InitialFrame Φ₀ ∧ ac2.FrameIn twoFrame.tree Φ₀ ∧
      ac2.CallOK twoFrame.tree Φ₀ 10 (.block midBlk) midFrame ∧
      ac2.CallOK twoFrame.tree midFrame 10 (.message (.envelope E)) midFrame ∧
      ac2.CallOK twoFrame.tree midFrame 10 (.block fullGrand) twoFrame := by
  classical
  intro Φ₀
  have ht : 2 ≤ sp2.toParams.slotOf 10 := by decide
  have hpg : Gen.parent = none := rfl
  have h1 : midBlk.slot ≤ sp2.toParams.slotOf 10 := le_trans (by decide) ht
  have hG2 : Gen ∈ twoFrame.tree := mem2G
  have hM2 : midBlk ∈ twoFrame.tree := mem2M
  have hF2 : fullGrand ∈ twoFrame.tree := mem2F
  have hGM : midFrame.Anc Gen midBlk := .single ⟨memMG, memMM, rfl⟩
  have rootedM (X : Blk) (hx : X ∈ midFrame.tree) : midFrame.Anc Gen X := by
    rcases member_mid hx with rfl | rfl
    · exact hGM
    · exact .refl
  have hGM2 : twoFrame.Anc Gen midBlk := .single ⟨hG2, hM2, rfl⟩
  have hGF2 : twoFrame.Anc Gen fullGrand := hGM2.tail ⟨hM2, hF2, rfl⟩
  have rooted2 (X : Blk) (hx : X ∈ twoFrame.tree) : twoFrame.Anc Gen X := by
    rcases member_two hx with rfl | rfl | rfl
    · exact hGF2
    · exact hGM2
    · exact .refl
  have hinit : ac2.InitialFrame Φ₀ := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hinitIn : ac2.FrameIn twoFrame.tree Φ₀ := ⟨singleton_frame_ok _ (by simp [hpg]),
    fun _ h => (Set.mem_singleton_iff.mp h).symm ▸ hG2⟩
  have hmidOK : ac2.FrameIn twoFrame.tree midFrame :=
    ⟨⟨(Set.finite_singleton Gen).insert midBlk, coherent_mid, ⟨memMG, rootedM⟩,
      fun _ h => (Set.mem_singleton_iff.mp h).symm ▸ memMM⟩,
      fun X h => by rcases member_mid h with rfl | rfl; exacts [mem2M, mem2G]⟩
  have htwoOK : ac2.FrameIn twoFrame.tree twoFrame :=
    ⟨⟨((Set.finite_singleton Gen).insert midBlk).insert fullGrand, coherent_two,
      ⟨hG2, rooted2⟩, fun _ h => (Set.mem_singleton_iff.mp h).symm ▸ hF2⟩, Set.Subset.rfl⟩
  have hstep1 : FrameStep Φ₀ midBlk midFrame := by
    refine ⟨fun h => ne_of_root (by decide) (Set.mem_singleton_iff.mp h),
      ⟨Gen, Set.mem_singleton _, rfl⟩, .refl, hGM, ?_⟩
    exact Set.Subset.antisymm (fun X h => ⟨h, rootedM X h⟩) (fun _ h => h.1)
  have hstep2 : FrameStep midFrame fullGrand twoFrame := by
    refine ⟨fun h => by rcases member_mid h with h | h <;> exact ne_of_root (by decide) h,
      ⟨midBlk, memMM, rfl⟩, .refl, hGF2, ?_⟩
    exact Set.Subset.antisymm (fun X h => ⟨h, rooted2 X h⟩) (fun _ h => h.1)
  exact ⟨hinit, hinitIn, ⟨hmidOK, hstep1, ⟨rfl, rfl⟩, h1⟩, ⟨hmidOK, rfl, trivial⟩,
    ⟨htwoOK, hstep2, ⟨rfl, rfl⟩, ht⟩⟩

private theorem tryHead_late (A : State sp2.n) (Ψ : Frame sp2.n) (i : Fin sp2.n) :
    AC.tryHead sp2 A Ψ 10 i = (A, []) := by
  unfold AC.tryHead; dsimp only
  exact ite_eq_left (Or.inr (Or.inr (by decide)))

private theorem optimistic_late (A : State sp2.n) (Ψ : Frame sp2.n) :
    AC.optimistic sp2 A Ψ 10 = A := by
  unfold AC.optimistic Confirmation.optimisticSelect; dsimp only
  have h : ¬ (AC.joined sp2 A 10 ∧ 0 < sp2.slot 10 ∧ 10 < sp2.ts (sp2.slot 10) + 2 * sp2.Δ) :=
    fun h => (by decide : ¬ (10 < sp2.ts (sp2.slot 10) + 2 * sp2.Δ)) h.2.2
  rw [ite_eq_right h, ite_eq_right h]

/-- The state after admitting `midBlk`, receiving `E` and admitting `fullGrand` at time `10`. -/
noncomputable abbrev after (E : Envelope sp2.n) : ac2.State :=
  let i := Gen.proposer
  let M₁ := (ac2.step i ac2.initial midFrame 10 (.block midBlk)).1
  let M₂ := (ac2.step i M₁ midFrame 10 (.message (.envelope E))).1
  (ac2.step i M₂ twoFrame 10 (.block fullGrand)).1

/-- The three calls are reachable, and leave no lock, no HEAD ballot, the envelope `E` held and
its slot, root and data stamped at `10`. -/
private theorem after_fields (E : Envelope sp2.n) (hE : E.root = 1) :
    ac2.ReachableAt Gen.proposer twoFrame.tree (after E) twoFrame 10 ∧
    (after E).locks = [] ∧ (after E).heads = [] ∧ (after E).envelopes = [(E, 10)] ∧
      (after E).observations = [(⟨E.slot, E.root, E.payload⟩, 10)] ∧
      (after E).restartTime = ⊥ := by
  classical
  let i := Gen.proposer
  let M₁ := (ac2.step i ac2.initial midFrame 10 (.block midBlk)).1
  let M₂ := (ac2.step i M₁ midFrame 10 (.message (.envelope E))).1
  obtain ⟨hi, hin, hc1, hc2, hc3⟩ := lawful_mid E
  have hr1 : ac2.ReachableAt i twoFrame.tree M₁ midFrame 10 :=
    ACInterface.ReachableAtFrom.step (A := ac2) (.block midBlk)
      (.init (⟨{Gen}, Gen, {Gen}⟩ : Frame sp2.n) hi hin) (by decide) hc1
  have hr2 : ac2.ReachableAt i twoFrame.tree M₂ midFrame 10 :=
    ACInterface.ReachableAtFrom.step (A := ac2) (.message (Message.envelope E)) hr1 le_rfl hc2
  refine ⟨ACInterface.ReachableAtFrom.step (A := ac2) (.block fullGrand) hr2 le_rfl hc3, ?_⟩
  have blockCall (A : ac2.State) (Ψ : ac2.Frm) (B : ac2.Blk) :
      (ac2.step i A Ψ 10 (.block B)).1 =
        if ∃ C u, (C,u) ∈ (eraseState A).blocks ∧ C.root = (eraseBlock B).root then eraseState A
        else {eraseState A with blocks := (eraseBlock B, 10) :: (eraseState A).blocks} := by
    change (AC.tryHead sp2 (AC.optimistic sp2 _ (eraseFrame Ψ) 10) (eraseFrame Ψ) 10 i).1 = _
    rw [tryHead_late, optimistic_late]
  have msgCall (A : ac2.State) (Ψ : ac2.Frm) (m : Message sp2.n) :
      (ac2.step i A Ψ 10 (.message m)).1 = AC.receive sp2 (eraseState A) 10 m := by
    change (AC.tryHead sp2 (AC.optimistic sp2 _ (eraseFrame Ψ) 10) (eraseFrame Ψ) 10 i).1 = _
    rw [tryHead_late, optimistic_late]
  have h1 : M₁.locks = [] ∧ M₁.heads = [] ∧ M₁.envelopes = [] ∧ M₁.observations = [] ∧
      M₁.restartTime = ⊥ := by
    rw [show M₁ = _ from blockCall ac2.initial midFrame midBlk]
    split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have h2 : M₂.locks = [] ∧ M₂.heads = [] ∧ M₂.envelopes = [(E, 10)] ∧
      M₂.observations = [(⟨E.slot, E.root, E.payload⟩, 10)] ∧ M₂.restartTime = ⊥ := by
    rw [show M₂ = _ from msgCall M₁ midFrame (.envelope E)]
    have hn : ¬ ((eraseState M₁).holds E ∨ E.root = sp2.genesisRoot) := by
      rintro (⟨_, h⟩ | h)
      · change _ ∈ M₁.envelopes at h; rw [h1.2.2.1] at h; cases h
      · rw [hE] at h; exact absurd h (by decide)
    have ho : ¬ ∃ u, ((⟨E.slot, E.root, E.payload⟩ : SampleObs), u) ∈
        (eraseState M₁).observations := by
      rintro ⟨_, h⟩; change _ ∈ M₁.observations at h; rw [h1.2.2.2.1] at h; cases h
    simp only [AC.receive, hn, ho, ite_false]
    exact ⟨h1.1, h1.2.1, by change (E, (10 : Time)) :: M₁.envelopes = _; rw [h1.2.2.1],
      by change (_, (10 : Time)) :: M₁.observations = _; rw [h1.2.2.2.1], h1.2.2.2.2⟩
  have hS : after E = _ := blockCall M₂ twoFrame fullGrand
  rw [hS]
  split <;> exact h2

/-- The stamp is keyed on the payload, not on the signer: receiving `foreignEnv` stamps
`midBlk`'s slot, root and data. But `foreignEnv` does not bind `midBlk` (wrong signer), so
`midBlk`'s payload is not ready, the walk stops PENDING at `midBlk`, below the only viable head,
and the proposal header binds EMPTY. -/
theorem foreignEnvelope_nonviable :
    let S := after foreignEnv
    ac2.ReachableAt Gen.proposer twoFrame.tree S twoFrame 10 ∧ S.sampled midEnv ∧
      ¬ ReadyPayload midBlk S.holds S.sampled id ∧
      ∃ d p, (ac2.proposal S twoFrame 10).2 = some (d,p) ∧
      d.head = midBlk ∧ p.parentPayload = none ∧ d.head ∉ twoFrame.viableHeads := by
  classical
  intro S
  have hs := after_fields foreignEnv rfl
  -- `foreignEnv` is the only held envelope, and it binds no block of the frame
  have nb (B : Blk) (hB : B ∈ twoFrame.tree) : ¬ ReadyPayload B S.holds S.sampled id := by
    rintro ⟨P, ⟨τ, hτ⟩, hb, -⟩
    rw [hs.2.2.2.1, List.mem_singleton] at hτ
    cases hτ
    rcases member_two hB with rfl | rfl | rfl <;> exact absurd hb.1 (by decide)
  refine ⟨hs.1, ⟨10, by rw [hs.2.2.2.2.1]; exact List.mem_cons_self⟩, nb midBlk mem2M, ?_⟩
  let T := eraseState S
  let V := AC.views sp2 T twoFrame 10 true
  let dom := fun x => (AC.domain sp2 T twoFrame twoFrame.tree x ∧ True ∨ x.root = Gen.root ∧
    x.status ≠ .pending ∧ Gen ∉ Goldilocks.Frame.viableTree twoFrame twoFrame.tree ∧
    AC.domain sp2 T twoFrame twoFrame.tree x) ∧ True
  have hG2 : Gen ∈ twoFrame.tree := mem2G
  have hM2 : midBlk ∈ twoFrame.tree := mem2M
  have hF2 : fullGrand ∈ twoFrame.tree := mem2F
  have aMF : twoFrame.Anc midBlk fullGrand := .single ⟨hM2, hF2, rfl⟩
  have aGM : twoFrame.Anc Gen midBlk := .single ⟨hG2, hM2, rfl⟩
  have vG : Gen ∈ twoFrame.viableTree twoFrame.tree :=
    ⟨hG2, .refl, fullGrand, hF2, rfl, aGM.trans aMF⟩
  have vM : midBlk ∈ twoFrame.viableTree twoFrame.tree :=
    ⟨hM2, aGM, fullGrand, hF2, rfl, aMF⟩
  have vF : fullGrand ∈ twoFrame.viableTree twoFrame.tree :=
    ⟨hF2, aGM.trans aMF, fullGrand, hF2, rfl, .refl⟩
  have hl : T.locks = [] := hs.2.1
  have hj : AC.joined sp2 T 10 := by
    have ht : T.restartTime = ⊥ := hs.2.2.2.2.2
    unfold AC.joined; rw [ht]; exact bot_le
  have ha : AC.anchor sp2 (AC.unlock sp2 T twoFrame 10 V 1) twoFrame 10 =
      ⟨Gen.root,.pending⟩ := by
    simp [AC.anchor, AC.live, AC.unlock, hl, Confirmation.deepest, twoFrame]
  have hg (x : Node) (hx : x.root = Gen.root) : AC.beacon sp2 twoFrame x = Gen := by
    unfold AC.beacon; split
    next h => rcases member_two h.choose_spec.1 with h' | h' | h'
              · exact absurd ((congrArg Block.root h').symm.trans (h.choose_spec.2.trans hx))
                  (by decide)
              · exact absurd ((congrArg Block.root h').symm.trans (h.choose_spec.2.trans hx))
                  (by decide)
              · exact h'
    next => rfl
  have hbeacon (B : Blk) (hB : B ∈ twoFrame.tree) (x : Node) (hx : x.root = B.root) :
      AC.beacon sp2 twoFrame x = B := by
    unfold AC.beacon; split
    next h =>
      have hr := h.choose_spec.2.trans hx
      rcases member_two h.choose_spec.1 with h' | h' | h' <;>
        rcases member_two hB with rfl | rfl | rfl <;>
        first | exact h' | exact absurd ((congrArg Block.root h').symm.trans hr) (by decide)
    next h => exact absurd ⟨B, hB, hx.symm⟩ h
  have eG : dom ⟨Gen.root, .empty⟩ :=
    ⟨Or.inl ⟨⟨Gen, vG, rfl, Or.inr ⟨fun h => absurd h (by decide), Or.inr ⟨midBlk, vM, rfl,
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
  -- no held envelope binds genesis
  have nfG : ¬ dom ⟨Gen.root, .full⟩ := by
    intro h
    obtain ⟨C, hC, hr, hor⟩ := h.1.elim (·.1) (·.2.2.2)
    obtain ⟨P, ⟨τ, hτ⟩, hb, -⟩ := (hor.resolve_left (fun h => by cases h)).1 rfl
    change _ ∈ S.envelopes at hτ
    rw [hs.2.2.2.1, List.mem_singleton] at hτ
    cases hτ
    have hCG : C = Gen := by
      rcases member_two hC.1 with rfl | rfl | rfl
      · exact absurd hr (by decide)
      · exact absurd hr (by decide)
      · rfl
    subst hCG
    exact absurd hb.2.2.1 (by decide)
  have csG : chooseStatus twoFrame ⟨Gen.root,.pending⟩ (sp2.slot 10) Gen V
      (AC.splitCount sp2 T twoFrame (sp2.slot 10) true Gen) dom T.holds id = .empty := by
    simp [chooseStatus, ForkChoice.olderStatus, nfG, eG, show sp2.slot 10 = 2 from rfl,
      show Gen.slot = 0 from rfl]
  have elig (C : Blk) : (C ∈ twoFrame.tree ∧ dom ⟨C.root, .pending⟩ ∧ ChildBinds Gen C .empty ∧
      (Gen ∉ twoFrame.viableHeads ∨ C.slot = sp2.slot 10 ∨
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
    Set.ncard_eq_three.mpr ⟨fullGrand, midBlk, Gen, ne_of_root (by decide),
      ne_of_root (by decide), ne_of_root (by decide), rfl⟩
  have nfM : ¬ dom ⟨midBlk.root, .full⟩ := by
    intro h
    obtain ⟨C, hC, _, hor⟩ := h.1.elim (·.1) (·.2.2.2)
    exact nb C hC.1 ((hor.resolve_left (fun h => by cases h)).1 rfl)
  have csM : chooseStatus twoFrame ⟨Gen.root,.pending⟩ (sp2.slot 10) midBlk V
      (AC.splitCount sp2 T twoFrame (sp2.slot 10) true midBlk) dom T.holds id = .pending := by
    simp [chooseStatus, nfM, neM, show sp2.slot 10 = 2 from rfl]
  have hw : (AC.walk sp2 T twoFrame 10 true).2 =
      (⟨midBlk.root,.pending⟩,⟨midBlk,Gen,twoFrame.tree⟩) := by
    have hhw : headWalk twoFrame ⟨Gen.root, .pending⟩ (sp2.slot 10) V
        (AC.splitCount sp2 T twoFrame (sp2.slot 10) true) V dom T.holds id 3 Gen .pending =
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
    rw [show sp2.slot 10 - 1 = 1 from rfl, ha, hg ⟨Gen.root, .pending⟩ rfl, hncard]
    change (headWalk twoFrame ⟨Gen.root, .pending⟩ (sp2.slot 10) V
        (AC.splitCount sp2 T twoFrame (sp2.slot 10) true) V dom T.holds id 3 Gen .pending, _) = _
    rw [hhw, hbeacon midBlk hM2 _ rfl]
  change ∃ d p, (AC.proposal sp2 T (eraseFrame twoFrame) 10).2 = _ ∧ _
  rw [erase_two]; unfold AC.proposal; rw [ite_eq_right (not_not_intro hj)]
  dsimp only; rw [show (AC.walk sp2 T twoFrame 10 true).2.2 = _ from congrArg Prod.snd hw,
    show (AC.walk sp2 T twoFrame 10 true).2.1 = _ from congrArg Prod.fst hw]; dsimp only
  refine ⟨_, _, rfl, rfl, rfl, ?_⟩
  exact fun h => ne_of_root (by decide) (Set.mem_singleton_iff.mp h)

/-- The positive twin: with the exact envelope `midEnv`, `midBlk`'s payload is ready and the walk
crosses `midBlk` FULL to the only viable head `fullGrand`, which binds it FULL. -/
theorem bindingEnvelope_viable :
    let S := after midEnv
    ac2.ReachableAt Gen.proposer twoFrame.tree S twoFrame 10 ∧
      ReadyPayload midBlk S.holds S.sampled id ∧
      ∃ d p, (ac2.proposal S twoFrame 10).2 = some (d,p) ∧
      d.head = fullGrand ∧ d.head ∈ twoFrame.viableHeads := by
  classical
  intro S
  have hs := after_fields midEnv rfl
  have hready : ReadyPayload midBlk S.holds S.sampled id :=
    ⟨midEnv, ⟨10, by rw [hs.2.2.2.1]; exact List.mem_cons_self⟩, ⟨rfl, rfl, rfl, rfl⟩,
      ⟨10, by rw [hs.2.2.2.2.1]; exact List.mem_cons_self⟩⟩
  refine ⟨hs.1, hready, ?_⟩
  let T := eraseState S
  let V := AC.views sp2 T twoFrame 10 true
  let dom := fun x => (AC.domain sp2 T twoFrame twoFrame.tree x ∧ True ∨ x.root = Gen.root ∧
    x.status ≠ .pending ∧ Gen ∉ Goldilocks.Frame.viableTree twoFrame twoFrame.tree ∧
    AC.domain sp2 T twoFrame twoFrame.tree x) ∧ True
  have hG2 : Gen ∈ twoFrame.tree := mem2G
  have hM2 : midBlk ∈ twoFrame.tree := mem2M
  have hF2 : fullGrand ∈ twoFrame.tree := mem2F
  have aMF : twoFrame.Anc midBlk fullGrand := .single ⟨hM2, hF2, rfl⟩
  have aGM : twoFrame.Anc Gen midBlk := .single ⟨hG2, hM2, rfl⟩
  have vG : Gen ∈ twoFrame.viableTree twoFrame.tree :=
    ⟨hG2, .refl, fullGrand, hF2, rfl, aGM.trans aMF⟩
  have vM : midBlk ∈ twoFrame.viableTree twoFrame.tree :=
    ⟨hM2, aGM, fullGrand, hF2, rfl, aMF⟩
  have vF : fullGrand ∈ twoFrame.viableTree twoFrame.tree :=
    ⟨hF2, aGM.trans aMF, fullGrand, hF2, rfl, .refl⟩
  have hl : T.locks = [] := hs.2.1
  have hj : AC.joined sp2 T 10 := by
    have ht : T.restartTime = ⊥ := hs.2.2.2.2.2
    unfold AC.joined; rw [ht]; exact bot_le
  have ha : AC.anchor sp2 (AC.unlock sp2 T twoFrame 10 V 1) twoFrame 10 =
      ⟨Gen.root,.pending⟩ := by
    simp [AC.anchor, AC.live, AC.unlock, hl, Confirmation.deepest, twoFrame]
  have hg (x : Node) (hx : x.root = Gen.root) : AC.beacon sp2 twoFrame x = Gen := by
    unfold AC.beacon; split
    next h => rcases member_two h.choose_spec.1 with h' | h' | h'
              · exact absurd ((congrArg Block.root h').symm.trans (h.choose_spec.2.trans hx))
                  (by decide)
              · exact absurd ((congrArg Block.root h').symm.trans (h.choose_spec.2.trans hx))
                  (by decide)
              · exact h'
    next => rfl
  have hbeacon (B : Blk) (hB : B ∈ twoFrame.tree) (x : Node) (hx : x.root = B.root) :
      AC.beacon sp2 twoFrame x = B := by
    unfold AC.beacon; split
    next h =>
      have hr := h.choose_spec.2.trans hx
      rcases member_two h.choose_spec.1 with h' | h' | h' <;>
        rcases member_two hB with rfl | rfl | rfl <;>
        first | exact h' | exact absurd ((congrArg Block.root h').symm.trans hr) (by decide)
    next h => exact absurd ⟨B, hB, hx.symm⟩ h
  have eG : dom ⟨Gen.root, .empty⟩ :=
    ⟨Or.inl ⟨⟨Gen, vG, rfl, Or.inr ⟨fun h => absurd h (by decide), Or.inr ⟨midBlk, vM, rfl,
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
  -- no held envelope binds genesis
  have nfG : ¬ dom ⟨Gen.root, .full⟩ := by
    intro h
    obtain ⟨C, hC, hr, hor⟩ := h.1.elim (·.1) (·.2.2.2)
    obtain ⟨P, ⟨τ, hτ⟩, hb, -⟩ := (hor.resolve_left (fun h => by cases h)).1 rfl
    change _ ∈ S.envelopes at hτ
    rw [hs.2.2.2.1, List.mem_singleton] at hτ
    cases hτ
    have hCG : C = Gen := by
      rcases member_two hC.1 with rfl | rfl | rfl
      · exact absurd hr (by decide)
      · exact absurd hr (by decide)
      · rfl
    subst hCG
    exact absurd hb.2.2.1 (by decide)
  have csG : chooseStatus twoFrame ⟨Gen.root,.pending⟩ (sp2.slot 10) Gen V
      (AC.splitCount sp2 T twoFrame (sp2.slot 10) true Gen) dom T.holds id = .empty := by
    simp [chooseStatus, ForkChoice.olderStatus, nfG, eG, show sp2.slot 10 = 2 from rfl,
      show Gen.slot = 0 from rfl]
  have elig (C : Blk) : (C ∈ twoFrame.tree ∧ dom ⟨C.root, .pending⟩ ∧ ChildBinds Gen C .empty ∧
      (Gen ∉ twoFrame.viableHeads ∨ C.slot = sp2.slot 10 ∨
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
    Set.ncard_eq_three.mpr ⟨fullGrand, midBlk, Gen, ne_of_root (by decide),
      ne_of_root (by decide), ne_of_root (by decide), rfl⟩
  have fM : dom ⟨midBlk.root, .full⟩ :=
    ⟨Or.inl ⟨⟨midBlk, vM, rfl, Or.inr ⟨fun _ => hready, Or.inr ⟨fullGrand, vF, rfl,
      by decide, rfl⟩⟩⟩, trivial⟩, trivial⟩
  have hheld : FullHeld T.holds id midBlk := hready.imp fun _ h => ⟨h.1, h.2.1⟩
  have pF : dom ⟨fullGrand.root, .pending⟩ :=
    ⟨Or.inl ⟨⟨fullGrand, vF, rfl, Or.inl rfl⟩, trivial⟩, trivial⟩
  have csM : chooseStatus twoFrame ⟨Gen.root,.pending⟩ (sp2.slot 10) midBlk V
      (AC.splitCount sp2 T twoFrame (sp2.slot 10) true midBlk) dom T.holds id = .full := by
    simp [chooseStatus, fM, hheld, neM, show sp2.slot 10 = 2 from rfl]
  have csF : chooseStatus twoFrame ⟨Gen.root,.pending⟩ (sp2.slot 10) fullGrand V
      (AC.splitCount sp2 T twoFrame (sp2.slot 10) true fullGrand) dom T.holds id = .pending := by
    simp [chooseStatus, show sp2.slot 10 = 2 from rfl]
  have eligM (C : Blk) : (C ∈ twoFrame.tree ∧ dom ⟨C.root, .pending⟩ ∧
      ChildBinds midBlk C .full ∧ (midBlk ∉ twoFrame.viableHeads ∨ C.slot = sp2.slot 10 ∨
        V.participants.card < 2 * V.score (Extends twoFrame ⟨C.root, .pending⟩) true)) ↔
      C = fullGrand := by
    constructor
    · rintro ⟨hC, -, hb, -⟩
      rcases member_two hC with rfl | rfl | rfl
      · rfl
      · exact absurd hb.1 (by decide)
      · exact absurd hb.1 (by decide)
    · rintro rfl
      exact ⟨hF2, pF, ⟨rfl, by decide, rfl⟩, Or.inr (Or.inl rfl)⟩
  have hw : (AC.walk sp2 T twoFrame 10 true).2 =
      (⟨fullGrand.root,.pending⟩,⟨fullGrand,Gen,twoFrame.tree⟩) := by
    have hhw : headWalk twoFrame ⟨Gen.root, .pending⟩ (sp2.slot 10) V
        (AC.splitCount sp2 T twoFrame (sp2.slot 10) true) V dom T.holds id 3 Gen .pending =
        ⟨fullGrand.root, .pending⟩ := by
      conv_lhs => unfold headWalk
      dsimp only
      rw [ite_eq_left_of_eq_true _ _ (eq_self _), csG]
      split
      next h =>
        rw [(elig _).mp h.choose_spec.1]
        conv_lhs => unfold headWalk
        dsimp only
        rw [ite_eq_left_of_eq_true _ _ (eq_self _), csM]
        split
        next h' =>
          rw [(eligM _).mp h'.choose_spec.1]
          conv_lhs => unfold headWalk
          dsimp only
          rw [ite_eq_left_of_eq_true _ _ (eq_self _), csF,
            dite_eq_right_of_eq_false (eq_false (by rintro ⟨C, ⟨_, _, hb, _⟩, _⟩; exact hb.2.2))]
        next h' =>
          exact absurd ⟨fullGrand, (eligM fullGrand).mpr rfl, fun D hD => by
            rw [(eligM D).mp hD]; exact Or.inr ⟨rfl, le_rfl⟩⟩ h'
      next h =>
        exact absurd ⟨midBlk, (elig midBlk).mpr rfl, fun D hD => by
          rw [(elig D).mp hD]; exact Or.inr ⟨rfl, le_rfl⟩⟩ h
    unfold AC.walk; dsimp only
    simp only [Bool.false_eq_true, ite_false, true_or, ite_true]
    rw [show sp2.slot 10 - 1 = 1 from rfl, ha, hg ⟨Gen.root, .pending⟩ rfl, hncard]
    change (headWalk twoFrame ⟨Gen.root, .pending⟩ (sp2.slot 10) V
        (AC.splitCount sp2 T twoFrame (sp2.slot 10) true) V dom T.holds id 3 Gen .pending, _) = _
    rw [hhw, hbeacon fullGrand hF2 _ rfl]
  change ∃ d p, (AC.proposal sp2 T (eraseFrame twoFrame) 10).2 = _ ∧ _
  rw [erase_two]; unfold AC.proposal; rw [ite_eq_right (not_not_intro hj)]
  dsimp only; rw [show (AC.walk sp2 T twoFrame 10 true).2.2 = _ from congrArg Prod.snd hw,
    show (AC.walk sp2 T twoFrame 10 true).2.1 = _ from congrArg Prod.fst hw]; dsimp only
  exact ⟨_, _, rfl, rfl, Set.mem_singleton _⟩

end Consensus.EpbsGoldilocks.MultiNode

end
