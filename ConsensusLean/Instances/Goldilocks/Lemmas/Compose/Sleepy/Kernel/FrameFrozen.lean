module
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Nodes
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Actions
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Restart
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Emission
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Frozen voter geometry from the native AC execution -/

namespace Consensus.Goldilocks.Compose.Growing.SleepyKernel

open AC (ACParams Vote)

variable {sp : ACParams} {FGP : Type} {H : Set (Fin sp.n)}
  {U : Set (AC.Blk sp.n FGP)} {tr : AC.GTrace sp FGP} {ini}

theorem add_mul_delta_lt {x a b : Time} (h : a < b) : x + a * sp.Δ < x + b * sp.Δ :=
  add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_right h sp.toParams.hΔ)

theorem optimistic_stamp (A : AC.ACState sp.n) (Φ : AC.Frm sp.n FGP)
    (t : Time) : (AC.optimisticConfirmation sp A Φ t).blockStamp = A.blockStamp := by
  exact AC.optimistic_blockStamp A Φ t

theorem honest_vote_restarts
    (hr : ACLocalRun (AC.goldilocksAC sp FGP) H U tr ini) {s : Nat}
    {y : Fin sp.n} (hy : y ∈ H) {i : Nat} {ℓ : ACLabel (AC.goldilocksAC sp FGP)}
    {e : AC.Em sp FGP} (hc : AC.CastAt tr y i ℓ e) (hs : e.msg.slot = s + 1) :
    (∀ c ≤ i, tr.RestartAt y c → tr.time c ≤ sp.ts s) ∧
      sp.ts s + 4 * sp.Δ ≤ tr.time i := by
  obtain ⟨-, hslot, hjoin, -⟩ := AC.castAt_specU hr.toU hy hc
  have hti : sp.slot (tr.time i) = s + 1 := hslot ▸ hs
  have hjp : AC.joined sp (tr.post i) (tr.time i) := by
    unfold AC.joined; rw [AC.restartTime_of_castAtU hr.toU hy hc]; exact hjoin
  refine ⟨fun c hc' hrc => ?_, ?_⟩
  · have h := (AC.joined_awakeU sp _ H _ tr hr.toU y hy i ℓ hc.1 hjp).2 c hc' hrc
    rw [hti, show (((s + 1 : Nat) : Int) - 1) = (s : Int) by push_cast; ring] at h
    exact h
  · have h := (AC.ts_le_iff_le_slot sp (hr.time_nonneg i) ((s : Int) + 1)).2
      (by rw [hti]; push_cast; rfl)
    have e4 : sp.ts ((s : Int) + 1) = sp.ts s + 4 * sp.Δ := by simp only [ACParams.ts]; ring
    rw [e4] at h
    exact h

theorem acOnTick_emits {self : Fin sp.n} {A : AC.ACState sp.n}
    {Φ : AC.Frm sp.n FGP} {t : Time} {e : AC.Em sp FGP}
    (he : e ∈ (AC.acOnTick sp self A Φ t).2) : t = sp.ts (sp.slot t) + sp.Δ := by
  exact (AC.acOnTick_vote_phase (List.ne_nil_of_mem he)).2

theorem honest_vote_call
    (hr : ACLocalRun (AC.goldilocksAC sp FGP) H U tr ini)
    {y : Fin sp.n} (hy : y ∈ H) {i : Nat} {ℓ : ACLabel (AC.goldilocksAC sp FGP)}
    {e : AC.Em sp FGP} (hc : AC.CastAt tr y i ℓ e) :
    (ℓ.call = .tick → tr.time i = sp.ts (sp.slot (tr.time i)) + sp.Δ) ∧ ℓ.call ≠ .proposal ∧
      ℓ.call ≠ .toFG ∧ ℓ.call ≠ .restart := by
  obtain ⟨hΦ, -⟩ : FrameOK ℓ.frame ∧ ℓ.frame.tree ⊆ U := by
    rcases hr.frameLaw y hy i ℓ hc.1 with ⟨-, Φ₀, -, -, h⟩ | ⟨j, ℓ', -, -, -, h⟩ <;> exact h.1
  have hx := hr.exec i ℓ hc.1.2 (hc.1.1 ▸ hy)
  rw [hc.1.1] at hx
  have he' : e ∈ ((AC.goldilocksAC sp _).step y (tr.state y i) ℓ.frame
      (tr.time i) ℓ.call).2 := by rw [hx]; exact hc.2
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> rw [h] at he'
  · exact acOnTick_emits (self := y) (A := tr.state y i) (Φ := ℓ.frame) he'
  · simp [ACInterface.step] at he'
  · simp [ACInterface.step] at he'
  · change e ∈ (AC.acRestart sp y _ ℓ.frame _).2 at he'
    rw [((AC.restart_state sp) _ y _ ℓ.frame _ hΦ (hr.time_nonneg i)).1] at he'
    simp at he'

theorem accepted_voter_tree
    (hr : ACLocalRun (AC.goldilocksAC sp FGP) H U tr ini)
    (vstart : ∀ y, AC.VoteStart sp.genesisRoot (ini y))
    {s : Nat} {y : Fin sp.n} (hy : y ∈ H) {i : Nat} {ℓ : ACLabel (AC.goldilocksAC sp FGP)}
    {e : AC.Em sp FGP} (hc : AC.CastAt tr y i ℓ e) (hs : e.msg.slot = s + 1)
    {X : AC.Blk sp.n FGP} (hXU : X ∈ U)
    (hacc : AC.AcceptedBefore tr y X (sp.ts s + 3 * sp.Δ)) (hFX : Anc U ℓ.frame.F X) :
    X ∈ AC.voterBlockTree sp e.readPoint ℓ.frame (s + 1) := by
  have hU := hr.coherent
  have hΔ : 0 < sp.Δ := sp.toParams.hΔ
  obtain ⟨hΦ, -⟩ : FrameOK ℓ.frame ∧ ℓ.frame.tree ⊆ U := by
    rcases hr.frameLaw y hy i ℓ hc.1 with ⟨-, Φ₀, -, -, h⟩ | ⟨j, ℓ', -, -, -, h⟩ <;> exact h.1
  obtain ⟨hrs, hti⟩ := honest_vote_restarts hr hy hc hs
  have hT : sp.ts s + 3 * sp.Δ < tr.time i :=
    (add_mul_delta_lt (by norm_num)).trans_le hti
  obtain ⟨G, hGU, hGr, hGp⟩ := AC.genesis_mem_of_callU sp hr.toU hy _ _ hc.1
  have hXt : X ∈ ℓ.frame.tree := by
    rcases hacc with hg | ⟨k, hk, hkt⟩
    · obtain rfl : X = G := hU.1 hXU hGU (hg.trans hGr.symm)
      obtain h | ⟨c, -, hcp⟩ := (Relation.ReflTransGen.cases_tail_iff _ _ _).1 hFX
      · exact h ▸ hΦ.rooted.1
      · exact absurd (hcp.2.2.symm.trans hGp) (Option.some_ne_none _)
    · have hki : k ≤ i := by
        by_contra h
        have := hr.time_mono (le_of_not_ge h)
        exact lt_irrefl _ (hT.trans (this.trans_lt hkt))
      exact AC.mem_tree_of_acceptAtU sp hr.toU hy hk hki hc.1 hFX
  have hbs := AC.blockStamp_lt_of_acceptedBeforeU sp hr.toU vstart hy hc.1 hXt hacc
    (fun k hk hrk => lt_of_le_of_lt (hrs k hk hrk)
      (lt_add_of_pos_right _ (mul_pos (by norm_num) hΔ))) (Or.inl hT.le)
  have hne : ∀ B, ℓ.call = .block B → X.root ≠ B.root := by
    intro B hcall hXB
    have hai : tr.AcceptAt y i B := ⟨ℓ, hc.1, hcall⟩
    obtain rfl : B = X := hΦ.coherent.1 ((AC.accept_new sp hr hy hai).1 ℓ hc.1) hXt hXB.symm
    rcases hacc with hg | ⟨k, hk, hkT⟩
    · exact AC.accept_ne_genesisU sp hr.toU hy hai hg
    · obtain rfl := AC.accept_uniqueU sp hr.toU hy hk hai
      exact absurd hkT (not_lt.2 hT.le)
  have hx := hr.exec i ℓ hc.1.2 (hc.1.1 ▸ hy)
  rw [hc.1.1] at hx
  have hnr := (honest_vote_call hr hy hc).2.2.2
  have hrp : e.readPoint.blockStamp X.root = (tr.state y i).blockStamp X.root := by
    have h1 : (tr.post i).blockStamp = e.readPoint.blockStamp := by
      rw [AC.post_of_castAtU hr.toU hy hc, optimistic_stamp, AC.admitVote_blockStamp]
    have hp : tr.post i = ((AC.goldilocksAC sp _).step y (tr.state y i)
        ℓ.frame (tr.time i) ℓ.call).1 := by rw [hx]
    obtain ⟨hblk, -, hoth⟩ := AC.step_blockStamp_eq y (tr.state y i) hΦ (hr.time_nonneg i) ℓ.call
    rw [← h1, hp]
    by_cases hb : ∃ B, ℓ.call = .block B
    · obtain ⟨B, hB⟩ := hb
      rw [hblk B hB, Function.update_of_ne (hne B hB)]
    · rw [hoth (fun B h => hb ⟨B, h⟩) hnr]
  have hfz : AC.freeze sp (s + 1) = sp.ts s + 3 * sp.Δ := by simp [AC.freeze]
  exact ⟨hXt, Or.inl (by rw [hrp, hfz]; exact hbs)⟩

end Consensus.Goldilocks.Compose.Growing.SleepyKernel

end
