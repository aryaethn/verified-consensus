module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.ProposalPrefix
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedRestartOrigin
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Trace
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Actions
import ConsensusLean.Lemmas.Tactic.Linarith

public section
namespace Consensus.Goldilocks.Dynasty
open Shape Goldilocks.AsChainShape Blocks
open Consensus.Model (pubOf protoOf)
open Consensus.Goldilocks.Dynasty.Simulation

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

private theorem restartTime_origin (y : Fin (Fintype.card V)) (k : Nat) :
    ((nativeACTrace S epochOf rho hn).state y k).restartTime = ⊥ ∨
      ∃ j < k, (nativeACTrace S epochOf rho hn).RestartAt y j ∧
        ((nativeACTrace S epochOf rho hn).state y k).restartTime =
          ((nativeACTrace S epochOf rho hn).time j : WithBot Time) := by
  classical
  let tr := nativeACTrace S epochOf rho hn
  induction k with
  | zero =>
    left
    rw [Trace.state, nativeACTrace_init_eq, nativeTrace_init_eq]
    change (((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).init
      (rho.ownKey (rho.key y)) (fun r => decide (rho.ownKey (rho.key y) ∈ rho.sel r))
      (rho.voteIO (rho.key y))).1 hn).node.ac.restartTime = ⊥
    dsimp only [protoOf, compiled, compile, withMempool,
      Shape.unweighted, AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
      Goldilocks.NodeAsChainShape.familyOps]
    change (S.vote.installVote
      (fun r => decide (rho.ownKey (rho.key y) ∈ rho.sel r))
      (goldilocksNode (S.params (pubOf E) hn)).initial).restartTime = ⊥
    unfold VoteBinding.installVote
    split <;> rfl
  | succ k ih =>
    change (tr.state y (k + 1)).restartTime = ⊥ ∨ _
    by_cases hc : ∃ l, tr.CallAt y k l
    · obtain ⟨l, hc⟩ := hc
      have he := nativeACTrace_exec S epochOf rho hn hc.2
      rw [hc.1] at he
      have hp : tr.post k = _ := (congrArg Prod.fst he).symm
      have hstate : tr.state y (k + 1) = tr.post k := by
        rw [Trace.state, ite_eq_left ⟨hc.1, by rw [hc.2]; exact Option.some_ne_none _⟩]
      rw [hstate, hp]
      by_cases hl : l.call = .restart
      · right
        refine ⟨k, Nat.lt_succ_self _, ⟨l, hc, hl⟩, ?_⟩
        rw [hl]
        rfl
      · rw [AC.step_restartTime y _ _ _ _ hl]
        rcases ih with ih | ⟨j, hj, hr, htime⟩
        · exact Or.inl ih
        · exact Or.inr ⟨j, by omega, hr, htime⟩
    · have hstate : tr.state y (k + 1) = tr.state y k := by
        rw [Trace.state, ite_eq_right]
        rintro ⟨hy, hl⟩
        obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.mp hl
        exact hc ⟨l, hy, hl⟩
      rw [hstate]
      rcases ih with ih | ⟨j, hj, hr, htime⟩
      · exact Or.inl ih
      · exact Or.inr ⟨j, by omega, hr, htime⟩

/-- At a positive slot boundary, an awake catch-up interval rules out every
restart later than the previous slot start. -/
theorem ready_proposal_joined (hv : rho.ExecutionValid)
    {y : Fin (Fintype.card V)} {k s : Nat} {c : Time} (hs : 0 < s)
    (hc : 4 * (S.params (pubOf E) hn).Δ ≤ c + 1)
    (ht : (nativeACTrace S epochOf rho hn).time k = (S.params (pubOf E) hn).ts s)
    (hw : ∀ u, max 0 ((S.params (pubOf E) hn).ts s - c - 1) ≤ u →
      u ≤ (S.params (pubOf E) hn).ts s → (nativeACTrace S epochOf rho hn).awake y u) :
    AC.joined (S.params (pubOf E) hn) ((nativeACTrace S epochOf rho hn).state y k)
      ((S.params (pubOf E) hn).ts s) := by
  let sp := S.params (pubOf E) hn
  have hΔ := sp.toParams.hΔ
  have hslot : sp.slot (sp.ts s) = s :=
    AC.slot_of_mem sp s le_rfl (by simp only [AC.ACParams.ts]; push_cast; nlinarith)
  have hprev : 0 ≤ sp.ts ((s : Int) - 1) := by
    simp only [AC.ACParams.ts]
    have hs' : (1 : Int) ≤ s := by exact_mod_cast hs
    positivity
  have hstart : max 0 (sp.ts s - c - 1) ≤ sp.ts ((s : Int) - 1) := by
    apply max_le hprev
    simp only [AC.ACParams.ts]
    nlinarith
  unfold AC.joined
  rw [hslot]
  rcases restartTime_origin S epochOf rho hn y k with hbot | ⟨j, hj, hr, hstamp⟩
  · rw [hbot]
    exact bot_le
  · rw [hstamp]
    apply WithBot.coe_le_coe.mpr
    obtain ⟨i, t, he, _, hjtime⟩ := nativeACTrace_restart_origin S epochOf rho hn hr
    have hrt : t ≤ sp.ts s := by
      rw [← hjtime, ← ht]
      rw [nativeACTrace_time_eq, nativeACTrace_time_eq]
      exact nativeTrace_time_mono S epochOf rho hn hv hj.le
    obtain ⟨_, _, hsleep⟩ := hv.restart_at_wake _ _ (List.mem_of_getElem? he)
    have hbefore : t - 1 < max 0 (sp.ts s - c - 1) := by
      by_contra hb
      have haw := hw (t - 1) (le_of_not_gt hb) (by linarith)
      have haw' := (nativeTrace_awake_iff S epochOf rho hn y _).mp
        ((nativeACTrace_awake_iff S epochOf rho hn y _).mp haw)
      rw [hsleep] at haw'
      cases haw'.1
    change (nativeACTrace S epochOf rho hn).time j ≤ _
    rw [hjtime]
    have htb : t ≤ max 0 (sp.ts s - c - 1) := by
      have h := Int.add_one_le_iff.mpr hbefore
      simpa only [sub_add_cancel] using h
    exact htb.trans hstart

/-- Native readiness suffices for a successful AC return in any proposal frame. -/
theorem ready_proposal_returns (hv : rho.ExecutionValid)
    {y : Fin (Fintype.card V)} {k s : Nat} {c : Time} (hs : 0 < s)
    (hc : 4 * (S.params (pubOf E) hn).Δ ≤ c + 1)
    (ht : (nativeACTrace S epochOf rho hn).time k = (S.params (pubOf E) hn).ts s)
    (hw : ∀ u, max 0 ((S.params (pubOf E) hn).ts s - c - 1) ≤ u →
      u ≤ (S.params (pubOf E) hn).ts s → (nativeACTrace S epochOf rho hn).awake y u)
    (f : (goldilocksNode (S.params (pubOf E) hn)).Frm) :
    ∃ d p, ((goldilocksNode (S.params (pubOf E) hn)).proposal
      ((nativeACTrace S epochOf rho hn).state y k) f ((S.params (pubOf E) hn).ts s)).2 =
        some (d, p) := by
  have hj := ready_proposal_joined S epochOf rho hn hv hs hc ht hw
  cases hp : ((goldilocksNode (S.params (pubOf E) hn)).proposal
      ((nativeACTrace S epochOf rho hn).state y k) f ((S.params (pubOf E) hn).ts s)).2 with
  | none =>
    exfalso
    exact (AC.acProposal_none_iff.mp hp) hj
  | some dp => exact ⟨dp.1, dp.2, rfl⟩

/-- A selected ready duty makes an actual proposal call with a successful return. -/
theorem scheduled_proposal_returns (hv : rho.ExecutionValid) {v : V} {i s : Nat}
    {c : Time} (hs : 0 < s)
    (he : rho.events[i]? = some (.tick v ((S.params (pubOf E) hn).ts s)))
    (hsel : rho.ownKey v ∈ rho.sel (.proposer s))
    (hc : 4 * (S.params (pubOf E) hn).Δ ≤ c + 1)
    (hw : ∀ u, max 0 ((S.params (pubOf E) hn).ts s - c - 1) ≤ u →
      u ≤ (S.params (pubOf E) hn).ts s →
        (nativeACTrace S epochOf rho hn).awake (rho.ownKey v) u) :
    ∃ k l d p, (nativeACTrace S epochOf rho hn).CallAt (rho.ownKey v) k l ∧
      l.call = .proposal ∧
      (nativeACTrace S epochOf rho hn).time k = (S.params (pubOf E) hn).ts s ∧
      ((goldilocksNode (S.params (pubOf E) hn)).proposal
        ((nativeACTrace S epochOf rho hn).state (rho.ownKey v) k) l.frame
        ((S.params (pubOf E) hn).ts s)).2 = some (d, p) := by
  obtain ⟨k, l, hcall, hl, ht, _⟩ := scheduled_proposal_call S epochOf rho hn hv hs he hsel
  obtain ⟨d, p, hp⟩ := ready_proposal_returns S epochOf rho hn hv hs hc ht hw l.frame
  exact ⟨k, l, d, p, hcall, hl, ht, hp⟩

/-- Readiness makes the actual scheduled node proposal succeed. -/
theorem scheduled_node_proposal (hv : rho.ExecutionValid) {v : V} {i s : Nat}
    {c : Time} (hs : 0 < s)
    (he : rho.events[i]? = some (.tick v ((S.params (pubOf E) hn).ts s)))
    (hsel : rho.ownKey v ∈ rho.sel (.proposer s))
    (hc : 4 * (S.params (pubOf E) hn).Δ ≤ c + 1)
    (hw : ∀ u, max 0 ((S.params (pubOf E) hn).ts s - c - 1) ≤ u →
      u ≤ (S.params (pubOf E) hn).ts s →
        (nativeACTrace S epochOf rho hn).awake (rho.ownKey v) u) :
    ∃ par info cs,
      let nd := proposalPrefix S epochOf rho v i ((S.params (pubOf E) hn).ts s)
      (NodeAsChainShape.propose (wireCodec (S.params (pubOf E) hn) S.vote
          (nd.st.1 hn).envelope.voteIO)
        (AsChainShape.adapter (S.sign (pubOf E)) (S.release (pubOf E)))
        (nd.st.1 hn) s).2 = some (par, info, cs) := by
  let t := (S.params (pubOf E) hn).ts s
  let nd := proposalPrefix S epochOf rho v i t
  obtain ⟨k, l, _, _, ht, hstate⟩ := scheduled_proposal_call S epochOf rho hn hv hs he hsel
  obtain ⟨d, p, hp⟩ := ready_proposal_returns S epochOf rho hn hv hs hc ht hw
    (nd.st.1 hn).fg.toStore.toFrame
  rw [hstate] at hp
  have hnw := proposalPrefix_now S epochOf rho hn v i t
  change (nd.st.1 hn).envelope.now = t at hnw
  change (AC.acProposal (S.params (pubOf E) hn) (nd.st.1 hn).node.ac
    (nd.st.1 hn).node.fg.toStore.toFrame t).2 = some (d, p) at hp
  dsimp only
  unfold NodeAsChainShape.propose
  dsimp only [AsChainShape.adapter]
  rw [hnw]
  rw (config := { transparency := .default }) [hp]
  exact ⟨_, _, _, rfl⟩

/-- A selected ready duty releases an actual signed block at its scheduled time. -/
theorem ready_proposal_released (hv : rho.ExecutionValid) {v : V} {i s : Nat}
    {c : Time} (hs : 0 < s)
    (he : rho.events[i]? = some (.tick v ((S.params (pubOf E) hn).ts s)))
    (hsel : rho.ownKey v ∈ rho.sel (.proposer s))
    (hc : 4 * (S.params (pubOf E) hn).Δ ≤ c + 1)
    (hw : ∀ u, max 0 ((S.params (pubOf E) hn).ts s - c - 1) ≤ u →
      u ≤ (S.params (pubOf E) hn).ts s →
        (nativeACTrace S epochOf rho hn).awake (rho.ownKey v) u) :
    ∃ par info cs x, rho.releases v
      (Model.Obj.mk (.signed (rho.ownKey v) (.proposer s))
        (.item ⟨par, s, x, info⟩) cs) ((S.params (pubOf E) hn).ts s) := by
  obtain ⟨par, info, cs, hp⟩ := scheduled_node_proposal S epochOf rho hn hv hs he hsel hc hw
  obtain ⟨x, hx⟩ := scheduled_proposal_released S epochOf rho hn hv hs he hsel par info cs hp
  exact ⟨par, info, cs, x, hx⟩

end Consensus.Goldilocks.Dynasty
end
