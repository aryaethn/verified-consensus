module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.ScheduledPublication
public import ConsensusLean.Lemmas.Model.SysLog
import ConsensusLean.Lemmas.Model.View
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.NodeInventorySchedule
import ConsensusLean.Lemmas.Tactic.Linarith

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape Blocks
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)

/-- Normal network service at a ready reader, strictly before its observation.
This is only the holding part: native admission is a separate obligation. -/
theorem publication_held_ready {g : Time} (hnet : rho.log.PSync rho.point g)
    {v w : V} {o : Wire (Fintype.card V) S.vote} {τ T c : Time}
    (hrel : rho.releases v o τ) (hv : rho.point.HonestAt v τ)
    (hrow : ¬ rho.log.fgAtt o) (hT : T ≤ rho.horizon)
    (hdelay : E.ΔAC ≤ c + 1)
    (hτ : τ ≤ T - E.ΔAC) (htime : max 0 g + E.ΔAC ≤ T)
    (hr : rho.point.Ready c w T) :
    rho.log.Held rho.point w o (T - 1) := by
  let a := T - E.ΔAC
  have ha : 0 ≤ a := by
    have := le_max_left (0 : Time) g
    dsimp only [a]; linarith
  have hga : g ≤ a := by
    have := le_max_right (0 : Time) g
    dsimp only [a]; linarith
  have hmax : max a g = a := max_eq_left hga
  have he : max a g + E.ΔAC - 1 = T - 1 := by rw [hmax]; dsimp only [a]; ring
  have hr' : rho.point.HonestAt w T ∧
      rho.point.AwakeOnClosed w (max 0 (T - c - 1)) T := hr
  have hh : rho.point.HonestAt w (T - 1) := by
    intro hf
    exact hr'.1 (rho.faultyAt_mono (show T - 1 ≤ T by linarith) hf)
  have hw : rho.point.AwakeOnClosed w a (T - 1) := by
    intro u hau hut
    apply hr'.2 u (max_le (ha.trans hau) ?_) (show u ≤ T by linarith)
    dsimp only [a] at hau
    linarith
  have h := hnet.msgs v o τ hrel hv hrow w a hτ
    (he.symm ▸ (show T - 1 ≤ rho.point.horizon by change T - 1 ≤ rho.horizon; linarith))
    (he.symm ▸ (show T - 1 ≤ rho.point.horizon by change T - 1 ≤ rho.horizon; linarith))
    (he.symm ▸ hh) (he.symm ▸ hw)
  change rho.log.Held rho.point w o (max a g + E.ΔAC - 1) at h
  rwa [he] at h

/-- Network holdings strictly before an actual event are in the reader's
actual publication view. This does not claim protocol admission. -/
theorem held_mem_viewIdx (hv : rho.ExecutionValid) {v : V} {i : Nat}
    {e : Model.Event V
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object}
    (he : rho.events[i]? = some e) {o : Wire (Fintype.card V) S.vote} {d : Time}
    (hh : rho.log.Held rho.point v o d) (hd : d < e.time) : o ∈ rho.ViewIdx v i := by
  obtain ⟨u, hud, hs, _⟩ := hh
  have hut : u < e.time := hud.trans_lt hd
  have before : ∀ {k : Nat} {f}, rho.events[k]? = some f → f.time = u → k < i := by
    intro k f hk htime
    rcases lt_trichotomy k i with hki | rfl | hik
    · exact hki
    · rw [he] at hk
      cases hk
      exact (lt_irrefl _ (htime ▸ hut)).elim
    · have horder := Goldilocks.NodeAsChainShape.CanonicalTrace.keyLe_of_lt rho hv he hk hik
      have hle : e.time ≤ f.time := horder.elim le_of_lt (fun h => h.1.le)
      rw [htime] at hle
      exact (not_lt_of_ge hle hut).elim
  apply rho.mem_viewIdx_iff.mpr
  rcases hs with hs | ⟨k, hk⟩
  · obtain ⟨k, hk, ho⟩ := hs
    have hki : k < i := by
      rcases hk with hk | ⟨r, hk⟩
      · exact before hk rfl
      · exact before hk rfl
    exact ⟨k, o, hki, Or.inl ⟨u, hk, ho⟩, Model.Obj.Contains.refl _⟩
  · exact ⟨k, o, before hk rfl, Or.inr ⟨u, hk⟩, Model.Obj.Contains.refl _⟩

/-- Normal service makes an actual publication visible at a ready reader's
observation event, without a canonical execution reconstruction. -/
theorem publication_mem_ready_view (hv : rho.ExecutionValid) {g : Time}
    (hnet : rho.log.PSync rho.point g) {v w : V} {i : Nat}
    {e : Model.Event V
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object}
    (he : rho.events[i]? = some e) {o : Wire (Fintype.card V) S.vote} {τ c : Time}
    (hrel : rho.releases v o τ) (hhonest : rho.point.HonestAt v τ)
    (hrow : ¬ rho.log.fgAtt o) (hdelay : E.ΔAC ≤ c + 1)
    (hτ : τ ≤ e.time - E.ΔAC) (htime : max 0 g + E.ΔAC ≤ e.time)
    (hr : rho.point.Ready c w e.time) : o ∈ rho.ViewIdx w i := by
  have hT := (hv.in_horizon _ (List.mem_of_getElem? he)).2
  exact held_mem_viewIdx S epochOf rho hv he
    (publication_held_ready S epochOf rho hnet hrel hhonest hrow hT hdelay hτ htime hr)
    (by linarith)

variable (hn : 1 ≤ Fintype.card V)

/-- A successful selected slot proposal is held by a ready recipient before
the observation time, using its actual engine release and the AC network bound. -/
theorem scheduled_proposal_held_ready (hv : rho.ExecutionValid)
    {g : Time} (hnet : rho.log.PSync rho.point g) {v w : V} {i s : Nat}
    (hs : 0 < s)
    (he : rho.events[i]? = some (.tick v ((S.params (pubOf E) hn).ts s)))
    (hsel : rho.ownKey v ∈ rho.sel (.proposer s))
    (par : ParentRef) (info : Info) (cs : List (Wire (Fintype.card V) S.vote))
    (hp : let nd := proposalPrefix S epochOf rho v i ((S.params (pubOf E) hn).ts s)
      (NodeAsChainShape.propose (wireCodec (S.params (pubOf E) hn) S.vote
          (nd.st.1 hn).envelope.voteIO)
        (AsChainShape.adapter (S.sign (pubOf E)) (S.release (pubOf E)))
        (nd.st.1 hn) s).2 = some (par, info, cs))
    (hhonest : rho.point.HonestAt v ((S.params (pubOf E) hn).ts s))
    {T c : Time} (hT : T ≤ rho.horizon) (hdelay : E.ΔAC ≤ c + 1)
    (hτ : (S.params (pubOf E) hn).ts s ≤ T - E.ΔAC)
    (htime : max 0 g + E.ΔAC ≤ T) (hr : rho.point.Ready c w T) :
    ∃ x, rho.log.Held rho.point w (Model.Obj.mk (.signed (rho.ownKey v) (.proposer s))
      (.item ⟨par, s, x, info⟩) cs) (T - 1) := by
  obtain ⟨x, hrel⟩ := scheduled_proposal_released S epochOf rho hn hv hs he hsel par info cs hp
  refine ⟨x, publication_held_ready S epochOf rho hnet hrel hhonest ?_ hT hdelay hτ htime hr⟩
  change ¬ isFGAtt (Model.Obj.mk (.signed (rho.ownKey v) (.proposer s))
    (.item ⟨par, s, x, info⟩) cs)
  simp only [isFGAtt, IsAttObj, not_false_eq_true]

end Consensus.Goldilocks.Dynasty.Simulation

end
