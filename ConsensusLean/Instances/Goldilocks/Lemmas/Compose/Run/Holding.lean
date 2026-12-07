module
public import ConsensusLean.Spec.Problem.Network
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Network holding before an awake reader's deadline -/

namespace Consensus.CommLog

/-- Normal network service gives holding strictly before a reader's
deadline, independently of its protocol or local admission rules. -/
theorem held_before_deadline_of_awake {V M : Type} {p : EnvPoint V} {L : CommLog V M}
    {y : V} {o : M} {σ Δ b c D : Time}
    (hΔ : p.env.ΔAC ≤ Δ) (hbh : b ≤ p.horizon)
    (hnet : ∀ a, σ ≤ a → a + p.env.ΔAC - 1 ≤ b →
      a + p.env.ΔAC - 1 ≤ p.horizon → p.HonestAt y (a + p.env.ΔAC - 1) →
      p.AwakeOnClosed y a (a + p.env.ΔAC - 1) → L.Held p y o (a + p.env.ΔAC - 1))
    (hy : ∀ d, d ≤ c → d ≤ p.horizon → p.HonestAt y d)
    (hw : ∃ a, σ ≤ a ∧ D = a + Δ ∧ p.AwakeOnClosed y a c)
    (hb : D ≤ b) (hd : D ≤ c) :
    ∃ d, L.Held p y o d ∧ d < D := by
  obtain ⟨a, ha, rfl, hw⟩ := hw
  have hslack : a + p.env.ΔAC - 1 < a + Δ := by linarith
  have hdb := hslack.le.trans hb
  have hdh := hdb.trans hbh
  have hdj := hslack.le.trans hd
  exact ⟨_, hnet a ha hdb hdh (hy _ hdj hdh)
    (fun u hau hud => hw u hau (hud.trans hdj)), hslack⟩

end Consensus.CommLog
