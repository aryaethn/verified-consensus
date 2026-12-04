module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockRow
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.Linarith

public section

/-! # NetService block row: the acceptor's envelope reaches the reader (step 2)

An honest acceptor of a child binding its parent FULL held a binding envelope of the parent, which
it sent or admitted no later than the acceptance; the NetService message row then puts it at every
honest reader before the acceptance's deadline. In the FG-store layer because it reads F2's
`full_parent_ready_of_accept` and `envelope_held_before_of_max` (Lemmas/Healing/HeadRelay). -/

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

/-- `deadline` is monotone in its start time. -/
theorem deadline_mono_start (r : (epbsSystem ep V).Run) (y : V) (k : Nat) {τ τ' : Time}
    (h : τ ≤ τ') (δ : Time) : deadline r y k τ δ ≤ deadline r y k τ' δ := by
  unfold deadline
  cases lastRestart r y k with
  | none => simp only [Option.elim]; linarith
  | some w =>
    simp only [Option.elim]
    have := max_le_max h (le_refl w)
    linarith

/-- An honest node that held an envelope at a cut sent or admitted it at an earlier event. The
statement of F2's `envelope_admitted` (Lemmas/Healing/HeadRelay, currently private), taken as a
named premise until it is exported. -/
def EnvelopeAdmitted (r : (epbsSystem ep V).Run) : Prop :=
  ∀ y m (P : Envelope (Fintype.card V)), (Reads.atCut r y m).node.ac.holds P →
    ∃ i < m, SendOrAdmitAt r y i (.envelope P)

/-- **Block-row step 2.** An honest acceptor of a child binding its parent `C` FULL holds a
binding envelope of `C` (F2's `full_parent_ready_of_accept`), which it admitted no later than the
acceptance; under the NetService message row every honest reader call at or after the acceptance's
deadline holds that envelope with a stamp strictly before the deadline. -/
theorem acceptor_envelope_at_reader {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    (hadm : EnvelopeAdmitted r) {g z : Time} (hnet : NetService r g z) {x : V} {i : Nat}
    {D C : Beacon (Fintype.card V)} {ρ : Nat} (hx : r.2.point.HonestAt x (evtTime r i))
    (hA : AcceptAt r x i D) (hp : D.parent = some ρ)
    (hC : (Reads.atCut r x (i + 1)).node.fg.blocks ρ = some C)
    (hf : D.acPayload.parentPayload = some C.acPayload.bid.digest) {y : V} {k : Nat}
    (hy : r.2.point.HonestAt y (evtTime r k)) (hc : IsCall r y k) (hz : evtTime r k ≤ z)
    (hd : deadline r y k (max (evtTime r i) g) r.1.ΔAC ≤ evtTime r k) :
    ∃ P : Envelope (Fintype.card V), P.Binds C id ∧
      ∃ u < deadline r y k (max (evtTime r i) g) r.1.ΔAC,
        (P, u) ∈ (Reads.atCut r y k).node.ac.envelopes := by
  obtain ⟨P, hP, hb, -⟩ := full_parent_ready_of_accept hv hA hp hC hf
  obtain ⟨i', hi', hs⟩ := hadm x (i + 1) P hP
  have hil : i < r.2.events.length := hA.1
  have hle : evtTime r i' ≤ evtTime r i := evtTime_mono hv (by omega) hil
  have hx' : r.2.point.HonestAt x (evtTime r i') := honestAt_of_le hle hx
  obtain ⟨u, hu, hmem⟩ := envelope_held_before_of_max hv hnet hx' hs hy hc hz
    (deadline_mono_start r y k (max_le_max hle (le_refl g)) _) hd
  exact ⟨P, hb, u, hu, hmem⟩

end Consensus.EpbsGoldilocks

end
