module
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Persists
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.RestoredCastService
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.EarlyCut
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ReselectCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.HeadEmitted
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.TreeFrom
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # An honestly held early line is in the restored caster's call store

A block held by an honest node at a cut by `ts s + 2Δ`, above the call store's finalized block,
is relayed by post-stop service to the slot-`(s + 1)` caster at a cut before its cast, so it is in
the caster's call store (as inside `restored_line_stamped_of_early_held`). -/

public section

namespace Consensus.EpbsGoldilocks.Correct

open Goldilocks ProtocolBlocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

/-- **Relay into the call store.** -/
theorem relay_into_store {r : (epbsSystem ep V).Run} (clean : CleanRun r)
    {b₁ : Time} (post : PostStopService r b₁) {v : HeadVote (Fintype.card V)} {i p s : Nat}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key v.signer) i)
    (hqv : q.emittedHead = some v) (cast : HonestHeadAt r (r.2.key v.signer) i p v)
    (slot : v.slot = s + 1) (restore : b₁ ≤ 4 * r.1.ΔAC * s + r.1.ΔAC)
    {D : Beacon (Fintype.card V)} {x : V} {k : Nat} (hk : k ≤ r.2.events.length)
    (hx : r.2.point.HonestAt x (r.2.cutTime k)) (hDk : D ∈ (Reads.atCut r x k).node.fg.tree)
    (hkt : r.2.cutTime k ≤ 4 * r.1.ΔAC * s + 2 * r.1.ΔAC)
    (hFD : Goldilocks.Anc (HonestBlocks r) (fgBeforeCall r (r.2.key v.signer) i p).F D) :
    D ∈ (fgBeforeCall r (r.2.key v.signer) i p).tree := by
  have hv := clean.1
  set y := r.2.key v.signer
  obtain ⟨len, hy, e₀, he₀, -⟩ := honestHeadAt_iff.mp cast
  have lift : ∀ {m : Nat}, m ≤ i → D ∈ (Reads.atCut r y m).node.fg.tree →
      D ∈ (fgBeforeCall r y i p).tree := fun hm h =>
    (fgBeforeCall_tree_bounds y i p).1 (atCut_tree_mono y hm h)
  rcases Family.tree_first x hDk with h0 | ⟨k₁, hk₁, hnew, hheld⟩
  · exact lift (Nat.zero_le _) h0
  obtain ⟨hacc, -⟩ := Family.new_block hv x hnew hheld
  have hl := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  have hk₁t : evtTime r k₁ ≤ r.2.cutTime k := hl.cutTime_mono (k₁ + 1) k (by omega) hk
  have hjt := hk₁t.trans hkt
  have hx' : r.2.point.HonestAt x (evtTime r k₁) := fun hf => hx (r.2.faultyAt_mono hk₁t hf)
  have hΔ := r.1.ΔAC_pos
  have lo : 4 * r.1.ΔAC * v.slot ≤ evtTime r i :=
    (emittedAt_time hv (emittedAt_of_honestHeadAt hv cast)).1
  rw [slot] at lo
  push_cast at lo
  have hr := head_cast_restarts hv hq hqv
  rw [slot, Nat.add_sub_cancel] at hr
  have hdl (m : Nat) (hm : m ≤ i) :
      deadline r y m (max (evtTime r k₁) b₁) r.1.ΔAC ≤ 4 * r.1.ΔAC * s + 3 * r.1.ΔAC := by
    have h1 := Family.deadline_le (r := r) (y := y) (k := m) (τ := max (evtTime r k₁) b₁)
      (δ := r.1.ΔAC) (fun l hl hR => hr l (hl.trans hm) hR)
    have h2 : max (max (evtTime r k₁) b₁) (4 * r.1.ΔAC * s) ≤ 4 * r.1.ΔAC * s + 2 * r.1.ΔAC :=
      max_le (max_le hjt (by linarith)) (by linarith)
    linarith
  obtain ⟨m, p', e', hm, he', hc', htm⟩ := post.relay _ _ _ hx' hacc y i p hy
    (List.getElem?_eq_some_iff.mp he₀).1 ((hdl i le_rfl).trans (by linarith)) hFD
  have hmi : m ≤ i := by rcases hm with h | ⟨h, -⟩ <;> omega
  have hmt : evtTime r m < 4 * r.1.ΔAC * s + 3 * r.1.ΔAC := htm.trans_le (hdl m hmi)
  have hlt : m < i := lt_of_le_of_ne hmi (fun h => by rw [h] at hmt; linarith)
  exact lift (Nat.succ_le_of_lt hlt)
    (Family.accept_tree hv ⟨hlt.trans len, e', List.mem_of_getElem? he', hc'⟩)

end Consensus.EpbsGoldilocks.Correct

end
