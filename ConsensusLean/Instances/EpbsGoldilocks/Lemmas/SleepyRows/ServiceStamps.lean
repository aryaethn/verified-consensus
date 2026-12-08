module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.HeadTransport
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.HeadEntries
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants

/-! # Stamped relay under AC service before a bound

The block and envelope relays of `ACServiceBefore` with the receipt stamps kept: an honest
node's stored block above a receiver's finalized block, and an envelope it held, reach a later
AC call of the receiver stamped before the relay deadline `max τ S + Δ`, where `τ` bounds the
source's events and `S` the receiver's restarts. HEAD ballots are `head_held_of_row` with
`headRelayRow_of_service`. Callers compare the stamps with a view's cut (a voter's freeze, a
proposer's slot start). -/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

private theorem receive_envelope_holds' {sp : Goldilocks.AC.ACParams} (A : State sp.n)
    (t : Time) (P : Envelope sp.n) (hg : P.root ≠ sp.genesisRoot) :
    (AC.receive sp A t (.envelope P)).holds P := by
  classical
  simp only [AC.receive]
  split
  · rename_i h; exact h.resolve_right hg
  · exact ⟨t, List.mem_cons_self⟩

/-- **A block an honest node stored reaches a later AC call, stamped before the deadline.** Let
`w` be honest at cut `i` with `B` in its store, and `y` honest at event `k` with a logged call
there, its restarts up to `k` by `S`, and `B` above its finalized block at `k`. If the deadline
`max (cutTime i) S + Δ` is at most the bound and the event's time, `B` is in `y`'s store at `k`
with an AC block entry stamped before the deadline. -/
theorem block_entry_of_service (hv : (epbsSystem ep V).Valid r) {b : Time}
    (hsvc : ACServiceBefore r b) {w : V} {i : Nat} (hil : i ≤ r.2.events.length)
    (hw : r.2.point.HonestAt w (r.2.cutTime i)) {B : Beacon (Fintype.card V)}
    (hB : B ∈ (Reads.atCut r w i).node.fg.tree) {y : V} {k : Nat}
    (hy : r.2.point.HonestAt y (evtTime r k)) (hc : 0 < (eventLog r y k).length) {S : Time}
    (hrs : ∀ k' ≤ k, RestartAt r y k' → evtTime r k' ≤ S)
    (hb : max (r.2.cutTime i) S + r.1.ΔAC ≤ b)
    (hk : max (r.2.cutTime i) S + r.1.ΔAC ≤ evtTime r k)
    (hanc : Goldilocks.Anc (HonestBlocks r) (Reads.atCut r y k).node.fg.F B) :
    B ∈ (Reads.atCut r y k).node.fg.tree ∧
      ∃ u < max (r.2.cutTime i) S + r.1.ΔAC,
        (eraseBlock B, u) ∈ (Reads.atCut r y k).node.ac.blocks := by
  have hΔ := r.1.ΔAC_pos
  have hl := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  have hkl : k < r.2.events.length := by
    by_contra! h
    simp [eventLog, List.getElem?_eq_none h] at hc
  have hi0 : (0 : Time) ≤ r.2.cutTime i := hl.cutTime_mono 0 i (Nat.zero_le _) hil
  rcases Family.tree_first w hB with h0 | ⟨e, he, hn, h1⟩
  · have h0' : B ∈ (Reads.atCut r y 0).node.fg.tree := h0
    obtain ⟨u, hu⟩ := (blockCorrespondence_iff.mp (blockCorrespondence_atCut r y 0)).1 B h0'
    have hu0 : u = 0 := by
      change (eraseBlock B, u) ∈ [((Family.params (Reads.atCut r y 0)).toParams.genesisBlock
        (epbsAC (Family.params (Reads.atCut r y 0))).genesisPayload, (0 : Time))] at hu
      exact (Prod.mk.inj (List.mem_singleton.mp hu)).2
    subst hu0
    exact ⟨store_tree_mono_le (Nat.zero_le k) hkl.le h0', 0,
      by have := le_max_left (r.2.cutTime i) S; linarith,
      Family.blocks_persist hv y (Nat.zero_le k) hu⟩
  obtain ⟨hacc, -⟩ := Family.new_block hv w hn h1
  have hei : evtTime r e ≤ r.2.cutTime i := hl.cutTime_mono (e + 1) i he hil
  have hwe : r.2.point.HonestAt w (evtTime r e) := fun hf => hw (r.2.faultyAt_mono hei hf)
  have he0 : 0 ≤ evtTime r e :=
    hl.cutTime_mono 0 (e + 1) (Nat.zero_le _) (show e + 1 ≤ r.2.events.length by omega)
  have hdl : ∀ k' ≤ k,
      deadline r y k' (evtTime r e) r.1.ΔAC ≤ max (r.2.cutTime i) S + r.1.ΔAC := by
    intro k' hk'
    have h1 := Family.deadline_le (r := r) (y := y) (k := k') (τ := evtTime r e) (δ := r.1.ΔAC)
      (fun j hj hR => hrs j (hj.trans hk') hR)
    have h2 : max (evtTime r e) S ≤ max (r.2.cutTime i) S := max_le_max hei le_rfl
    linarith
  obtain ⟨k'', p'', e'', hearl, he'', hcut'', hlt⟩ := hsvc.relay w e B hwe hacc he0 y k 0 hy hc
    ((hdl k le_rfl).trans hb) ((hdl k le_rfl).trans hk) hanc
  have hk'' : k'' < k := by rcases hearl with h | ⟨-, h⟩ <;> omega
  have hAy : AcceptAt r y k'' B := ⟨by omega, e'', List.mem_of_getElem? he'', hcut''⟩
  have hTa := Family.accept_tree hv hAy
  obtain ⟨u, hu, hule⟩ := Family.stored_block_entry hv y (by omega) hk'' hTa
  exact ⟨store_tree_mono_le hk'' hkl.le hTa, u,
    lt_of_le_of_lt hule (hlt.trans_le (hdl k'' hk''.le)), hu⟩

/-- **An envelope an honest node held reaches a later AC call, stamped before the deadline.**
Let `w` be honest at cut `i` holding `P`, and `y` honest at event `k` with a logged AC call there,
its restarts up to `k` by `S`. If the deadline `max (cutTime i) S + Δ` is at most the bound and
the event's time, `y` holds `P` at `k` with a receipt stamped before the deadline. -/
theorem envelope_entry_of_service (hv : (epbsSystem ep V).Valid r) {b : Time}
    (hsvc : ACServiceBefore r b) {w : V} {i : Nat} (hil : i ≤ r.2.events.length)
    (hw : r.2.point.HonestAt w (r.2.cutTime i)) {P : Envelope (Fintype.card V)}
    (hP : (Reads.atCut r w i).node.ac.holds P) {y : V} {k : Nat}
    (hy : r.2.point.HonestAt y (evtTime r k))
    (hc : ∃ (q : Nat) (e : LogEntry (Family.params (Reads.atCut r y k)))
        (ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y k)))),
        (eventLog r y k)[q]? = some e ∧ e.cut = .ac ℓ) {S : Time}
    (hrs : ∀ k' ≤ k, RestartAt r y k' → evtTime r k' ≤ S)
    (hb : max (r.2.cutTime i) S + r.1.ΔAC ≤ b)
    (hk : max (r.2.cutTime i) S + r.1.ΔAC ≤ evtTime r k) :
    ∃ u < max (r.2.cutTime i) S + r.1.ΔAC, (P, u) ∈ (Reads.atCut r y k).node.ac.envelopes := by
  have hl := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  obtain ⟨e, he, hs⟩ := Family.envelope_admitted hv w hP
  have hei : evtTime r e ≤ r.2.cutTime i := hl.cutTime_mono (e + 1) i he hil
  have hwe : r.2.point.HonestAt w (evtTime r e) := fun hf => hw (r.2.faultyAt_mono hei hf)
  have he0 : 0 ≤ evtTime r e :=
    hl.cutTime_mono 0 (e + 1) (Nat.zero_le _) (show e + 1 ≤ r.2.events.length by omega)
  have hdl : ∀ k' ≤ k,
      deadline r y k' (evtTime r e) r.1.ΔAC ≤ max (r.2.cutTime i) S + r.1.ΔAC := by
    intro k' hk'
    have h1 := Family.deadline_le (r := r) (y := y) (k := k') (τ := evtTime r e) (δ := r.1.ΔAC)
      (fun j hj hR => hrs j (hj.trans hk') hR)
    have h2 : max (evtTime r e) S ≤ max (r.2.cutTime i) S := max_le_max hei le_rfl
    linarith
  obtain ⟨q, e₀, ℓ, he₀, hℓ⟩ := hc
  have hkl : k < r.2.events.length := by
    by_contra! h
    simp [eventLog, List.getElem?_eq_none h] at he₀
  obtain ⟨use, -, k', p, e', hearl, he', hcase, hlt, -⟩ :=
    hsvc.message w e (.envelope P) hwe hs he0 y k q e₀ ℓ hy he₀ hℓ
      ((hdl k le_rfl).trans hb) ((hdl k le_rfl).trans hk)
  have hk'k : k' ≤ k := by rcases hearl with h | ⟨h, -⟩ <;> omega
  have hk'l : k' < r.2.events.length := by
    by_contra! h
    simp [eventLog, List.getElem?_eq_none h] at he'
  have hk'k' : k' < k := by
    rcases Nat.lt_or_eq_of_le hk'k with h | rfl
    · exact h
    · exact absurd (lt_of_lt_of_le hlt ((hdl k' le_rfl).trans hk)) (lt_irrefl _)
  have hmem := List.mem_of_getElem? he'
  have hpost : e'.acPost.holds P := by
    rcases hcase with ⟨-, ℓ', hℓ', hcall⟩ | hhold | ⟨hm, -⟩
    · obtain ⟨self, hstep⟩ := eventLog_ac_step r hv hmem hℓ'
      rw [hcall] at hstep
      have h1 := congrArg Prod.fst hstep
      change (AC.tryHead _ (AC.optimistic _ (AC.receive _ (eraseState e'.acPre) _ (.envelope P))
        (eraseFrame ℓ'.frame) _) (eraseFrame ℓ'.frame) _ self).1 = e'.acPost at h1
      obtain ⟨u, hu⟩ := receive_envelope_holds' (eraseState e'.acPre) (evtTime r k') P
        (envelope_root_ne_of_sendOrAdmit hv hs)
      refine ⟨u, ?_⟩
      rw [← h1, tryHead_envelopes, optimistic_envelopes]
      exact hu
    · exact hhold
    · exact hm.elim
  obtain ⟨u, hu⟩ := hpost
  have hu1 := entry_envelopes_cut hv y hmem _ hu
  obtain ⟨m, hm, hmu, -⟩ := envelope_receipt_cut r.2 hv y hk'l hu1
  have hmu' : r.2.cutTime m = u := hmu
  have hule : u ≤ evtTime r k' := by
    rw [← hmu']; exact hl.cutTime_mono m (k' + 1) hm hk'l
  exact ⟨u, lt_of_le_of_lt hule (hlt.trans_le (hdl k' hk'k)),
    envelopes_persist hv y (Nat.succ_le_of_lt hk'k') hkl.le _ hu1⟩

end Consensus.EpbsGoldilocks

end
