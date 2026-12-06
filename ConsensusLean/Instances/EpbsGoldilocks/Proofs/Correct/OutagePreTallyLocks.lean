module
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Persists
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.Timing
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AvailablePrefix
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Kernel
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PoolSeats
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlotRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.EmitOnce
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.HeadEntries
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.TallyIndex
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # Locks written before a restored cast in the same event

A tally `q'` that precedes an honest HEAD cast `q` of slot `s` in the same event `i` writes a lock
below its confirmation `x`. It cannot be regular: the regular phase `ts(m+1) + 2Δ` is never in a
voting window `[ts s, ts s + Δ]`. So it is optimistic, of the cast's slot, and its ¾ quorum has a
supporter outside the outage's charged seats (`outage_signer_counts_in_slot`), emitted by an
honest signer at an event `j ≤ i` with target above `x`. At `j = i` the supporter is the cast's own
ballot, which the tally read from the pool before the event or from an earlier release in the
delivered packet, so it was also emitted strictly before `i`. The strictly earlier casts of slots
after the restored label are above the origin `P`, hence so is the supporter, and `P` and the lock
target are comparable (`restored_pre_tally_writer_compatible`). -/

public section

namespace Consensus.EpbsGoldilocks.Correct

open Goldilocks ProtocolBlocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

private theorem tally_actor'' {r : (epbsSystem ep V).Run} {v : V} {j : Nat}
    {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r v j) {e} (he : r.2.events[j]? = some e) : e.node = v := by
  by_contra hn
  have h := (Family.atCut_succ_other (r := r) v (i := j) (fun e' he' => by
    rw [he] at he'
    cases he'
    exact hn)).1
  unfold Reads.talliesAt at hq
  dsimp only at hq
  rw [h, Nat.sub_self, List.take_zero, List.reverse_nil] at hq
  exact List.not_mem_nil hq

open Classical in
/-- **A writer before a restored cast in the same event is comparable with the origin.** -/
theorem restored_pre_tally_writer_compatible {r : (epbsSystem ep V).Run} (clean : CleanRun r)
    {T b₀ b₁ : Time} (hout : OutagePolicy r T b₀ b₁) (hn : 0 < (Model.pubOf r.1).n) {P : Node}
    {i : Nat} {v : HeadVote (Fintype.card V)} {q q' : Tally (Fintype.card V)}
    (honest : r.2.point.HonestAt (r.2.key v.signer) (evtTime r i))
    (hq : q ∈ Reads.talliesAt r (r.2.key v.signer) i) (emits : q.emittedHead = some v)
    (hq' : q' ∈ Reads.talliesAt r (r.2.key v.signer) i)
    (late : outageRestoredLabel (clock ep (Model.pubOf r.1) hn) b₁ < v.slot)
    (earlier : ∀ j < i, ∀ u, EmittedAt r u j →
      outageRestoredLabel (clock ep (Model.pubOf r.1) hn) b₁ < u.slot → RunExtends r P u.target)
    (pool : ∀ c ∈ q'.heads.held ∪ q'.heads.support, c.slot = q'.slot ∧
      ((∃ t, (c, t) ∈ (Reads.atCut r (r.2.key v.signer) i).node.ac.heads) ∨
        (∃ o x, r.2.events[i]? = some (.deliver (r.2.key v.signer) o (evtTime r i)) ∧
          x ∈ o.parts ∧ x.msg = .data (.ac (.head c)) ∧ Wire.authentic x (.head c)) ∨
        c.slot < v.slot))
    {l : Lock} {x : Node}
    (confirms : Compat.Confirms (Family.params (Reads.atCut r (r.2.key v.signer) i)) q' x)
    (path : LocalExtends (Reads.atCut r (r.2.key v.signer) (i + 1)) l.target x) :
    CompatibleNodes r P l.target := by
  let y := r.2.key v.signer
  let sp := Family.params (Reads.atCut r y i)
  let η := (12 * (ep.k : Time) + 7) * r.1.ΔAC
  have hv := clean.1
  have hΔ := r.1.ΔAC_pos
  obtain ⟨e₀, he₀, -⟩ := cast_event r hv hq emits
  have hi : i < r.2.events.length := (List.getElem?_eq_some_iff.mp he₀).1
  obtain ⟨-, hqt, hvlo, hvhi⟩ := head_cast_sends hv hq emits
  obtain ⟨-, -, hvs, -⟩ := walkInput_of_head_cast r hv hq emits
  have hq't : q'.time = evtTime r i := (tally_frame_retained r.2 hv y i hi q' hq').1
  have hsub := store_subset_honestBlocks hv (Nat.succ_le_of_lt hi) honest
  have toRun {a b : Node} (h : LocalExtends (Reads.atCut r y (i + 1)) a b) : RunExtends r a b :=
    runExtends_of_local hsub (hsub (Goldilocks.Store.cache_invariants _ _ _ _
      (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y (i + 1))).1).1) h
  rcases Compat.confirms_iff.mp confirms with ⟨hreg, -⟩ | ⟨hopt, -⟩
  · -- a regular tally is never in a voting window
    exfalso
    obtain ⟨_, _, _, _, _, hr, _, _, _, _⟩ := Family.regular_event hv y hq' hreg
    have ht := (AC.regTally_iff.mp hr).1
    change q'.time = 4 * r.1.ΔAC * (q'.slot + 1 : Nat) + 2 * r.1.ΔAC at ht
    rw [hq't] at ht
    push_cast at ht
    by_cases h : (q'.slot : Int) + 2 ≤ v.slot
    · have hm := Int.mul_le_mul_of_nonneg_left h (show 0 ≤ 4 * r.1.ΔAC by positivity)
      linarith
    · have h' : (v.slot : Int) ≤ q'.slot + 1 := by omega
      have hm := Int.mul_le_mul_of_nonneg_left h' (show 0 ≤ 4 * r.1.ΔAC by positivity)
      linarith
  -- an optimistic tally of the cast's slot
  obtain ⟨_, _jn, _ve, hselect⟩ := (Compat.confirms_iff.mp confirms).resolve_left
    (fun h => by rw [hopt] at h; cases h.1)
  have hq's : q'.slot = v.slot := by
    have h1 := (AC.optTally_iff.mp (Family.optimistic_event hv y hq' hopt)).1
    rw [h1, hq't, hvs, ← hqt]
  -- its supporters are pooled after the event
  obtain ⟨p', e', he', hd'⟩ := (mem_talliesAt_iff hv).mp hq'
  obtain ⟨ℓ', hc'⟩ := tallyDelta_ac he' hd'
  obtain ⟨self, hr⟩ := eventLog_ac_step r hv (List.mem_of_getElem? he') hc'
  have hnr : ℓ'.call ≠ .restart := by
    intro h
    rw [h] at hr
    have ht : e'.acPost.tallies = e'.acPre.tallies := (congrArg (fun z => z.1.tallies) hr).symm
    rw [tallyDelta_eq, ht, Nat.sub_self, List.take_zero] at hd'
    cases hd'
  obtain ⟨qs, hqs, hO⟩ := AC.optimistic_step e'.acPre ℓ'.frame (evtTime r i) self ℓ'.call hnr
  rw [congrArg Prod.fst hr] at hqs hO
  have hmem := hd'
  rw [tallyDelta_eq, hqs, List.length_append, Nat.add_sub_cancel, List.take_left] at hmem
  have hsupp := (AC.optTally_iff.mp (hO q' hmem hopt)).2.2
  -- the charged seats are fewer than half the committee at the event
  let z := evtTime r i
  let D := {q'.heads with held := q'.heads.support}
  let K := r.2.sel (.c1 q'.slot)
  have hcard := hv.selValid (.c1 q'.slot)
  change K.card = min ep.headSeats (Fintype.card V) at hcard
  have hne : K.Nonempty := Finset.card_pos.mp
    (hcard ▸ lt_min ep.headSeats_pos (Fintype.card_pos_iff.mpr ⟨y⟩))
  have hz : z ≤ r.2.horizon := (hv.in_horizon _ (List.mem_of_getElem? he₀)).2.trans_eq'
    (Family.evtTime_of he₀).symm
  have hη : r.1.ΔAC ≤ η := by
    have hk : (2 : Time) ≤ ep.k := by exact_mod_cast ep.two_le_k
    change r.1.ΔAC ≤ (12 * (ep.k : Time) + 7) * r.1.ΔAC
    nlinarith
  have hstart : max 0 (z - η) ≤ 4 * r.1.ΔAC * q'.slot := by
    rw [hq's]
    exact max_le (by positivity) (by linarith)
  let B := K.filter fun k => r.2.key k ∈
    ((r.2.point.retain z).awakeIn (max 0 (z - η)) z \
      (r.2.point.retain z).readyAt (max ((epbsSystem ep V).cDur (epbsContract ep) r) (η - 1)) z)
      ∪ r.2.point.faultyAt z
  have counts : 2 * B.card < K.card := (outage_signer_counts_in_slot hout q'.slot z hz hne
    (u := z) ⟨by rw [hq's]; exact hvlo, by rw [hq's]; linarith⟩
    ⟨hstart.trans (by rw [hq's]; exact hvlo), le_rfl⟩).2
  have hquorum := Confirmation.actual_quorum_of_optimisticSelect hselect
    (.refl : Extends q'.frame x x)
  have hseats : K.card = sp.committeeSize := hcard.trans (min_comm ..)
  change 3 * sp.committeeSize ≤ 4 * (Confirmation.actual q'.frame D x).card at hquorum
  have outside : ∃ k ∈ Confirmation.actual q'.frame D x, k ∉ B := by
    by_contra! h
    have hs := Finset.card_le_card h
    omega
  obtain ⟨k, hk, hkB⟩ := outside
  obtain ⟨a, ha, rfl, hxa, _⟩ := Compat.mem_actual hk
  have backed b (hb : b ∈ D.held) :
      b.slot = q'.slot ∧ (Reads.atCut r y (i + 1)).node.ac.heads.counts b := by
    obtain ⟨u, hu, hs⟩ := hsupp b hb
    exact ⟨hs, Or.inl (List.mem_map.mpr
      ⟨(b, u), entry_heads_cut hv y (List.mem_of_getElem? he') _ hu, rfl⟩)⟩
  obtain ⟨-, emitsBefore⟩ := outage_declaration_signers (z := z) hv (Nat.succ_le_of_lt hi)
    backed hstart le_rfl
  obtain ⟨j, hj, hE⟩ := emitsBefore a ha hkB
  have has : a.slot = v.slot := ((backed a ha).1).trans hq's
  -- the supporter, or the cast's own ballot it is, was emitted strictly before the event
  have hPa : RunExtends r P a.target := by
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj | rfl
    · exact earlier j hj a hE (has ▸ late)
    obtain ⟨Q, hQ, -, -⟩ := emittedAt_iff.mp hE
    have hkey : r.2.key a.signer = y := (tally_actor'' hQ he₀).symm.trans (tally_actor'' hq he₀)
    have hvE : EmittedAt r v j := by
      rw [emittedAt_iff]
      exact ⟨q, hq, emits, hqt ▸ honest⟩
    have hav := honestEmitsOnce_iff.mp (honestEmitsOnce_of_run hv) a v j j hE hvE
      (r.2.key.injective hkey) has
    subst hav
    obtain ⟨-, hsrc⟩ := pool a (Finset.mem_union_right _ ha)
    rcases hsrc with ⟨t, ht⟩ | ⟨o, w, hd, hw, hm, hauth⟩ | hlt
    · have hcut : r.2.cutTime j ≤ evtTime r j := cutTime_le hv (Nat.le_succ j) hi
      obtain ⟨j', hj', hE'⟩ := pool_ballot_emitted hv hi.le ht
        (fun hf => honest (r.2.point.faultyAt_mono hcut hf))
      exact earlier j' hj' a hE' late
    · have hsig : r.2.signerOf w = some y := by
        have hAuth : w.auth = .signed a.signer (.c1 a.slot) := hauth
        obtain ⟨auth, msg, parts⟩ := w
        change auth = _ at hAuth
        subst auth
        rfl
      have hv' : r.2.ExecutionValid := hv
      obtain ⟨i', t', hi', hsend, hrel⟩ := hv'.unforgeable j y o (evtTime r j) hd w hw y hsig honest
      obtain ⟨j', hj', hE'⟩ := emittedAt_of_release hv hsend hrel hm
      exact earlier j' (lt_of_le_of_lt hj' hi') a hE' late
    · exact (lt_irrefl _ hlt).elim
  have hla : RunExtends r l.target a.target :=
    runExtends_trans (toRun path) (runExtends_of_tally hv hi honest hq' hxa)
  exact run_extends_total clean hPa hla

end Consensus.EpbsGoldilocks.Correct

end
