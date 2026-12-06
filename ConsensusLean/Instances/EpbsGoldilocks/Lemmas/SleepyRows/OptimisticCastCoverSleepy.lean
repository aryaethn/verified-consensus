module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OptimisticCastCover
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.SlottedConfirmation
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Sleepy
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ServiceStamps
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReadMajority
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Invariant
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.TallyIndex
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.HeadTransport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.EmitOnce
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PoolSeats
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SuccessorCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Votes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.EmitOnce
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.RefinedAncestry
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # The optimistic writer cover at a later cast, in a Sleepy run

The Sleepy form of `optimistic_cast_cover`: the supporters of an honest optimistic read of slot
`k` selecting `x` reach an honest slot-`(k+1)` HEAD's cast views by the freeze `ts(k) + 3Δ`
under AC service before the horizon (`head_held_of_row`, `block_entry_of_service`,
`envelope_entry_of_service`): each is held, supported and above `y ⪯ x` there, or its seat holds
two ballots. They are a three-quarter quorum of the committee (`optimistic_quorum`); a seat of
the cover that equivocates in the views is compromised by the cast, hence among the fewer than
half compromised by `min (ts(k) + 6Δ) horizon` (`committee_bound_capped`). So the cover outnumbers
the participants outside it or equivocating. `optimistic_cast_cover_sleepy_of_event` takes the
confirmation as a logged event before `ts(k+1)` (necessarily optimistic) instead of a tally. -/

public section

namespace Consensus.EpbsGoldilocks

open Family FGProjection.RunCuts

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- The cast of an honest HEAD is a logged AC call of its signer. -/
private theorem cast_call (hv : (epbsSystem ep V).Valid r) {a : HeadVote (Fintype.card V)}
    {j : Nat} (ha : EmittedAt r a j) :
    ∃ (q : Nat) (e : LogEntry (Family.params (Reads.atCut r (r.2.key a.signer) j)))
      (ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r (r.2.key a.signer) j)))),
      (eventLog r (r.2.key a.signer) j)[q]? = some e ∧ e.cut = .ac ℓ := by
  obtain ⟨Q, hQ, hQa, -⟩ := emittedAt_iff.mp ha
  obtain ⟨⟨-, -, cc, hcc, ℓ, hcut, -⟩, -⟩ := head_cast_sends hv hQ hQa
  obtain ⟨p, hp⟩ := List.mem_iff_getElem?.mp hcc
  exact ⟨p, cc, ℓ, hp, hcut⟩

/-- The cast's time and restarts: the caster has not restarted since `ts(a.slot - 1)`, is honest
at its cast event, which is at or after `ts(a.slot)` and within the horizon. -/
private theorem cast_facts (hv : (epbsSystem ep V).Valid r) {a : HeadVote (Fintype.card V)}
    {j : Nat} (ha : EmittedAt r a j) {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r (r.2.key a.signer) j) (hqa : q.emittedHead = some a)
    (hqh : r.2.point.HonestAt (r.2.key a.signer) q.time) :
    (∀ j' ≤ j, RestartAt r (r.2.key a.signer) j' →
      evtTime r j' ≤ 4 * r.1.ΔAC * (a.slot - 1 : Nat)) ∧
    r.2.point.HonestAt (r.2.key a.signer) (evtTime r j) ∧
    (4 * r.1.ΔAC * (a.slot : Int) ≤ evtTime r j) ∧ evtTime r j ≤ r.2.horizon := by
  obtain ⟨-, ht, hlow, -⟩ := head_cast_sends hv hq hqa
  have hjl : j < r.2.events.length := emittedAt_lt_length hv ha
  refine ⟨head_cast_restarts hv hq hqa, ht ▸ hqh, hlow, ?_⟩
  simp only [evtTime, Model.Run.cutTime, List.getElem?_eq_getElem hjl]
  exact ((show r.2.ExecutionValid from hv).in_horizon _ (List.getElem_mem hjl)).2

private theorem views_held_pooled' {a : HeadVote (Fintype.card V)} {j : Nat}
    {q : Tally (Fintype.card V)} {A : State (Fintype.card V)}
    (hA : CastState r (r.2.key a.signer) j q a A) {c : HeadVote (Fintype.card V)}
    (hc : c ∈ (AC.views (params (Reads.atCut r (r.2.key a.signer) j)) A q.frame q.time
      false).held) :
    c.slot = a.slot - 1 ∧
      ∃ c₀ u, (c₀, u) ∈ (Reads.atCut r (r.2.key a.signer) (j + 1)).node.ac.heads ∧
      c₀.signer = c.signer ∧ c₀.slot = c.slot ∧ (c₀ ≠ c → ∃ c₁ u₁,
        (c₁, u₁) ∈ (Reads.atCut r (r.2.key a.signer) (j + 1)).node.ac.heads ∧ c₁ ≠ c₀ ∧
        c₁.signer = c.signer ∧ c₁.slot = c.slot) := by
  obtain ⟨-, -, has, -, -, -, -, hAH, -⟩ := castState_iff.mp hA
  obtain ⟨hs, hsrc⟩ := views_held_slot hc
  refine ⟨has ▸ hs, ?_⟩
  rcases hsrc with ⟨u, hu⟩ | hcnt | ⟨x, hx, y, hy, hxy, hxs, hys, hxk, hyk⟩
  · exact ⟨c, u, hAH hu, rfl, rfl, fun h => (h rfl).elim⟩
  · obtain ⟨⟨c', u⟩, hu, rfl⟩ := List.mem_map.mp hcnt
    exact ⟨c', u, hAH hu, rfl, rfl, fun h => (h rfl).elim⟩
  · obtain ⟨⟨x', ux⟩, hux, rfl⟩ := List.mem_map.mp hx
    obtain ⟨⟨y', uy⟩, huy, rfl⟩ := List.mem_map.mp hy
    exact ⟨x', ux, hAH hux, hxk, hxs, fun _ => ⟨y', uy, hAH huy, fun h => hxy h.symm, hyk, hys⟩⟩

private theorem quorum_count' {N C : Nat} (sel S Fs bad : Finset (Fin N)) (hsel : sel.card = C)
    (hS : S ⊆ sel) (hq : 3 * C ≤ 4 * S.card) (hF : 2 * Fs.card < C)
    (hbad : ∀ k ∈ bad, (k ∈ sel ∧ k ∉ S) ∨ (k ∈ S ∧ k ∈ Fs)) :
    bad.card < S.card ∧ C ≤ 2 * S.card := by
  have h1 : bad ⊆ (sel \ S) ∪ (S ∩ Fs) := fun k hk => by
    rcases hbad k hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨h1, h2⟩)
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨h1, h2⟩)
  have := Finset.card_le_card h1
  have := Finset.card_union_le (sel \ S) (S ∩ Fs)
  have := Finset.card_sdiff_of_subset hS
  have := Finset.card_le_card (Finset.inter_subset_right (s₁ := S) (s₂ := Fs))
  have := Finset.card_le_card hS
  omega

/-- A held ballot of the cast's views whose seat is honest at the cast was emitted. -/
private theorem views_held_emitted' (hv : (epbsSystem ep V).Valid r)
    {a : HeadVote (Fintype.card V)} {j : Nat} (ha : EmittedAt r a j)
    {q : Tally (Fintype.card V)} {A : State (Fintype.card V)}
    (hA : CastState r (r.2.key a.signer) j q a A) {c : HeadVote (Fintype.card V)}
    (hc : c ∈ (AC.views (params (Reads.atCut r (r.2.key a.signer) j)) A q.frame q.time
      false).held) (honest : r.2.point.HonestAt (r.2.key c.signer) (r.2.cutTime (j + 1))) :
    ∃ jc, EmittedAt r c jc := by
  have hjl : j < r.2.events.length := emittedAt_lt_length hv ha
  have once := honestEmitsOnce_iff.mp (honestEmitsOnce_of_run hv)
  obtain ⟨-, c₀, u, hu, hk₀, hs₀, hpair⟩ := views_held_pooled' hA hc
  obtain ⟨j₀, -, he₀⟩ := pool_ballot_emitted hv (i := j + 1) hjl hu (by rw [hk₀]; exact honest)
  by_cases h : c₀ = c
  · exact ⟨j₀, h ▸ he₀⟩
  · obtain ⟨c₁, u₁, hu₁, h10, hk₁, hs₁⟩ := hpair h
    obtain ⟨j₁, -, he₁⟩ := pool_ballot_emitted hv (i := j + 1) hjl hu₁ (by rw [hk₁]; exact honest)
    exact absurd (once c₁ c₀ j₁ j₀ he₁ he₀ (hk₁.trans hk₀.symm) (hs₁.trans hs₀.symm)) h10

/-- A seat honest at the cast holds at most one ballot in the cast's views. -/
private theorem views_cast_unique (hv : (epbsSystem ep V).Valid r)
    {a : HeadVote (Fintype.card V)} {j : Nat} (ha : EmittedAt r a j)
    {q : Tally (Fintype.card V)} {A : State (Fintype.card V)}
    (hA : CastState r (r.2.key a.signer) j q a A) {c c' : HeadVote (Fintype.card V)}
    (hc : c ∈ (AC.views (params (Reads.atCut r (r.2.key a.signer) j)) A q.frame q.time
      false).held)
    (hc' : c' ∈ (AC.views (params (Reads.atCut r (r.2.key a.signer) j)) A q.frame q.time
      false).held)
    (hk : c'.signer = c.signer)
    (hck : r.2.point.HonestAt (r.2.key c.signer) (r.2.cutTime (j + 1))) : c' = c := by
  obtain ⟨jc, hec⟩ := views_held_emitted' hv ha hA hc hck
  obtain ⟨jc', hec'⟩ := views_held_emitted' hv ha hA hc' (hk ▸ hck)
  obtain ⟨hs, -⟩ := views_held_pooled' hA hc
  obtain ⟨hs', -⟩ := views_held_pooled' hA hc'
  exact (honestEmitsOnce_iff.mp (honestEmitsOnce_of_run hv)) c' c jc' jc hec' hec hk
    (hs'.trans hs.symm)

/-- **An optimistic read's supporter reaches the voter before the freeze**, under AC service: it
was admitted by the reader before `ts(a.slot - 1) + 2Δ`, so it is pooled at the voter's cut
before the cast stamped before `ts(a.slot - 1) + 3Δ`, or two other ballots of its seat and slot
are (`head_held_of_row`). -/
private theorem optSupporter_relayed_sleepy (hv : (epbsSystem ep V).Valid r)
    (hsvc : ACServiceBefore r r.2.horizon) {a : HeadVote (Fintype.card V)} {j : Nat}
    (ha : EmittedAt r a j) {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r (r.2.key a.signer) j) (hqa : q.emittedHead = some a)
    (hqh : r.2.point.HonestAt (r.2.key a.signer) q.time)
    {v₀ : V} {j' : Nat} (hj'l : j' < r.2.events.length)
    (hv₀ : r.2.point.HonestAt v₀ (r.2.cutTime (j' + 1)))
    {q' : Tally (Fintype.card V)} (hq' : q' ∈ Reads.talliesAt r v₀ j')
    (hk' : q'.kind = .optimistic) (hqs : q'.slot = a.slot - 1) (ha2 : 1 ≤ a.slot)
    {c : HeadVote (Fintype.card V)} (hc : c ∈ q'.heads.support) :
    let H := (Reads.atCut r (r.2.key a.signer) j).node.ac.heads
    c.slot = a.slot - 1 ∧
    ((∃ u, u < 4 * r.1.ΔAC * (a.slot - 1 : Nat) + 3 * r.1.ΔAC ∧ (c, u) ∈ H) ∨
      ∃ c₁ c₂ : HeadVote (Fintype.card V), c₁ ≠ c₂ ∧ c₁ ≠ c ∧ c₂ ≠ c ∧
        c₁.signer = c.signer ∧ c₂.signer = c.signer ∧ c₁.slot = c.slot ∧ c₂.slot = c.slot ∧
        (∃ u, u < 4 * r.1.ΔAC * (a.slot - 1 : Nat) + 3 * r.1.ΔAC ∧ (c₁, u) ∈ H) ∧
        ∃ u, u < 4 * r.1.ΔAC * (a.slot - 1 : Nat) + 3 * r.1.ΔAC ∧ (c₂, u) ∈ H) := by
  intro H
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hs1 : ((a.slot - 1 : Nat) : Int) = (a.slot : Int) - 1 := by omega
  obtain ⟨hqs', htime, hsup⟩ := AC.optTally_iff.mp (optimistic_event hv v₀ hq' hk')
  obtain ⟨u, hu, hcs⟩ := hsup c hc
  have hcs' : c.slot = a.slot - 1 := hcs.trans hqs
  obtain ⟨e, he, hsend, heu⟩ := pool_head_admitted hv hu
  have hqt : q'.time = r.2.cutTime (j' + 1) :=
    (tally_frame_retained r.2 hv v₀ j' hj'l q' hq').1
  have hej : evtTime r e ≤ evtTime r j' := cutTime_le hv (by omega) (by omega)
  have hτ0 : evtTime r j' < 4 * r.1.ΔAC * (a.slot - 1 : Nat) + 2 * r.1.ΔAC := by
    change r.2.cutTime (j' + 1) < _
    rw [← hqt, ← hqs]
    exact htime
  have hve : r.2.point.HonestAt v₀ (evtTime r e) :=
    fun hf => hv₀ (r.2.point.faultyAt_mono hej hf)
  have he0 : 0 ≤ evtTime r e := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r
    hv).cutTime_mono 0 (e + 1) (Nat.zero_le _) (show e + 1 ≤ r.2.events.length by omega)
  obtain ⟨hrs, hvj, hlowj, hjH⟩ := cast_facts hv ha hq hqa hqh
  refine ⟨hcs', ?_⟩
  have hm0 : (0 : Time) ≤ 4 * r.1.ΔAC * (c.slot : Nat) := by positivity
  have h := head_held_of_row hv (headRelayRow_of_service hv hsvc) hve hsend he0
    (T := 4 * r.1.ΔAC * (c.slot : Nat) + 3 * r.1.ΔAC)
    (by
      rw [max_eq_left he0]
      have : max (evtTime r e) (4 * r.1.ΔAC * (c.slot : Nat)) ≤
          4 * r.1.ΔAC * (c.slot : Nat) + 2 * r.1.ΔAC :=
        max_le (by rw [hcs']; linarith) (by linarith)
      linarith)
    (by linarith) hvj (cast_call hv ha)
    (by
      have : 4 * r.1.ΔAC * (c.slot : Nat) + 3 * r.1.ΔAC ≤ evtTime r j := by
        rw [hcs', hs1]; linarith
      linarith)
    (by rw [hcs', hs1]; rw [hs1] at hrs; linarith)
    (by rw [hcs']; exact hrs)
  rw [hcs'] at h
  rcases h with h | ⟨c₁, c₂, h12, h1, h2, hk1, hk2, hs1, hs2, hp1, hp2⟩
  · exact Or.inl h
  · exact Or.inr ⟨c₁, c₂, h12, h1, h2, hk1, hk2, hs1.trans hcs'.symm, hs2.trans hcs'.symm, hp1,
      hp2⟩

/-- **An optimistic writer's pooled supporter covers `b` at the cast**, under AC service: its
target block and, when FULL, its envelope reach the voter before the freeze
(`block_entry_of_service`, `envelope_entry_of_service`; the target is above the voter's
finalized block because `b` is in the cast frame and below `x`, below the target). -/
private theorem optSupporter_cover_sleepy (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) (hsvc : ACServiceBefore r r.2.horizon)
    {a : HeadVote (Fintype.card V)} {j : Nat} (ha : EmittedAt r a j)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key a.signer) j)
    (hqa : q.emittedHead = some a) (hqh : r.2.point.HonestAt (r.2.key a.signer) q.time)
    {A : State (Fintype.card V)} (hA : CastState r (r.2.key a.signer) j q a A)
    {P : Beacon (Fintype.card V)} (hP : P ∈ HonestBlocks r) {b : Beacon (Fintype.card V)}
    (hb : b ∈ q.frame.tree) (hbr : b.root = P.root) (ha1 : 1 ≤ a.slot)
    {v₀ : V} {j' : Nat} (hj'l : j' < r.2.events.length)
    (hv₀ : r.2.point.HonestAt v₀ (r.2.cutTime (j' + 1)))
    {q' : Tally (Fintype.card V)} (hq' : q' ∈ Reads.talliesAt r v₀ j')
    (hk' : q'.kind = .optimistic) (hqs : q'.slot = a.slot - 1)
    {y x : Node} (hPy : P.root = y.root) (hyx : RunExtends r y x)
    {c : HeadVote (Fintype.card V)} (hc : c ∈ q'.heads.support)
    (hcx : Extends q'.frame x c.target) (hcs : c.slot = a.slot - 1)
    (hpool : ∃ u, u < 4 * r.1.ΔAC * (a.slot - 1 : Nat) + 3 * r.1.ΔAC ∧
      (c, u) ∈ (Reads.atCut r (r.2.key a.signer) j).node.ac.heads) :
    c ∈ (AC.views (params (Reads.atCut r (r.2.key a.signer) j)) A q.frame q.time false).held ∧
      c ∈ (AC.views (params (Reads.atCut r (r.2.key a.signer) j)) A q.frame q.time false).support ∧
      Extends q.frame ⟨b.root, .pending⟩ c.target := by
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hv' : r.2.ExecutionValid := hv
  have hcoh := heldBlocks_coherent hv hnc
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    hcoh.1.mono honestBlocks_subset_held
  obtain ⟨hqt, htree⟩ := tally_frame_retained r.2 hv' v₀ j' hj'l q' hq'
  have hsub := store_subset_honestBlocks hv (Nat.succ_le_of_lt hj'l) hv₀
  obtain ⟨⟨B₁, hB₁, hB₁r, hB₁s, hB₁sh⟩, -, hfull⟩ :=
    (optReceipts_iff _ _ _).mp (optimistic_tally_receipts r hv hq') hk' c hc
  obtain ⟨T, hT, rfl⟩ := htree hB₁
  have hTH : T ∈ HonestBlocks r := hsub hT
  have hTr : T.root = c.target.root := hB₁r
  -- `T` is above `P`
  have hyc : RunExtends r y c.target :=
    runExtends_trans hyx (runExtends_of_tally hv hj'l hv₀ hq' hcx)
  obtain ⟨C₀, -, hext⟩ := runExtends_iff.mp hyc
  have hext' : Extends ⟨HonestBlocks r, C₀, ∅⟩ ⟨P.root, y.status⟩ c.target := by
    rw [hPy]; exact hext
  obtain ⟨C, hC, hCr, hPC⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, C₀, ∅⟩) hinj hP hext'
  obtain rfl : C = T := hinj hC hTH (hCr.trans hTr.symm)
  have hPT : Goldilocks.Anc (HonestBlocks r) P C := hPC
  -- the read is early
  obtain ⟨-, htime, -⟩ := AC.optTally_iff.mp (optimistic_event hv v₀ hq' hk')
  have hτ0 : evtTime r j' < 4 * r.1.ΔAC * (a.slot - 1 : Nat) + 2 * r.1.ΔAC := by
    change r.2.cutTime (j' + 1) < _
    rw [← hqt, ← hqs]
    exact htime
  have hbs : a.slot = (a.slot - 1) + 1 := by omega
  obtain ⟨-, -, -, -, -, -, -, -, hFP, -⟩ := castStore_facts hv hnc hq hqa hqh hP hb hbr
  -- the block entry at the voter
  have hcall := cast_call hv ha
  have hlen : 0 < (eventLog r (r.2.key a.signer) j).length := by
    obtain ⟨p, e, ℓ, hp, -⟩ := hcall
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) (List.getElem?_eq_some_iff.mp hp).1
  obtain ⟨hrs, hvj, hlowj, hjH⟩ := cast_facts hv ha hq hqa hqh
  have hD : max (r.2.cutTime (j' + 1)) (4 * r.1.ΔAC * (a.slot - 1 : Nat)) + r.1.ΔAC <
      4 * r.1.ΔAC * (a.slot - 1 : Nat) + 3 * r.1.ΔAC := by
    have : max (r.2.cutTime (j' + 1)) (4 * r.1.ΔAC * (a.slot - 1 : Nat)) <
        4 * r.1.ΔAC * (a.slot - 1 : Nat) + 2 * r.1.ΔAC := max_lt hτ0 (by linarith)
    linarith
  have hDj : max (r.2.cutTime (j' + 1)) (4 * r.1.ΔAC * (a.slot - 1 : Nat)) + r.1.ΔAC ≤
      evtTime r j := by
    have h1 : ((a.slot - 1 : Nat) : Int) = (a.slot : Int) - 1 := by omega
    have h2 : 4 * r.1.ΔAC * (a.slot - 1 : Nat) + 3 * r.1.ΔAC ≤ evtTime r j := by
      rw [h1]; linarith
    exact hD.le.trans h2
  have hent := block_entry_of_service hv hsvc (Nat.succ_le_of_lt hj'l) hv₀ hT hvj hlen hrs
    (hDj.trans hjH) hDj (hFP.trans hPT)
  obtain ⟨-, u, hu', hu⟩ := hent
  have huF : u < 4 * r.1.ΔAC * (a.slot - 1 : Nat) + 3 * r.1.ΔAC := hu'.trans hD
  refine ballot_cover hv hnc ha hq hqa hqh hA hP hb hbr ha1 hcs hpool hTH hTr hPT
    ⟨hB₁s, hB₁sh⟩ ⟨⟨eraseBlock C, u, hu, hTr, huF⟩, fun hf => ?_⟩
  obtain ⟨E, w, hE, B, w', hB, hBr, hBind⟩ := hfull hf
  -- the binding block is `C`
  have hbc := (blockCorrespondence_iff.mp (blockCorrespondence_atCut r v₀ (j' + 1))).2.1
  have hBind' : E.Binds (eraseBlock C) id := by
    rcases hB with hB | hB
    · obtain ⟨D, hD, rfl⟩ := hbc B w' hB
      obtain rfl : D = C := hinj (hsub hD) hTH (hBr.trans hTr.symm)
      exact hBind
    · obtain ⟨D, hD, hDe⟩ := hbc _ w' hB
      have hDr : D.root = B.root := by
        have := congrArg Goldilocks.Block.root hDe
        exact this
      obtain rfl : D = C := hinj (hsub hD) hTH (hDr.trans (hBr.trans hTr.symm))
      have h : E.Binds (eraseBlock B) id := hBind
      rwa [← hDe] at h
  -- the envelope at the voter
  obtain ⟨t, ht, hEt⟩ := envelope_entry_of_service hv hsvc (Nat.succ_le_of_lt hj'l) hv₀ ⟨w, hE⟩
    hvj hcall hrs (hDj.trans hjH) hDj
  exact ⟨eraseBlock C, E, u, hu, hTr, hBind', t, ht.trans hD, hEt⟩
private theorem optSupporters_in_cast_views_sleepy (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) (hsvc : ACServiceBefore r r.2.horizon)
    {a : HeadVote (Fintype.card V)} {j : Nat} (ha : EmittedAt r a j)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key a.signer) j)
    (hqa : q.emittedHead = some a) (hqh : r.2.point.HonestAt (r.2.key a.signer) q.time)
    {A : State (Fintype.card V)} (hA : CastState r (r.2.key a.signer) j q a A)
    {P : Beacon (Fintype.card V)} (hP : P ∈ HonestBlocks r) {b : Beacon (Fintype.card V)}
    (hb : b ∈ q.frame.tree) (hbr : b.root = P.root) (ha1 : 1 ≤ a.slot)
    {v₀ : V} {j' : Nat} (hj'l : j' < r.2.events.length)
    (hv₀ : r.2.point.HonestAt v₀ (r.2.cutTime (j' + 1)))
    {q' : Tally (Fintype.card V)} (hq' : q' ∈ Reads.talliesAt r v₀ j')
    (hk' : q'.kind = .optimistic) (hqs : q'.slot = a.slot - 1)
    {y x : Node} (hPy : P.root = y.root) (hyx : RunExtends r y x)
    (hconf : Compat.Confirms (Family.params (Reads.atCut r v₀ j')) q' x) :
    let M := AC.views (params (Reads.atCut r (r.2.key a.signer) j)) A q.frame q.time false
    ∀ c ∈ optimisticSupporters q' x, c.signer ∈ M.participants ∧
      ((c ∈ M.held ∧ c ∈ M.support ∧ Extends q.frame ⟨b.root, .pending⟩ c.target) ∨
        1 < (M.held.filter fun v : HeadVote (Fintype.card V) => v.signer = c.signer).card) := by
  intro M c hcm
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  obtain ⟨-, hsupp⟩ := optimistic_quorum hk' hconf
  obtain ⟨hcsup, hcx⟩ := hsupp c hcm
  obtain ⟨⟨hLH, -, -, -⟩, -, has, -⟩ := castState_iff.mp hA
  have hs0 : (params (Reads.atCut r (r.2.key a.signer) j)).slot q.time ≠ 0 := by
    rw [← has]; omega
  have hF : Goldilocks.AC.freeze (params (Reads.atCut r (r.2.key a.signer) j))
      ((params (Reads.atCut r (r.2.key a.signer) j)).slot q.time) =
      4 * r.1.ΔAC * (a.slot - 1 : Nat) + 3 * r.1.ΔAC := by
    rw [← has]
    unfold Goldilocks.AC.freeze
    rw [show ((a.slot : Nat) : Int) - 1 = ((a.slot - 1 : Nat) : Int) by omega]
    rfl
  have held_of_pooled : ∀ d : HeadVote (Fintype.card V), d.slot = a.slot - 1 →
      (∃ u, u < 4 * r.1.ΔAC * (a.slot - 1 : Nat) + 3 * r.1.ΔAC ∧
        (d, u) ∈ (Reads.atCut r (r.2.key a.signer) j).node.ac.heads) → d ∈ M.held := by
    intro d hds ⟨u, hu, hm⟩
    exact views_held_of_frozen hs0 (by rw [hds, has]) ⟨u, hF ▸ hu, hLH hm⟩
  obtain ⟨hcs, hrel⟩ := optSupporter_relayed_sleepy hv hsvc ha hq hqa hqh hj'l hv₀ hq' hk' hqs ha1
    hcsup
  rcases hrel with hpool | ⟨c₁, c₂, h12, -, -, hk1, hk2, hs1, hs2, hp1, hp2⟩
  · obtain ⟨hh, hsu, hext⟩ := optSupporter_cover_sleepy hv hnc hsvc ha hq hqa hqh hA hP hb hbr
      ha1 hj'l hv₀ hq' hk' hqs hPy hyx hcsup hcx hcs hpool
    exact ⟨Finset.mem_image.mpr ⟨c, hh, rfl⟩, Or.inl ⟨hh, hsu, hext⟩⟩
  · have h1 := held_of_pooled c₁ (hs1.trans hcs) hp1
    have h2 := held_of_pooled c₂ (hs2.trans hcs) hp2
    exact ⟨Finset.mem_image.mpr ⟨c₁, h1, hk1⟩, Or.inr (Finset.one_lt_card.mpr
      ⟨c₁, Finset.mem_filter.mpr ⟨h1, hk1⟩, c₂, Finset.mem_filter.mpr ⟨h2, hk2⟩, h12⟩)⟩

open Classical in
/-- **Fewer than half of a slot's committee is compromised by its update**, capped by the
horizon: the members compromised by `d = min (t_m + 6Δ) horizon` are outnumbered by those ready
at the slot's HEAD duty and honest through `d` (`committee_bound_capped`), and the two are
disjoint. -/
private theorem committee_half_update (hrun : SleepyRun r) (y : V) (m : Nat)
    (hth : 4 * r.1.ΔAC * m + r.1.ΔAC ≤ r.2.horizon) :
    2 * ((r.2.sel (.c1 m)).filter fun k =>
      r.2.key k ∈ r.2.point.faultyAt (min (updateTime r m) r.2.horizon)).card <
      min (Fintype.card V) ep.headSeats := by
  have hb := committee_bound_capped hrun y m hth
  set d := min (updateTime r m) r.2.horizon
  set K := (r.2.sel (.c1 m)).map r.2.key.toEmbedding with hK
  have h1 : (K.filter fun v => v ∈ r.2.point.faultyAt d).card =
      ((r.2.sel (.c1 m)).filter fun k => r.2.key k ∈ r.2.point.faultyAt d).card := by
    rw [hK, Finset.filter_map, Finset.card_map]
    rfl
  have h2 := Finset.card_filter_add_card_filter_not (s := K)
    (fun v => v ∈ r.2.point.faultyAt d)
  have h3 : (K.filter fun v => r.2.point.Ready ((epbsSystem ep V).cDur (epbsContract ep) r) v
      (4 * r.1.ΔAC * m + r.1.ΔAC) ∧ r.2.point.HonestAt v d).card ≤
      (K.filter fun v => ¬ v ∈ r.2.point.faultyAt d).card :=
    Finset.card_le_card fun v hv => by
      simp only [Finset.mem_filter] at hv ⊢
      exact ⟨hv.1, hv.2.2⟩
  have hcard : K.card = min (Fintype.card V) ep.headSeats := by
    have h := hrun.1.1.selValid (.c1 m)
    change (r.2.sel (.c1 m)).card = min ep.headSeats (Fintype.card V) at h
    rw [hK, Finset.card_map, h, min_comm]
  omega

/-- The tip of an extension in a frame is in the frame when its ancestor is. -/
private theorem extends_tip_mem' {n : Nat} {Φ : Frame n} {x y : Node} (h : Extends Φ x y)
    (hx : ∃ X ∈ Φ.tree, X.root = x.root) : ∃ Y ∈ Φ.tree, Y.root = y.root := by
  induction h with
  | refl => exact hx
  | tail _ e _ =>
    obtain ⟨B, hB, -, h | ⟨-, C, hC, hCr, -⟩⟩ := e
    · exact ⟨B, hB, h.2.1.symm⟩
    · exact ⟨C, hC, hCr⟩

/-- **An optimistic confirmation covers its ancestors at a later cast**, in a Sleepy run. Let an
honest optimistic read `q'` of slot `a.slot - 1` (at event `j'`, its reader honest at the next
cut) select `x`, with `y ⪯ x`, `P` an honest block at `y`'s root and its erasure `b` in the cast
frame of an honest HEAD `a`. Then a cover of the cast's views outnumbers the participants outside
it or equivocating, each member equivocating or holding a supported ballot above `y`, and is at
least half the committee. -/
theorem optimistic_cast_cover_sleepy (hrun : SleepyRun r) (hsvc : ACServiceBefore r r.2.horizon)
    {v₀ : V} {j' : Nat} {q' : Tally (Fintype.card V)} {x : Node}
    (hj'l : j' < r.2.events.length) (hv₀ : r.2.point.HonestAt v₀ (r.2.cutTime (j' + 1)))
    (hq' : q' ∈ Reads.talliesAt r v₀ j') (hkopt : q'.kind = .optimistic)
    (hconf : Compat.Confirms (Family.params (Reads.atCut r v₀ j')) q' x)
    {y : Node} (hyx : RunExtends r y x)
    {P : Beacon (Fintype.card V)} (hP : P ∈ HonestBlocks r) (hPr : P.root = y.root)
    {a : HeadVote (Fintype.card V)} {j : Nat} (ha : EmittedAt r a j) (hqs : q'.slot + 1 = a.slot)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key a.signer) j)
    (hqa : q.emittedHead = some a) (hqh : r.2.point.HonestAt (r.2.key a.signer) q.time)
    {A : State (Fintype.card V)} (hA : CastState r (r.2.key a.signer) j q a A)
    {b : Beacon (Fintype.card V)} (hb : b ∈ q.frame.tree) (hbr : b.root = P.root) :
    let sp := Family.params (Reads.atCut r (r.2.key a.signer) j)
    let Φ := q.frame
    let t := q.time
    ∃ S : Finset (Fin sp.n), sp.committeeSize ≤ 2 * S.card ∧
      (∀ k ∈ S, k ∈ (AC.views sp A Φ t false).participants ∧
        (1 < ((AC.views sp A Φ t false).held.filter
            fun (v : HeadVote sp.n) => v.signer = k).card ∨
          ∃ c ∈ (AC.views sp A Φ t false).held, c.signer = k ∧
            c ∈ (AC.views sp A Φ t false).support ∧ Extends Φ y c.target)) ∧
      ((AC.views sp A Φ t false).participants.filter fun k => k ∉ S ∨
        1 < ((AC.views sp A Φ t false).held.filter
          fun (v : HeadVote sp.n) => v.signer = k).card).card < S.card := by
  intro sp Φ t
  have hv := hrun.1.1
  have hnc := hrun.1.2
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hjl1 : j + 1 ≤ r.2.events.length := emittedAt_lt_length hv ha
  have hcutq : r.2.cutTime (j + 1) = q.time := by
    obtain ⟨ev, hev, het⟩ := cast_event r hv hq hqa
    simp only [Model.Run.cutTime, hev]; exact het
  have hvh : r.2.point.HonestAt (r.2.key a.signer) (r.2.cutTime (j + 1)) := hcutq ▸ hqh
  have hqs' : q'.slot = a.slot - 1 := by omega
  have ha1 : 1 ≤ a.slot := by omega
  obtain ⟨hquo, hsupp⟩ := optimistic_quorum hkopt hconf
  set S : Finset (Fin sp.n) := (optimisticSupporters q' x).image Ballot.signer with hSdef
  have hquo' : 3 * min (Fintype.card V) ep.headSeats ≤ 4 * S.card := hquo
  have cover : ∀ k : Fin sp.n, k ∈ S → k ∈ (AC.views sp A Φ t false).participants ∧
      (1 < ((AC.views sp A Φ t false).held.filter
          fun (v : HeadVote sp.n) => v.signer = k).card ∨
        ∃ c ∈ (AC.views sp A Φ t false).held, c.signer = k ∧
          c ∈ (AC.views sp A Φ t false).support ∧
          Extends Φ y c.target) := by
    intro k hk
    obtain ⟨c, hcm, hck⟩ := Finset.mem_image.mp hk
    obtain ⟨hp, hgood | heq⟩ := optSupporters_in_cast_views_sleepy hv hnc hsvc ha hq hqa hqh hA
      hP hb hbr ha1 hj'l hv₀ hq' hkopt hqs' hPr hyx hconf c hcm
    · obtain ⟨hh, hsu, hext⟩ := hgood
      have hyc : RunExtends r y c.target :=
        runExtends_trans hyx (runExtends_of_tally hv hj'l hv₀ hq' (hsupp c hcm).2)
      exact ⟨hck ▸ hp, Or.inr ⟨c, hh, hck, hsu,
        runExtends_in_cast hv hnc hq hqa hjl1 hvh hyc ⟨b, hb, hbr.trans hPr⟩
          (extends_tip_mem' hext ⟨b, hb, rfl⟩)⟩⟩
    · exact ⟨hck ▸ hp, Or.inl (hck ▸ heq)⟩
  -- the counts
  have hSsel : S ⊆ r.2.sel (.c1 (a.slot - 1)) :=
    fun k hk => views_participants_seated hv hA (cover k hk).1
  have hcard : (r.2.sel (.c1 (a.slot - 1))).card = min (Fintype.card V) ep.headSeats := by
    have h := (show r.2.ExecutionValid from hv).selValid (.c1 (a.slot - 1))
    change (r.2.sel (.c1 (a.slot - 1))).card = min ep.headSeats (Fintype.card V) at h
    rw [h, min_comm]
  -- fewer than half the committee is compromised by `min (ts(a.slot - 1) + 6Δ) horizon`
  obtain ⟨-, -, hlowj, hjH⟩ := cast_facts hv ha hq hqa hqh
  have hs1 : ((a.slot - 1 : Nat) : Int) = (a.slot : Int) - 1 := by omega
  have hhi := (emittedAt_time hv ha).2
  have hjt : r.2.cutTime (j + 1) = evtTime r j := rfl
  have hhalf := committee_half_update hrun (r.2.key a.signer) (a.slot - 1)
    (by rw [hs1]; linarith)
  have hcd : r.2.cutTime (j + 1) ≤ min (updateTime r (a.slot - 1)) r.2.horizon :=
    le_min (by unfold updateTime; rw [hs1]; linarith) (hjt ▸ hjH)
  obtain ⟨Fs, hFs, hFmem⟩ : ∃ Fs : Finset (Fin (Fintype.card V)),
      2 * Fs.card < min (Fintype.card V) ep.headSeats ∧
      ∀ k ∈ r.2.sel (.c1 (a.slot - 1)), ¬ r.2.point.HonestAt (r.2.key k) (r.2.cutTime (j + 1)) →
        k ∈ Fs := by
    classical
    exact ⟨_, hhalf, fun k hk hn =>
      Finset.mem_filter.mpr ⟨hk, r.2.point.faultyAt_mono hcd (not_not.mp hn)⟩⟩
  have hbad : ∀ k ∈ ((AC.views sp A Φ t false).participants.filter fun k => k ∉ S ∨
      1 < ((AC.views sp A Φ t false).held.filter
        fun (v : HeadVote sp.n) => v.signer = k).card),
      (k ∈ r.2.sel (.c1 (a.slot - 1)) ∧ k ∉ S) ∨ (k ∈ S ∧ k ∈ Fs) := by
    intro k hk
    obtain ⟨hkp, hko⟩ := Finset.mem_filter.mp hk
    have hks := views_participants_seated hv hA hkp
    by_cases hkS : k ∈ S
    · rcases hko with h | h
      · exact (h hkS).elim
      refine Or.inr ⟨hkS, hFmem k hks fun hkh => ?_⟩
      obtain ⟨c, hc, c', hc', hne⟩ := Finset.one_lt_card.mp h
      rw [Finset.mem_filter] at hc hc'
      obtain ⟨hcm, hck⟩ := hc
      obtain ⟨hcm', hck'⟩ := hc'
      exact hne (views_cast_unique hv ha hA hcm hcm' (hck'.trans hck.symm)
        (by rw [hck]; exact hkh)).symm
    · exact Or.inl ⟨hks, hkS⟩
  obtain ⟨hlt, hle⟩ := quorum_count' _ _ _ _ hcard hSsel hquo' hFs hbad
  exact ⟨S, hle, cover, hlt⟩

/-- **The cover from a logged optimistic confirmation before the next slot.** As
`optimistic_cast_cover_sleepy`, with the confirmation given as an event of label `a.slot - 1`
before `ts(a.slot)`: a regular confirmation of that label is only at `ts(a.slot) + 2Δ`, so the
event is an optimistic selection, recorded as an optimistic tally (`optimistic_quorum_at_call`). -/
theorem optimistic_cast_cover_sleepy_of_event (hrun : SleepyRun r)
    (hsvc : ACServiceBefore r r.2.horizon) {v₀ : V} {j' p : Nat} {x : Node}
    {a : HeadVote (Fintype.card V)} (hx : SlottedConfirmation r v₀ j' p (a.slot - 1) x)
    (hv₀ : r.2.point.HonestAt v₀ (evtTime r j')) (hj't : evtTime r j' < slotStart r a.slot)
    (ha1 : 1 ≤ a.slot) {y : Node} (hyx : RunExtends r y x)
    {P : Beacon (Fintype.card V)} (hP : P ∈ HonestBlocks r) (hPr : P.root = y.root)
    {j : Nat} (ha : EmittedAt r a j)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key a.signer) j)
    (hqa : q.emittedHead = some a) (hqh : r.2.point.HonestAt (r.2.key a.signer) q.time)
    {A : State (Fintype.card V)} (hA : CastState r (r.2.key a.signer) j q a A)
    {b : Beacon (Fintype.card V)} (hb : b ∈ q.frame.tree) (hbr : b.root = P.root) :
    let sp := Family.params (Reads.atCut r (r.2.key a.signer) j)
    let Φ := q.frame
    let t := q.time
    ∃ S : Finset (Fin sp.n), sp.committeeSize ≤ 2 * S.card ∧
      (∀ k ∈ S, k ∈ (AC.views sp A Φ t false).participants ∧
        (1 < ((AC.views sp A Φ t false).held.filter
            fun (v : HeadVote sp.n) => v.signer = k).card ∨
          ∃ c ∈ (AC.views sp A Φ t false).held, c.signer = k ∧
            c ∈ (AC.views sp A Φ t false).support ∧ Extends Φ y c.target)) ∧
      ((AC.views sp A Φ t false).participants.filter fun k => k ∉ S ∨
        1 < ((AC.views sp A Φ t false).held.filter
          fun (v : HeadVote sp.n) => v.signer = k).card).card < S.card := by
  have hv := hrun.1.1
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hst : slotStart r a.slot = 4 * r.1.ΔAC * (((a.slot - 1 : Nat) + 1 : Nat) : Int) := by
    rw [show (a.slot - 1 : Nat) + 1 = a.slot by omega]; rfl
  obtain ⟨e, he, ℓ, hℓ, hreg | ⟨hs, U, hU, hsel⟩⟩ := slottedConfirmation_iff.mp hx
  · exfalso
    obtain ⟨q₀, hq₀, hk₀, hs₀, -⟩ := hreg
    have hq₀' : q₀ ∈ Reads.talliesAt r v₀ j' :=
      (mem_talliesAt_iff hv).mpr ⟨p, e, he, by rw [tallyDelta_eq]; exact hq₀⟩
    obtain ⟨-, -, -, hle, A₀, hreg₀, -⟩ := regular_event hv v₀ hq₀' hk₀
    have ht₀ := (AC.regTally_iff.mp hreg₀).1
    change q₀.time = 4 * r.1.ΔAC * ((q₀.slot + 1 : Nat) : Int) + 2 * r.1.ΔAC at ht₀
    rw [hs₀] at ht₀
    rw [hst] at hj't
    linarith
  have hj'l : j' < r.2.events.length := by
    by_contra! h
    simp [eventLog, List.getElem?_eq_none h] at he
  obtain ⟨q', hq', -, hk', hfr, htm, hsl, hheads, -⟩ := optimistic_quorum_at_call hv he hℓ hU hsel
  have hconf : Compat.Confirms (Family.params (Reads.atCut r v₀ j')) q' x := by
    refine Compat.confirms_iff.mpr (Or.inr ⟨hk', AC.joined (Family.params (Reads.atCut r v₀ j'))
      U (evtTime r j'), AC.veto (Family.params (Reads.atCut r v₀ j')) U (eraseFrame ℓ.frame)
      (evtTime r j'), ?_⟩)
    rw [hheads, hsl, hfr, htm]
    exact hsel
  have hqs : q'.slot + 1 = a.slot := by
    have : q'.slot = a.slot - 1 := by rw [hsl]; exact hs.symm
    omega
  exact optimistic_cast_cover_sleepy hrun hsvc hj'l hv₀ hq' hk' hconf hyx hP hPr ha hqs hq hqa hqh
    hA hb hbr

end Consensus.EpbsGoldilocks

end
