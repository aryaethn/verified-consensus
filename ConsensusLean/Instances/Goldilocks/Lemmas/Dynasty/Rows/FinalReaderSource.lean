module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalLaterReport
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalWarmPropagation
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalRenewalSupply
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Schedule
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.Geometry
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.Trivial
import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.HealingEdges
import ConsensusLean.Lemmas.Tactic.Linarith

public section
namespace Consensus.Goldilocks.Dynasty.FinalProgress
open Shape Goldilocks.AsChainShape
variable {S : Setup} {A : ContractAssumptions S} {V : Type} [Fintype V] [DecidableEq V]
  {cfg : AsChainShape.AdapterConfig V} {M : Valset.Policy (Valset.Slot V)}

/-- A fixed honest reader reports above a warm proposal once completed
renewals supply extending fast updates with the proposal still viable. -/
theorem final_warm_reader_source (Q : FinalQueryAt S A V cfg M)
    {af bf : Time} {s₀ u k m : Nat} {top : Prop} {J B : Blk Q.params}
    {z : Fin (Fintype.card V)}
    (haf : Q.start + 4 * Q.params.Δ ≤ af)
    (hs : af ≤ Q.params.toParams.slotTime s₀) (hwu : s₀ + 2 * S.k ≤ u)
    (win : Generic.FrameWindow Q.trace
      (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) af bf m top J)
    (hgap : Q.params.toParams.slotTime (u + 1) + 2 * Q.params.Δ +
      (A.signGap : Time) * Q.params.Δ ≤ bf) (hbf : bf ≤ Q.deadline)
    (hp : Generic.HonestProposal Q.trace
      (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})
      (NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn) u z k B)
    (hsupply : ∀ i ell,
      Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ < Q.trace.time i →
      Q.trace.time i ≤ Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ +
        (A.signGap : Time) * Q.params.Δ →
      Q.trace.projAC.CallAt Q.readerKey i ell → ell.call = .toFG →
      ∀ r j lr, u ≤ r → Q.params.ts r + 6 * Q.params.Δ < Q.trace.time i →
        AC.UpdateAt Q.trace.projAC Q.readerKey j r lr →
        ∃ D CV, AC.FastUpdateAt Q.trace.projAC Q.readerKey j r D CV ∧
          Anc (Q.trace.HonestBlocksAt
            (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) B D ∧
          af ≤ Q.trace.time j ∧ B ∈ lr.frame.viableHeads) :
    ∃ i R, Q.run.2.key Q.readerKey ∉ Q.run.2.faultyAt
        (max (Healing.cutZ Q.params.toParams Q.gst) (Q.trace.time i)) ∧
      Generic.ReportAt Q.trace Q.readerKey i R ∧
      Q.trace.time i ≤ Q.params.toParams.slotTime (u + 1) + 2 * Q.params.Δ +
        (A.signGap : Time) * Q.params.Δ ∧
      Anc (Q.trace.HonestBlocksAt
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) B R := by
  obtain ⟨hlo, hcut, hmargin, hpub, hy⟩ := reset_report_timing Q haf hs hwu hgap hbf
  have hg : 0 ≤ (A.signGap : Time) * Q.params.Δ :=
    mul_nonneg (Nat.cast_nonneg _) Q.params.toParams.hΔ.le
  have hub : Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ ≤ bf := by
    change Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ +
      (A.signGap : Time) * Q.params.Δ ≤ bf at hgap
    linarith
  have hsu : af ≤ Q.params.ts s₀ := hs
  have hm : AC.gbar Q.gst + 4 * Q.params.Δ ≤ Q.params.ts s₀ := by
    have hstart : Q.start = AC.gbar Q.gst + 19 * Q.params.Δ + 1 := rfl
    linarith [Q.params.toParams.hΔ]
  have hext := final_warm_later_votes_extend Q hbf win hm hwu hsu
    (by linarith [Q.params.toParams.hΔ]) hp
  have hyb : Q.run.2.key Q.readerKey ∉ Q.run.2.faultyAt
      (Q.params.ts u + 6 * Q.params.Δ) := by
    apply final_reader_honest Q
    have hts := AC.ts_succ u (sp := Q.params)
    linarith
  obtain ⟨i, R, hi, hR, _, htime, hBR⟩ := final_source_by_sign_gap Q (B := B) win hbf hlo hub
    hcut hmargin hpub (hgap.trans hbf) hy (by
      intro _
      obtain ⟨j, ell, hu, ht, hvi, hconf, hfast, hva, hhead⟩ :=
        final_warm_boundary_update Q hbf (win.mono hsu le_rfl) hm hwu
          (by have := AC.ts_succ u (sp := Q.params); linarith) hp hyb
      have hyj := final_reader_honest Q ((ht ▸ hub).trans hbf)
      have hnv := final_warm_update_no_veto Q hbf (win.mono hsu le_rfl) hm hwu
        hub hp hyj hu.1 ht hvi.1
      exact ⟨j, ell, hu, ht, hvi, hconf, hfast, hva, hnv, hhead⟩) (by
      intro t ht htb i ell hc hcall htime
      have hib : Q.trace.time i ≤ bf := htime ▸ htb.trans hgap
      exact final_renewal_reader_witness Q (final_reader_honest Q (hib.trans hbf)) hc
        (htime ▸ ht) hmargin win hbf hib
        (hsupply i ell (htime ▸ ht) (htime ▸ htb) hc hcall)
        (fun r hur x q e hx hv hqi he =>
          hext (r + 1) (by omega) x q e hx hv (hqi.trans hib) he))
  exact ⟨i, R, hi, hR, htime, hBR⟩

/-- Warm renewal evidence is supplied by the actual updates and extending
votes. Only the receiving-time live-lock comparison remains explicit. -/
theorem final_warm_reader_source_of_live_locks (Q : FinalQueryAt S A V cfg M)
    {af bf : Time} {s₀ u k m : Nat} {top : Prop} {J B : Blk Q.params}
    {z : Fin (Fintype.card V)}
    (haf : Q.start + 4 * Q.params.Δ ≤ af)
    (hs : af ≤ Q.params.toParams.slotTime s₀) (hwu : s₀ + 2 * S.k ≤ u)
    (win : Generic.FrameWindow Q.trace
      (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) af bf m top J)
    (hgap : Q.params.toParams.slotTime (u + 1) + 2 * Q.params.Δ +
      (A.signGap : Time) * Q.params.Δ ≤ bf) (hbf : bf ≤ Q.deadline)
    (hp : Generic.HonestProposal Q.trace
      (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})
      (NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn) u z k B)
    (hcomp : ∀ y j, Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time j) →
      Q.trace.time j ≤ bf → ∀ l ∈ (Q.trace.state y j).ac.locks,
      u + 1 ≤ l.slot + Q.params.k →
      ∀ L ∈ (Q.trace.state y j).fg.tree, L.root = l.block →
        Compatible (Q.trace.HonestBlocksAt
          (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) B L) :
    ∃ i R, Q.run.2.key Q.readerKey ∉ Q.run.2.faultyAt
        (max (Healing.cutZ Q.params.toParams Q.gst) (Q.trace.time i)) ∧
      Generic.ReportAt Q.trace Q.readerKey i R ∧
      Q.trace.time i ≤ Q.params.toParams.slotTime (u + 1) + 2 * Q.params.Δ +
        (A.signGap : Time) * Q.params.Δ ∧
      Anc (Q.trace.HonestBlocksAt
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) B R := by
  have hd := Q.params.toParams.hΔ
  have hs' : af ≤ Q.params.ts s₀ := hs
  have hm : AC.gbar Q.gst + 4 * Q.params.Δ ≤ Q.params.ts s₀ := by
    have hstart : Q.start = AC.gbar Q.gst + 19 * Q.params.Δ + 1 := rfl
    linarith
  have hub : Q.params.ts (u + 1 : Nat) + Q.params.Δ ≤ bf := by
    change Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ +
      (A.signGap : Time) * Q.params.Δ ≤ bf at hgap
    linarith [mul_nonneg (show (0 : Time) ≤ (A.signGap : Time) from Nat.cast_nonneg _) hd.le]
  apply final_warm_reader_source Q haf hs hwu win hgap hbf hp
  intro i ell _ htime _ _ r j lr hur hcomplete hu
  have hib : Q.trace.time i ≤ bf := htime.trans hgap
  have ht : Q.trace.time j = Q.params.ts r + 6 * Q.params.Δ := hu.2.2.1
  have hji : Q.trace.time j ≤ bf := (ht ▸ hcomplete.le).trans hib
  have hy := final_reader_honest Q (hji.trans hbf)
  apply final_warm_renewal_supply Q hbf win hm hwu hs hub hp hur hy hu hji
  intro hlater l hl hlive L hL hr
  apply hcomp Q.readerKey j hy hji l hl ?_ L hL hr
  have hslot : Q.params.slot (Q.trace.time j) = r + 1 := by
    rw [ht]
    apply AC.slot_of_mem
    · rw [AC.ts_succ]
      linarith
    · rw [AC.ts_succ (r + 1), AC.ts_succ r]
      linarith
  rw [hslot] at hlive
  omega

end Consensus.Goldilocks.Dynasty.FinalProgress
end
