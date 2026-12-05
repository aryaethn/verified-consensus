module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.FollowSource
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.ProposerCoverVotes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.ProposalCall
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastVoterCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CommitteeHalf
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposerSeats
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.OldOrigin
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Lemmas.Tactic.Linarith

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- Supply the logged proposer cover from the previous-slot ballot ancestry: each such ballot
by the proposal extends the warm fast lock's PENDING prefix, and every horizon-honest such
ballot targets a descendant of the proposer's at-cut floor. The votes, committee cover,
strict slot bound, and recent live-lock comparisons are derived from those inputs. -/
theorem windowProposerCoverSupply_of_ballotAncestry {g b : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)}
    (ancestry : HealthyRun r g → NetService r g b → CatchRun r g (2 * r.1.ΔAC) → b ≤ r.2.horizon →
      FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J →
      max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀ → slotStart r N + 2 * r.1.ΔAC ≤ b →
      ∀ y j (p : Nat) (e : LogEntry (Family.params (Reads.atCut r y j))),
        r.2.point.HonestAt y (evtTime r j) → (eventLog r y j)[p]? = some e →
        slotStart r (s₀ + 2 * ep.k) ≤ evtTime r j → evtTime r j ≤ slotStart r N + 2 * r.1.ΔAC →
        ∀ l ∈ e.acPre.locks, l.fast →
          (Family.params (Reads.atCut r y j)).slot (evtTime r j) ≤ l.slot + 2 →
          ∀ P ∈ HonestBlocks r, P.root = l.target.root →
            ∀ (w : V) (k q : Nat) (e' : LogEntry (Family.params (Reads.atCut r w k)))
              (ℓ : ACLabel (epbsAC (Family.params (Reads.atCut r w k)))),
              r.2.point.HonestAt w (evtTime r k) →
              (eventLog r w k)[q]? = some e' → e'.cut = .ac ℓ → ℓ.call = .proposal →
              slotStart r ((Family.params (Reads.atCut r y j)).slot (evtTime r j) + 2) ≤
                evtTime r k →
              evtTime r k ≤ slotStart r N → ¬ Anc (HonestBlocks r) P ℓ.frame.F →
              P ∈ ℓ.frame.viableTree ℓ.frame.tree →
              ∀ s, (Family.params (Reads.atCut r w k)).slot (evtTime r k) = s + 1 →
                (∀ a i, EmittedAt r a i → a.slot = s → r.2.cutTime (i + 1) ≤ evtTime r k →
                    RunExtends r ⟨P.root, .pending⟩ a.target) ∧
                (∀ a i, EmittedAt r a i → a.slot = s →
                  r.2.point.HonestAt (r.2.key a.signer) r.2.horizon →
                  ∀ B ∈ HonestBlocks r, B.root = a.target.root →
                    Anc (HonestBlocks r) (Reads.atCut r w k).node.fg.F B)) :
    WindowProposerCoverSupply r g b s₀ N M top J := by
  classical
  apply windowProposerCoverSupply_iff.mpr
  intro hh hn hc hb hW hg hNb y j p e hy he hjw hjhi l hl hf hs P hP hPr
    w k q e' ℓ hw he' hcut hcall _ d h _ hk hkN hfloor hviable
  let _ : Nonempty V := ⟨w⟩
  have hv := hh.1.1
  have hΔ := r.1.ΔAC_pos
  have hmono : Monotone (slotStart r) := fun _ _ hab =>
    Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hab) (by linarith only [hΔ])
  obtain ⟨_, ht0, htm, -, -⟩ := proposal_call_read he' hcut hcall
  let sj := (Family.params (Reads.atCut r y j)).slot (evtTime r j)
  let sk := (Family.params (Reads.atCut r w k)).slot (evtTime r k)
  have hj0 : 0 ≤ evtTime r j := by
    have hj := (isCall_of_log_index (List.getElem?_eq_some_iff.mp he).1).1
    rw [Family.evtTime_of (List.getElem?_eq_getElem hj)]
    exact (hv.in_horizon _ (List.getElem_mem hj)).1
  have hsj : s₀ ≤ sj := by
    exact_mod_cast (ProtocolBlocks.ts_le_iff_le_slot (Family.params (Reads.atCut r y j)) hj0 s₀).mp
      ((hmono (show s₀ ≤ s₀ + 2 * ep.k by omega)).trans hjw)
  have hsk : sj + 2 ≤ sk := by
    have hgap : (Family.params (Reads.atCut r w k)).ts ((sj + 2 : Nat) : Int) ≤ evtTime r k := hk
    exact_mod_cast (ProtocolBlocks.ts_le_iff_le_slot (Family.params (Reads.atCut r w k)) ht0.le
      ((sj + 2 : Nat) : Int)).mp hgap
  let s := sk - 1
  have hslot : sk = s + 1 := by dsimp [s]; omega
  have ht : evtTime r k = slotStart r (s + 1) := by
    have hdiv := ProtocolBlocks.slot_eq (Family.params (Reads.atCut r w k)) ht0.le
    change (sk : Int) = evtTime r k / (4 * r.1.ΔAC) at hdiv
    change _ = 4 * r.1.ΔAC * (s + 1 : Nat)
    rw [← hslot, hdiv]
    exact (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero htm)).symm
  have hbefore {a i} (ha : EmittedAt r a i) (has : a.slot = s) :
      r.2.cutTime (i + 1) ≤ evtTime r k := by
    have ht' := (emittedAt_time hv ha).2
    rw [has] at ht'
    rw [ht, slotStart, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    linarith only [ht', hΔ]
  have hgs : g ≤ slotStart r (s - 1) := by
    have hs₀ := hmono (show s₀ ≤ s - 1 by omega)
    linarith only [hs₀, hg, le_max_left g 0, hΔ]
  have hg' := hgs.trans (hmono (Nat.sub_le s 1))
  have hz : evtTime r k ≤ b := by linarith only [hkN, hNb, hΔ]
  have hdeadline : slotStart r s + r.1.ΔAC ≤ r.2.horizon := by
    have hts : slotStart r (s + 1) = slotStart r s + 4 * r.1.ΔAC := by
      simp only [slotStart, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    linarith only [ht, hts, hz, hb, hΔ]
  have hF := committeeHonestHalf_of_healthy_gst hv hh.2.2 (σ := s) hg'
  have hrs := restarts_le_of_healthy hv hh.2.2 hg' w k
  obtain ⟨habove, hFB⟩ := ancestry hh hn hc hb hW hg hNb y j p e hy he hjw hjhi l hl hf hs
    P hP hPr w k q e' ℓ hw he' hcut hcall hk hkN hfloor hviable s hslot
  have hPΦ : ∃ B ∈ (eraseFrame ℓ.frame).tree, B.root = P.root :=
    ⟨eraseBlock P, ⟨P, hviable.1, rfl⟩, rfl⟩
  obtain ⟨hsub, hmaj, hsize, hpart, hvotes⟩ := proposerCover_committee_of_votes hv hh.1.2 hn
    he' hcut hcall hw hz hslot hrs hg' hF
    (fun m hm hmh => by
      obtain ⟨a, i, ha, ham, has, -⟩ := honest_seat_casts_by hv hh.2.2.2.1.2 (by omega) hgs
        hdeadline hm hmh
      exact ⟨a, i, ha, ham, has⟩)
    hFB (fun _ _ ha _ _ _ => emitted_target_shape hv hh.1.2 ha) hPΦ
    (fun a i ha has _ => habove a i ha has (hbefore ha has))
  have hprefix := proposal_prefix_slot_lt hv he' hcut hcall hslot hviable.1
  exact ⟨_, _, windowProposerCover_iff.mpr ⟨hprefix, hsub, hmaj, hsize, hpart, hvotes,
    proposerCover_liveLocks_of_votes hv hh.1.2 he' hcut hcall hw hslot hF hPΦ habove⟩⟩

end Consensus.EpbsGoldilocks
