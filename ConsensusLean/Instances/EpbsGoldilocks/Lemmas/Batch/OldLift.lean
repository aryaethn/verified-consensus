module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.OldLocks
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LocalPath
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.TallyFrames
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # Locks of older slots through node events

The event lift of `AC.OldStep` and `AC.VotedRise` (Batch/OldLocks) inside the window
`[ts(lo+1), ts(lo+1) + 2Δ)` of slot `lo + 1`. Relative to a fixed earlier node state `P0`, every
lock of a slot below `lo` is a lock of `P0` moved down in the store; and once the voting guard
passes `lo + 1` (the node's walk in slot `lo + 1`), every such lock is below an admissible unlock
destination against the views of a voter tally appended since `P0`. -/

public section

namespace Consensus.EpbsGoldilocks

namespace Family

open Goldilocks Model Wire

variable {ep : EpbsParams} {p : Public}

/-- **Older locks since `P0`.** -/
def OldLift (lo : Nat) (P0 L : Local ep p) : Prop :=
  ∃ qs, L.node.ac.tallies = qs ++ P0.node.ac.tallies ∧
    (∀ l ∈ L.node.ac.locks, l.slot < lo →
      ∃ l₀ ∈ P0.node.ac.locks, l₀.slot = l.slot ∧ LocalExtends L l.target l₀.target) ∧
    (P0.node.ac.voted < ((lo + 1 : Nat) : Int) → ((lo + 1 : Nat) : Int) ≤ L.node.ac.voted →
      ∃ q ∈ qs, q.kind = .voter ∧ lo ≤ q.slot ∧ (∀ l ∈ L.node.ac.locks, l.slot < lo →
        ∃ x, LocalExtends L l.target x ∧ AC.UnlockOk q.frame q.heads x) ∧
        ∃ st : Goldilocks.Store (params L).toParams (Header p.n),
          st.Reachable (epbsAC (params L)).genesisPayload ∧ BoundTree st.tree ∧
          q.frame = eraseFrame st.toFrame ∧ st.tree ⊆ L.node.fg.tree)

theorem oldLift_iff {lo : Nat} {P0 L : Local ep p} : OldLift lo P0 L ↔
    ∃ qs, L.node.ac.tallies = qs ++ P0.node.ac.tallies ∧
      (∀ l ∈ L.node.ac.locks, l.slot < lo →
        ∃ l₀ ∈ P0.node.ac.locks, l₀.slot = l.slot ∧ LocalExtends L l.target l₀.target) ∧
      (P0.node.ac.voted < ((lo + 1 : Nat) : Int) → ((lo + 1 : Nat) : Int) ≤ L.node.ac.voted →
        ∃ q ∈ qs, q.kind = .voter ∧ lo ≤ q.slot ∧ (∀ l ∈ L.node.ac.locks, l.slot < lo →
          ∃ x, LocalExtends L l.target x ∧ AC.UnlockOk q.frame q.heads x) ∧
          ∃ st : Goldilocks.Store (params L).toParams (Header p.n),
            st.Reachable (epbsAC (params L)).genesisPayload ∧ BoundTree st.tree ∧
            q.frame = eraseFrame st.toFrame ∧ st.tree ⊆ L.node.fg.tree) := Iff.rfl

theorem oldLift_refl (lo : Nat) (P0 : Local ep p) : OldLift lo P0 P0 :=
  ⟨[], rfl, fun l hl _ => ⟨l, hl, rfl, LocalExtends.refl _⟩,
    fun h₁ h₂ => absurd (lt_of_lt_of_le h₁ h₂) (lt_irrefl _)⟩

/-- A time of the window has slot `lo + 1` and is before its support cutoff. -/
theorem window_slot (L : Local ep p) {lo : Nat} {t : Time}
    (h₁ : 4 * p.ΔAC * (lo + 1 : Nat) ≤ t) (h₂ : t < 4 * p.ΔAC * (lo + 1 : Nat) + 2 * p.ΔAC) :
    (params L).slot t = lo + 1 ∧
      t < (params L).ts ((params L).slot t) + 2 * (params L).Δ := by
  have hΔ : 0 < p.ΔAC := p.ΔAC_pos
  have h0 : 0 ≤ t := le_trans (by positivity) h₁
  have hlo : ((lo + 1 : Nat) : Int) ≤ (params L).slot t :=
    (ProtocolBlocks.ts_le_iff_le_slot (params L) h0 _).mp h₁
  have hhi : (params L).slot t ≤ lo + 1 :=
    slot_le_of_lt L (c := lo + 1) (by push_cast at h₂ ⊢; linarith)
  have hs : (params L).slot t = lo + 1 := by omega
  refine ⟨hs, ?_⟩
  rw [hs]
  exact h₂

/-- An AC call in the window, on a node state whose store contains `L`'s, keeps `OldLift`. -/
private theorem oldLift_acCall {lo : Nat} {P0 L : Local ep p} (h : OldLift lo P0 L)
    (nd : Goldilocks.NodeState (epbsAC (params L))) (hac : nd.ac = L.node.ac)
    (hn : AC.NodeChain nd) (hT : L.node.fg.tree ⊆ nd.fg.tree) {t : Time}
    (h₁ : 4 * p.ΔAC * (lo + 1 : Nat) ≤ t) (h₂ : t < 4 * p.ΔAC * (lo + 1 : Nat) + 2 * p.ΔAC)
    (c : (epbsAC (params L)).Call) (hc : c ≠ .restart) (U : Local ep p)
    (hU : U.node = (Goldilocks.Node.acCall L.key nd t c).1) : OldLift lo P0 U := by
  obtain ⟨qs, hqs, hmv, hun⟩ := h
  obtain ⟨hr, hb, -, -⟩ := AC.nodeChain_iff.mp hn
  obtain ⟨hsl, hcut⟩ := window_slot L h₁ h₂
  have hlo : lo ≤ (params L).slot t := by omega
  obtain ⟨qs', hqs', hmv', hun'⟩ := AC.oldStep_iff.mp (AC.oldStep_step (lo := lo)
    (Ψ := Goldilocks.Node.frame nd)
    (AC.erase_anchored hb) rfl nd.ac L.key c hc hlo hcut)
  obtain ⟨qs'', hqs'', hvr⟩ := AC.votedRise_iff.mp
    (AC.votedRise_step (Ψ := Goldilocks.Node.frame nd) nd.ac L.key c hc hcut)
  have hq2 : qs' = qs'' := List.append_cancel_right (hqs'.symm.trans hqs'')
  subst hq2
  have hUfg : U.node.fg = nd.fg := by rw [hU]; rfl
  have hUac : U.node.ac = ((epbsAC (params L)).step L.key nd.ac (Goldilocks.Node.frame nd) t c).1 :=
    by rw [hU]; rfl
  have hsub : L.node.fg.tree ⊆ U.node.fg.tree := hT.trans (by rw [hUfg])
  have hloc : ∀ {x y : Node}, Extends (eraseFrame (Goldilocks.Node.frame nd)) x y →
      LocalExtends U x y := fun hx => localExtends_iff.mpr
    (extends_of_erase (Ψ := Goldilocks.Node.frame nd)
      (Φ := ⟨U.node.fg.tree, U.node.fg.F, ∅⟩) (fun X hX => by rw [hUfg]; exact hX.1) hx)
  refine ⟨qs' ++ qs, by rw [hUac, hqs', hac, hqs, List.append_assoc], fun l hl hs => ?_, ?_⟩
  · rw [hUac] at hl
    obtain ⟨l', hl', hs', hx'⟩ := hmv' l hl hs
    rw [hac] at hl'
    obtain ⟨l₀, h₀, hs₀, hx₀⟩ := hmv l' hl' (hs' ▸ hs)
    exact ⟨l₀, h₀, hs₀.trans hs', (hloc hx').trans (hx₀.mono hsub)⟩
  · intro hP hUv
    rw [hUac] at hUv
    by_cases hL : ((lo + 1 : Nat) : Int) ≤ L.node.ac.voted
    · obtain ⟨q, hq, hk, hqs₀, hall, st, hst⟩ := hun hP hL
      refine ⟨q, List.mem_append_right _ hq, hk, hqs₀, fun l hl hs => ?_,
        st, hst.1, hst.2.1, hst.2.2.1, hst.2.2.2.trans hsub⟩
      rw [hUac] at hl
      obtain ⟨l', hl', hs', hx'⟩ := hmv' l hl hs
      rw [hac] at hl'
      obtain ⟨x, hx, hok⟩ := hall l' hl' (hs' ▸ hs)
      exact ⟨x, (hloc hx').trans (hx.mono hsub), hok⟩
    · obtain ⟨q, hq, hk, hqs₀⟩ := hvr _ (by rw [hac]; exact lt_of_not_ge hL) hUv
      have hlq : lo ≤ q.slot := by omega
      obtain ⟨qsT, hqsT, hqf⟩ := AC.tallyFrames_iff.mp <|
        AC.tallyFrames_step (t := t) nd.ac (Goldilocks.Node.frame nd) L.key c
      have hTq : qsT = qs' := List.append_cancel_right (hqsT.symm.trans hqs')
      refine ⟨q, List.mem_append_left _ hq, hk, hlq, fun l hl hs => ?_, nd.fg, hr, hb, ?_,
        fun _ h => by rw [hUfg]; exact h⟩
      · rw [hUac] at hl
        obtain ⟨x, hx, hf, hok⟩ := hun' q hq hk hlq l hl hs
        exact ⟨x, hloc hx, hf ▸ hok⟩
      · exact hqf q (hTq ▸ hq)

/-- **`OldLift` lifts through node events in the window of slot `lo + 1`.** -/
theorem oldLift_step (lo : Nat) (P0 : Local ep p) (ok : Object p.n → Prop) :
    NodeStepOn (ep := ep) ok
      (fun t => 4 * p.ΔAC * (lo + 1 : Nat) ≤ t ∧ t < 4 * p.ΔAC * (lo + 1 : Nat) + 2 * p.ΔAC)
      (OldLift lo P0) := by
  refine ⟨fun L U _ _ hq _ hn => ?_, fun L U _ _ hq _ hf ⟨tal, dec, rcp, inp, blk, ha⟩ => ?_,
    fun L m hn _ hq hG _ => ?_, fun L B hn _ hq hG hbind => ?_, fun L a hn _ hq _ => ?_,
    fun L t hn _ hq hG => ?_⟩
  · obtain ⟨qs, hqs, hmv, hun⟩ := hq
    refine ⟨qs, by rw [hn]; exact hqs, fun l hl hs => ?_, fun hP hUv => ?_⟩
    · rw [hn] at hl
      obtain ⟨l₀, h₀, hs₀, hx₀⟩ := hmv l hl hs
      exact ⟨l₀, h₀, hs₀, hx₀.congr (by rw [hn])⟩
    · rw [hn] at hUv
      obtain ⟨q, hq, hk, hlq, hall, st, h1, h2, h3, h4⟩ := hun hP hUv
      refine ⟨q, hq, hk, hlq, fun l hl hs => ?_, st, h1, h2, h3, fun _ h => by rw [hn]; exact h4 h⟩
      rw [hn] at hl
      obtain ⟨x, hx, hok⟩ := hall l hl hs
      exact ⟨x, hx.congr (by rw [hn]), hok⟩
  · obtain ⟨qs, hqs, hmv, hun⟩ := hq
    have hl : U.node.ac.locks = L.node.ac.locks := by rw [ha]
    have hv : U.node.ac.voted = L.node.ac.voted := by rw [ha]
    refine ⟨List.map (fun q : Tally _ => {q with emittedHead := none}) tal ++ qs,
      by rw [ha]; dsimp only; rw [hqs, List.append_assoc], fun l hl' hs => ?_, fun hP hUv => ?_⟩
    · rw [hl] at hl'
      obtain ⟨l₀, h₀, hs₀, hx₀⟩ := hmv l hl' hs
      exact ⟨l₀, h₀, hs₀, hx₀.congr hf⟩
    · rw [hv] at hUv
      obtain ⟨q, hq, hk, hlq, hall, st, h1, h2, h3, h4⟩ := hun hP hUv
      refine ⟨q, List.mem_append_right _ hq, hk, hlq, fun l hl' hs => ?_, st, h1, h2, h3,
        fun _ h => by rw [hf]; exact h4 h⟩
      rw [hl] at hl'
      obtain ⟨x, hx, hok⟩ := hall l hl' hs
      exact ⟨x, hx.congr hf, hok⟩
  · exact oldLift_acCall hq L.node rfl hn (fun _ h => h) hG.1 hG.2 (.message m) nofun _ rfl
  · show OldLift lo P0 {L with node := (Goldilocks.Node.onBlock L.key L.node L.time B).1}
    unfold Goldilocks.Node.onBlock
    split
    · exact hq
    split
    · exact hq
    · rename_i fg' hfg
      have hr := (AC.nodeChain_iff.mp hn).1
      have hT : fg'.tree = insert B L.node.fg.tree :=
        (Goldilocks.Store.tree_grows _ _ _ L.node.fg hr).1 B fg' hfg
      exact oldLift_acCall hq { L.node with fg := fg' } rfl (AC.nodeChain_fgBlock hn hfg hbind)
        (by rw [hT]; exact Set.subset_insert _ _) hG.1 hG.2 (.block B) nofun _ rfl
  · obtain ⟨qs, hqs, hmv, hun⟩ := hq
    have hT : (L.node.fg.onAttestation a).tree = L.node.fg.tree :=
      (Goldilocks.Store.tree_grows _ _ _ L.node.fg (AC.nodeChain_iff.mp hn).1).2 a
    have hsub : L.node.fg.tree ⊆ (L.node.fg.onAttestation a).tree := by rw [hT]
    refine ⟨qs, hqs, fun l hl hs => ?_, fun hP hUv => ?_⟩
    · obtain ⟨l₀, h₀, hs₀, hx₀⟩ := hmv l hl hs
      exact ⟨l₀, h₀, hs₀, hx₀.mono hsub⟩
    · obtain ⟨q, hq, hk, hlq, hall, st, h1, h2, h3, h4⟩ := hun hP hUv
      refine ⟨q, hq, hk, hlq, fun l hl hs => ?_, st, h1, h2, h3, h4.trans hsub⟩
      obtain ⟨x, hx, hok⟩ := hall l hl hs
      exact ⟨x, hx.mono hsub, hok⟩
  · exact oldLift_acCall hq L.node rfl hn (fun _ h => h) hG.1 hG.2 .tick nofun _ rfl

end Family

end Consensus.EpbsGoldilocks

end
