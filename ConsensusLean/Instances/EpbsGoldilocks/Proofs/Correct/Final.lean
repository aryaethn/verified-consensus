module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Correct
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LedgerPrefix
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.FGProjection.Main
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.ProtocolBlocks.Lemmas.Growing.FG.Safety
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Frame

public section

namespace Consensus.EpbsGoldilocks.Correct

open Goldilocks Model FGProjection FGProjection.RunCuts

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]
  {E : Env V} (rho : Model.Run (epbsFamily ep) E) (hn : 0 < (pubOf E).n)

private theorem fg_final_succ (y : Fin (Fintype.card V)) (i : Nat) :
    let tr := (runTrace rho hn).projFG
    (tr.store y (i+1)).Anc (tr.store y i).F (tr.store y (i+1)).F := by
  change ((runTrace rho hn).projFG.state y (i+1)).1.Anc
    ((runTrace rho hn).projFG.state y i).1.F ((runTrace rho hn).projFG.state y (i+1)).1.F
  erw [Trace.state.eq_2]
  split
  · rename_i hcall
    obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.mp hcall.2
    have hs := fg_exec rho hn i l hl
    rw [hcall.1] at hs
    cases l with
    | block B acc =>
      rcases hs with ⟨_, hb, _⟩ | ⟨_, _, he⟩
      · exact (Store.finalized_monotone _ _ _).1 B _ hb
      · rw [he]; exact .refl
    | attestation a =>
      rw [hs, (Store.finalized_monotone _ _ _).2 a]
      exact .refl
    | attest src signed =>
      rw [hs.1]
      exact .refl
  · exact .refl

include hn in
/-- Across event cuts, including restarts, the finalized beacon only advances down
the node's retained FG tree. This requires neither global coherence nor validity. -/
private theorem final_anc (v : V) {i j : Nat} (hij : i ≤ j) (hj : j ≤ rho.events.length) :
    let A := (rho.stateBefore i v).st.node.fg
    let B := (rho.stateBefore j v).st.node.fg
    B.Anc A.F B.F := by
  let y := rho.ownKey v
  let tr := (runTrace rho hn).projFG
  have h (a b : Nat) (hab : a ≤ b) : (tr.store y b).Anc (tr.store y a).F (tr.store y b).F := by
    induction hab with
    | refl => exact .refl
    | step _ ih => exact (Anc.mono (fg_tree_succ rho hn y _) ih).trans (fg_final_succ rho hn y _)
  have ha := h _ _ (offs_mono rho hn hij)
  change (tr.state y (offs rho hn j)).1.Anc (tr.state y (offs rho hn i)).1.F
    (tr.state y (offs rho hn j)).1.F at ha
  rw [state_offs rho hn (hij.trans hj), state_offs rho hn hj] at ha
  have hy : rho.key y = v := rho.key.apply_symm_apply v
  rw [hy] at ha
  exact ha

private theorem time_before_offs (hv : rho.ExecutionValid) {i : Nat} (hi : i ≤ rho.events.length)
    {k : Nat} (hk : k < offs rho hn i) : (runTrace rho hn).projFG.time k ≤ rho.cutTime i := by
  have hlen : k < (cuts rho hn).length := by
    rw [cuts_length]
    exact hk.trans_le (offs_mono rho hn hi)
  obtain ⟨c, hc⟩ : ∃ c, (cuts rho hn)[k]? = some c :=
    ⟨_, List.getElem?_eq_getElem hlen⟩
  obtain ⟨he, l, hk', _⟩ := cuts_inv rho hn hc
  have hci : c.1 < i := by
    by_contra! hle
    have := offs_mono rho hn hle
    omega
  obtain ⟨ev, hev⟩ : ∃ ev, rho.events[c.1]? = some ev := ⟨_, List.getElem?_eq_getElem he⟩
  change (runTrace rho hn).time k ≤ rho.cutTime i
  rw [time_of hc, evTime_of hev]
  have hmono := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace ⟨E, rho⟩ hv).cutTime_mono
    (c.1+1) i hci hi
  change rho.cutTime (c.1+1) ≤ rho.cutTime i at hmono
  simpa only [Model.Run.cutTime, hev] using hmono

private theorem projected_convictions (r : (epbsSystem ep V).Run) (hpos : 0 < (pubOf r.1).n)
    (hv : (epbsSystem ep V).Valid r) (hc : ¬ (epbsSystem ep V).Excuse r)
    (u v : V) {i j : Nat} (hi : ((epbsSystem ep V).trace r).InCuts 0 i)
    (hj : ((epbsSystem ep V).trace r).InCuts 0 j)
    (hu : r.2.point.HonestAt u (r.2.cutTime i)) (hw : r.2.point.HonestAt v (r.2.cutTime j)) :
    let tr := (runTrace r.2 hpos).projFG
    ¬ Goldilocks.Compatible ((runTrace r.2 hpos).HonestBlocksAt (honestAt r.2))
      (tr.store (r.2.ownKey u) (offs r.2 hpos i)).F
      (tr.store (r.2.ownKey v) (offs r.2 hpos j)).F →
    (Fintype.card V : ℚ) * (epbsContract ep).params.α ≤
      (Consensus.convicted ((epbsSystem ep V).convicts r)
        ((epbsSystem ep V).view r u i ∪ (epbsSystem ep V).view r v j)).card := by
  classical
  intro tr hne
  let hr := fgLocalRun r hpos hv hc
  have honest (w : V) (m : Nat) (h : r.2.point.HonestAt w (r.2.cutTime m)) :
      r.2.ownKey w ∈ honestAt r.2 (r.2.cutTime m) := by
    rw [mem_honestAt, Model.Run.ownKey, Equiv.apply_symm_apply]
    exact h
  obtain ⟨c₁, σ₁, h₁, hF₁, hU₁, hcompat₁, _, hchain₁⟩ :=
    hr.finalized_chain_upTo hi.2 (fun _ hk => time_before_offs r.2 hpos hv hi.1 hk)
      (honest u i hu)
  obtain ⟨c₂, σ₂, h₂, hF₂, hU₂, hcompat₂, _, hchain₂⟩ :=
    hr.finalized_chain_upTo hj.2 (fun _ hk => time_before_offs r.2 hpos hv hj.1 hk)
      (honest v j hw)
  obtain ⟨S, hS, hSv⟩ := FG.accountable_safety _ c₁ c₂ σ₁ σ₂ h₁ h₂
    (fun h => hne (hcompat₂ _ hU₁ (hF₁ ▸ h)))
    (fun h => hne (hcompat₁ _ hU₂ (hF₂ ▸ h)).symm)
  let P := (sp ep r.1 hpos).toParams
  have witnessed (w : V) {m : Nat} (hm : m ≤ r.2.events.length) (c : List (FG.FGBlock P.n))
      (hchain : ∀ a ∈ P.fg.chainAtts c, ∃ Y ∈ (tr.store (r.2.ownKey w) (offs r.2 hpos m)).tree,
        a ∈ Y.fgPayload) {a : FG.Att P.n} (ha : a ∈ P.fg.chainAtts c) :
      ∃ x ∈ r.2.ViewIdx w m, r.2.signerOf x = some (r.2.key a.val) ∧ x.msg = .data (.fg a) := by
    obtain ⟨Y, hY, haY⟩ := hchain _ ha
    change Y ∈ (tr.state (r.2.ownKey w) (offs r.2 hpos m)).1.tree at hY
    rw [state_offs r.2 hpos hm] at hY
    have hW : r.2.key (r.2.ownKey w) = w := r.2.key.apply_symm_apply w
    simpa only [hW] using attestation_in_view r.2 hpos (r.2.key (r.2.ownKey w)) m hY haY
  let A := (epbsSystem ep V).view r u i ∪ (epbsSystem ep V).view r v j
  have evidence {a : FG.Att P.n} (ha : a ∈ P.fg.chainAtts c₁ ++ P.fg.chainAtts c₂) :
      ∃ x, (⟨r.1, x⟩ : (epbsSystem ep V).Obs) ∈ A ∧
        r.2.signerOf x = some (r.2.key a.val) ∧ x.msg = .data (.fg a) := by
    rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨x, hx, hs, hm⟩ := witnessed u hi.1 c₁ (fun b hb => by
          obtain ⟨Y, hY, _, h⟩ := (Exists.choose_spec hchain₁).2 b hb
          exact ⟨Y, hY, h⟩) ha
      exact ⟨x, Or.inl ⟨x, hx, rfl⟩, hs, hm⟩
    · obtain ⟨x, hx, hs, hm⟩ := witnessed v hj.1 c₂ (fun b hb => by
          obtain ⟨Y, hY, _, h⟩ := (Exists.choose_spec hchain₂).2 b hb
          exact ⟨Y, hY, h⟩) ha
      exact ⟨x, Or.inr ⟨x, hx, rfl⟩, hs, hm⟩
  have hsub : S.map r.2.key.toEmbedding ⊆ Consensus.convicted ((epbsSystem ep V).convicts r) A := by
    intro w hw'
    obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hw'
    obtain ⟨a, ha, b, hb, rfl, hab⟩ := hSv k hk
    obtain ⟨x, hx, hxs, hxm⟩ := evidence ha
    obtain ⟨y, hy, hys, hym⟩ := evidence hb
    unfold Consensus.convicted
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨x, hx, y, hy, hxs, ?_, ?_⟩⟩
    · rw [← hab.1] at hys
      exact hys
    · simp only [protoOf, epbsFamily]
      erw [hxm, hym]
      exact @decide_eq_true _ (FG.instDecidableSlashable a b) hab
  have hcard : S.card ≤ (Consensus.convicted ((epbsSystem ep V).convicts r) A).card :=
    (Finset.card_map _).ge.trans (Finset.card_le_card hsub)
  have hn : (sp ep r.1 hpos).toParams.fg.n = Fintype.card V := rfl
  have hthird : Fintype.card V ≤ 3 * S.card := by
    unfold FG.FGParams.q at hS
    rw [← hn]
    omega
  unfold epbsContract Params.standard
  let count := (Consensus.convicted ((epbsSystem ep V).convicts r) A).card
  change (Fintype.card V : ℚ) * (1 / 3) ≤ (count : ℚ)
  have hh : Fintype.card V ≤ 3 * count := by omega
  have hq : (Fintype.card V : ℚ) ≤ 3 * (count : ℚ) := by
    exact_mod_cast hh
  rw [← div_eq_mul_one_div]
  exact (div_le_iff₀ (by decide : (0 : ℚ) < 3)).mpr (by simpa only [mul_comm] using hq)

private theorem store_offs (v : V) {i : Nat} (hi : i ≤ rho.events.length) :
    ((runTrace rho hn).projFG.store (rho.ownKey v) (offs rho hn i)) =
      (rho.stateBefore i v).st.node.fg := by
  have h := congrArg Prod.fst (state_offs rho hn hi (rho.ownKey v))
  have hv : rho.key (rho.ownKey v) = v := rho.key.apply_symm_apply v
  rw [hv] at h
  exact h

omit [DecidableEq V] in
private theorem restrict_anc {S : Set (Beacon (Fintype.card V))} (hS : Coherent S)
    {T : Set (Beacon (Fintype.card V))} (hT : T ⊆ S)
    (parent : ∀ C ∈ T, ∀ {p}, C.parent = some p → ∃ B ∈ T, B.root = p)
    {A B : Beacon (Fintype.card V)} (h : Anc S A B) (hB : B ∈ T) : A ∈ T ∧ Anc T A B := by
  induction h with
  | refl => exact ⟨hB, .refl⟩
  | @tail C D _ he ih =>
    obtain ⟨Q, hQ, hr⟩ := parent D hB he.2.2
    obtain rfl : Q = C := hS.1 (hT hQ) he.1 hr
    obtain ⟨hA, ha⟩ := ih hQ
    exact ⟨hA, ha.tail ⟨hQ, hB, he.2.2⟩⟩

/-- The finalized ledger does not roll back on any valid run of the unrestricted system. -/
theorem finalMonotone_unrestricted : ∀ g, (epbsSystem ep V).schema.output .final = some g →
    (epbsSystem ep V).HoldsAlways (fun r => ((epbsSystem ep V).trace r).Monotone g 0) := by
  intro g hg r _ v i j hi hij hj _ _
  change some Output.finalized = some g at hg
  obtain rfl := Option.some.inj hg
  have hn : 0 < (pubOf r.1).n := Fintype.card_pos_iff.mpr ⟨v⟩
  have hj' : j ≤ r.2.events.length := hj.1
  have hr := fg_reachable r.2 hn (r.2.ownKey v) (offs r.2 hn j)
  rw [store_offs r.2 hn v hj'] at hr
  have hco := (Store.accepted_tree _ _ _ _ hr).2.1
  have sub := fg_tree_mono r.2 hn (r.2.ownKey v) (offs_mono r.2 hn hij)
  rw [store_offs r.2 hn v hi.1, store_offs r.2 hn v hj'] at sub
  have hF := F_mem_stateBefore r.2 hn hi.1 v
  exact finalized_ledger_prefix r v v i j hco sub (fun _ h => h) (sub hF)
    (final_anc r.2 hn v hij hj')

theorem finalMonotone : FinalMonotone ep V :=
  fun g hg r hv => finalMonotone_unrestricted g hg r hv.1

/-- Accountable safety of the finalized ledger on the unrestricted system. -/
theorem finalAccountable_unrestricted : ∀ g, (epbsSystem ep V).schema.output .final = some g →
    (epbsSystem ep V).Holds (fun _ => True)
      (fun r => (epbsSystem ep V).AccountablySafe r (epbsContract ep).params.α g 0) := by
  intro g hg r hv _
  change some Output.finalized = some g at hg
  obtain rfl := Option.some.inj hg
  by_cases hc : (epbsSystem ep V).Excuse r
  · exact Or.inr hc
  refine Or.inl fun u v i j hi hj hu hw => ?_
  have hn : 0 < (pubOf r.1).n := Fintype.card_pos_iff.mpr ⟨u⟩
  let T := (runTrace r.2 hn).HonestBlocksAt (honestAt r.2)
  let tr := (runTrace r.2 hn).projFG
  have hco : Coherent T := fg_coherent r hn hv hc
  have localTree (w : V) {m : Nat} (hm : ((epbsSystem ep V).trace r).InCuts 0 m)
      (h : r.2.point.HonestAt w (r.2.cutTime m)) : (Reads.atCut r w m).node.fg.tree ⊆ T := by
    have hhon : r.2.ownKey w ∈ honestAt r.2 (r.2.cutTime m) :=
      (mem_honestAt r.2).mpr ((r.2.key.apply_symm_apply w).symm ▸ h)
    have hs := fg_tree_subset r.2 hn (r.2.ownKey w) (offs r.2 hn m) (r.2.cutTime m) hm.2
      (fun _ hk => time_before_offs r.2 hn hv hm.1 hk) hhon
    rw [store_offs r.2 hn w hm.1] at hs
    exact hs
  have ledgerPre (x y : V) {a b : Nat} (hb : b ≤ r.2.events.length)
      (hx : (Reads.atCut r x a).node.fg.tree ⊆ T) (hy : (Reads.atCut r y b).node.fg.tree ⊆ T)
      (ha : Anc T (Reads.atCut r x a).node.fg.F (Reads.atCut r y b).node.fg.F) :
      Family.out (Reads.atCut r x a) .finalized <+: Family.out (Reads.atCut r y b) .finalized := by
    have hr := fg_reachable r.2 hn (r.2.ownKey y) (offs r.2 hn b)
    rw [store_offs r.2 hn y hb] at hr
    have parents := (Store.accepted_tree _ _ _ _ hr).2.2.2
    obtain ⟨hheld, hlocal⟩ := restrict_anc hco hy (fun C hC p hp => by
      rcases (parents C hC).cases_tail with hgen | ⟨Q, _, hQ, _, hQC⟩
      · rw [hgen] at hp
        cases hp
      · exact ⟨Q, hQ, Option.some.inj (hQC.symm.trans hp)⟩)
      ha (F_mem_stateBefore r.2 hn hb y)
    exact finalized_ledger_prefix r x y a b hco hx hy hheld hlocal
  by_cases h : Goldilocks.Compatible T (tr.store (r.2.ownKey u) (offs r.2 hn i)).F
      (tr.store (r.2.ownKey v) (offs r.2 hn j)).F
  · rw [store_offs r.2 hn u hi.1, store_offs r.2 hn v hj.1] at h
    have h₁ := localTree u hi hu
    have h₂ := localTree v hj hw
    exact Or.inl (h.elim (fun h => Or.inl (ledgerPre u v hj.1 h₁ h₂ h))
      (fun h => Or.inr (ledgerPre v u hi.1 h₂ h₁ h)))
  · exact Or.inr (projected_convictions r hn hv hc u v hi hj hu hw h)

theorem finalAccountable : FinalAccountable ep V :=
  fun g hg r hv ha => finalAccountable_unrestricted g hg r hv.1 ha

end Consensus.EpbsGoldilocks.Correct

end
