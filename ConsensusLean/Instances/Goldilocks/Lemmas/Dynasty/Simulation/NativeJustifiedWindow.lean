module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeFinalProgress
public import ConsensusLean.ProtocolBlocks.Lemmas.FGDynasty.JustifiedWindow
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.ReadAncestor
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalWindowFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedFinalDelivery
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedFinalCoverage
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalProposalHead
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalResetNative
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedRetention
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # The justified window on the last anchor's held chain

At the engine cut after the last final anchor's acceptance, its proposer's held
chain of the last anchor replays through the four anchors with strictly
increasing heights, so `replay_justified_window` gives three consecutive height
advances there, the last two justifying exactly the height before them. -/

public section

namespace Consensus.Goldilocks.Dynasty.FinalProgress
open Shape Goldilocks.AsChainShape
variable {S : Setup} {A : ContractAssumptions S} {V : Type} [Fintype V] [DecidableEq V]
  {cfg : AsChainShape.AdapterConfig V} {M : Valset.Policy (Valset.Slot V)}

/-- A proper snoc prefix of a snoc list leaves a snoc segment ending at its last element. -/
private theorem snoc_prefix_split {α : Type} {a b : List α} {x y : α}
    (hp : (a ++ [x]).IsPrefix (b ++ [y])) (hne : a ++ [x] ≠ b ++ [y]) :
    ∃ l, b ++ [y] = a ++ [x] ++ l ++ [y] := by
  obtain ⟨r, hr⟩ := hp
  rcases List.eq_nil_or_concat r with rfl | ⟨r', z, rfl⟩
  · exact absurd (by simpa using hr) hne
  · have h : (a ++ [x] ++ r') ++ [z] = b ++ [y] := by
      simpa only [List.concat_eq_append, List.append_assoc] using hr
    obtain ⟨-, hz⟩ := List.append_inj' h rfl
    have hz' : z = y := by simpa using hz
    subst hz'
    exact ⟨r', h.symm⟩

set_option backward.isDefEq.respectTransparency false in
/-- **The justified window at the last anchor's engine cut.** Four designated
final anchors with honest ancestry and an anchor step between consecutive ones:
at the engine cut after the last anchor's acceptance its honest proposer holds
it, and the held chain of the last anchor decomposes into three consecutive
height advances, the first after the first anchor and the last at or before
the last anchor, the last two each justifying exactly the height before them. -/
theorem final_window_store_replay (Q : FinalQueryAt S A V cfg M)
    {start : Nat} {B : Fin 4 → Blk Q.params} {q : Fin 4 → Nat}
    (hd : ∀ i, Compose.OwnProposalAt (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot)
          Q.trace (B i).proposer (q i) (q i + 1) (B i) ∧
        (B i).slot = start + i.val * A.finalSlots ∧ 0 < (B i).slot ∧
        Q.query < Q.trace.time (q i + 1) ∧
        Q.trace.time (q i + 1) + Q.params.Δ ≤ Q.deadline ∧
        Q.trace.time (q i + 1) = Q.params.toParams.slotTime (B i).slot ∧
        Regimes.Growing.ReadyAt Q.trace Q.keys Q.duration (B i).proposer
          (Q.trace.time (q i + 1)) ∧
        Q.trace.AcceptAt (B i).proposer (q i + 1) (B i) ∧
        Generic.HonestProposal Q.trace
          (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})
          (NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn)
          (B i).slot (B i).proposer (q i + 1) (B i))
    (hpair : ∀ i : Fin 3, Anc (Q.trace.HonestBlocksAt
      (fun u => {z | Q.run.2.key z ∉ Q.run.2.faultyAt u})) (B i.castSucc) (B i.succ))
    (hstep : ∀ i : Fin 3, Obligations.Growing.AnchorStepAt Q.trace
      (fun u => {z | Q.run.2.key z ∉ Q.run.2.faultyAt u}) (B i.castSucc) (B i.succ)) :
    ∃ (y : V) (j : Nat), j ≤ Q.run.2.events.length ∧
      Q.run.2.point.HonestAt y (Q.run.2.cutTime j) ∧
      B 3 ∈ ((Q.run.2.stateBefore j y).st.1 Q.hn).fg.toStore.tree ∧
      ∃ q₁ m₁ m₂ m₃ a₁ a₂ a₃ u₁ w₁ u₂ w₂ u₃ w₃,
        (((Q.run.2.stateBefore j y).st.1 Q.hn).fg.chains (B 3).root).map
            (Store.blockView AsChainShape.encodeAC) =
          q₁ ++ [a₁] ++ m₁ ++ [a₂] ++ m₂ ++ [a₃] ++ m₃ ∧
        replay { Q.params.toParams.fg with
          registry := policyRegistry (cfg.policies M (Fintype.card V)).toFGPolicy } q₁ =
            some u₁ ∧
        stateTransition { Q.params.toParams.fg with
          registry := policyRegistry (cfg.policies M (Fintype.card V)).toFGPolicy } u₁ a₁ =
            some w₁ ∧ u₁.h < w₁.h ∧
        replay { Q.params.toParams.fg with
          registry := policyRegistry (cfg.policies M (Fintype.card V)).toFGPolicy }
            (q₁ ++ [a₁] ++ m₁) = some u₂ ∧
        stateTransition { Q.params.toParams.fg with
          registry := policyRegistry (cfg.policies M (Fintype.card V)).toFGPolicy } u₂ a₂ =
            some w₂ ∧
          u₂.h = w₁.h ∧ u₂.h < w₂.h ∧ w₂.hj = u₂.h ∧
        replay { Q.params.toParams.fg with
          registry := policyRegistry (cfg.policies M (Fintype.card V)).toFGPolicy }
            (q₁ ++ [a₁] ++ m₁ ++ [a₂] ++ m₂) = some u₃ ∧
        stateTransition { Q.params.toParams.fg with
          registry := policyRegistry (cfg.policies M (Fintype.card V)).toFGPolicy } u₃ a₃ =
            some w₃ ∧
          u₃.h = w₂.h ∧ u₃.h < w₃.h ∧ w₃.hj = u₃.h ∧
        (B 0).slot < a₁.slot ∧ a₁.slot ≤ (B 1).slot ∧ (B 1).slot < a₂.slot ∧
        a₂.slot ≤ (B 2).slot ∧ a₃.slot ≤ (B 3).slot := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  let H := fun u => {z | Q.run.2.key z ∉ Q.run.2.faultyAt u}
  have hΔ := Q.params.toParams.hΔ
  have hr := Simulation.projectedTrace_localRun S policy Q.run.2 Q.hn Q.valid Q.noCollision
  have hts (x : Nat) : Q.params.toParams.slotTime x = Q.params.ts x := by
    rw [Q.params.slotTime_eq]; rfl
  -- the event of the last anchor's acceptance and the engine cut after it
  obtain ⟨-, -, -, -, -, ht3, -, hacc3, hp3⟩ := hd 3
  set p := (B 3).proposer
  have hc3 := (projectedTrace_callAt S policy Q.run.2 Q.hn _ _ _).mp hacc3
  obtain ⟨i, jj, e, he, hk, hte, hnode, hg⟩ :=
    Simulation.nativeTrace_time_event S policy Q.run.2 Q.hn Q.valid hc3.2
  have hpe : Q.run.2.key p = e.node := by
    have h := hc3.1.symm.trans hnode
    rw [h]; exact Q.run.2.key.apply_symm_apply e.node
  have hlen : i + 1 ≤ Q.run.2.events.length := by
    have := (List.getElem?_eq_some_iff.mp he).1; omega
  have hcut : Q.run.2.cutTime (i + 1) = e.time := by
    unfold Model.Run.cutTime
    dsimp only
    split
    · next e' he' =>
      have := he'.symm.trans he
      cases this
      rfl
    · next he' => exact absurd (he'.symm.trans he) (by simp)
  have htime : Q.trace.time (q 3 + 1) = e.time := by
    rw [projectedTrace_time]; exact hte
  have hts3 : e.time = Q.params.ts (B 3).slot := by rw [← htime, ht3, hts]
  have hhon : Q.run.2.key p ∉ Q.run.2.faultyAt e.time := by
    intro hf
    apply hp3.honest
    exact Q.run.2.faultyAt_mono (by rw [hts, ← hts3]; linarith) hf
  set N := Simulation.nativeCutMap S policy Q.run.2 Q.hn (i + 1) with hN
  have hkN : q 3 + 1 + 1 ≤ N := by
    have hl := (List.getElem?_eq_some_iff.mp hg).1
    rw [hN, Simulation.nativeCutMap_succ,
      Simulation.nativeEventAddresses_length S policy Q.run.2 Q.hn he]
    omega
  have hpre : ∀ m < N, Q.trace.time m ≤ e.time := fun m hm =>
    hcut ▸ Simulation.projectedTrace_prefix_before_boundary S policy Q.run.2 Q.hn Q.valid
      hlen hm
  have h0e : 0 ≤ e.time := by rw [← htime]; exact hr.time_nonneg _
  have G := heldStoreGeometry S policy Q.run.2 Q.hn e.time Q.valid Q.noCollision
  have hm3 : B 3 ∈ (Q.trace.state p (q 3 + 1 + 1)).fg.tree := by
    rw [projectedTrace_state, Simulation.project_eq]
    exact Simulation.nativeTrace_accept_mem S policy Q.run.2 Q.hn hc3
  have hB3N : B 3 ∈ (Q.trace.state p N).fg.tree :=
    G.tree_mono p N e.time h0e le_rfl hpre hhon _ hkN hm3
  have hst : (Q.trace.state p N).fg =
      ((Q.run.2.stateBefore (i + 1) (Q.run.2.key p)).st.1 Q.hn).fg.toStore := by
    rw [projectedTrace_state, Simulation.project_eq, Simulation.nativeTrace_state_boundary]
    rfl
  have hreach := Simulation.engine_reachable S policy Q.run.2 Q.hn (Q.run.2.key p) (i + 1)
  set st := ((Q.run.2.stateBefore (i + 1) (Q.run.2.key p)).st.1 Q.hn).fg with hstd
  have sub : st.toStore.tree ⊆ Q.trace.HonestBlocksAt H := fun X hX =>
    ⟨p, N, e.time, h0e, hpre, hhon, by rw [hst]; exact hX⟩
  have coh := (Simulation.projectedTrace_honest_blocks_coherent S policy Q.run.2 Q.hn
    Q.valid Q.noCollision).1
  have hB3 : B 3 ∈ st.toStore.tree := by rw [← hst]; exact hB3N
  have memOf : ∀ {X Y : Blk Q.params}, st.toStore.Anc X Y → Y ∈ st.toStore.tree →
      X ∈ st.toStore.tree := by
    intro X Y h hY
    by_cases he : X = Y
    · exact he ▸ hY
    · exact (Goldilocks.Anc.mem h he).1
  have s23 : st.toStore.Anc (B 2) (B 3) := store_lift_ancestry hreach sub coh (hpair 2) hB3
  have hB2 : B 2 ∈ st.toStore.tree := memOf s23 hB3
  have s12 : st.toStore.Anc (B 1) (B 2) := store_lift_ancestry hreach sub coh (hpair 1) hB2
  have hB1 : B 1 ∈ st.toStore.tree := memOf s12 hB2
  have s01 : st.toStore.Anc (B 0) (B 1) := store_lift_ancestry hreach sub coh (hpair 0) hB1
  have hB0 : B 0 ∈ st.toStore.tree := memOf s01 hB1
  -- heights strictly increase along the anchors at this store
  have stepN : ∀ X Y, Obligations.Growing.AnchorStepAt Q.trace H X Y →
      X ∈ st.toStore.tree → Y ∈ st.toStore.tree →
      (st.toStore.σ X.root).h + 1 ≤ (st.toStore.σ Y.root).h := by
    intro X Y hs hX hY
    obtain ⟨z, j1, j2, hz1, hz2, hA, hB, hlt⟩ := Obligations.Growing.anchorStepAt_iff.mp hs
    have G' := heldStoreGeometry S policy Q.run.2 Q.hn
      (max e.time (max (Q.trace.time j1) (Q.trace.time j2))) Q.valid Q.noCollision
    rw [← hst] at hX hY ⊢
    have e1 := G'.shared_state z j1 _ p N e.time (hr.time_nonneg _)
      (le_max_of_le_right (le_max_left _ _)) (fun m hm => hr.time_mono hm.le) hz1 h0e
      (le_max_left _ _) hpre hhon X hA hX
    have e2 := G'.shared_state z j2 _ p N e.time (hr.time_nonneg _)
      (le_max_of_le_right (le_max_right _ _)) (fun m hm => hr.time_mono hm.le) hz2 h0e
      (le_max_left _ _) hpre hhon Y hB hY
    rw [← e1, ← e2]
    exact hlt
  have lt01 : (st.toStore.σ (B 0).root).h + 1 ≤ (st.toStore.σ (B 1).root).h :=
    stepN _ _ (hstep 0) hB0 hB1
  have lt12 : (st.toStore.σ (B 1).root).h + 1 ≤ (st.toStore.σ (B 2).root).h :=
    stepN _ _ (hstep 1) hB1 hB2
  have lt23 : (st.toStore.σ (B 2).root).h + 1 ≤ (st.toStore.σ (B 3).root).h :=
    stepN _ _ (hstep 2) hB2 hB3
  -- the held chains of the anchors
  have hlast : ∀ X ∈ st.toStore.tree, 0 < X.slot → ∃ pre, st.chains X.root = pre ++ [X] := by
    intro X hX hpos
    rcases (Store.chain_local hreach hX).2.2.1 with ⟨-, hgen⟩ | hl
    · have hz : X.slot = 0 := congrArg (·.slot) hgen
      omega
    · exact List.getLast?_eq_some_iff.mp hl
  have hne : ∀ {X Y : Blk Q.params}, (st.toStore.σ X.root).h + 1 ≤ (st.toStore.σ Y.root).h →
      ∀ {a b : List (Blk Q.params)}, a ++ [X] ≠ b ++ [Y] := by
    intro X Y h a b he
    obtain ⟨-, hxy⟩ := List.append_inj' he rfl
    have : X = Y := by simpa using hxy
    subst this
    omega
  obtain ⟨p0, c0⟩ := hlast _ hB0 (hd 0).2.2.1
  obtain ⟨p1, c1⟩ := hlast _ hB1 (hd 1).2.2.1
  obtain ⟨p2, c2⟩ := hlast _ hB2 (hd 2).2.2.1
  obtain ⟨p3, c3⟩ := hlast _ hB3 (hd 3).2.2.1
  have f01 := Store.chains_prefix_of_anc hreach s01
  have f12 := Store.chains_prefix_of_anc hreach s12
  have f23 := Store.chains_prefix_of_anc hreach s23
  rw [c0, c1] at f01
  rw [c1, c2] at f12
  rw [c2, c3] at f23
  obtain ⟨l1, e1⟩ := snoc_prefix_split f01 (hne lt01)
  obtain ⟨l2, e2⟩ := snoc_prefix_split f12 (hne lt12)
  obtain ⟨l3, e3⟩ := snoc_prefix_split f23 (hne lt23)
  -- the replayed prefixes
  have rp := fun (X : Blk Q.params) => Store.chains_replay hreach X.root
  have h₀ := rp (B 0)
  rw [c0] at h₀
  have h₁ := rp (B 1)
  rw [c1, e1] at h₁
  have h₂ := rp (B 2)
  rw [c2, e2, e1] at h₂
  have h₃ := rp (B 3)
  rw [c3, e3, e2, e1] at h₃
  simp only [List.map_append, List.map_cons, List.map_nil] at h₀ h₁ h₂ h₃
  have hfs : 2 ≤ A.finalSlots := by
    have := A.two_le_fgSlots
    simp only [ContractAssumptions.finalSlots, ContractAssumptions.fgDelay]
    omega
  have hδ : 3 * A.finalSlots ≤ S.δt := A.timeout
  have sl := fun (k : Fin 4) => (hd k).2.1
  obtain ⟨q₁, m₁, m₂, m₃, a₁, a₂, a₃, u₁, w₁, u₂, w₂, u₃, w₃, hdec, r₁, t₁, lt₁, r₂, t₂, eq₂,
      lt₂, hj₂, r₃, t₃, eq₃, lt₃, hj₃, b₁, b₂, b₃, b₄, b₅⟩ :=
    replay_justified_window _ h₀ (by simpa only [List.append_assoc] using h₁)
      (by simpa only [List.append_assoc] using h₂) (by simpa only [List.append_assoc] using h₃)
      (show (st.chainState (B 0).root).h < (st.chainState (B 1).root).h from
        Nat.lt_of_succ_le lt01)
      (show (st.chainState (B 1).root).h < (st.chainState (B 2).root).h from
        Nat.lt_of_succ_le lt12)
      (show (st.chainState (B 2).root).h < (st.chainState (B 3).root).h from
        Nat.lt_of_succ_le lt23)
      (by
        change (B 2).slot ≤ (B 0).slot + S.δt
        rw [sl 2, sl 0]
        simp only [Fin.val_zero, Fin.isValue]
        have : ((2 : Fin 4) : Nat) = 2 := rfl
        rw [this]
        omega)
      (by
        change (B 3).slot ≤ (B 1).slot + S.δt
        rw [sl 3, sl 1]
        have h3 : ((3 : Fin 4) : Nat) = 3 := rfl
        have h1 : ((1 : Fin 4) : Nat) = 1 := rfl
        rw [h3, h1]
        omega)
  refine ⟨Q.run.2.key p, i + 1, hlen, by rw [hcut]; exact hhon, hB3, q₁, m₁, m₂, m₃, a₁, a₂, a₃,
    u₁, w₁, u₂, w₂, u₃, w₃, ?_, r₁, t₁, lt₁, r₂, t₂, eq₂, lt₂, hj₂, r₃, t₃, eq₃, lt₃, hj₃,
    b₁, b₂, b₃, b₄, b₅⟩
  rw [c3, e3, e2, e1]
  simp only [List.map_append, List.map_cons, List.map_nil]
  simpa only [List.append_assoc] using hdec

set_option backward.isDefEq.respectTransparency false in
/-- **The anchor-window facts of a final query.** From the report cover `gapA`
and the post-drain seed before any fresh start `gapS`, the four designated
anchors of the recurrence window at the query, with the first within the outer
index of it, satisfy `FinalWindowFacts`. -/
theorem final_window_facts (Q : FinalQueryAt S A V cfg M)
    (gapA : ∀ {M : Valset.Policy (Valset.Slot V)} {cap : Capability}
      (Q : HealthyQueryAt S A V cfg M cap) {a : Time},
      Healing.Growing.IsReset Q.trace
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst a →
      (Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst Q.deadline ∨
        Healing.Growing.HighSourceCover Q.trace
          (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline) →
      ∀ {u : Nat}, Healing.drainTime Q.params a ≤ Q.params.ts u →
      AC.gbar Q.gst + 4 * Q.params.Δ ≤ Q.params.ts u →
      ∀ {B : Blk Q.params}, B.slot = u →
      ∀ {z : Fin (Fintype.card V)} {q k : Nat},
      Compose.OwnProposalAt (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot)
        Q.trace z q k B →
      Q.trace.time k = Q.params.ts u →
      z = NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn u →
      Q.run.2.key z ∉ Q.run.2.faultyAt (Q.params.ts u + Q.params.Δ) →
      Healing.cutZ Q.params.toParams Q.gst ≤ Q.params.ts u + 6 * Q.params.Δ →
      Q.params.toParams.IsPublic (Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ) →
      (Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ +
        (A.signGap : Time) * Q.params.Δ) ≤ Q.deadline →
      ∀ {c d : Time},
      (Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ +
        (A.signGap : Time) * Q.params.Δ) ≤ c →
      max (Healing.cutZ Q.params.toParams Q.gst) (Q.params.ts (u + 1 : Nat) +
        2 * Q.params.Δ + (A.signGap : Time) * Q.params.Δ) ≤ d →
      (∀ y q, Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time q) →
        Q.params.ts u + 6 * Q.params.Δ ≤ Q.trace.time q →
        Q.trace.time q ≤ (Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ +
          (A.signGap : Time) * Q.params.Δ) → B ∈ (Q.trace.state y q).fg.tree →
        Healing.Growing.HZ Q.trace
          (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst + 1 ≤
          ((Q.trace.state y q).fg.σ B.root).h) →
      (∀ z, Q.run.2.key z ∉ Q.run.2.faultyAt d →
        ∃ r R, Generic.ReportAt Q.trace z r R ∧ Q.trace.time r ≤ c ∧
          Q.run.2.key z ∉ Q.run.2.faultyAt (Q.trace.time r) ∧
          R ∈ (Q.trace.state z r).fg.tree ∧ Anc (Q.trace.HonestBlocksAt
          (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) B R) ∨
      ∃ z r R, Generic.ReportAt Q.trace z r R ∧ Q.trace.time r ≤ c ∧
        Q.run.2.key z ∉ Q.run.2.faultyAt
          (max (Healing.cutZ Q.params.toParams Q.gst) (Q.trace.time r)) ∧
        R ∈ (Q.trace.state z r).fg.tree ∧ Anc (Q.trace.HonestBlocksAt
          (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) B R ∧
        ((Q.trace.state z r).fg.σ B.root).h < ((Q.trace.state z r).fg.σ R.root).h)
    (gapS : ∀ {M : Valset.Policy (Valset.Slot V)} (Q : FinalQueryAt S A V cfg M) {a : Time},
      Healing.Growing.IsReset Q.trace
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst a →
      ∀ start : Nat, Q.query < Q.params.ts start →
      ∃ (u : Nat) (Bs : Blk Q.params) (zs : Fin (Fintype.card V)) (qs : Nat),
        Bs.slot = u ∧
        Compose.OwnProposalAt (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot)
          Q.trace zs qs (qs + 1) Bs ∧
        Q.trace.time (qs + 1) = Q.params.ts u ∧
        zs = NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn u ∧
        Q.run.2.key zs ∉ Q.run.2.faultyAt (Q.params.ts u + Q.params.Δ) ∧
        Healing.drainTime Q.params a ≤ Q.params.ts u ∧
        Q.params.ts u ≤ Healing.drainTime Q.params a +
          4 * (((Q.index.1 : Nat) : Time) - 1) * Q.params.Δ ∧
        AC.gbar Q.gst + 4 * Q.params.Δ ≤ Q.params.ts u ∧
        Healing.cutZ Q.params.toParams Q.gst ≤ Q.params.ts u + 6 * Q.params.Δ ∧
        u + S.δt ≤ start) :
    FinalWindowFacts Q := by
  have hΔ := Q.params.toParams.hΔ
  have hts (x : Nat) : Q.params.toParams.slotTime x = Q.params.ts x := by
    rw [Q.params.slotTime_eq]; rfl
  have hgrid (x : Nat) : Q.grid.slotTime x = Q.params.ts x := by
    change (x : Time) * (4 * Q.run.1.ΔAC) = 4 * Q.run.1.ΔAC * (x : Time)
    ring
  obtain ⟨a, ha, -⟩ := final_reset_native Q.toHealthyQueryAt
  obtain ⟨start, hwid, hdut⟩ := final_window_duties_within Q
  obtain ⟨B, q, -, hd⟩ := final_four_designated_of_duties Q hdut
  have hq0 : Q.query < Q.params.ts start := by
    have h := (hdut 0).2.1
    simp only [Fin.val_zero, zero_mul, add_zero, hgrid] at h
    exact h
  obtain ⟨u, Bs, zs, qs, hBs, hos, htqs, hdes, hzs, hRu, hux, hgu, hzu, hus⟩ :=
    gapS Q ha start hq0
  obtain ⟨h0, hsteps⟩ :=
    final_seed_anchor_inputs Q gapA ha hd hBs hos htqs hdes hzs hRu hux hgu hzu hus
  obtain ⟨hpos, hacc, hready, hbud, hspan, -, hpair, hstep⟩ :=
    final_anchor_chain_of_anchors Q ha
      (fun hp _ _ _ _ hc hcall hdh hti hib =>
        final_high_origin_below_proposal_head Q.toHealthyQueryAt ha hp hc hcall hdh hti hib)
      hd h0 hsteps
  have hcap := final_anchors_captured_of_pairs Q B (q 3 + 1) hpos hacc hready hbud hpair
    hstep hspan
  obtain ⟨y, j, hj, hy, hB3, q₁, m₁, m₂, m₃, a₁, a₂, a₃, u₁, w₁, u₂, w₂, u₃, w₃, hdec, r₁, t₁,
    lt₁, r₂, t₂, eq₂, lt₂, hj₂, r₃, t₃, eq₃, lt₃, hj₃, b₁, -, -, -, b₅⟩ :=
    final_window_store_replay Q hd hpair hstep
  -- each anchor is held at its proposer's store and is two heights above the snapshot
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have held (b : Fin 4) : B b ∈ (Q.trace.state (B b).proposer (q b + 1 + 1)).fg.tree ∧
      Q.run.2.key (B b).proposer ∉ Q.run.2.faultyAt (Q.trace.time (q b + 1)) := by
    obtain ⟨ho, _, _, _, _, ht, _, hacc, hp⟩ := hd b
    refine ⟨?_, ?_⟩
    · rw [projectedTrace_state, Simulation.project_eq]
      exact Simulation.nativeTrace_accept_mem S policy Q.run.2 Q.hn
        ((projectedTrace_callAt S policy Q.run.2 Q.hn _ _ _).mp hacc)
    · rw [ht]
      intro hf
      apply hp.honest
      exact Q.run.2.faultyAt_mono (le_add_of_nonneg_right hΔ.le) hf
  have hta (b : Fin 4) : Q.trace.time (q b + 1) ≤ Q.deadline := by
    have := (hd b).2.2.2.2.1; linarith
  have f1 := final_floor_of_anchor_step Q (hstep 0) (held 0).1 (held 0).2 (hta 0) h0
  have f2 := final_floor_of_anchor_step Q (hstep 1) (held 1).1 (held 1).2 (hta 1) f1
  have f3 := final_floor_of_anchor_step Q (hstep 2) (held 2).1 (held 2).2 (hta 2) f2
  have floor (b : Fin 4) : ∀ y j t, 0 ≤ t → t ≤ Q.deadline → (∀ k < j, Q.trace.time k ≤ t) →
      Q.run.2.key y ∉ Q.run.2.faultyAt t → B b ∈ (Q.trace.state y j).fg.tree →
      Healing.Growing.HZ Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst + 2 ≤
        ((Q.trace.state y j).fg.σ (B b).root).h := by
    rcases b with ⟨_ | _ | _ | _ | n, hn⟩
    · exact h0
    · exact f1
    · exact f2
    · exact f3
    · omega
  have hr := Simulation.projectedTrace_localRun S policy Q.run.2 Q.hn Q.valid Q.noCollision
  have hB0 : (B 0).slot = start := by simpa using (hd 0).2.1
  have hu0 : Q.params.ts u ≤ Q.params.ts (B 0).slot :=
    (AC.ts_le_iff Q.params).mpr (by rw [hB0]; exact_mod_cast (by omega : u ≤ start))
  refine (finalWindowFacts_iff Q).mpr ⟨a, start, B, q, ha, fun i =>
    ⟨(hd i).1, (hd i).2.1, (hd i).2.2.2.1, (hd i).2.2.2.2.1, (hd i).2.2.2.2.2.1,
      (hd i).2.2.2.2.2.2.2.2⟩, hRu.trans hu0, hgu.trans hu0, fun i => ?_, hcap, ?_, y, j, hj,
    hy, hB3, q₁, m₁, m₂, m₃, a₁, a₂, a₃, u₁, w₁, u₂, w₂, u₃, w₃, hdec, r₁, t₁, lt₁, r₂, t₂,
    eq₂, lt₂, hj₂, r₃, t₃, eq₃, lt₃, hj₃, b₁, b₅⟩
  · obtain ⟨_, _, _, hqi, hci, hti, _, hacci, hpi⟩ := hd i
    have hzi : Q.run.2.key (B i).proposer ∉
        Q.run.2.faultyAt (Q.params.ts (B i).slot + Q.params.Δ) := by
      have h := hpi.honest; rwa [hts] at h
    have hgi : AC.gbar Q.gst ≤ Q.params.ts (B i).slot := by
      have := hgu.trans hu0
      have h0i : Q.params.ts (B 0).slot ≤ Q.params.ts (B i).slot :=
        (AC.ts_le_iff Q.params).mpr (by
          rw [hB0, (hd i).2.1]; exact_mod_cast Nat.le_add_right _ _)
      linarith
    obtain ⟨c, hc, hBc⟩ := final_accepted_held_at_tick Q hacci (hti.trans (hts _)) hgi
      (by rw [← hts, ← hti]; exact hci) hzi
    have hcd : Q.trace.time c ≤ Q.deadline := by rw [hc, ← hts, ← hti]; exact hci
    have hzc : Q.run.2.key (B i).proposer ∉ Q.run.2.faultyAt (Q.trace.time c) := by
      rw [hc]; exact hzi
    exact ⟨_, c, hzc, hcd, hBc, le_trans (Nat.le_succ _)
      (floor i _ _ _ (hr.time_nonneg c) hcd (fun m hm => hr.time_mono hm.le) hzc hBc)⟩
  · rw [hgrid] at hwid
    rw [hB0]
    change Q.params.ts start ≤ Q.query + ((Q.index : Nat) : Time) * (4 * Q.run.1.ΔAC) at hwid
    change Q.params.ts start ≤ Q.query + 4 * ((Q.index.1 : Nat) : Time) * Q.run.1.ΔAC
    linarith

end Consensus.Goldilocks.Dynasty.FinalProgress
end
