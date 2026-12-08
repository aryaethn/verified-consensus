module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Binding.Source
public import ConsensusLean.ProtocolBlocks.Lemmas.FGDynasty.Snapshots
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.FG.Markers

public section
namespace Consensus.Goldilocks.Dynasty.Binding
open Consensus

private theorem markerPrefixes_step (L : Valset.CommittedLog) (e : Valset.Entry) :
    Dynasty.markerPrefixes (L ++ [e]) = Dynasty.markerPrefixes L ++
      (match e with | .handoff _ _ => [L ++ [e]] | _ => []) := by
  unfold Dynasty.markerPrefixes
  simp only [List.length_append, List.length_singleton, List.range_succ, List.filterMap_append]
  have he : (List.range L.length).filterMap (fun n =>
      match ((L ++ [e])[n]? : Option Valset.Entry) with
      | some (.handoff _ _) => some ((L ++ [e]).take (n + 1))
      | _ => none) =
    (List.range L.length).filterMap (fun n =>
      match (L[n]? : Option Valset.Entry) with
      | some (.handoff _ _) => some (L.take (n + 1))
      | _ => none) := by
    apply List.filterMap_congr
    intro n hn
    rw [List.getElem?_append_left (List.mem_range.mp hn),
      List.take_append_of_le_length (by have := List.mem_range.mp hn; omega)]
  apply congrArg₂ List.append he
  cases e <;> simp

private theorem markerPrefixes_chain (L : Valset.CommittedLog) :
    (Dynasty.markerPrefixes L).Pairwise (· <+: ·) ∧ ∀ x ∈ Dynasty.markerPrefixes L, x <+: L := by
  induction L using List.reverseRecOn with
  | nil => simp [Dynasty.markerPrefixes]
  | append_singleton L e ih =>
    have grow : ∀ x ∈ Dynasty.markerPrefixes L, x <+: L ++ [e] :=
      fun x hx => (ih.2 x hx).trans (List.prefix_append _ _)
    rw [markerPrefixes_step]
    cases e with
    | request x t =>
      simpa using ⟨ih.1, grow⟩
    | handoff h f =>
      refine ⟨List.pairwise_append.mpr ⟨ih.1, by simp, fun x hx y hy => ?_⟩, ?_⟩
      · simp only [List.mem_singleton] at hy
        subst y
        exact grow x hx
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact grow x hx
        · simp only [List.mem_singleton] at hx
          subst x
          exact List.prefix_refl _

/-- Every capture is a prefix of its committed log. -/
theorem markerCapture_prefix (L : Valset.CommittedLog) (j : Nat) :
    Dynasty.markerCapture L j <+: L := by
  unfold Dynasty.markerCapture
  split
  · exact List.nil_prefix
  · rw [List.getD_eq_getElem?_getD]
    cases h : (Dynasty.markerPrefixes L)[j - 1]? with
    | none => exact List.nil_prefix
    | some x => exact (markerPrefixes_chain L).2 x (List.mem_of_getElem? h)

/-- Captures grow with their marker index. -/
theorem markerCapture_mono (L : Valset.CommittedLog) {j k : Nat} (hjk : j ≤ k)
    (hk : k ≤ Dynasty.markers L) :
    Dynasty.markerCapture L j <+: Dynasty.markerCapture L k := by
  unfold Dynasty.markerCapture
  split
  · exact List.nil_prefix
  · rename_i hj
    simp only [show ¬ k = 0 by omega, ↓reduceIte]
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
    have hlen := Dynasty.markerPrefixes_length L
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
    rcases Nat.lt_or_eq_of_le hjk with hlt | heq
    · exact List.pairwise_iff_getElem.mp (markerPrefixes_chain L).1 _ _ (by omega) (by omega)
        (by omega)
    · subst heq
      exact List.prefix_refl _

private theorem markerCapture_stable (L : Valset.CommittedLog) (e : Valset.Entry)
    (j : Nat) (hj : j ≤ Dynasty.markers L) :
    Dynasty.markerCapture (L ++ [e]) j = Dynasty.markerCapture L j := by
  unfold Dynasty.markerCapture
  split
  · rfl
  · rename_i hn
    rw [markerPrefixes_step, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by rw [Dynasty.markerPrefixes_length]; omega),
      List.getD_eq_getElem?_getD]

private theorem markerCapture_last (L : Valset.CommittedLog) (h f : Nat) :
    Dynasty.markerCapture (L ++ [.handoff h f]) (Dynasty.markers L + 1) =
      L ++ [.handoff h f] := by
  simp only [Dynasty.markerCapture, Nat.add_eq_zero_iff, Nat.one_ne_zero,
    and_false, ↓reduceIte, Nat.add_sub_cancel, markerPrefixes_step,
    List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by rw [Dynasty.markerPrefixes_length])]
  simp [Dynasty.markerPrefixes_length]

private theorem markerCapture_requests (L : Valset.CommittedLog) (xs : List Nat)
    (epoch j : Nat) :
    Dynasty.markerCapture (L ++ xs.map (fun x => .request x epoch)) j =
      Dynasty.markerCapture L j := by
  have hp : Dynasty.markerPrefixes (L ++ xs.map (fun x => .request x epoch)) =
      Dynasty.markerPrefixes L := by
    induction xs using List.reverseRecOn with
    | nil => simp
    | append_singleton xs x ih =>
      simpa only [List.map_append, List.map_singleton, ← List.append_assoc,
        markerPrefixes_step, List.append_nil] using ih
  simp only [Dynasty.markerCapture, hp]

private theorem markers_requests (L : Valset.CommittedLog) (xs : List Nat) (epoch : Nat) :
    Dynasty.markers (L ++ xs.map (fun x => .request x epoch)) = Dynasty.markers L := by
  induction xs using List.reverseRecOn with
  | nil => simp
  | append_singleton xs x _ =>
    simp [List.map_append, ← List.append_assoc, Dynasty.markers, List.filter_append]

/-- A capture's root prefix is unchanged when the chain is extended. -/
theorem prefixThrough_append_captured (gp : FG.FGParams) (epochOf : Nat → Nat)
    {chain : List (FGBlock gp.n)} {p : Snapshot (Fin gp.n)}
    (hp : Captured ⟨gp, canonicalRegistry _ epochOf⟩ chain p) (tail : List (FGBlock gp.n))
    (hg : ∀ B ∈ chain ++ tail, B.root ≠ gp.genesis)
    (hu : ((chain ++ tail).map (·.root)).Nodup) :
    AsChainShape.prefixThrough gp.genesis p.captureRoot (chain ++ tail) =
      AsChainShape.prefixThrough gp.genesis p.captureRoot chain := by
  rcases hp with (rfl | rfl) | ⟨pre, B, suf, s, t, rfl, hs, ht, hd, rfl⟩
  · simp [AsChainShape.prefixThrough, initial]
  · simp [AsChainShape.prefixThrough, initial]
  · have hB := hg B (by simp)
    have hpre : ∀ X ∈ pre, X.root ≠ B.root := by
      have hdis := (List.nodup_append.mp (by simpa using hu)).2.2
      intro X hX he
      exact hdis X.root (List.mem_map.mpr ⟨X, hX, rfl⟩) B.root (by simp) he
    have hroot : t.cfg.next.captureRoot = B.root := by
      obtain ⟨_, rfl⟩ := (stateTransition_eq_some _).mp ht
      dsimp only at hd ⊢
      unfold rotate at hd ⊢
      split_ifs at hd ⊢
      · rfl
      · exact (Nat.lt_irrefl _ hd).elim
    rw [hroot, show (pre ++ B :: suf) ++ tail = pre ++ B :: (suf ++ tail) by simp,
      prefixThrough_capture gp.genesis pre B (suf ++ tail) hB hpre,
      prefixThrough_capture gp.genesis pre B suf hB hpre]

/-- A capture's source on an extended chain is the same table as on the chain itself. -/
theorem source_append_sameTable (gp : FG.FGParams) (epochOf : Nat → Nat)
    {V : Type} (key : Fin gp.n ≃ V)
    {chain : List (FGBlock gp.n)} {p : Snapshot (Fin gp.n)}
    (hp : Captured ⟨gp, canonicalRegistry _ epochOf⟩ chain p) (tail : List (FGBlock gp.n))
    (hg : ∀ B ∈ chain ++ tail, B.root ≠ gp.genesis)
    (hu : ((chain ++ tail).map (·.root)).Nodup) :
    (AsChainShape.reindexSource key (AsChainShape.source gp epochOf (chain ++ tail) p)).SameTable
      (AsChainShape.reindexSource key (AsChainShape.source gp epochOf chain p)) := by
  have h := prefixThrough_append_captured gp epochOf hp tail hg hu
  simp only [Valset.Source.SameTable, AsChainShape.reindexSource, AsChainShape.source, h,
    and_self]

private theorem source_append_log (gp : FG.FGParams) (epochOf : Nat → Nat)
    {chain : List (FGBlock gp.n)} {p : Snapshot (Fin gp.n)}
    (hp : Captured ⟨gp, canonicalRegistry _ epochOf⟩ chain p) (tail : List (FGBlock gp.n))
    (hg : ∀ B ∈ chain ++ tail, B.root ≠ gp.genesis)
    (hu : ((chain ++ tail).map (·.root)).Nodup) :
    (AsChainShape.source gp epochOf (chain ++ tail) p).log =
      (AsChainShape.source gp epochOf chain p).log := by
  simp only [AsChainShape.source, prefixThrough_append_captured gp epochOf hp tail hg hu]

/-- Installed roles are the two preceding captures; staged next is the latest
capture. Requests between handoffs never alter any of these frozen logs. -/
theorem replay_role_logs (gp : FG.FGParams) (epochOf : Nat → Nat)
    {chain : List (FGBlock gp.n)} {s : ChainState gp.n CanonApp}
    (hr : replay ⟨gp, canonicalRegistry _ epochOf⟩ chain = some s)
    (hg : ∀ B ∈ chain, B.root ≠ gp.genesis) (hu : (chain.map (·.root)).Nodup) :
    (AsChainShape.source gp epochOf chain s.cfg.previous).log =
        Dynasty.markerCapture s.cfg.app.log (s.cfg.dynasty - 2) ∧
    (AsChainShape.source gp epochOf chain s.cfg.current).log =
        Dynasty.markerCapture s.cfg.app.log (s.cfg.dynasty - 1) ∧
    (AsChainShape.source gp epochOf chain s.cfg.next).log =
        Dynasty.markerCapture s.cfg.app.log s.cfg.dynasty := by
  apply replay_induction ⟨gp, canonicalRegistry _ epochOf⟩ (P := fun chain s =>
    (∀ B ∈ chain, B.root ≠ gp.genesis) → (chain.map (·.root)).Nodup →
    (AsChainShape.source gp epochOf chain s.cfg.previous).log =
        Dynasty.markerCapture s.cfg.app.log (s.cfg.dynasty - 2) ∧
    (AsChainShape.source gp epochOf chain s.cfg.current).log =
        Dynasty.markerCapture s.cfg.app.log (s.cfg.dynasty - 1) ∧
    (AsChainShape.source gp epochOf chain s.cfg.next).log =
        Dynasty.markerCapture s.cfg.app.log s.cfg.dynasty) ?_ ?_ hr hg hu
  · intro _ _
    simp [AsChainShape.source, AsChainShape.prefixThrough, initial,
      Dynasty.markerCapture, AsChainShape.committedLog, replay, canonicalRegistry]
  · intro chain s B t hc ih ht hg hu
    have hgpre : ∀ X ∈ chain, X.root ≠ gp.genesis := fun X hX => hg X (by simp [hX])
    have hupre : (chain.map (·.root)).Nodup :=
      (List.nodup_append.mp (by simpa only [List.map_append] using hu)).1
    obtain ⟨hp, hq, hn⟩ := ih hgpre hupre
    obtain ⟨cp, cq, cn⟩ := replay_captured _ hc
    have ep := source_append_log gp epochOf cp [B] hg hu
    have eq := source_append_log gp epochOf cq [B] hg hu
    have en := source_append_log gp epochOf cn [B] hg hu
    rw [hp] at ep
    rw [hq] at eq
    rw [hn] at en
    have hm := replay_markers gp epochOf hc
    have hB := hg B (by simp)
    have hpre : ∀ X ∈ chain, X.root ≠ B.root := by
      have hdis := (List.nodup_append.mp (by simpa only [List.map_append] using hu)).2.2
      intro X hX he
      exact hdis X.root (List.mem_map.mpr ⟨X, hX, rfl⟩) B.root (by simp) he
    have htfull : replay ⟨gp, canonicalRegistry _ epochOf⟩ (chain ++ [B]) = some t := by
      rw [replay_append, hc]; exact ht
    have hnew : s.cfg.dynasty < t.cfg.dynasty →
        (AsChainShape.source gp epochOf (chain ++ [B]) t.cfg.next).log = t.cfg.app.log := by
      intro hd
      have hroot : t.cfg.next.captureRoot = B.root := by
        obtain ⟨_, rfl⟩ := (stateTransition_eq_some _).mp ht
        dsimp only at hd ⊢
        unfold rotate at hd ⊢
        split_ifs at hd ⊢
        · rfl
        · exact (Nat.lt_irrefl _ hd).elim
      simp only [AsChainShape.source, hroot]
      rw [show chain ++ [B] = chain ++ B :: [] from rfl,
        prefixThrough_capture gp.genesis chain B [] hB hpre]
      simp only [AsChainShape.committedLog, htfull, Option.map_some, Option.getD_some]
    obtain ⟨_, rfl⟩ := (stateTransition_eq_some _).mp ht
    dsimp only at hnew ⊢
    unfold rotate at hnew ⊢
    split_ifs at hnew ⊢
    · dsimp only [canonicalRegistry] at hnew ⊢
      simp only [Nat.add_sub_cancel] at ⊢
      refine ⟨?_, ?_, ?_⟩
      · rw [markerCapture_stable _ _ _ (by
          rw [markers_requests]; omega),
          markerCapture_requests]
        rw [show s.cfg.dynasty + 1 - 2 = s.cfg.dynasty - 1 by omega]
        exact eq
      · rw [markerCapture_stable _ _ _ (by
          rw [markers_requests]; omega),
          markerCapture_requests]
        exact en
      · rw [hnew (by omega)]
        have he : s.cfg.dynasty = Dynasty.markers
            (s.cfg.app.log ++ (Blocks.decodeTxs B.input).map
              (fun x => Valset.Entry.request x (epochOf B.slot))) := by
          rw [markers_requests]; exact hm
        rw [he, markerCapture_last]
    · dsimp only [canonicalRegistry]
      rw [markerCapture_requests, markerCapture_requests, markerCapture_requests]
      exact ⟨ep, eq, en⟩

set_option backward.isDefEq.respectTransparency false in
/-- Both roles of an actual receipt name exactly the dynasty's installed capture
logs, including failed tests. No execution-binding theorem is used. -/
theorem receipt_installed_logs {sp : AC.ACParams} (epochOf : Nat → Nat)
    {vb : Goldilocks.AsChainShape.VoteBinding}
    {receipt : AsChainShape.Receipt sp (canonicalRegistry _ epochOf)}
    (ho : AsChainShape.ReceiptOrigin (binding := vb) receipt) :
    (AsChainShape.source sp.toParams.fg epochOf receipt.candidate receipt.test.previous).log =
        (Dynasty.markerPair receipt.preState.cfg.app.log).previous ∧
    (AsChainShape.source sp.toParams.fg epochOf receipt.candidate receipt.test.current).log =
        (Dynasty.markerPair receipt.preState.cfg.app.log).current := by
  obtain ⟨_, hp, _, hprev, hcurr, _, _, hu, hg⟩ :=
    AsChainShape.receipt_origin_facts ho
  have hprefix := List.dropLast_prefix receipt.candidate
  have hgpre : ∀ B ∈ receipt.candidate.dropLast, B.root ≠ sp.genesisRoot :=
    fun B hB => hg B (hprefix.subset hB)
  have hupre : (receipt.candidate.dropLast.map (·.root)).Nodup :=
    hu.sublist (hprefix.sublist.map _)
  obtain ⟨hpre, hcur, _⟩ := replay_role_logs sp.toParams.fg epochOf hp hgpre hupre
  have hm := replay_markers sp.toParams.fg epochOf hp
  obtain ⟨suffix, hsuffix⟩ := hprefix
  have ep := source_append_log sp.toParams.fg epochOf (replay_captured _ hp).1
    suffix (by rw [hsuffix]; exact hg) (by rw [hsuffix]; exact hu)
  have eq := source_append_log sp.toParams.fg epochOf (replay_captured _ hp).2.1
    suffix (by rw [hsuffix]; exact hg) (by rw [hsuffix]; exact hu)
  rw [hsuffix] at ep eq
  rw [hpre] at ep
  rw [hcur] at eq
  rw [hprev, hcurr]
  exact ⟨ep.trans (by rw [Dynasty.markerPair, ← hm]),
    eq.trans (by rw [Dynasty.markerPair, ← hm])⟩

set_option backward.isDefEq.respectTransparency false in
/-- Every consumed event retains the installed role logs of its actual
predecessor. This receipt-origin fact also holds on runs with collisions. -/
theorem event_installed_logs {V : Type} [Fintype V] [DecidableEq V]
    (S : Goldilocks.AsChainShape.Setup) (cfg : AsChainShape.AdapterConfig V)
    (r : (Shape.WSys (AsChainShape.goldilocks S
      cfg.epochOf) V).Run)
    (v : V) (i : Nat) (e : Valset.TestEvent V)
    (he : (AsChainShape.execution S cfg).eligibleTest r v i e) :
    e.previous.log = (Dynasty.markerPair e.preState).previous ∧
      e.current.log = (Dynasty.markerPair e.preState).current := by
  classical
  change e ∈ (AsChainShape.engineReadouts S
    cfg.epochOf V).consumed r v i at he
  cases i with
  | zero => cases he
  | succ i =>
    simp only [Valset.EngineReadouts.consumed] at he
    split at he
    · cases he
    · split at he
      · dsimp only [AsChainShape.engineReadouts] at he
        split at he
        · rename_i hn
          obtain ⟨receipt, hr, rfl⟩ := he
          have ho := Simulation.consumed_origin S
            cfg.epochOf r.2 hn v (i + 1) receipt
            (List.mem_of_mem_drop hr)
          have result := receipt_installed_logs cfg.epochOf ho
          simpa only [AsChainShape.reindexEvent, AsChainShape.testEvent,
            AsChainShape.reindexSource] using result
        · cases he
      · cases he

end Consensus.Goldilocks.Dynasty.Binding
end
