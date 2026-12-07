module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Binding.Source
public import ConsensusLean.ProtocolBlocks.Lemmas.FGDynasty.Snapshots

public section
namespace Consensus.Goldilocks.Dynasty.Binding
open Consensus

private theorem markerPrefixes_step (L : Valset.CommittedLog) (e : Valset.Entry) :
    Valset.markerPrefixes (L ++ [e]) = Valset.markerPrefixes L ++
      (match e with | .handoff _ _ => [L ++ [e]] | _ => []) := by
  unfold Valset.markerPrefixes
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

private theorem markerCapture_stable (L : Valset.CommittedLog) (e : Valset.Entry)
    (j : Nat) (hj : j ≤ Valset.markers L) :
    Valset.markerCapture (L ++ [e]) j = Valset.markerCapture L j := by
  unfold Valset.markerCapture
  split
  · rfl
  · rename_i hn
    rw [markerPrefixes_step, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by rw [Valset.markerPrefixes_length]; omega),
      List.getD_eq_getElem?_getD]

private theorem markerCapture_last (L : Valset.CommittedLog) (h f : Nat) :
    Valset.markerCapture (L ++ [.handoff h f]) (Valset.markers L + 1) =
      L ++ [.handoff h f] := by
  simp only [Valset.markerCapture, Nat.add_eq_zero_iff, Nat.one_ne_zero,
    and_false, ↓reduceIte, Nat.add_sub_cancel, markerPrefixes_step,
    List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by rw [Valset.markerPrefixes_length])]
  simp [Valset.markerPrefixes_length]

private theorem markerCapture_requests (L : Valset.CommittedLog) (xs : List Nat)
    (epoch j : Nat) :
    Valset.markerCapture (L ++ xs.map (fun x => .request x epoch)) j =
      Valset.markerCapture L j := by
  have hp : Valset.markerPrefixes (L ++ xs.map (fun x => .request x epoch)) =
      Valset.markerPrefixes L := by
    induction xs using List.reverseRecOn with
    | nil => simp
    | append_singleton xs x ih =>
      simpa only [List.map_append, List.map_singleton, ← List.append_assoc,
        markerPrefixes_step, List.append_nil] using ih
  simp only [Valset.markerCapture, hp]

private theorem markers_requests (L : Valset.CommittedLog) (xs : List Nat) (epoch : Nat) :
    Valset.markers (L ++ xs.map (fun x => .request x epoch)) = Valset.markers L := by
  induction xs using List.reverseRecOn with
  | nil => simp
  | append_singleton xs x _ =>
    simp [List.map_append, ← List.append_assoc, Valset.markers, List.filter_append]

private theorem source_append_log (gp : FG.FGParams) (P : Valset.FGPolicy gp.n)
    {chain : List (FGBlock gp.n)} {p : Snapshot (Fin gp.n)}
    (hp : Captured ⟨gp, policyRegistry P⟩ chain p) (tail : List (FGBlock gp.n))
    (hg : ∀ B ∈ chain ++ tail, B.root ≠ gp.genesis)
    (hu : ((chain ++ tail).map (·.root)).Nodup) :
    (AsChainShape.source gp P (chain ++ tail) p).log =
      (AsChainShape.source gp P chain p).log := by
  rcases hp with (rfl | rfl) | ⟨pre, B, suf, s, t, rfl, hs, ht, hd, rfl⟩
  · simp [AsChainShape.source, AsChainShape.prefixThrough, initial]
  · simp [AsChainShape.source, AsChainShape.prefixThrough, initial]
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
    simp only [AsChainShape.source, hroot]
    rw [show (pre ++ B :: suf) ++ tail = pre ++ B :: (suf ++ tail) by simp]
    rw [prefixThrough_capture gp.genesis pre B (suf ++ tail) hB hpre,
      prefixThrough_capture gp.genesis pre B suf hB hpre]

/-- Installed roles are the two preceding captures; staged next is the latest
capture. Requests between handoffs never alter any of these frozen logs. -/
theorem replay_role_logs (gp : FG.FGParams) (P : Valset.FGPolicy gp.n)
    {chain : List (FGBlock gp.n)} {s : ChainState gp.n (PolicyApp P)}
    (hr : replay ⟨gp, policyRegistry P⟩ chain = some s)
    (hg : ∀ B ∈ chain, B.root ≠ gp.genesis) (hu : (chain.map (·.root)).Nodup) :
    (AsChainShape.source gp P chain s.cfg.previous).log =
        Valset.markerCapture s.cfg.app.log (s.cfg.dynasty - 2) ∧
    (AsChainShape.source gp P chain s.cfg.current).log =
        Valset.markerCapture s.cfg.app.log (s.cfg.dynasty - 1) ∧
    (AsChainShape.source gp P chain s.cfg.next).log =
        Valset.markerCapture s.cfg.app.log s.cfg.dynasty := by
  apply replay_induction ⟨gp, policyRegistry P⟩ (P := fun chain s =>
    (∀ B ∈ chain, B.root ≠ gp.genesis) → (chain.map (·.root)).Nodup →
    (AsChainShape.source gp P chain s.cfg.previous).log =
        Valset.markerCapture s.cfg.app.log (s.cfg.dynasty - 2) ∧
    (AsChainShape.source gp P chain s.cfg.current).log =
        Valset.markerCapture s.cfg.app.log (s.cfg.dynasty - 1) ∧
    (AsChainShape.source gp P chain s.cfg.next).log =
        Valset.markerCapture s.cfg.app.log s.cfg.dynasty) ?_ ?_ hr hg hu
  · intro _ _
    simp [AsChainShape.source, AsChainShape.prefixThrough, initial,
      Valset.markerCapture, AsChainShape.committedLog, replay, policyRegistry]
  · intro chain s B t hc ih ht hg hu
    have hgpre : ∀ X ∈ chain, X.root ≠ gp.genesis := fun X hX => hg X (by simp [hX])
    have hupre : (chain.map (·.root)).Nodup :=
      (List.nodup_append.mp (by simpa only [List.map_append] using hu)).1
    obtain ⟨hp, hq, hn⟩ := ih hgpre hupre
    obtain ⟨cp, cq, cn⟩ := replay_captured _ hc
    have ep := source_append_log gp P cp [B] hg hu
    have eq := source_append_log gp P cq [B] hg hu
    have en := source_append_log gp P cn [B] hg hu
    rw [hp] at ep
    rw [hq] at eq
    rw [hn] at en
    have hm := replay_markers gp P hc
    have hB := hg B (by simp)
    have hpre : ∀ X ∈ chain, X.root ≠ B.root := by
      have hdis := (List.nodup_append.mp (by simpa only [List.map_append] using hu)).2.2
      intro X hX he
      exact hdis X.root (List.mem_map.mpr ⟨X, hX, rfl⟩) B.root (by simp) he
    have htfull : replay ⟨gp, policyRegistry P⟩ (chain ++ [B]) = some t := by
      rw [replay_append, hc]; exact ht
    have hnew : s.cfg.dynasty < t.cfg.dynasty →
        (AsChainShape.source gp P (chain ++ [B]) t.cfg.next).log = t.cfg.app.log := by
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
    · dsimp only [policyRegistry] at hnew ⊢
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
        have he : s.cfg.dynasty = Valset.markers
            (s.cfg.app.log ++ (P.decode B.input).map
              (fun x => Valset.Entry.request x (P.epochOf B.slot))) := by
          rw [markers_requests]; exact hm
        rw [he, markerCapture_last]
    · dsimp only [policyRegistry]
      rw [markerCapture_requests, markerCapture_requests, markerCapture_requests]
      exact ⟨ep, eq, en⟩

set_option backward.isDefEq.respectTransparency false in
/-- Both roles of an actual receipt name exactly the policy-installed capture
logs, including failed tests. No execution-binding theorem is used. -/
theorem receipt_installed_logs {sp : AC.ACParams} (P : Valset.FGPolicy sp.n)
    (Q : P.policy.Serves) {Idx : Type} (D : Valset.Service Idx)
    (binding : Valset.ServiceBinding P.policy Q D) {vb : Goldilocks.AsChainShape.VoteBinding}
    {receipt : AsChainShape.Receipt sp (policyRegistry P)}
    (ho : AsChainShape.ReceiptOrigin (binding := vb) receipt) :
    (AsChainShape.source sp.toParams.fg P receipt.candidate receipt.test.previous).log =
        (P.policy.installedPair receipt.preState.cfg.app.log).previous ∧
    (AsChainShape.source sp.toParams.fg P receipt.candidate receipt.test.current).log =
        (P.policy.installedPair receipt.preState.cfg.app.log).current := by
  obtain ⟨_, hp, _, hprev, hcurr, _, _, hu, hg⟩ :=
    AsChainShape.receipt_origin_facts ho
  have hprefix := List.dropLast_prefix receipt.candidate
  have hgpre : ∀ B ∈ receipt.candidate.dropLast, B.root ≠ sp.genesisRoot :=
    fun B hB => hg B (hprefix.subset hB)
  have hupre : (receipt.candidate.dropLast.map (·.root)).Nodup :=
    hu.sublist (hprefix.sublist.map _)
  obtain ⟨hpre, hcur, _⟩ := replay_role_logs sp.toParams.fg P hp hgpre hupre
  have hm := replay_markers sp.toParams.fg P hp
  obtain ⟨suffix, hsuffix⟩ := hprefix
  have ep := source_append_log sp.toParams.fg P (replay_captured _ hp).1
    suffix (by rw [hsuffix]; exact hg) (by rw [hsuffix]; exact hu)
  have eq := source_append_log sp.toParams.fg P (replay_captured _ hp).2.1
    suffix (by rw [hsuffix]; exact hg) (by rw [hsuffix]; exact hu)
  rw [hsuffix] at ep eq
  rw [hpre] at ep
  rw [hcur] at eq
  rw [hprev, hcurr, binding.installedPairExact]
  exact ⟨ep.trans (by rw [Valset.markerPair, ← hm]),
    eq.trans (by rw [Valset.markerPair, ← hm])⟩

set_option backward.isDefEq.respectTransparency false in
/-- Every consumed event retains the installed role logs of its actual
predecessor. This receipt-origin fact also holds on runs with collisions. -/
theorem event_installed_logs {V : Type} [Fintype V] [DecidableEq V]
    (S : Goldilocks.AsChainShape.Setup) (cfg : AsChainShape.AdapterConfig V)
    (M : Valset.Policy (Valset.Slot V)) (Q : M.Serves)
    {Idx : Type} (D : Valset.Service Idx) (binding : Valset.ServiceBinding M Q D)
    (r : (Shape.WSys (AsChainShape.goldilocks S
      (fun n => (cfg.policies M n).toFGPolicy)) V).Run)
    (v : V) (i : Nat) (e : Valset.TestEvent V)
    (he : (AsChainShape.execution S cfg M).eligibleTest r v i e) :
    e.previous.log = (M.installedPair e.preState).previous ∧
      e.current.log = (M.installedPair e.preState).current := by
  classical
  change e ∈ (AsChainShape.engineReadouts S
    (fun n => (cfg.policies M n).toFGPolicy) V).consumed r v i at he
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
            (fun n => (cfg.policies M n).toFGPolicy) r.2 hn v (i + 1) receipt
            (List.mem_of_mem_drop hr)
          have heq := cfg.policy_eq M
          let Q' : (cfg.policies M (Fintype.card V)).policy.Serves := heq.symm ▸ Q
          have bind : Valset.ServiceBinding (cfg.policies M (Fintype.card V)).policy Q' D := by
            have transport : ∀ (N : Valset.Policy (Valset.Slot V)) (h : N = M),
                Valset.ServiceBinding N (h.symm ▸ Q) D := by
              intro N h
              subst N
              exact binding
            exact transport _ heq
          have result := receipt_installed_logs (cfg.policies M _).toFGPolicy Q' D bind ho
          simpa only [AsChainShape.reindexEvent, AsChainShape.testEvent,
            AsChainShape.reindexSource, heq] using result
        · cases he
      · cases he

end Consensus.Goldilocks.Dynasty.Binding
end
