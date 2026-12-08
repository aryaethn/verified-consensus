module
public import ConsensusLean.Instances.Goldilocks.Dynasty.AsChainShape
public import ConsensusLean.ProtocolBlocks.Lemmas.FGDynasty.Replay

public section
namespace Consensus.Goldilocks.Dynasty.Binding
open Consensus

/-- Capture before rotate/activate agrees with the policy's committed endpoint.
The service binding, not admissibility alone, supplies the two capture laws. -/
theorem capture_marker {V : Type} [DecidableEq V]
    (M : Valset.Policy V) (Q : M.Serves) {Idx : Type} (D : Valset.Service Idx)
    (B : Valset.ServiceBinding M Q D) (L : Valset.CommittedLog) (h f : Nat) :
    M.captured (M.handoff (M.replay L).1 h f) =
      (M.snapshot (L ++ [.handoff h f])).2 := by
  simp only [Valset.Policy.snapshot, Valset.Policy.replay, List.foldl_append,
    List.foldl_cons, List.foldl_nil, Valset.Policy.step]
  rw [B.activationCaptured, B.rotationCaptured]

variable {n : Nat} (epochOf : Nat → Nat)

private theorem update_consistent (a : PolicyApp P) (ha : a.Consistent)
    (B : FGBlock n) (s : FG.ChainState n) :
    ((canonicalRegistry _ epochOf).update a B s).Consistent := by
  change _ = P.policy.replay (a.log ++ _)
  change a.state = P.policy.replay a.log at ha
  simp only [Valset.Policy.replay] at ha
  rw [Valset.Policy.replay, List.foldl_append, ← ha]
  rfl

private theorem cycle_consistent (a : PolicyApp P) (ha : a.Consistent)
    (w : Weight (Fin n)) :
    ((canonicalRegistry _ epochOf).activate ((canonicalRegistry _ epochOf).pop a) w).Consistent := by
  change _ = P.policy.replay (a.log ++ [.handoff a.epoch a.finalizedEpoch])
  change a.state = P.policy.replay a.log at ha
  simp only [Valset.Policy.replay] at ha
  rw [Valset.Policy.replay, List.foldl_append, List.foldl_cons, List.foldl_nil, ← ha]
  rfl

/-- Every accepted outer history maintains exactly the policy replay of its
committed log, including blocks with requests and handoffs in the same step. -/
theorem replay_consistent (gp : FG.FGParams) (epochOf : Nat → Nat)
    {chain : List (FGBlock gp.n)} {s : ChainState gp.n (PolicyApp P)}
    (hr : replay ⟨gp, canonicalRegistry _ epochOf⟩ chain = some s) :
    s.cfg.app.Consistent := by
  apply replay_induction ⟨gp, canonicalRegistry _ epochOf⟩
    (P := fun _ s => s.cfg.app.Consistent) rfl ?_ hr
  intro c s B t hc ih ht
  obtain ⟨_, rfl⟩ := (stateTransition_eq_some _).mp ht
  dsimp only
  unfold rotate
  split
  · exact cycle_consistent P _ (update_consistent P _ ih _ _) s.cfg.next.weights
  · exact update_consistent P _ ih _ _

/-- Every committed request entry is a decoded input of a block of the replayed history. -/
theorem replay_requests (gp : FG.FGParams) (epochOf : Nat → Nat)
    {chain : List (FGBlock gp.n)} {s : ChainState gp.n (PolicyApp P)}
    (hr : replay ⟨gp, canonicalRegistry _ epochOf⟩ chain = some s) :
    ∀ x t, Valset.Entry.request x t ∈ s.cfg.app.log → ∃ b ∈ chain, x ∈ P.decode b.input := by
  apply replay_induction ⟨gp, canonicalRegistry _ epochOf⟩
    (P := fun c s => ∀ x t, Valset.Entry.request x t ∈ s.cfg.app.log →
      ∃ b ∈ c, x ∈ P.decode b.input) (fun _ _ h => by simp [initial, policyRegistry] at h) ?_ hr
  intro c s B t hc ih ht
  obtain ⟨_, rfl⟩ := (stateTransition_eq_some _).mp ht
  have hnew : ∀ x t', Valset.Entry.request x t' ∈
      (P.decode B.input).map (fun y => Valset.Entry.request y (P.epochOf B.slot)) →
      ∃ b ∈ c ++ [B], x ∈ P.decode b.input := by
    intro x t' hm
    obtain ⟨y, hy, he⟩ := List.mem_map.mp hm
    cases he
    exact ⟨B, List.mem_append_right _ (List.mem_singleton_self _), hy⟩
  have hold : ∀ x t', Valset.Entry.request x t' ∈ s.cfg.app.log →
      ∃ b ∈ c ++ [B], x ∈ P.decode b.input := fun x t' hm => by
    obtain ⟨b, hb, hx⟩ := ih x t' hm
    exact ⟨b, List.mem_append_left _ hb, hx⟩
  intro x t' hm
  dsimp only at hm
  unfold rotate at hm
  split at hm
  · simp only [policyRegistry, List.mem_append, List.mem_singleton] at hm
    rcases hm with (hm | hm) | hm
    · exact hold x t' hm
    · exact hnew x t' hm
    · cases hm
  · simp only [policyRegistry, List.mem_append] at hm
    rcases hm with hm | hm
    · exact hold x t' hm
    · exact hnew x t' hm

/-- Every request entry of a committed log is a decoded input of a block of its chain. -/
theorem committedLog_requests (gp : FG.FGParams) (epochOf : Nat → Nat)
    (chain : List (FGBlock gp.n)) {x t : Nat}
    (hm : Valset.Entry.request x t ∈ AsChainShape.committedLog gp P chain) :
    ∃ b ∈ chain, x ∈ P.decode b.input := by
  unfold AsChainShape.committedLog at hm
  cases hr : replay ⟨gp, canonicalRegistry _ epochOf⟩ chain with
  | none => simp [hr] at hm
  | some s =>
    simp only [hr, Option.map_some, Option.getD_some] at hm
    exact replay_requests gp P hr x t hm

/-- The replay's dynasty counter counts committed handoff markers exactly. -/
theorem replay_markers (gp : FG.FGParams) (epochOf : Nat → Nat)
    {chain : List (FGBlock gp.n)} {s : ChainState gp.n (PolicyApp P)}
    (hr : replay ⟨gp, canonicalRegistry _ epochOf⟩ chain = some s) :
    s.cfg.dynasty = Dynasty.markers s.cfg.app.log := by
  apply replay_induction ⟨gp, canonicalRegistry _ epochOf⟩
    (P := fun _ s => s.cfg.dynasty = Dynasty.markers s.cfg.app.log) rfl ?_ hr
  intro c s B t hc ih ht
  obtain ⟨_, rfl⟩ := (stateTransition_eq_some _).mp ht
  dsimp only
  unfold rotate
  split <;> simp [policyRegistry, Dynasty.markers, List.filter_append, ih]

/-- A handoff's newly archived vector has the policy weight and marker index
of the post-handoff log; intervening requests are included before capture. -/
theorem transition_capture (gp : FG.FGParams) (epochOf : Nat → Nat)
    (Q : P.policy.Serves) {Idx : Type} (D : Valset.Service Idx)
    (binding : Valset.ServiceBinding P.policy Q D)
    {chain : List (FGBlock gp.n)} {s t : ChainState gp.n (PolicyApp P)}
    {B : FGBlock gp.n}
    (hr : replay ⟨gp, canonicalRegistry _ epochOf⟩ chain = some s)
    (ht : stateTransition ⟨gp, canonicalRegistry _ epochOf⟩ s B = some t)
    (hd : s.cfg.dynasty < t.cfg.dynasty) :
    t.cfg.next.index = (P.policy.snapshot t.cfg.app.log).1 ∧
      t.cfg.next.weights = (P.policy.snapshot t.cfg.app.log).2 := by
  have hm := replay_markers gp P (replay_append ⟨gp, canonicalRegistry _ epochOf⟩ chain B |>.trans
    (by rw [hr]; exact ht))
  have hs := replay_consistent gp P hr
  obtain ⟨_, rfl⟩ := (stateTransition_eq_some _).mp ht
  dsimp only at hd hm ⊢
  unfold rotate at hd hm ⊢
  split_ifs at hd hm ⊢
  · constructor
    · dsimp only at hm ⊢
      change s.cfg.dynasty + 1 = Dynasty.markers _ at hm
      change s.cfg.dynasty + 2 = Dynasty.markers _ + 1
      omega
    · have ha := update_consistent P _ hs B (heightEvents gp s.cfg (countingState s B))
      change P.policy.captured (P.policy.handoff _ _ _) =
        (P.policy.snapshot _).2
      change _ = P.policy.replay _ at ha
      simp only [policyRegistry] at ha ⊢
      rw [congrArg Prod.fst ha]
      exact capture_marker P.policy Q D binding _ _ _
  · exact (Nat.lt_irrefl _ hd).elim

/-- Every captured snapshot comes from genesis or the policy snapshot of an
actual replay prefix. The pre-captured index-one seed uses the empty prefix. -/
theorem captured_policy (gp : FG.FGParams) (epochOf : Nat → Nat)
    (Q : P.policy.Serves) {Idx : Type} (D : Valset.Service Idx)
    (binding : Valset.ServiceBinding P.policy Q D)
    {chain : List (FGBlock gp.n)} {p : Snapshot (Fin gp.n)}
    (hp : Captured ⟨gp, canonicalRegistry _ epochOf⟩ chain p) :
    (p.index = 0 ∧ p.captureRoot = gp.genesis ∧
      p.weights = P.policy.captured P.policy.init) ∨
    ∃ pre t, pre <+: chain ∧ replay ⟨gp, canonicalRegistry _ epochOf⟩ pre = some t ∧
      p.captureRoot = (pre.map (·.root)).getLastD gp.genesis ∧
      p.index = (P.policy.snapshot t.cfg.app.log).1 ∧
      p.weights = (P.policy.snapshot t.cfg.app.log).2 := by
  rcases hp with (rfl | rfl) | ⟨pre, B, suf, s, t, rfl, hs, ht, hd, rfl⟩
  · exact Or.inl ⟨rfl, rfl, rfl⟩
  · exact Or.inr ⟨[], initial ⟨gp, canonicalRegistry _ epochOf⟩, List.nil_prefix, rfl,
      rfl, rfl, rfl⟩
  · obtain ⟨hi, hw⟩ := transition_capture gp P Q D binding hs ht hd
    refine Or.inr ⟨pre ++ [B], t, ⟨suf, by simp⟩, ?_, ?_, hi, hw⟩
    · rw [replay_append, hs]; exact ht
    · obtain ⟨_, rfl⟩ := (stateTransition_eq_some _).mp ht
      dsimp only at hd ⊢
      unfold rotate at hd ⊢
      split_ifs at hd ⊢
      · simp
      · exact (Nat.lt_irrefl _ hd).elim

/-- Root lookup returns this capture prefix when no earlier block has its root.
It does not replace root authentication with mere equality of weights. -/
theorem prefixThrough_capture {n : Nat} (genesis : Nat)
    (pre : List (FGBlock n)) (B : FGBlock n) (suf : List (FGBlock n))
    (hg : B.root ≠ genesis) (hu : ∀ X ∈ pre, X.root ≠ B.root) :
    AsChainShape.prefixThrough genesis B.root (pre ++ B :: suf) = pre ++ [B] := by
  have hn : pre.findIdx? (fun X => decide (X.root = B.root)) = none := by
    apply List.findIdx?_eq_none_iff.mpr
    intro X hX
    simpa using hu X hX
  simp [AsChainShape.prefixThrough, hg, List.findIdx?_append, hn,
    List.findIdx?_cons, List.take_append]

/-- Policy weights are read from the exact prefix selected by the concrete
source, once the candidate's roots are authenticated. -/
theorem captured_source_policy (gp : FG.FGParams) (epochOf : Nat → Nat)
    (Q : P.policy.Serves) {Idx : Type} (D : Valset.Service Idx)
    (binding : Valset.ServiceBinding P.policy Q D)
    {chain : List (FGBlock gp.n)} {p : Snapshot (Fin gp.n)}
    (hp : Captured ⟨gp, canonicalRegistry _ epochOf⟩ chain p)
    (hg : ∀ B ∈ chain, B.root ≠ gp.genesis) (hu : (chain.map (·.root)).Nodup) :
    let src := AsChainShape.source gp P chain p
    (p.index = 0 ∧ src.log = [] ∧ src.ledger = [] ∧
      p.weights = P.policy.captured P.policy.init) ∨
      (p.index = (P.policy.snapshot src.log).1 ∧
        p.weights = (P.policy.snapshot src.log).2) := by
  rcases hp with (rfl | rfl) | ⟨pre, B, suf, r, t, rfl, hs, ht, hd, rfl⟩
  · exact Or.inl ⟨rfl, by simp [AsChainShape.source, AsChainShape.prefixThrough,
      AsChainShape.committedLog, replay, initial, policyRegistry],
      by simp [AsChainShape.source, AsChainShape.prefixThrough, initial], rfl⟩
  · right
    change 1 = _ ∧ _
    simp [AsChainShape.source, AsChainShape.prefixThrough, AsChainShape.committedLog,
      replay, initial, policyRegistry, Valset.Policy.snapshot, Valset.Policy.replay,
      Dynasty.markers]
  · have hB := hg B (by simp)
    have hpre : ∀ X ∈ pre, X.root ≠ B.root := by
      have hdis := (List.nodup_append.mp (by simpa using hu)).2.2
      intro X hX he
      exact hdis X.root (List.mem_map.mpr ⟨X, hX, rfl⟩) B.root (by simp) he
    have hc : replay ⟨gp, canonicalRegistry _ epochOf⟩ (pre ++ [B]) = some t := by
      rw [replay_append, hs]; exact ht
    have hroot : t.cfg.next.captureRoot = B.root := by
      obtain ⟨_, rfl⟩ := (stateTransition_eq_some _).mp ht
      dsimp only at hd ⊢
      unfold rotate at hd ⊢
      split_ifs at hd ⊢
      · rfl
      · exact (Nat.lt_irrefl _ hd).elim
    right
    have hprefix := prefixThrough_capture gp.genesis pre B suf hB hpre
    have hlog : (AsChainShape.source gp P (pre ++ B :: suf) t.cfg.next).log =
        t.cfg.app.log := by
      simp only [AsChainShape.source, hroot, hprefix, AsChainShape.committedLog]
      rw [hc]; rfl
    rw [hlog]
    exact transition_capture gp P Q D binding hs ht hd

/-- Capture-root identity and prefix membership are properties of the concrete
source's ledger, including both genesis seeds. -/
theorem captured_source_ledger (gp : FG.FGParams) (epochOf : Nat → Nat)
    {chain : List (FGBlock gp.n)} {p : Snapshot (Fin gp.n)}
    (hp : Captured ⟨gp, canonicalRegistry _ epochOf⟩ chain p)
    (hg : ∀ B ∈ chain, B.root ≠ gp.genesis) (hu : (chain.map (·.root)).Nodup) :
    let src := AsChainShape.source gp P chain p
    p.captureRoot = src.ledger.getLastD gp.genesis ∧ src.ledger <+: src.chain := by
  rcases hp with (rfl | rfl) | ⟨pre, B, suf, r, t, rfl, hs, ht, hd, rfl⟩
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
    simp only [AsChainShape.source, hroot,
      prefixThrough_capture gp.genesis pre B suf hB hpre]
    constructor
    · simp
    · exact (show pre ++ [B] <+: pre ++ B :: suf from ⟨suf, by simp⟩).map _

end Consensus.Goldilocks.Dynasty.Binding
end
