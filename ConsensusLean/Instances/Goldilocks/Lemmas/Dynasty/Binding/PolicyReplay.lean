module
public import ConsensusLean.Instances.Goldilocks.Dynasty.AsChainShape
public import ConsensusLean.ProtocolBlocks.Lemmas.FGDynasty.Replay

/-! # Canonical-registry replay

The dynasty registry appends every decoded request to its committed log and, at a handoff,
captures canonical membership of the whole log so far. These lemmas read the replayed
application state back as committed logs, applied sets and captured weights. -/

public section
namespace Consensus.Goldilocks.Dynasty.Binding
open Consensus

/-- A whole-log index range is an applied set: it lies in the log and is downward closed. -/
theorem appliedSet_range (n : Nat) (L : Valset.CommittedLog) :
    Valset.AppliedSet n L (Finset.range L.length) :=
  ⟨fun _ hi => Finset.mem_range.mp hi,
    fun _ hi _ hj _ _ => Finset.mem_range.mpr (hj.trans (Finset.mem_range.mp hi))⟩

/-- Every committed request entry is a decoded input of a block of the replayed history. -/
theorem replay_requests (gp : FG.FGParams) (epochOf : Nat → Nat)
    {chain : List (FGBlock gp.n)} {s : ChainState gp.n CanonApp}
    (hr : replay ⟨gp, canonicalRegistry _ epochOf⟩ chain = some s) :
    ∀ x t, Valset.Entry.request x t ∈ s.cfg.app.log →
      ∃ b ∈ chain, x ∈ Blocks.decodeTxs b.input := by
  apply replay_induction ⟨gp, canonicalRegistry _ epochOf⟩
    (P := fun c s => ∀ x t, Valset.Entry.request x t ∈ s.cfg.app.log →
      ∃ b ∈ c, x ∈ Blocks.decodeTxs b.input)
    (fun _ _ h => by simp [initial, canonicalRegistry] at h) ?_ hr
  intro c s B t hc ih ht
  obtain ⟨_, rfl⟩ := (stateTransition_eq_some _).mp ht
  have hnew : ∀ x t', Valset.Entry.request x t' ∈
      (Blocks.decodeTxs B.input).map (fun y => Valset.Entry.request y (epochOf B.slot)) →
      ∃ b ∈ c ++ [B], x ∈ Blocks.decodeTxs b.input := by
    intro x t' hm
    obtain ⟨y, hy, he⟩ := List.mem_map.mp hm
    cases he
    exact ⟨B, List.mem_append_right _ (List.mem_singleton_self _), hy⟩
  have hold : ∀ x t', Valset.Entry.request x t' ∈ s.cfg.app.log →
      ∃ b ∈ c ++ [B], x ∈ Blocks.decodeTxs b.input := fun x t' hm => by
    obtain ⟨b, hb, hx⟩ := ih x t' hm
    exact ⟨b, List.mem_append_left _ hb, hx⟩
  intro x t' hm
  dsimp only at hm
  unfold rotate at hm
  split at hm
  · simp only [canonicalRegistry, List.mem_append, List.mem_singleton] at hm
    rcases hm with (hm | hm) | hm
    · exact hold x t' hm
    · exact hnew x t' hm
    · cases hm
  · simp only [canonicalRegistry, List.mem_append] at hm
    rcases hm with hm | hm
    · exact hold x t' hm
    · exact hnew x t' hm

/-- Every request entry of a committed log is a decoded input of a block of its chain. -/
theorem committedLog_requests (gp : FG.FGParams) (epochOf : Nat → Nat)
    (chain : List (FGBlock gp.n)) {x t : Nat}
    (hm : Valset.Entry.request x t ∈ AsChainShape.committedLog gp epochOf chain) :
    ∃ b ∈ chain, x ∈ Blocks.decodeTxs b.input := by
  unfold AsChainShape.committedLog at hm
  cases hr : replay ⟨gp, canonicalRegistry _ epochOf⟩ chain with
  | none => simp [hr] at hm
  | some s =>
    simp only [hr, Option.map_some, Option.getD_some] at hm
    exact replay_requests gp epochOf hr x t hm

/-- The replay's dynasty counter counts committed handoff markers exactly. -/
theorem replay_markers (gp : FG.FGParams) (epochOf : Nat → Nat)
    {chain : List (FGBlock gp.n)} {s : ChainState gp.n CanonApp}
    (hr : replay ⟨gp, canonicalRegistry _ epochOf⟩ chain = some s) :
    s.cfg.dynasty = Dynasty.markers s.cfg.app.log := by
  apply replay_induction ⟨gp, canonicalRegistry _ epochOf⟩
    (P := fun _ s => s.cfg.dynasty = Dynasty.markers s.cfg.app.log) rfl ?_ hr
  intro c s B t hc ih ht
  obtain ⟨_, rfl⟩ := (stateTransition_eq_some _).mp ht
  dsimp only
  unfold rotate
  split <;> simp [canonicalRegistry, Dynasty.markers, List.filter_append, ih]

/-- Installed and staged indices follow the dynasty counter: previous `dynasty - 1`,
current `dynasty`, next `dynasty + 1`. -/
theorem replay_indices (gp : FGParams) {chain : List (FGBlock gp.n)}
    {s : ChainState gp.n gp.registry.App} (hr : replay gp chain = some s) :
    s.cfg.previous.index = s.cfg.dynasty - 1 ∧ s.cfg.current.index = s.cfg.dynasty ∧
      s.cfg.next.index = s.cfg.dynasty + 1 := by
  apply replay_induction gp (P := fun _ s => s.cfg.previous.index = s.cfg.dynasty - 1 ∧
    s.cfg.current.index = s.cfg.dynasty ∧ s.cfg.next.index = s.cfg.dynasty + 1)
    ⟨rfl, rfl, rfl⟩ ?_ hr
  intro c s B t hc ih ht
  obtain ⟨_, rfl⟩ := (stateTransition_eq_some _).mp ht
  dsimp only
  unfold rotate
  split
  · dsimp only
    omega
  · exact ih

/-- A handoff applies the whole post-handoff log, marker included, and captures its
canonical membership; intervening requests are applied before capture. -/
theorem transition_capture (gp : FG.FGParams) (epochOf : Nat → Nat)
    {s t : ChainState gp.n CanonApp} {B : FGBlock gp.n}
    (ht : stateTransition ⟨gp, canonicalRegistry _ epochOf⟩ s B = some t)
    (hd : s.cfg.dynasty < t.cfg.dynasty) :
    t.cfg.app.applied = Finset.range t.cfg.app.log.length ∧
      t.cfg.next.weights = Valset.membersOn t.cfg.app.log t.cfg.app.applied ∧
      t.cfg.next.index = t.cfg.dynasty + 1 := by
  obtain ⟨_, rfl⟩ := (stateTransition_eq_some _).mp ht
  dsimp only at hd ⊢
  unfold rotate at hd ⊢
  split_ifs at hd ⊢
  · simp [canonicalRegistry, Nat.add_assoc]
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

/-- A captured snapshot is canonical membership of the whole log of the exact prefix
selected by its concrete source, once the candidate's roots are authenticated. Both
genesis seeds read the empty log. -/
theorem captured_source_members (gp : FG.FGParams) (epochOf : Nat → Nat)
    {chain : List (FGBlock gp.n)} {p : Snapshot (Fin gp.n)}
    (hp : Captured ⟨gp, canonicalRegistry _ epochOf⟩ chain p)
    (hg : ∀ B ∈ chain, B.root ≠ gp.genesis) (hu : (chain.map (·.root)).Nodup) :
    let src := AsChainShape.source gp epochOf chain p
    src.applied = Finset.range src.log.length ∧
      p.weights = Valset.membersOn src.log src.applied := by
  rcases hp with (rfl | rfl) | ⟨pre, B, suf, r, t, rfl, hs, ht, hd, rfl⟩
  · simp [AsChainShape.source, AsChainShape.prefixThrough, AsChainShape.committedLog,
      AsChainShape.committedApplied, replay, initial, canonicalRegistry]
  · simp [AsChainShape.source, AsChainShape.prefixThrough, AsChainShape.committedLog,
      AsChainShape.committedApplied, replay, initial, canonicalRegistry]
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
    have hprefix := prefixThrough_capture gp.genesis pre B suf hB hpre
    have hlog : (AsChainShape.source gp epochOf (pre ++ B :: suf) t.cfg.next).log =
        t.cfg.app.log := by
      simp only [AsChainShape.source, hroot, hprefix, AsChainShape.committedLog]
      rw [hc]; rfl
    have happ : (AsChainShape.source gp epochOf (pre ++ B :: suf) t.cfg.next).applied =
        t.cfg.app.applied := by
      simp only [AsChainShape.source, hroot, hprefix, AsChainShape.committedApplied]
      rw [hc]; rfl
    dsimp only
    rw [hlog, happ]
    exact ⟨(transition_capture gp epochOf ht hd).1, (transition_capture gp epochOf ht hd).2.1⟩

/-- A captured snapshot's index is the genesis index zero with an empty log and ledger, or
its source log's marker count plus one. -/
theorem captured_source_index (gp : FG.FGParams) (epochOf : Nat → Nat)
    {chain : List (FGBlock gp.n)} {p : Snapshot (Fin gp.n)}
    (hp : Captured ⟨gp, canonicalRegistry _ epochOf⟩ chain p)
    (hg : ∀ B ∈ chain, B.root ≠ gp.genesis) (hu : (chain.map (·.root)).Nodup) :
    let src := AsChainShape.source gp epochOf chain p
    (p.index = 0 ∧ src.log = [] ∧ src.ledger = []) ∨
      p.index = Dynasty.markers src.log + 1 := by
  rcases hp with (rfl | rfl) | ⟨pre, B, suf, r, t, rfl, hs, ht, hd, rfl⟩
  · left
    simp [AsChainShape.source, AsChainShape.prefixThrough, AsChainShape.committedLog,
      replay, initial, canonicalRegistry]
  · right
    simp [AsChainShape.source, AsChainShape.prefixThrough, AsChainShape.committedLog,
      replay, initial, canonicalRegistry, Dynasty.markers]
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
    have hprefix := prefixThrough_capture gp.genesis pre B suf hB hpre
    have hlog : (AsChainShape.source gp epochOf (pre ++ B :: suf) t.cfg.next).log =
        t.cfg.app.log := by
      simp only [AsChainShape.source, hroot, hprefix, AsChainShape.committedLog]
      rw [hc]; rfl
    right
    dsimp only
    rw [hlog, ← replay_markers gp epochOf hc]
    exact (transition_capture gp epochOf ht hd).2.2

/-- Capture-root identity and prefix membership are properties of the concrete
source's ledger, including both genesis seeds. -/
theorem captured_source_ledger (gp : FG.FGParams) (epochOf : Nat → Nat)
    {chain : List (FGBlock gp.n)} {p : Snapshot (Fin gp.n)}
    (hp : Captured ⟨gp, canonicalRegistry _ epochOf⟩ chain p)
    (hg : ∀ B ∈ chain, B.root ≠ gp.genesis) (hu : (chain.map (·.root)).Nodup) :
    let src := AsChainShape.source gp epochOf chain p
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
