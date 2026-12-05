module
public import ConsensusLean.ProtocolBlocks.Lemmas.FGDynasty.Triggers

public section
namespace Consensus.Goldilocks.Dynasty

/-- Index zero is the seed; later captures are the next snapshot at dynasty entry. -/
def snapshot (gp : FGParams) (c : List (FGBlock gp.n)) (k : Nat) :
    Option (Snapshot (Fin gp.n)) :=
  match k with
  | 0 => some (initial gp).cfg.current
  | k + 1 => ((history gp c).find? (fun s => s.cfg.dynasty == k)).map (·.cfg.next)

theorem snapshot_zero (gp : FGParams) (c : List (FGBlock gp.n)) :
    snapshot gp c 0 = some (initial gp).cfg.current := by rfl

theorem snapshot_succ (gp : FGParams) (c : List (FGBlock gp.n)) (k : Nat) :
    snapshot gp c (k + 1) =
      ((history gp c).find? (fun s => s.cfg.dynasty == k)).map (·.cfg.next) := by rfl

theorem snapshot_append (gp : FGParams) {c : List (FGBlock gp.n)} {k : Nat}
    {p : Snapshot (Fin gp.n)} (hp : snapshot gp c k = some p) (d : List (FGBlock gp.n)) :
    snapshot gp (c ++ d) k = some p := by
  obtain ⟨tail, he⟩ := history_mono gp c d
  cases k with
  | zero => simpa only [snapshot_zero] using hp
  | succ k =>
    rw [snapshot_succ] at hp ⊢
    rw [← he, List.find?_append]
    cases hf : (history gp c).find? (fun s => s.cfg.dynasty == k) with
    | none => simp [hf] at hp
    | some s => simpa only [hf, Option.some_or] using hp

theorem dynastyEntry_new (gp : FGParams) {c : List (FGBlock gp.n)}
    {s t : ChainState gp.n gp.registry.App} {B : FGBlock gp.n}
    (hc : replay gp c = some s) (ht : stateTransition gp s B = some t)
    (hd : s.cfg.dynasty < t.cfg.dynasty) :
    (history gp (c ++ [B])).find? (fun u => u.cfg.dynasty == t.cfg.dynasty) = some t := by
  have hn : (history gp c).find? (fun u => u.cfg.dynasty == t.cfg.dynasty) = none := by
    apply List.find?_eq_none.mpr
    intro u hu he
    have hb := (history_le_tip gp hc u hu).2.1
    have hhe : u.cfg.dynasty = t.cfg.dynasty := by simpa using he
    omega
  simp [history_append, List.find?_append, hn, replay_append, hc, ht]

theorem cfg_indices (gp : FGParams) {c : List (FGBlock gp.n)}
    {s : ChainState gp.n gp.registry.App} (hc : replay gp c = some s) :
    s.cfg.previous.index = s.cfg.dynasty - 1 ∧ s.cfg.current.index = s.cfg.dynasty ∧
      s.cfg.next.index = s.cfg.dynasty + 1 := by
  apply replay_induction gp (P := fun _ s =>
    s.cfg.previous.index = s.cfg.dynasty - 1 ∧ s.cfg.current.index = s.cfg.dynasty ∧
      s.cfg.next.index = s.cfg.dynasty + 1) ⟨rfl, rfl, rfl⟩ ?_ hc
  intro c s B t _ ih ht
  obtain ⟨_, rfl⟩ := (stateTransition_eq_some gp).mp ht
  dsimp only
  unfold rotate
  split_ifs <;> dsimp only <;> omega

theorem replay_snapshots (gp : FGParams) {c : List (FGBlock gp.n)}
    {s : ChainState gp.n gp.registry.App} (hc : replay gp c = some s) :
    snapshot gp c (s.cfg.dynasty - 1) = some s.cfg.previous ∧
    snapshot gp c s.cfg.dynasty = some s.cfg.current ∧
    snapshot gp c (s.cfg.dynasty + 1) = some s.cfg.next := by
  apply replay_induction gp (P := fun c s =>
    snapshot gp c (s.cfg.dynasty - 1) = some s.cfg.previous ∧
    snapshot gp c s.cfg.dynasty = some s.cfg.current ∧
    snapshot gp c (s.cfg.dynasty + 1) = some s.cfg.next) ?_ ?_ hc
  · simp [snapshot, history_nil, initial, FG.ChainState.init]
  · intro c s B t hc ih ht
    have hp := snapshot_append gp ih.1 [B]
    have hq := snapshot_append gp ih.2.1 [B]
    have hn := snapshot_append gp ih.2.2 [B]
    by_cases hr : s.cfg.dynasty < t.cfg.dynasty
    · have hnew := dynastyEntry_new gp hc ht hr
      have hnext : snapshot gp (c ++ [B]) (t.cfg.dynasty + 1) = some t.cfg.next := by
        rw [snapshot_succ, hnew]; rfl
      refine ⟨?_, ?_, hnext⟩
      all_goals
        obtain ⟨_, rfl⟩ := (stateTransition_eq_some gp).mp ht
        dsimp only at hr ⊢
        unfold rotate at hr ⊢
        split_ifs at hr ⊢
        · simpa only [Nat.add_sub_cancel] using (by first | exact hq | exact hn)
        · exact (Nat.lt_irrefl _ hr).elim
    · obtain ⟨_, rfl⟩ := (stateTransition_eq_some gp).mp ht
      dsimp only at hr ⊢
      unfold rotate at hr ⊢
      split_ifs at hr ⊢
      · dsimp only at hr; omega
      · exact ⟨hp, hq, hn⟩

theorem captured_snapshot (gp : FGParams) {c : List (FGBlock gp.n)}
    {p : Snapshot (Fin gp.n)} (hp : Captured gp c p) :
    snapshot gp c p.index = some p := by
  rcases hp with (rfl | rfl) | ⟨pre, B, suf, s, t, rfl, hs, ht, hd, rfl⟩
  · exact snapshot_zero gp c
  · change snapshot gp c 1 = some (initial gp).cfg.next
    exact snapshot_append gp (replay_snapshots gp (replay_nil gp)).2.2 c
  · have hfull : replay gp (pre ++ [B]) = some t := by rw [replay_append, hs]; exact ht
    have hn := (replay_snapshots gp hfull).2.2
    rw [← (cfg_indices gp hfull).2.2] at hn
    simpa only [List.append_assoc, List.singleton_append] using snapshot_append gp hn suf

theorem captured_index_unique (gp : FGParams) {c : List (FGBlock gp.n)}
    {p q : Snapshot (Fin gp.n)} (hp : Captured gp c p) (hq : Captured gp c q)
    (hi : p.index = q.index) : p = q := by
  have h := captured_snapshot gp hp
  rw [hi, captured_snapshot gp hq] at h
  exact (Option.some.inj h).symm

theorem shared_snapshots (gp : FGParams) {c d : List (FGBlock gp.n)}
    {u : ChainState gp.n gp.registry.App} {j : Nat}
    (hu : entryState gp c j = some u) (hv : entryState gp d j = some u) :
    Captured gp c u.cfg.current ∧ Captured gp d u.cfg.current ∧
      Captured gp c u.cfg.next ∧ Captured gp d u.cfg.next := by
  obtain ⟨pre, suf, rfl, hp, _⟩ := entryState_prefix gp hu
  obtain ⟨other, tail, rfl, hq, _⟩ := entryState_prefix gp hv
  exact ⟨captured_append gp (replay_captured gp hp).2.1 suf,
    captured_append gp (replay_captured gp hq).2.1 tail,
    captured_append gp (replay_captured gp hp).2.2 suf,
    captured_append gp (replay_captured gp hq).2.2 tail⟩

theorem countedAt_snapshots (gp : FGParams) {c : List (FGBlock gp.n)} {j : Nat}
    {cfg : Cfg gp.n gp.registry.App} {votes : Finset (Fin gp.n)} {candidate}
    (hc : CountedAt gp c j cfg votes candidate) :
    cfg.previous.index = cfg.dynasty - 1 ∧ cfg.current.index = cfg.dynasty ∧
      Captured gp c cfg.previous ∧ Captured gp c cfg.current ∧ dualQuorum cfg votes := by
  obtain ⟨pre, B, suf, s, t, rfl, _, hp, _, rfl, hq, _⟩ := hc
  have hi := cfg_indices gp hp
  have hs := replay_captured gp hp
  exact ⟨hi.1, hi.2.1, captured_append gp hs.1 (B :: suf),
    captured_append gp hs.2.1 (B :: suf), hq⟩

end Consensus.Goldilocks.Dynasty
end
