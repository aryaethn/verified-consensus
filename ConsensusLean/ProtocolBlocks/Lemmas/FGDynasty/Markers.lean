module
public import ConsensusLean.ProtocolBlocks.Lemmas.FGDynasty.Triggers

public section

/-! # Handoff markers from two finalizing advances

On a replayed chain with distinct, non-genesis roots, the slot of the finalized block,
read through the replay's root-to-slot table, never decreases
(`replay_finalized_mono`). Hence a block `Y₁` followed by a height-advancing block
`Y₂` whose finalized slot reaches `slot Y₁` forces a handoff marker after `Y₁`, at a
slot above `Y₁`'s and with a finalized slot at least `Y₁`'s finalized slot
(`marker_of_two_advances`). The threshold is the chain's own finalized slot at `Y₁`, so
any time threshold below it transfers by slot-time monotonicity. A replay whose blocks are
determined by their roots has fresh roots (`freshRoots_of_replay`), and its finalized root is
genesis at slot zero or a chain block at that block's slot (`replay_finalized_block`), at
most the tip slot (`replay_finalized_le`). -/

namespace Consensus.Goldilocks.Dynasty

/-- The roots that a replay of `c` can name: genesis and the chain's own roots. -/
private def Named (gp : FGParams) (c : List (FGBlock gp.n)) (x : Nat) : Prop :=
  x = gp.genesis ∨ ∃ B ∈ c, B.root = x

/-- The slot-ordering facts of a replay that the finalized-slot monotonicity reads. -/
private structure SlotOrder (gp : FGParams) (c : List (FGBlock gp.n))
    (s : ChainState gp.n gp.registry.App) : Prop where
  bound : ∀ x, s.slots x ≤ s.s
  single : s.pending.length ≤ 1
  final_entry : s.slots s.F ≤ s.slots s.Th
  pending : ∀ p ∈ s.pending, s.slots s.F ≤ s.slots p.2 ∧ s.slots p.2 ≤ s.slots s.Th
  named_F : Named gp c s.F
  named_Th : Named gp c s.Th
  named_pending : ∀ p ∈ s.pending, Named gp c p.2

private theorem countingState_F {n : Nat} {App : Type} (s : ChainState n App)
    (B : FGBlock n) : (countingState s B).F = s.F ∧ (countingState s B).L = B.root := by
  have fields : ∀ (as : List (FG.Att n)) (u : FG.ChainState n),
      (as.foldl FG.ChainState.processAtt u).F = u.F ∧
        (as.foldl FG.ChainState.processAtt u).L = u.L := by
    intro as
    induction as with
    | nil => intro u; exact ⟨rfl, rfl⟩
    | cons a as ih =>
      intro u
      rw [List.foldl_cons, (ih _).1, (ih _).2]
      unfold FG.ChainState.processAtt
      cases a.fin <;> simp only <;> split_ifs <;> exact ⟨rfl, rfl⟩
  exact ⟨(fields B.atts _).1, rfl⟩

/-- The finality, entry and pending fields of one transition: the finalized block is the
old one or a pending entry, and the new entry is the block itself whenever the pending
list gains the old entry. -/
private theorem stateTransition_shape (gp : FGParams)
    {s t : ChainState gp.n gp.registry.App} {B : FGBlock gp.n}
    (ht : stateTransition gp s B = some t) :
    t.slots = Function.update s.slots B.root B.slot ∧ t.s = B.slot ∧
      ((t.F = s.F ∧ t.hF = s.hF) ∨ (t.hF, t.F) ∈ s.pending) ∧
      ((t.Th = B.root ∧ t.pending = [(s.h, s.Th)]) ∨
        (t.Th = B.root ∧ t.pending = s.pending.filter (fun p => t.hF < p.1)) ∨
        (t.Th = s.Th ∧ t.pending = s.pending.filter (fun p => t.hF < p.1))) := by
  have hl := (stateTransition_latest gp ht).2
  obtain ⟨_, rfl⟩ := (stateTransition_eq_some gp).mp ht
  refine ⟨rfl, hl, ?_⟩
  obtain ⟨hh, hTh, -, hhF, hp⟩ := countingState_fields s B
  obtain ⟨hF₀, hL⟩ := countingState_F s B
  obtain ⟨F, hF, he, hsel⟩ := finalizedCountingState_eq s.cfg (countingState s B)
  have hsel' : (F = s.F ∧ hF = s.hF) ∨ (hF, F) ∈ s.pending := by
    rcases hsel with ⟨h₁, h₂⟩ | ⟨hm, _⟩
    · exact Or.inl ⟨h₁.trans hF₀, h₂.trans hhF⟩
    · exact Or.inr (hp ▸ hm)
  rcases heightEvents_cases gp.toFGParams s.cfg (countingState s B) with
    ⟨_, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ <;> rw [h] <;> simp only [he, FG.ChainState.advance]
  · exact ⟨hsel', Or.inl ⟨hL, by rw [hh, hTh]⟩⟩
  · exact ⟨hsel', Or.inr (Or.inl ⟨hL, by rw [hp]⟩)⟩
  · exact ⟨hsel', Or.inr (Or.inr ⟨hTh, by rw [hp]⟩)⟩

private theorem named_append {gp : FGParams} {c : List (FGBlock gp.n)} {x : Nat}
    (h : Named gp c x) (d : List (FGBlock gp.n)) : Named gp (c ++ d) x :=
  h.imp_right fun ⟨B, hB, he⟩ => ⟨B, List.mem_append_left _ hB, he⟩

/-- A root the replay of `c` names differs from a later fresh, non-genesis root. -/
private theorem named_ne {gp : FGParams} {c : List (FGBlock gp.n)} {B : FGBlock gp.n}
    (hfresh : ∀ C ∈ c, C.root ≠ B.root) (hg : B.root ≠ gp.genesis) {x : Nat}
    (h : Named gp c x) : x ≠ B.root := by
  rcases h with rfl | ⟨C, hC, rfl⟩
  · exact hg.symm
  · exact hfresh C hC

private theorem slotOrder_step (gp : FGParams) {c : List (FGBlock gp.n)}
    {s t : ChainState gp.n gp.registry.App} {B : FGBlock gp.n}
    (hs : SlotOrder gp c s) (ht : stateTransition gp s B = some t)
    (hfresh : ∀ C ∈ c, C.root ≠ B.root) (hg : B.root ≠ gp.genesis) :
    SlotOrder gp (c ++ [B]) t ∧ s.slots s.F ≤ t.slots t.F := by
  obtain ⟨htab, hts, hfin, hentry⟩ := stateTransition_shape gp ht
  have hslot := ((stateTransition_eq_some gp).mp ht).1.1
  have keep : ∀ x, Named gp c x → t.slots x = s.slots x := fun x hx => by
    rw [htab, Function.update_of_ne (named_ne hfresh hg hx)]
  have hBslot : t.slots B.root = B.slot := by rw [htab, Function.update_self]
  have hBnamed : Named gp (c ++ [B]) B.root := Or.inr ⟨B, by simp, rfl⟩
  have big : ∀ x, s.slots x ≤ t.slots B.root := fun x => by
    rw [hBslot]; exact (hs.bound x).trans hslot.le
  -- the new finalized block: the old one, or the single pending entry
  have hF : Named gp c t.F ∧ s.slots s.F ≤ s.slots t.F ∧ s.slots t.F ≤ s.slots s.Th ∧
      ((t.F = s.F) ∨ s.pending.filter (fun p => t.hF < p.1) = []) := by
    rcases hfin with ⟨hF, -⟩ | hm
    · rw [hF]; exact ⟨hs.named_F, le_rfl, hs.final_entry, Or.inl rfl⟩
    · refine ⟨hs.named_pending _ hm, (hs.pending _ hm).1, (hs.pending _ hm).2, Or.inr ?_⟩
      rcases hp : s.pending with _ | ⟨q, _ | ⟨r, rest⟩⟩
      · rfl
      · rw [hp, List.mem_singleton] at hm
        simp [← hm]
      · have := hs.single; rw [hp] at this; simp at this
  obtain ⟨hFn, hFlo, hFhi, hFcase⟩ := hF
  have hFt : t.slots t.F = s.slots t.F := keep _ hFn
  have bound : ∀ x, t.slots x ≤ t.s := fun x => by
    rw [htab, hts]
    by_cases he : x = B.root
    · rw [he, Function.update_self]
    · rw [Function.update_of_ne he]; exact (hs.bound x).trans hslot.le
  -- the filtered pending list keeps the old order facts
  have filtered : ∀ p ∈ s.pending.filter (fun p => t.hF < p.1),
      t.slots t.F ≤ t.slots p.2 ∧ Named gp c p.2 := by
    intro p hp
    have hp' := List.mem_of_mem_filter hp
    have hn := hs.named_pending p hp'
    refine ⟨?_, hn⟩
    rw [hFt, keep _ hn]
    rcases hFcase with he | he
    · rw [he]; exact (hs.pending p hp').1
    · rw [he] at hp; cases hp
  refine ⟨⟨bound, ?_, ?_, ?_, named_append hFn [B], ?_, ?_⟩, by rw [hFt]; exact hFlo⟩
  · rcases hentry with ⟨-, hp⟩ | ⟨-, hp⟩ | ⟨-, hp⟩ <;> rw [hp]
    · simp
    all_goals exact (List.length_filter_le _ _).trans hs.single
  · rcases hentry with ⟨hTh, -⟩ | ⟨hTh, -⟩ | ⟨hTh, -⟩ <;> rw [hTh]
    · rw [hFt]; exact big _
    · rw [hFt]; exact big _
    · rw [hFt, keep _ hs.named_Th]; exact hFhi
  · intro p hp
    rcases hentry with ⟨hTh, hpe⟩ | ⟨hTh, hpe⟩ | ⟨hTh, hpe⟩ <;> rw [hpe] at hp <;> rw [hTh]
    · rw [List.mem_singleton] at hp
      subst p
      rw [hFt, keep _ hs.named_Th]
      exact ⟨hFhi, big _⟩
    · exact ⟨(filtered p hp).1, by rw [keep _ (filtered p hp).2]; exact big _⟩
    · refine ⟨(filtered p hp).1, ?_⟩
      have hp' := List.mem_of_mem_filter hp
      rw [keep _ (hs.named_pending p hp'), keep _ hs.named_Th]
      exact (hs.pending p hp').2
  · rcases hentry with ⟨hTh, -⟩ | ⟨hTh, -⟩ | ⟨hTh, -⟩ <;> rw [hTh]
    · exact hBnamed
    · exact hBnamed
    · exact named_append hs.named_Th [B]
  · intro p hp
    rcases hentry with ⟨-, hpe⟩ | ⟨-, hpe⟩ | ⟨-, hpe⟩ <;> rw [hpe] at hp
    · rw [List.mem_singleton] at hp
      subst p
      exact named_append hs.named_Th [B]
    · exact named_append (filtered p hp).2 [B]
    · exact named_append (filtered p hp).2 [B]

/-- Roots of the chain are distinct and none is genesis. -/
def FreshRoots (gp : FGParams) (c : List (FGBlock gp.n)) : Prop :=
  (c.map (·.root)).Nodup ∧ ∀ B ∈ c, B.root ≠ gp.genesis

theorem freshRoots_iff (gp : FGParams) (c : List (FGBlock gp.n)) :
    FreshRoots gp c ↔ (c.map (·.root)).Nodup ∧ ∀ B ∈ c, B.root ≠ gp.genesis := Iff.rfl

private theorem freshRoots_prefix {gp : FGParams} {c d : List (FGBlock gp.n)}
    (h : FreshRoots gp (c ++ d)) : FreshRoots gp c :=
  ⟨(List.nodup_append.mp (by simpa only [List.map_append] using h.1)).1,
    fun B hB => h.2 B (List.mem_append_left _ hB)⟩

private theorem freshRoots_last {gp : FGParams} {c : List (FGBlock gp.n)}
    {B : FGBlock gp.n} (h : FreshRoots gp (c ++ [B])) :
    (∀ C ∈ c, C.root ≠ B.root) ∧ B.root ≠ gp.genesis := by
  refine ⟨fun C hC he => ?_, h.2 B (by simp)⟩
  have hn : (c.map (·.root) ++ [B.root]).Nodup := by simpa using h.1
  exact (List.nodup_append.mp hn).2.2 _ (List.mem_map_of_mem hC) _ (List.mem_singleton_self _) he

private theorem replay_slotOrder (gp : FGParams) {c : List (FGBlock gp.n)}
    {s : ChainState gp.n gp.registry.App} (hc : replay gp c = some s)
    (hf : FreshRoots gp c) : SlotOrder gp c s := by
  suffices FreshRoots gp c → SlotOrder gp c s from this hf
  apply replay_induction gp (P := fun c s => FreshRoots gp c → SlotOrder gp c s) ?_ ?_ hc
  · intro _
    refine ⟨fun _ => le_rfl, by simp [initial, FG.ChainState.init], le_rfl, ?_,
      Or.inl rfl, Or.inl rfl, ?_⟩ <;> simp [initial, FG.ChainState.init]
  · intro c s B t _ ih ht hf
    obtain ⟨hfresh, hg⟩ := freshRoots_last hf
    exact (slotOrder_step gp (ih (freshRoots_prefix hf)) ht hfresh hg).1

/-- **The finalized slot never decreases** along a replayed chain with fresh roots. -/
theorem replay_finalized_mono (gp : FGParams) {c d : List (FGBlock gp.n)}
    {s t : ChainState gp.n gp.registry.App} (hc : replay gp c = some s)
    (hd : replay gp (c ++ d) = some t) (hf : FreshRoots gp (c ++ d)) :
    s.slots s.F ≤ t.slots t.F := by
  induction d using List.reverseRecOn generalizing t with
  | nil => simp only [List.append_nil, hc, Option.some.injEq] at hd; rw [hd]
  | append_singleton d B ih =>
    rw [← List.append_assoc, replay_append, Option.bind_eq_some_iff] at hd
    obtain ⟨u, hu, ht⟩ := hd
    rw [← List.append_assoc] at hf
    obtain ⟨hfresh, hg⟩ := freshRoots_last hf
    exact (ih hu (freshRoots_prefix hf)).trans
      (slotOrder_step gp (replay_slotOrder gp hu (freshRoots_prefix hf)) ht hfresh hg).2

/-- A replay whose blocks are determined by their roots has fresh roots once none of them
is genesis: replayed slots strictly increase, so no block repeats. -/
theorem freshRoots_of_replay (gp : FGParams) {c : List (FGBlock gp.n)}
    {s : ChainState gp.n gp.registry.App} (hc : replay gp c = some s)
    (hu : ∀ B ∈ c, ∀ C ∈ c, B.root = C.root → B = C) (hg : ∀ B ∈ c, B.root ≠ gp.genesis) :
    FreshRoots gp c := by
  refine ⟨?_, hg⟩
  suffices (∀ B ∈ c, ∀ C ∈ c, B.root = C.root → B = C) → (c.map (·.root)).Nodup from this hu
  apply replay_induction gp (P := fun c _ =>
    (∀ B ∈ c, ∀ C ∈ c, B.root = C.root → B = C) → (c.map (·.root)).Nodup) ?_ ?_ hc
  · intro _; simp
  · intro c s B t hc ih ht hu
    have hslot := ((stateTransition_eq_some gp).mp ht).1.1
    rw [List.map_append, List.nodup_append]
    refine ⟨ih fun X hX Y hY => hu X (by simp [hX]) Y (by simp [hY]), by simp, ?_⟩
    intro x hx y hy he
    obtain ⟨X, hX, rfl⟩ := List.mem_map.mp hx
    obtain rfl : y = B.root := by simpa using hy
    obtain rfl := hu X (by simp [hX]) B (by simp) he
    have := (replay_slots gp hc).1 X hX
    omega

/-- The finalized root of a replay with fresh roots is genesis, at slot zero, or a block of
the chain, at that block's slot. -/
theorem replay_finalized_block (gp : FGParams) {c : List (FGBlock gp.n)}
    {s : ChainState gp.n gp.registry.App} (hc : replay gp c = some s) (hf : FreshRoots gp c) :
    (s.F = gp.genesis ∧ s.slots s.F = 0) ∨ ∃ X ∈ c, X.root = s.F ∧ s.slots s.F = X.slot := by
  rcases (replay_slotOrder gp hc hf).named_F with he | ⟨X, hX, he⟩
  · exact Or.inl ⟨he, by rw [he]; exact replay_slots_genesis gp hc hf.2⟩
  · refine Or.inr ⟨X, hX, he, ?_⟩
    rw [← he]
    exact (replay_slots gp hc).2 (fun B hB C hC => List.inj_on_of_nodup_map hf.1 hB hC) X hX

/-- The finalized slot of a replay with fresh roots is at most its tip slot. -/
theorem replay_finalized_le (gp : FGParams) {c : List (FGBlock gp.n)}
    {s : ChainState gp.n gp.registry.App} (hc : replay gp c = some s) (hf : FreshRoots gp c) :
    s.slots s.F ≤ s.s :=
  (replay_slotOrder gp hc hf).bound s.F

private theorem replay_start_le (gp : FGParams) {c : List (FGBlock gp.n)}
    {s : ChainState gp.n gp.registry.App} (hc : replay gp c = some s) :
    s.cfg.startSlot ≤ s.s := by
  apply replay_induction gp (P := fun _ s => s.cfg.startSlot ≤ s.s) le_rfl ?_ hc
  intro c s B t _ ih ht
  have hslot := ((stateTransition_eq_some gp).mp ht).1.1
  have hl := (stateTransition_latest gp ht).2
  obtain ⟨_, rfl⟩ := (stateTransition_eq_some gp).mp ht
  dsimp only at hl ⊢
  rw [hl]
  unfold rotate
  split_ifs
  · exact le_rfl
  · exact ih.trans hslot.le

/-- The rotation trigger, read on the transition's own outputs, fires a handoff. -/
private theorem stateTransition_rotates (gp : FGParams)
    {s t : ChainState gp.n gp.registry.App} {B : FGBlock gp.n}
    (ht : stateTransition gp s B = some t)
    (htr : s.h < t.h ∧ 0 < t.hF ∧ s.cfg.startSlot ≤ t.slots t.F) :
    s.cfg.dynasty < t.cfg.dynasty := by
  obtain ⟨_, rfl⟩ := (stateTransition_eq_some gp).mp ht
  dsimp only at htr ⊢
  unfold rotate
  split_ifs
  exact Nat.lt_succ_self _

/-- A handoff marker of a chain: the block at which the replay's dynasty counter rises,
with the replay states before and after it. -/
def MarkerAt (gp : FGParams) (c : List (FGBlock gp.n)) (pre : List (FGBlock gp.n))
    (M : FGBlock gp.n) (a b : ChainState gp.n gp.registry.App) : Prop :=
  pre ++ [M] <+: c ∧ replay gp pre = some a ∧ stateTransition gp a M = some b ∧
    a.cfg.dynasty < b.cfg.dynasty

theorem markerAt_iff (gp : FGParams) (c pre : List (FGBlock gp.n)) (M : FGBlock gp.n)
    (a b : ChainState gp.n gp.registry.App) :
    MarkerAt gp c pre M a b ↔ pre ++ [M] <+: c ∧ replay gp pre = some a ∧
      stateTransition gp a M = some b ∧ a.cfg.dynasty < b.cfg.dynasty := Iff.rfl

/-- The replay through a marker ends in the post-marker state. -/
theorem markerAt_replay {gp : FGParams} {c pre : List (FGBlock gp.n)} {M : FGBlock gp.n}
    {a b : ChainState gp.n gp.registry.App} (h : MarkerAt gp c pre M a b) :
    replay gp (pre ++ [M]) = some b := by
  rw [replay_append, h.2.1]; exact h.2.2.1

/-- Either some block of `mid` after `P` is a marker above `P`'s tip slot and finalized
slot, or the configuration's start slot is still at most `P`'s tip slot. -/
private theorem marker_or_start (gp : FGParams) {P : List (FGBlock gp.n)}
    {s₁ : ChainState gp.n gp.registry.App} (hP : replay gp P = some s₁) :
    ∀ (mid : List (FGBlock gp.n)) (u : ChainState gp.n gp.registry.App),
      replay gp (P ++ mid) = some u → FreshRoots gp (P ++ mid) →
      (∃ pre M a b, P <+: pre ∧ MarkerAt gp (P ++ mid) pre M a b ∧ s₁.s < M.slot ∧
        s₁.slots s₁.F ≤ b.slots b.F) ∨ u.cfg.startSlot ≤ s₁.s := by
  intro mid
  induction mid using List.reverseRecOn with
  | nil =>
    intro u hu _
    simp only [List.append_nil, hP, Option.some.injEq] at hu
    exact Or.inr (hu ▸ replay_start_le gp hP)
  | append_singleton mid B ih =>
    intro t ht hf
    rw [← List.append_assoc] at ht hf ⊢
    rw [replay_append, Option.bind_eq_some_iff] at ht
    obtain ⟨u, hu, hut⟩ := ht
    have hext : ∀ {pre M a b}, MarkerAt gp (P ++ mid) pre M a b →
        MarkerAt gp (P ++ mid ++ [B]) pre M a b := fun ⟨hp, h₁, h₂, h₃⟩ =>
      ⟨hp.trans (List.prefix_append _ _), h₁, h₂, h₃⟩
    by_cases hr : u.cfg.dynasty < t.cfg.dynasty
    · left
      have hslot := ((stateTransition_eq_some gp).mp hut).1.1
      have hle : s₁.s ≤ u.s := by
        rcases P.eq_nil_or_concat with rfl | ⟨P', Y, rfl⟩
        · simp only [replay_nil, Option.some.injEq] at hP; subst hP
          exact Nat.zero_le _
        · rw [List.concat_eq_append] at hP hu
          have hY := (replay_slots gp hu).1 Y (by simp)
          have hl : s₁.s = Y.slot := by
            rw [replay_append, Option.bind_eq_some_iff] at hP
            obtain ⟨_, _, h⟩ := hP
            exact (stateTransition_latest gp h).2
          omega
      have hfull : replay gp (P ++ mid ++ [B]) = some t := by rw [replay_append, hu]; exact hut
      refine ⟨P ++ mid, B, u, t, List.prefix_append _ _,
        ⟨List.prefix_refl _, hu, hut, hr⟩, by omega, ?_⟩
      exact replay_finalized_mono gp hP (by rw [List.append_assoc] at hfull; exact hfull)
        (by rw [List.append_assoc] at hf; exact hf)
    · rcases ih u hu (freshRoots_prefix hf) with ⟨pre, M, a, b, hp, hm, hs, hb⟩ | hst
      · exact Or.inl ⟨pre, M, a, b, hp, hext hm, hs, hb⟩
      · right
        have heq : t.cfg = { u.cfg with app := t.cfg.app } := by
          obtain ⟨_, rfl⟩ := (stateTransition_eq_some gp).mp hut
          dsimp only at hr ⊢
          unfold rotate at hr ⊢
          split_ifs at hr ⊢ with htr
          · exact absurd (Nat.lt_succ_self _) hr
          · rfl
        rw [heq]; exact hst

/-- **Two finalizing advances force a handoff marker.** On a replayed chain with fresh
roots, let `Y₁` end a prefix with replay state `s₁`, and let a later block `Y₂` advance
the height with a finalized slot at least `slot Y₁`. Then a block after `Y₁` (up to and
including `Y₂`) is a handoff marker at a slot above `slot Y₁`, and its post-state's
finalized slot is at least `s₁`'s. -/
theorem marker_of_two_advances (gp : FGParams) {pre mid : List (FGBlock gp.n)}
    {Y₁ Y₂ : FGBlock gp.n} {s₁ u w : ChainState gp.n gp.registry.App}
    (h₁ : replay gp (pre ++ [Y₁]) = some s₁)
    (hu : replay gp (pre ++ [Y₁] ++ mid) = some u) (h₂ : stateTransition gp u Y₂ = some w)
    (hadv : u.h < w.h) (hfin : Y₁.slot ≤ w.slots w.F)
    (hf : FreshRoots gp (pre ++ [Y₁] ++ mid ++ [Y₂])) :
    ∃ pre' M a b, pre ++ [Y₁] <+: pre' ∧ MarkerAt gp (pre ++ [Y₁] ++ mid ++ [Y₂]) pre' M a b ∧
      Y₁.slot < M.slot ∧ s₁.slots s₁.F ≤ b.slots b.F := by
  have hs₁ : s₁.s = Y₁.slot := by
    rw [replay_append, Option.bind_eq_some_iff] at h₁
    obtain ⟨_, _, h⟩ := h₁
    exact (stateTransition_latest gp h).2
  have hfull : replay gp (pre ++ [Y₁] ++ mid ++ [Y₂]) = some w := by
    rw [replay_append, hu]; exact h₂
  rcases marker_or_start gp h₁ mid u hu (freshRoots_prefix hf) with
    ⟨pre', M, a, b, hp, ⟨hpm, ha, hb, hd⟩, hs, hbF⟩ | hst
  · exact ⟨pre', M, a, b, hp, ⟨hpm.trans (List.prefix_append _ _), ha, hb, hd⟩,
      hs₁ ▸ hs, hbF⟩
  · -- no marker in `mid`: `Y₂` itself triggers
    have hpos : 0 < Y₁.slot := by
      rw [replay_append, Option.bind_eq_some_iff] at h₁
      obtain ⟨v, _, h⟩ := h₁
      have := ((stateTransition_eq_some gp).mp h).1.1
      omega
    have hhF : 0 < w.hF := by
      by_contra hz
      have hg := (replay_ordered gp hfull).final_zero (by omega)
      rw [hg, replay_slots_genesis gp hfull hf.2] at hfin
      omega
    have hd := stateTransition_rotates gp h₂ ⟨hadv, hhF, hst.trans (hs₁ ▸ hfin)⟩
    have hslot := ((stateTransition_eq_some gp).mp h₂).1.1
    have hY : Y₁.slot ≤ u.s := (replay_slots gp hu).1 Y₁ (by simp)
    refine ⟨pre ++ [Y₁] ++ mid, Y₂, u, w, List.prefix_append _ _,
      ⟨List.prefix_refl _, hu, h₂, hd⟩, by omega, ?_⟩
    exact replay_finalized_mono gp h₁ (by rw [List.append_assoc] at hfull; exact hfull)
      (by rw [List.append_assoc] at hf; exact hf)

end Consensus.Goldilocks.Dynasty
end
