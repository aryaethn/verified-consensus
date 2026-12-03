module
public import ConsensusLeanWitness.EpbsGoldilocks.Healthy.Avail

@[expose] public section

/-! # Healthy kit: deciding a run in segments

The kernel keeps every term of one evaluation, so one check of a long run's facts (`HKOkOf hz`,
`SampW`, `OrW`) needs memory for the whole run: about 40 GB at horizon `62`. `SegOk L a b` collects
what the kit decides about the events of the times `a + 1, …, b` (`segEs a b`), read from the world
at the end of `a`, with the envelope releases `L`; `PreOk L a` is the same for the times `0, …, a`
from the initial world. `PreOk.seg` extends a prefix by a segment, so consecutive checks give
`PreOk L hz`, and `hkOk_of_pre` turns it, at `L = envRel hz` and with the item check, into the
run's facts. -/

namespace Consensus.EpbsGoldilocks.Healthy

open Goldilocks Model

/-! ## Segments of the generator -/

/-- The times `a + 1, …, b`. -/
def timesFT (a b : Nat) : List Time := ((List.range (b - a)).map (fun k => a + 1 + k)).map Int.ofNat

theorem timesTo_split {a b : Nat} (h : a ≤ b) : timesTo b = timesTo a ++ timesFT a b := by
  unfold timesTo timesFT
  rw [← List.map_append]
  congr 1
  rw [show b + 1 = (a + 1) + (b - a) by omega, List.range_add]

theorem timesFT_split {a b c : Nat} (hab : a ≤ b) (hbc : b ≤ c) :
    timesFT a c = timesFT a b ++ timesFT b c := by
  unfold timesFT
  rw [← List.map_append]
  congr 1
  rw [show c - a = (b - a) + (c - b) by omega, List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro k _
  simp only [Function.comp_apply]
  omega

/-- The events of the times `a + 1, …, b`, from the world at the end of `a`. -/
noncomputable def segEs (a b : Nat) : List Ev := (gen (worldH a) (timesFT a b)).2

/-- The events of the times `0, …, a`. -/
noncomputable def preEs (a : Nat) : List Ev := (gen w0 (timesTo a)).2

theorem gen_seg {a b : Nat} (h : a ≤ b) : (gen (worldH a) (timesFT a b)).1 = worldH b := by
  unfold worldH
  rw [timesTo_split h, gen_append]

theorem preEs_split {a b : Nat} (h : a ≤ b) : preEs b = preEs a ++ segEs a b := by
  unfold preEs segEs worldH
  rw [timesTo_split h, gen_append]

theorem simW_preEs (a : Nat) : simW w0 (preEs a) = worldH a := gen_sim _ _

theorem esOf_preEs (hz : Nat) : esOf hz = preEs hz := rfl

/-! ## Folds over appended event lists -/

theorem simOk_append : ∀ (w : Wd) (l₁ l₂ : List Ev),
    SimOk w (l₁ ++ l₂) ↔ SimOk w l₁ ∧ SimOk (simW w l₁) l₂
  | w, [], l₂ => by simp [SimOk, simW]
  | w, e :: l₁, l₂ => by
    simp only [List.cons_append, SimOk, simOk_append _ l₁ l₂, simW_cons, and_assoc]

theorem relOf_append : ∀ (w : Wd) (l₁ l₂ : List Ev),
    relOf w (l₁ ++ l₂) = relOf w l₁ ++ relOf (simW w l₁) l₂
  | w, [], l₂ => by simp [relOf, simW]
  | w, e :: l₁, l₂ => by
    simp only [List.cons_append, relOf, relOf_append _ l₁ l₂, simW_cons, List.append_assoc]

theorem chkDel_append : ∀ (w : Wd) (R : Rel) (l₁ l₂ : List Ev),
    ChkDel w R (l₁ ++ l₂) ↔ ChkDel w R l₁ ∧ ChkDel (simW w l₁) (R ++ relOf w l₁) l₂
  | w, R, [], l₂ => by simp [ChkDel, simW, relOf]
  | w, R, e :: l₁, l₂ => by
    simp only [List.cons_append, ChkDel, chkDel_append _ _ l₁ l₂, simW_cons, relOf,
      List.append_assoc, and_assoc]

theorem sampW_append (L : List (PayloadId × Time)) : ∀ (w : Wd) (l₁ l₂ : List Ev),
    SampW L w l₁ → SampW L (simW w l₁) l₂ → SampW L w (l₁ ++ l₂)
  | _, [], _, _, h => h
  | w, e :: l₁, l₂, h₁, h₂ => by
    unfold SampW at h₁ ⊢
    exact ⟨h₁.1, sampW_append L _ l₁ l₂ h₁.2 h₂⟩

theorem orW_append (L : List (PayloadId × Time)) : ∀ (w : Wd) (l₁ l₂ : List Ev),
    OrW L w l₁ → OrW L (simW w l₁) l₂ → OrW L w (l₁ ++ l₂)
  | _, [], _, _, h => h
  | w, e :: l₁, l₂, h₁, h₂ => by
    unfold OrW at h₁ ⊢
    exact ⟨h₁.1, orW_append L _ l₁ l₂ h₁.2 h₂⟩

theorem envOfRel_append (R₁ R₂ : Rel) : envOfRel (R₁ ++ R₂) = envOfRel R₁ ++ envOfRel R₂ :=
  List.filterMap_append

/-- The slots of the items of a list of releases. -/
def itemSlots (R : Rel) : List Nat := (R.filterMap fun y => y.2.2.item?).map (·.slot)

theorem itemSlots_append (R₁ R₂ : Rel) : itemSlots (R₁ ++ R₂) = itemSlots R₁ ++ itemSlots R₂ := by
  unfold itemSlots; rw [List.filterMap_append, List.map_append]

theorem delivAll_append {w : Wd} {l₁ l₂ : List Ev} (h₁ : DelivAll (relOf w l₁) l₁)
    (h₂ : DelivAll (relOf (simW w l₁) l₂) l₂) : DelivAll (relOf w (l₁ ++ l₂)) (l₁ ++ l₂) := by
  intro x hx
  rw [relOf_append, List.mem_append] at hx
  rcases hx with hx | hx
  · exact List.mem_append_left _ (h₁ x hx)
  · exact List.mem_append_right _ (h₂ x hx)

theorem chkDel_mono : ∀ (w : Wd) (R R' : Rel) (l : List Ev), (∀ x ∈ R, x ∈ R') →
    ChkDel w R l → ChkDel w R' l
  | _, _, _, [], _, _ => trivial
  | w, R, R', e :: l, hR, h => by
    unfold ChkDel at h ⊢
    obtain ⟨hd, hc⟩ := h
    refine ⟨?_, chkDel_mono _ _ _ l (fun x hx => ?_) hc⟩
    · cases e with
      | deliver v o t =>
        unfold DelOk at hd ⊢
        rcases hd with hd | hd
        · exact Or.inl hd
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hd
          exact Or.inr (List.mem_map_of_mem (hR x hx))
      | _ => trivial
    · rcases List.mem_append.1 hx with hx | hx
      · exact List.mem_append_left _ (hR x hx)
      · exact List.mem_append_right _ hx

/-! ## Schedules -/

/-- The schedule facts of the events `es` of the times `a + 1, …, b`. -/
def SegSched (a b : Nat) (es : List Ev) : Prop :=
  es.Pairwise Event.keyLe ∧ es.Nodup ∧ (∀ e ∈ es, (a : Time) + 1 ≤ e.time ∧ e.time ≤ b) ∧
    (∀ e ∈ es, isRestart e = false) ∧
    ∀ v : VH, ∀ n ∈ List.range (b - a), Event.tick v ((a + 1 + n : Nat) : Time) ∈ es

noncomputable instance (a b : Nat) (es : List Ev) : Decidable (SegSched a b es) := by
  unfold SegSched; infer_instance

theorem SchedOk.seg {a b : Nat} {l₁ l₂ : List Ev} (h₁ : SchedOk a l₁) (h₂ : SegSched a b l₂)
    (hab : a ≤ b) : SchedOk b (l₁ ++ l₂) := by
  obtain ⟨p₁, n₁, t₁, r₁, k₁⟩ := h₁
  obtain ⟨p₂, n₂, t₂, r₂, k₂⟩ := h₂
  have hlt : ∀ x ∈ l₁, ∀ y ∈ l₂, x.time < y.time := fun x hx y hy => by
    have h₁ := (t₁ x hx).2; have h₂ := (t₂ y hy).1; simp only [Time] at *; omega
  refine ⟨List.pairwise_append.2 ⟨p₁, p₂, fun x hx y hy => Or.inl (hlt x hx y hy)⟩,
    List.nodup_append.2 ⟨n₁, n₂, fun x hx y hy hxy => ?_⟩, fun e he => ?_,
    fun e he => ?_, fun v n hn => ?_⟩
  · subst hxy; exact lt_irrefl _ (hlt x hx x hy)
  · rcases List.mem_append.1 he with he | he
    · exact ⟨(t₁ e he).1, le_trans (t₁ e he).2 (by exact_mod_cast hab)⟩
    · exact ⟨le_trans (by simp only [Time]; omega) (t₂ e he).1, (t₂ e he).2⟩
  · rcases List.mem_append.1 he with he | he
    · exact r₁ e he
    · exact r₂ e he
  · rw [List.mem_range] at hn
    by_cases hna : n < a + 1
    · exact List.mem_append_left _ (k₁ v n (List.mem_range.2 hna))
    · have := k₂ v (n - (a + 1)) (List.mem_range.2 (by omega))
      rw [show a + 1 + (n - (a + 1)) = n by omega] at this
      exact List.mem_append_right _ this

/-! ## Prefixes and segments -/

/-- What the kit decides about the events of the times `0, …, a`, with the envelope releases `L`;
`E` are the envelopes and `I` the slots of the items these events release. -/
def PreOk (L E : List (PayloadId × Time)) (I : List Nat) (a : Nat) : Prop :=
  SimOk w0 (preEs a) ∧ ChkDel w0 [] (preEs a) ∧ SchedOk a (preEs a) ∧
    DelivAll (relOf w0 (preEs a)) (preEs a) ∧ SampW L w0 (preEs a) ∧ OrW L w0 (preEs a) ∧
    envOfRel (relOf w0 (preEs a)) = E ∧ itemSlots (relOf w0 (preEs a)) = I

noncomputable instance (L E : List (PayloadId × Time)) (I : List Nat) (a : Nat) :
    Decidable (PreOk L E I a) := by
  unfold PreOk; infer_instance

/-- What the kit decides about the events of the times `a + 1, …, b`, with the releases `L`. Every
delivery of a segment is checked against the segment's own releases (in the kit's runs each
release is delivered at its own time), so no check re-reads the prefix's releases. -/
def SegOk (L E : List (PayloadId × Time)) (I : List Nat) (a b : Nat) : Prop :=
  SimOk (worldH a) (segEs a b) ∧ ChkDel (worldH a) [] (segEs a b) ∧
    SegSched a b (segEs a b) ∧ DelivAll (relOf (worldH a) (segEs a b)) (segEs a b) ∧
    SampW L (worldH a) (segEs a b) ∧ OrW L (worldH a) (segEs a b) ∧
    envOfRel (relOf (worldH a) (segEs a b)) = E ∧ itemSlots (relOf (worldH a) (segEs a b)) = I

noncomputable instance (L E : List (PayloadId × Time)) (I : List Nat) (a b : Nat) :
    Decidable (SegOk L E I a b) := by
  unfold SegOk; infer_instance

theorem PreOk.seg {L E₁ E₂ : List (PayloadId × Time)} {I₁ I₂ : List Nat} {a b : Nat}
    (h₁ : PreOk L E₁ I₁ a) (h₂ : SegOk L E₂ I₂ a b) (hab : a ≤ b) :
    PreOk L (E₁ ++ E₂) (I₁ ++ I₂) b := by
  obtain ⟨s₁, c₁, k₁, d₁, m₁, o₁, e₁, i₁⟩ := h₁
  obtain ⟨s₂, c₂, k₂, d₂, m₂, o₂, e₂, i₂⟩ := h₂
  rw [← simW_preEs] at s₂ c₂ d₂ m₂ o₂ e₂ i₂
  unfold PreOk
  rw [preEs_split hab]
  refine ⟨(simOk_append _ _ _).2 ⟨s₁, s₂⟩, (chkDel_append _ _ _ _).2 ⟨c₁, ?_⟩, k₁.seg k₂ hab,
    delivAll_append d₁ d₂, sampW_append L _ _ _ m₁ m₂, orW_append L _ _ _ o₁ o₂, ?_, ?_⟩
  · rw [List.nil_append]
    exact chkDel_mono _ [] _ _ (fun _ h => absurd h List.not_mem_nil) c₂
  · rw [relOf_append, envOfRel_append, e₁, e₂]
  · rw [relOf_append, itemSlots_append, i₁, i₂]

/-- The run's facts from its full prefix, whose envelopes are `L` and whose item slots `I` are
distinct. -/
theorem hkOk_of_pre {hz : Nat} {L : List (PayloadId × Time)} {I : List Nat} (h : PreOk L L I hz)
    (hI : I.Nodup) :
    HKOkOf hz ∧ SampW (envRel hz) w0 (esOf hz) ∧ OrW (envRel hz) w0 (esOf hz) := by
  obtain ⟨s, c, k, d, m, o, e, i⟩ := h
  have hL : envRel hz = L := e
  have hi : ItemsOk (relOf w0 (esOf hz)) := by
    change (itemSlots (relOf w0 (preEs hz))).Nodup
    rw [i]; exact hI
  rw [hL]
  exact ⟨⟨s, c, hi, k, d⟩, m, o⟩

/-! ## HL's envelope releases -/

/-- The slots whose proposals and envelopes HL releases at the times `a + 1, …, b`: slot `s`
releases both at `4s`. Each segment check verifies its lists. -/
def slotsFT (a b : Nat) : List Nat := (List.range (b / 4 - a / 4)).map fun k => a / 4 + k + 1

/-- The envelopes HL releases at the times `a + 1, …, b`: the builder of slot `s` releases the
envelope of payload `⟨s, s + 1, 0⟩` at `4s`. -/
def envSlots (a b : Nat) : List (PayloadId × Time) :=
  (slotsFT a b).map fun s => (⟨s, s + 1, 0⟩, ((4 * s : Nat) : Time))

/-- The envelopes HL releases. -/
def envHL : List (PayloadId × Time) := envSlots 0 62

end Consensus.EpbsGoldilocks.Healthy

end
