module
public import ConsensusLean.ProtocolBlocks.Lemmas.Growing.Trace.UpTo
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Run.Growing.Premises
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Compose.GenericRun
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Tree
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Trees

public section

/-! # Prefix restriction of generic node traces -/

namespace Consensus.Goldilocks

variable {P : Params}

namespace RunTrace

variable {A : NodeAC P} (tr : RunTrace A) {d : Time}

theorem upTo_isCall {y : Fin P.n} {i : Nat} :
    (tr.upTo d).IsCall y i ↔ tr.time i ≤ d ∧ tr.IsCall y i := by
  simp only [IsCall, Trace.upTo_callAt, exists_and_left]

theorem upTo_restartAt {y : Fin P.n} {k : Nat} :
    (tr.upTo d).RestartAt y k ↔ tr.time k ≤ d ∧ tr.RestartAt y k := by
  simp only [RestartAt, Trace.upTo_callAt]
  exact ⟨fun ⟨ℓ, ⟨h, hc⟩, hl⟩ => ⟨h, ℓ, hc, hl⟩, fun ⟨h, ℓ, hc, hl⟩ => ⟨ℓ, ⟨h, hc⟩, hl⟩⟩

theorem upTo_blockCallAt {y : Fin P.n} {k : Nat} {B : A.Blk} :
    (tr.upTo d).BlockCallAt y k B ↔ tr.time k ≤ d ∧ tr.BlockCallAt y k B := by
  simp only [BlockCallAt, Trace.upTo_callAt, exists_and_left]

theorem upTo_ownBlockAt {y : Fin P.n} {k : Nat} {B : A.Blk} :
    (tr.upTo d).OwnBlockAt y k B ↔ tr.time k ≤ d ∧ tr.OwnBlockAt y k B := by
  simp only [OwnBlockAt, upTo_blockCallAt, and_assoc]
  rfl

theorem upTo_signAt {y : Fin P.n} {k : Nat} {a : FG.Att P.n} :
    (tr.upTo d).SignAt y k a ↔ tr.time k ≤ d ∧ tr.SignAt y k a := by
  simp only [SignAt, Trace.upTo_callAt, exists_and_left]

theorem upTo_attCallAt {y : Fin P.n} {k : Nat} {a : FG.Att P.n} :
    (tr.upTo d).AttCallAt y k a ↔ tr.time k ≤ d ∧ tr.AttCallAt y k a := by
  simp only [AttCallAt, Trace.upTo_callAt]

theorem upTo_acceptAt {y : Fin P.n} {k : Nat} {B : A.Blk} :
    (tr.upTo d).AcceptAt y k B ↔ tr.time k ≤ d ∧ tr.AcceptAt y k B := by
  simp only [AcceptAt, Trace.upTo_callAt]

theorem upTo_emitAt {y : Fin P.n} {k : Nat} {m : A.Msg} :
    (tr.upTo d).EmitAt y k m ↔ tr.time k ≤ d ∧ tr.EmitAt y k m := by
  simp only [EmitAt, Trace.upTo_callAt]
  exact ⟨fun ⟨ℓ, ⟨h, hc⟩, he⟩ => ⟨h, ℓ, hc, he⟩, fun ⟨h, ℓ, hc, he⟩ => ⟨ℓ, ⟨h, hc⟩, he⟩⟩

theorem upTo_msgCallAt {y : Fin P.n} {k : Nat} {m : A.Msg} :
    (tr.upTo d).MsgCallAt y k m ↔ tr.time k ≤ d ∧ tr.MsgCallAt y k m := by
  simp only [MsgCallAt, Trace.upTo_callAt]
  exact ⟨fun ⟨ℓ, ⟨h, hc⟩, he⟩ => ⟨h, ℓ, hc, he⟩, fun ⟨h, ℓ, hc, he⟩ => ⟨ℓ, ⟨h, hc⟩, he⟩⟩

theorem upTo_processMsgAt {y : Fin P.n} {k : Nat} {m : A.Msg} :
    (tr.upTo d).ProcessMsgAt y k m ↔ tr.time k ≤ d ∧ tr.ProcessMsgAt y k m := by
  simp only [ProcessMsgAt, upTo_msgCallAt, upTo_emitAt, ← and_or_left]

theorem upTo_processAttAt {y : Fin P.n} {k : Nat} {a : FG.Att P.n} :
    (tr.upTo d).ProcessAttAt y k a ↔ tr.time k ≤ d ∧ tr.ProcessAttAt y k a := by
  simp only [ProcessAttAt, upTo_attCallAt, upTo_acceptAt]
  constructor
  · rintro (⟨h, hc⟩ | ⟨B, ⟨h, hc⟩, ha⟩)
    exacts [⟨h, Or.inl hc⟩, ⟨h, Or.inr ⟨B, hc, ha⟩⟩]
  · rintro ⟨h, hc | ⟨B, hc, ha⟩⟩
    exacts [Or.inl ⟨h, hc⟩, Or.inr ⟨B, ⟨h, hc⟩, ha⟩]

variable {tr}

/-- In a run whose cuts are in time order, the state before a cut at a time `≤ d` is the run's. -/
theorem upTo_state_of_le (hmono : Monotone tr.time) {y : Fin P.n} {i : Nat}
    (hi : tr.time i ≤ d) : (tr.upTo d).state y i = tr.state y i :=
  Trace.upTo_state tr y fun _ hk => (hmono hk.le).trans hi

theorem upTo_sendOrAdmitAt (hmono : Monotone tr.time) {x : Fin P.n} {i : Nat} {m : A.Msg} :
    (tr.upTo d).SendOrAdmitAt x i m ↔ tr.time i ≤ d ∧ tr.SendOrAdmitAt x i m := by
  simp only [SendOrAdmitAt, Trace.upTo_callAt]
  constructor
  · rintro ⟨ℓ, ⟨h, hc⟩, hm⟩
    rw [upTo_state_of_le hmono h] at hm
    exact ⟨h, ℓ, hc, hm⟩
  · rintro ⟨h, ℓ, hc, hm⟩
    rw [← upTo_state_of_le hmono h] at hm
    exact ⟨ℓ, ⟨h, hc⟩, hm⟩

theorem upTo_sendOrAdmitAttAt (hmono : Monotone tr.time) {x : Fin P.n} {i : Nat}
    {a : FG.Att P.n} :
    (tr.upTo d).SendOrAdmitAttAt x i a ↔ tr.time i ≤ d ∧ tr.SendOrAdmitAttAt x i a := by
  simp only [SendOrAdmitAttAt, upTo_signAt, Trace.upTo_callAt]
  constructor
  · rintro (⟨h, hs⟩ | ⟨ℓ, ⟨h, hc⟩, hn⟩)
    · exact ⟨h, Or.inl hs⟩
    · rw [upTo_state_of_le hmono h] at hn
      exact ⟨h, Or.inr ⟨ℓ, hc, hn⟩⟩
  · rintro ⟨h, hs | ⟨ℓ, hc, hn⟩⟩
    · exact Or.inl ⟨h, hs⟩
    · rw [← upTo_state_of_le hmono h] at hn
      exact Or.inr ⟨ℓ, ⟨h, hc⟩, hn⟩

/-- The latest wake before a cut at a time `≤ d` is the run's. -/
theorem upTo_lastWake (hmono : Monotone tr.time) (y : Fin P.n) :
    ∀ {k : Nat}, tr.time k ≤ d → (tr.upTo d).lastWake y k = tr.lastWake y k
  | 0, h => by
    unfold lastWake
    by_cases hr : tr.RestartAt y 0
    · have hr' : (tr.upTo d).RestartAt y 0 := (upTo_restartAt tr).mpr ⟨h, hr⟩
      simp only [hr, hr', ite_true]
      rfl
    · have hr' : ¬ (tr.upTo d).RestartAt y 0 := fun h' => hr ((upTo_restartAt tr).mp h').2
      simp only [hr, hr', ite_false]
  | k + 1, h => by
    have ih := upTo_lastWake hmono y (k := k) ((hmono (Nat.le_succ k)).trans h)
    unfold lastWake
    by_cases hr : tr.RestartAt y (k + 1)
    · have hr' : (tr.upTo d).RestartAt y (k + 1) := (upTo_restartAt tr).mpr ⟨h, hr⟩
      simp only [hr, hr', ite_true]
      rfl
    · have hr' : ¬ (tr.upTo d).RestartAt y (k + 1) := fun h' => hr ((upTo_restartAt tr).mp h').2
      simp only [hr, hr', ite_false]
      exact ih

theorem upTo_deadline (hmono : Monotone tr.time) {y : Fin P.n} {k : Nat} (h : tr.time k ≤ d)
    (τ Δ' : Time) : (tr.upTo d).deadline y k τ Δ' = tr.deadline y k τ Δ' := by
  simp only [deadline, upTo_lastWake hmono y h]

/-- Restriction retains the original event supplier, including its auxiliary state. -/
theorem upTo_groupAtWith {labels : EventLabels A} {y : Fin P.n} {j : Nat} {t : Time}
    {e : Node.Event A} :
    (tr.upTo d).GroupAtWith labels y j t e ↔ t ≤ d ∧ tr.GroupAtWith labels y j t e := by
  constructor
  · rintro ⟨hne, hcuts, hev⟩
    have h0 := hcuts 0 (List.length_pos_of_ne_nil hne)
    have ht : tr.time j = t := h0.2.1
    have hl := (Trace.upTo_label_eq_some tr).mp h0.2.2.2.2
    refine ⟨ht ▸ hl.1, hne, fun k hk => ?_, hev⟩
    obtain ⟨hn, ht, he, hp, hc⟩ := hcuts k hk
    exact ⟨hn, ht, he, hp, ((Trace.upTo_label_eq_some tr).mp hc).2⟩
  · rintro ⟨htd, hne, hcuts, hev⟩
    refine ⟨hne, fun k hk => ?_, hev⟩
    obtain ⟨hn, ht, he, hp, hc⟩ := hcuts k hk
    exact ⟨hn, ht, he, hp, (Trace.upTo_label_eq_some tr).mpr ⟨ht ▸ htd, hc⟩⟩

/-- A cut remains in its supplied event group before the horizon. -/
theorem upTo_inGroupWith {labels : EventLabels A} {y : Fin P.n} {j i : Nat} {t : Time}
    {e : Node.Event A} (htd : t ≤ d) (h : tr.InGroupWith labels y j i t e) :
    (tr.upTo d).InGroupWith labels y j i t e :=
  ⟨upTo_groupAtWith.mpr ⟨htd, h.1⟩, h.2⟩

/-- Restriction preserves the supplied tick calendar through its horizon. -/
theorem upTo_tickAtWith {labels : EventLabels A} {y : Fin P.n} {j : Nat} {t : Time} :
    (tr.upTo d).TickAtWith labels y j t ↔ t ≤ d ∧ tr.TickAtWith labels y j t := by
  simp only [TickAtWith, upTo_groupAtWith, exists_and_left]

/-- Signing ticks retain the supplied engine-event calendar under restriction. -/
theorem upTo_signTickAtWith {labels : EventLabels A} {y : Fin P.n} {j : Nat} {t : Time} :
    (tr.upTo d).SignTickAtWith labels y j t ↔ t ≤ d ∧ tr.SignTickAtWith labels y j t := by
  simp only [SignTickAtWith, upTo_groupAtWith, exists_and_left]

/-- A prefix keeps the same due flag on each retained engine-event tick group. -/
theorem upTo_signCalendarAtWith {labels : EventLabels A}
    {H : Time → Set (Fin P.n)} {sign : Fin P.n → Time → Bool}
    (h : tr.SignCalendarAtWith labels H sign) :
    (tr.upTo d).SignCalendarAtWith labels H sign := by
  intro y j t x due hy hg
  exact h y j t x due hy (upTo_groupAtWith.mp hg).2

/-- An own publication before the horizon keeps the original event supplier. -/
theorem upTo_ownPublicationAtWith (hmono : Monotone tr.time) {labels : EventLabels A}
    {y : Fin P.n} {j : Nat} {t : Time} (htd : t ≤ d)
    (h : tr.OwnPublicationAtWith labels y j t) :
    (tr.upTo d).OwnPublicationAtWith labels y j t := by
  obtain ⟨a, hg, hav, hn, j₀, x, f, hg₀, hle, hk⟩ := h
  have hj : tr.time j = t := (hg.2.1 0 (List.length_pos_of_ne_nil hg.1)).2.1
  rw [← upTo_state_of_le (y := y) hmono (d := d) (hj ▸ htd)] at hn
  refine ⟨a, upTo_groupAtWith.mpr ⟨htd, hg⟩, hav, hn, j₀, x, f,
    upTo_groupAtWith.mpr ⟨htd, hg₀⟩, hle, fun k hk₁ hk₂ => ?_⟩
  obtain ⟨hnk, b, hb, hl⟩ := hk k hk₁ hk₂
  exact ⟨hnk, b, hb, (Trace.upTo_label_eq_some _).mpr
    ⟨(hmono hk₂.le).trans (hj ▸ htd), hl⟩⟩

/-- A group of the prefix is a group of the run at a time `≤ d`, and conversely. -/
theorem upTo_groupAt (hmono : Monotone tr.time) {proposer : Nat → Fin P.n}
    {dg : Digest (List (FG.Att P.n)) A.Payload} {y : Fin P.n} {j : Nat} {t : Time}
    {e : Node.Event A} :
    (tr.upTo d).GroupAt proposer dg y j t e ↔ t ≤ d ∧ tr.GroupAt proposer dg y j t e := by
  constructor
  · rintro ⟨hne, hcuts, hev⟩
    have h0 := hcuts 0 (List.length_pos_of_ne_nil hne)
    have ht : tr.time j = t := h0.2.1
    have hl : (tr.upTo d).label j ≠ none := by
      change (tr.upTo d).label (j + 0) ≠ none
      rw [h0.2.2.2.2]
      exact Option.some_ne_none _
    have hjd : tr.time j ≤ d := by
      by_contra hc
      exact hl (by simp [RunTrace.upTo, Trace.upTo_label, hc])
    have hs := upTo_state_of_le (y := y) hmono hjd
    rw [hs] at hne hcuts hev
    refine ⟨ht ▸ hjd, hne, fun k hk => ?_, hev⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := hcuts k hk
    have hkd : tr.time (j + k) ≤ d := by
      rw [show tr.time (j + k) = t from h2, ← ht]
      exact hjd
    exact ⟨h1, h2, h3, h4, by simpa [RunTrace.upTo, Trace.upTo_label, hkd] using h5⟩
  · rintro ⟨htd, hne, hcuts, hev⟩
    have h0 := hcuts 0 (List.length_pos_of_ne_nil hne)
    have ht : tr.time j = t := h0.2.1
    have hs := upTo_state_of_le (y := y) hmono (d := d) (ht ▸ htd)
    refine ⟨?_, fun k hk => ?_, ?_⟩
    · rw [hs]; exact hne
    · rw [hs] at hk
      obtain ⟨h1, h2, h3, h4, h5⟩ := hcuts k hk
      have hkd : tr.time (j + k) ≤ d := by
        rw [show tr.time (j + k) = t from h2]
        exact htd
      refine ⟨h1, h2, h3, h4, ?_⟩
      simp only [RunTrace.upTo, Trace.upTo_label, hkd, ite_true]
      rw [h5]
      simp [hs]
    · rw [hs]; exact hev

theorem upTo_inGroup (hmono : Monotone tr.time) {proposer : Nat → Fin P.n}
    {dg : Digest (List (FG.Att P.n)) A.Payload} {y : Fin P.n} {j i : Nat} {t : Time}
    {e : Node.Event A} (htd : t ≤ d) (h : tr.InGroup proposer dg y j i t e) :
    (tr.upTo d).InGroup proposer dg y j i t e := by
  obtain ⟨hg, hji, hlt⟩ := h
  have hne := hg.1
  have ht : tr.time j = t := (hg.2.1 0 (List.length_pos_of_ne_nil hne)).2.1
  refine ⟨(upTo_groupAt hmono).mpr ⟨htd, hg⟩, hji, ?_⟩
  rwa [upTo_state_of_le hmono (ht ▸ htd)]

theorem upTo_tickAt (hmono : Monotone tr.time) {proposer : Nat → Fin P.n}
    {dg : Digest (List (FG.Att P.n)) A.Payload} {y : Fin P.n} {j : Nat} {t : Time} :
    (tr.upTo d).TickAt proposer dg y j t ↔ t ≤ d ∧ tr.TickAt proposer dg y j t := by
  simp only [TickAt, upTo_groupAt hmono, exists_and_left]

/-- An own publication of the run at a time `≤ d` is one of the prefix. -/
theorem upTo_ownPublicationAt (hmono : Monotone tr.time) {proposer : Nat → Fin P.n}
    {dg : Digest (List (FG.Att P.n)) A.Payload} {y : Fin P.n} {j : Nat} {t : Time}
    (htd : t ≤ d) (h : tr.OwnPublicationAt proposer dg y j t) :
    (tr.upTo d).OwnPublicationAt proposer dg y j t := by
  obtain ⟨a, hg, hav, hn, j₀, x, f, hg₀, hle, hk⟩ := h
  have hj : tr.time j = t := (hg.2.1 0 (List.length_pos_of_ne_nil hg.1)).2.1
  have hj₀ : tr.time j₀ = t := (hg₀.2.1 0 (List.length_pos_of_ne_nil hg₀.1)).2.1
  have hs := upTo_state_of_le (y := y) hmono (d := d) (hj ▸ htd)
  have hs₀ := upTo_state_of_le (y := y) hmono (d := d) (hj₀ ▸ htd)
  refine ⟨a, (upTo_groupAt hmono).mpr ⟨htd, hg⟩, hav, hs ▸ hn, j₀, x, f,
    (upTo_groupAt hmono).mpr ⟨htd, hg₀⟩, hs₀ ▸ hle, fun k hk₁ hk₂ => ?_⟩
  obtain ⟨hnk, b, hb, hl⟩ := hk k (hs₀ ▸ hk₁) hk₂
  exact ⟨hnk, b, hb, (Trace.upTo_label_eq_some _).mpr
    ⟨(hmono hk₂.le).trans (hj ▸ htd), hl⟩⟩

theorem upTo_inHorizon {t : Time} (htd : t ≤ d) (h : tr.InHorizon t) :
    (tr.upTo d).InHorizon t := by
  obtain ⟨i, _, hi⟩ := h
  exact ⟨i, Or.inr ⟨d, rfl, htd⟩, hi⟩

/-- The AC projection of the prefix is the prefix of the AC projection. -/
theorem upTo_projAC : (tr.upTo d).projAC = tr.projAC.upTo d := by
  simp only [projAC, RunTrace.upTo, Trace.upTo]
  congr 1
  funext i
  by_cases h : tr.time i ≤ d <;> simp [h]

/-- The FG projection of the prefix is the prefix of the FG projection. -/
theorem upTo_projFG : (tr.upTo d).projFG = tr.projFG.upTo d := by
  simp only [projFG, RunTrace.upTo, Trace.upTo]
  congr 1
  funext i
  by_cases h : tr.time i ≤ d <;> simp [h]

theorem upTo_occurs {B : A.Blk} (h : (tr.upTo d).Occurs B) : tr.Occurs B := by
  obtain ⟨y, k, hk⟩ := h
  exact ⟨y, k, ((upTo_blockCallAt tr).mp hk).2⟩

/-- The blocks that the prefix's nodes honest at `d` hold are held while honest in the run. -/
theorem honestBlocks_upTo_subset (hmono : Monotone tr.time) {H : Time → Set (Fin P.n)}
    (hd : 0 ≤ d) : (tr.upTo d).HonestBlocks (H d) ⊆ tr.HonestBlocksAt H := by
  rintro B ⟨y, hy, i, hB⟩
  obtain ⟨i₀, -, hb, hs⟩ := Trace.upTo_state_exists tr hmono y i
  exact ⟨y, i₀, d, hd, hb, hy, hs ▸ hB⟩

/-- **Retention of `Sync`.** On the prefix through `d ≥ 0`, `SyncOnAt` gives `SyncOn` for the
validators honest at `d`. -/
theorem SyncOnAt.upTo (hmono : Monotone tr.time) {H : Time → Set (Fin P.n)} (hanti : Antitone H)
    {ΔF : Time} {W Wr : Time → Prop} {eff : Time → Time} (h : tr.SyncOnAt H ΔF W Wr eff)
    (hd0 : 0 ≤ d) : (tr.upTo d).SyncOn (H d) ΔF W Wr eff := by
  have anti : ∀ {t}, t ≤ d → H d ⊆ H t := fun ht => hanti ht
  refine ⟨h.deltaF, h.delta_le, fun x hx i m hs hw y hy j hc hd => ?_,
    fun x hx i B hs hw y hy j hc hd => ?_, fun x hx i B hs hw y hy j hc hd hanc => ?_,
    fun x hx i a hs hw y hy j hc hd => ?_⟩
  · obtain ⟨hid, hs⟩ := (upTo_sendOrAdmitAt hmono).mp hs
    obtain ⟨hjd, hc⟩ := (upTo_isCall _).mp hc
    rw [upTo_deadline hmono hjd] at hd
    obtain ⟨k, hkj, hk0, hk, hkd⟩ := h.message x i m (anti hid hx) hs hw y j (anti hjd hy) hc hd
    have hkd' : tr.time k ≤ d := (hmono hkj).trans hjd
    exact ⟨k, hkj, hk0, (upTo_processMsgAt _).mpr ⟨hkd', hk⟩, by rwa [upTo_deadline hmono hkd']⟩
  · have hid : tr.time i ≤ d := by
      rcases hs with hs | hs
      exacts [((upTo_acceptAt _).mp hs).1, ((upTo_ownBlockAt _).mp hs).1]
    have hs' : tr.AcceptAt x i B ∨ tr.OwnBlockAt x i B := by
      rcases hs with hs | hs
      exacts [Or.inl ((upTo_acceptAt _).mp hs).2, Or.inr ((upTo_ownBlockAt _).mp hs).2]
    obtain ⟨hjd, hc⟩ := (upTo_isCall _).mp hc
    rw [upTo_deadline hmono hjd] at hd
    obtain ⟨k, hkj, hk0, hk, hkd⟩ := h.block x i B (anti hid hx) hs' hw y j (anti hjd hy) hc hd
    have hkd' : tr.time k ≤ d := (hmono hkj).trans hjd
    exact ⟨k, hkj, hk0, (upTo_blockCallAt _).mpr ⟨hkd', hk⟩, by rwa [upTo_deadline hmono hkd']⟩
  · obtain ⟨hid, hs⟩ := (upTo_acceptAt _).mp hs
    obtain ⟨hjd, hc⟩ := (upTo_isCall _).mp hc
    rw [upTo_deadline hmono hjd] at hd
    rw [upTo_state_of_le hmono hjd] at hanc
    obtain ⟨k, hkj, hk, hkd⟩ := h.relay x i B (anti hid hx) hs hw y j (anti hjd hy) hc hd
      (Anc.mono (honestBlocks_upTo_subset hmono hd0) hanc)
    have hkd' : tr.time k ≤ d := (hmono hkj).trans hjd
    exact ⟨k, hkj, (upTo_acceptAt _).mpr ⟨hkd', hk⟩, by rwa [upTo_deadline hmono hkd']⟩
  · obtain ⟨hid, hs⟩ := (upTo_sendOrAdmitAttAt hmono).mp hs
    obtain ⟨hjd, hc⟩ := (upTo_isCall _).mp hc
    rw [upTo_deadline hmono hjd] at hd
    obtain ⟨k, hkj, hk, hkd⟩ := h.attestation x i a (anti hid hx) hs hw
      (fun _ _ _ _ h0 => (h0 rfl).elim) y j (anti hjd hy) hc hd
    have hkd' : tr.time k ≤ d := (hmono hkj).trans hjd
    exact ⟨k, hkj, (upTo_processAttAt _).mpr ⟨hkd', hk⟩, by rwa [upTo_deadline hmono hkd']⟩

end RunTrace

/-- **Retention of `NoColl`.** The blocks occurring in the prefix occur in the run. -/
theorem Compose.NoCollRun.upTo {A : NodeAC P} {dg : Digest (List (FG.Att P.n)) A.Payload}
    {tr : RunTrace A} (h : Compose.NoCollRun dg tr) (d : Time) :
    Compose.NoCollRun dg (tr.upTo d) :=
  Compose.NoCollOn.mono h (Set.insert_subset_insert fun _ hB => RunTrace.upTo_occurs hB)

end Consensus.Goldilocks

end
