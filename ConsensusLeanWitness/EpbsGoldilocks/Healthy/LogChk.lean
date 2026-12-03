module
public import ConsensusLeanWitness.EpbsGoldilocks.Healthy.LogEv
public import ConsensusLeanWitness.EpbsGoldilocks.Healthy.Segs
public import ConsensusLeanWitness.EpbsGoldilocks.Healthy.Drain

@[expose] public section

/-! # Healthy kit: deciding the drain's log facts

In the kit's runs every object released at a time is delivered at that time, so the log facts of
`Drain.lean` hold within one time unit: whatever a node sends or newly holds, accepts, proposes or
signs at time `t`, every node calls, holds, accepts or processes by the end of `t`. `BlkOk w t`
decides this for the events of time `t` from the world `w`, with the projected logs of
`LogEv.lean`; `LogChk` collects it over a list of times, segment by segment. It also checks the
FG signatures of the reset: none at height `h` before time `a`, one at `a`. -/

namespace Consensus.EpbsGoldilocks.Healthy

open Goldilocks Model

/-- The node an event belongs to. -/
def actor : Ev → VH
  | .tick v _ => v
  | .deliver v _ _ => v
  | .restart v _ => v

/-- The projected logs of a list of events, each with its node. -/
noncomputable def evLogs : Wd → List Ev → List (VH × List PE)
  | _, [] => []
  | w, e :: es => (actor e, evNL w e (actor e)) :: evLogs (stepE w e).1 es

/-- Whether an AC message is networked. -/
def isNet : Message N → Bool
  | .observation _ => false
  | _ => true

/-- The networked messages an entry emits or newly holds. -/
def sendMsgs (pe : PE) : List (Message N) := match pe.cut with
  | .ac c es => (es ++ match c with
    | .restart => []
    | _ => pe.newHeld).filter isNet
  | .fg _ => []

/-- The messages an entry calls or emits. -/
def callMsgs (pe : PE) : List (Message N) := match pe.cut with
  | .ac (.message m) es => m :: es
  | .ac _ es => es
  | .fg _ => []

/-- The blocks an entry accepts, or proposes as a direct admission. -/
def blkOf (pe : PE) : List Blk := match pe.cut with
  | .fg (.block B acc) => if acc || pe.own then [B] else []
  | _ => []

/-- The blocks an entry accepts. -/
def accOf (pe : PE) : List Blk := match pe.cut with
  | .fg (.block B true) => [B]
  | _ => []

/-- The attestations an entry processes. -/
def procOf (pe : PE) : List (FG.Att N) := match pe.cut with
  | .fg (.attestation a) => [a]
  | .fg (.block B true) => B.fgPayload
  | _ => []

/-- The attestations an entry signs. -/
def signOf (pe : PE) : List (FG.Att N) := match pe.cut with
  | .fg (.attest _ (some a)) => [a]
  | _ => []

/-- Whether an entry is a restart. -/
def isRst (pe : PE) : Bool := match pe.cut with
  | .ac .restart _ => true
  | _ => false

/-- `holdsC`, by membership. -/
def holdsB (A : State N) : Message N → Bool
  | .head v => v ∈ A.heads.map Prod.fst
  | .ptc v => v ∈ A.ptc.map Prod.fst
  | .envelope p => p ∈ A.envelopes.map Prod.fst
  | .observation p => p ∈ A.observations.map Prod.fst
  | .bid b => b ∈ A.offers

/-- The entries of node `y` in a list of logs. -/
def entriesOf (L : List (VH × List PE)) (y : VH) : List PE :=
  (L.filter fun p => p.1 == y).flatMap (·.2)

/-- A test at both nodes. -/
def bothB (f : VH → Bool) : Bool := f 0 && f 1

theorem bothB_iff {f : VH → Bool} : bothB f = true ↔ ∀ y, f y = true := by
  unfold bothB
  rw [Bool.and_eq_true]
  constructor
  · rintro ⟨h0, h1⟩ y
    rcases vh_cases y with rfl | rfl
    · exact h0
    · exact h1
  · intro h; exact ⟨h 0, h 1⟩

/-- What the kit decides about the events of time `t` from the world `w`: the log facts, and the
FG signatures at height `h` relative to the time `a`. -/
noncomputable def BlkB (h : Nat) (a : Time) (c H : Nat) (w : Wd) (t : Time) : Bool :=
  let E := (genT w t).2
  let L := evLogs w E
  let Wl := simW w E.dropLast
  (L.all fun p => p.2.all fun pe => !isRst pe &&
    (sendMsgs pe).all (fun m => bothB fun y =>
      decide (m ∈ (entriesOf L y).flatMap callMsgs) || holdsB (Wl y).S.ac m) &&
    (blkOf pe).all (fun B => bothB fun y => decide (B ∈ (entriesOf L y).flatMap accOf)) &&
    (signOf pe).all (fun x => bothB fun y => decide (x ∈ (entriesOf L y).flatMap procOf)) &&
    (!decide (t < a) || (signOf pe).all fun x => decide (x.h ≠ h))) &&
  (!decide (t = a) || L.any fun p => p.2.any fun pe => (signOf pe).any fun x => decide (x.h = h)) &&
  (!decide (t = (c : Time)) || bothB fun y => decide (((genT w t).1 y).S.fg.hmax = H))

/-- `BlkB` holds. -/
def BlkOk (h : Nat) (a : Time) (c H : Nat) (w : Wd) (t : Time) : Prop := BlkB h a c H w t = true

noncomputable instance (h : Nat) (a : Time) (c H : Nat) (w : Wd) (t : Time) :
    Decidable (BlkOk h a c H w t) := by
  unfold BlkOk; infer_instance

theorem BlkOk.spec {h : Nat} {a : Time} {c H : Nat} {w : Wd} {t : Time}
    (hb : BlkOk h a c H w t) :
    let E := (genT w t).2
    let L := evLogs w E
    let Wl := simW w E.dropLast
    (∀ p ∈ L, ∀ pe ∈ p.2, isRst pe = false ∧
      (∀ m ∈ sendMsgs pe, ∀ y : VH,
        m ∈ (entriesOf L y).flatMap callMsgs ∨ holdsB (Wl y).S.ac m = true) ∧
      (∀ B ∈ blkOf pe, ∀ y : VH, B ∈ (entriesOf L y).flatMap accOf) ∧
      (∀ x ∈ signOf pe, ∀ y : VH, x ∈ (entriesOf L y).flatMap procOf) ∧
      (t < a → ∀ x ∈ signOf pe, x.h ≠ h)) ∧
    (t = a → ∃ p ∈ L, ∃ pe ∈ p.2, ∃ x ∈ signOf pe, x.h = h) ∧
    (t = (c : Time) → ∀ y : VH, ((genT w t).1 y).S.fg.hmax = H) := by
  unfold BlkOk BlkB at hb
  dsimp only at hb ⊢
  rw [Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true] at hb
  refine ⟨fun p hp pe hpe => ?_, fun hta => ?_, fun htc y => ?_⟩
  · have h1 := List.all_eq_true.1 (hb.1.1 p hp) pe hpe
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, Bool.or_eq_true,
      decide_eq_true_eq, bothB_iff] at h1
    obtain ⟨⟨⟨⟨hr, hm⟩, hB⟩, hx⟩, ht⟩ := h1
    refine ⟨hr, hm, hB, hx, fun hlt => ?_⟩
    rcases ht with ht | ht
    · simp only [decide_eq_false_iff_not] at ht; exact absurd hlt ht
    · exact ht
  · have h2 := hb.1.2
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.any_eq_true,
      decide_eq_true_eq] at h2
    rcases h2 with h2 | h2
    · exact absurd hta h2
    · obtain ⟨p, hp, pe, hpe, x, hx, hxh⟩ := h2
      exact ⟨p, hp, pe, hpe, x, hx, hxh⟩
  · have h3 := hb.2
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, bothB_iff,
      decide_eq_true_eq] at h3
    rcases h3 with h3 | h3
    · exact absurd htc h3
    · exact h3 y

/-- `BlkOk` at every time of a list, from the world `w`. -/
def LogChk (h : Nat) (a : Time) (c H : Nat) : Wd → List Time → Prop
  | _, [] => True
  | w, t :: ts => BlkOk h a c H w t ∧ LogChk h a c H (genT w t).1 ts

noncomputable instance decLogChk (h : Nat) (a : Time) (c H : Nat) : ∀ (w : Wd) (ts : List Time),
    Decidable (LogChk h a c H w ts)
  | _, [] => isTrue trivial
  | w, t :: ts => by
    unfold LogChk
    haveI := decLogChk h a c H (genT w t).1 ts
    infer_instance

theorem logChk_append (h : Nat) (a : Time) (c H : Nat) : ∀ (w : Wd) (l₁ l₂ : List Time),
    LogChk h a c H w (l₁ ++ l₂) ↔ LogChk h a c H w l₁ ∧ LogChk h a c H (gen w l₁).1 l₂
  | w, [], l₂ => by simp [LogChk, gen]
  | w, t :: l₁, l₂ => by
    simp only [List.cons_append, LogChk, logChk_append h a c H _ l₁ l₂, gen, and_assoc]

/-- `LogChk` from a prefix check and a segment check. -/
theorem LogChk.seg {h : Nat} {a : Time} {c H x y : Nat} (h₁ : LogChk h a c H w0 (timesTo x))
    (h₂ : LogChk h a c H (worldH x) (timesFT x y)) (hxy : x ≤ y) :
    LogChk h a c H w0 (timesTo y) := by
  rw [timesTo_split hxy, logChk_append]
  exact ⟨h₁, h₂⟩

/-! ## Blocks of the generated run -/

theorem bfs_time (t : Time) : ∀ (n : Nat) (w : Wd) (q : List (VH × PH.Object)),
    ∀ e ∈ (bfs t n w q).2, e.time = t
  | 0, _, _, _, he => absurd he List.not_mem_nil
  | _ + 1, _, [], _, he => absurd he List.not_mem_nil
  | n + 1, w, (v, o) :: q, e, he => by
    simp only [bfs, List.mem_cons] at he
    rcases he with rfl | he
    · rfl
    · exact bfs_time t n _ _ e he

theorem genT_time (w : Wd) (t : Time) : ∀ e ∈ (genT w t).2, e.time = t := by
  intro e he
  simp only [genT, List.mem_cons] at he
  rcases he with rfl | rfl | he
  · rfl
  · rfl
  · exact bfs_time t _ _ _ e he

theorem genT_ne (w : Wd) (t : Time) : 0 < (genT w t).2.length := by
  rw [genT_events]; simp

theorem gen_take_succ (w : Wd) (ts : List Time) (j : Nat) (hj : j < ts.length) :
    gen w (ts.take (j + 1)) = ((genT (gen w (ts.take j)).1 ts[j]).1,
      (gen w (ts.take j)).2 ++ (genT (gen w (ts.take j)).1 ts[j]).2) := by
  rw [List.take_succ_eq_append_getElem hj, gen_append]
  simp only [gen, List.append_nil]

theorem gen_locate : ∀ (ts : List Time) (w : Wd) (i : Nat), i < (gen w ts).2.length →
    ∃ j, ∃ hj : j < ts.length, ∃ k, k < (genT (gen w (ts.take j)).1 ts[j]).2.length ∧
      i = (gen w (ts.take j)).2.length + k
  | [], w, i, hi => absurd hi (by simp [gen])
  | t :: ts, w, i, hi => by
    by_cases h0 : i < (genT w t).2.length
    · refine ⟨0, by simp, i, ?_, ?_⟩
      · simp only [List.take_zero, gen, List.getElem_cons_zero]; exact h0
      · simp [gen]
    · have hi' : i - (genT w t).2.length < (gen (genT w t).1 ts).2.length := by
        simp only [gen, List.length_append] at hi; omega
      obtain ⟨j, hj, k, hk, he⟩ := gen_locate ts _ _ hi'
      refine ⟨j + 1, by simp; omega, k, ?_, ?_⟩
      · simp only [List.take_succ_cons, gen, List.getElem_cons_succ]; exact hk
      · simp only [List.take_succ_cons, gen, List.length_append]; omega

theorem gen_split (w : Wd) (ts : List Time) (j : Nat) (hj : j < ts.length) :
    ∃ rest, (gen w ts).2 =
      (gen w (ts.take j)).2 ++ ((genT (gen w (ts.take j)).1 ts[j]).2 ++ rest) := by
  refine ⟨(gen (gen w (ts.take (j + 1))).1 (ts.drop (j + 1))).2, ?_⟩
  conv_lhs => rw [← List.take_append_drop (j + 1) ts]
  rw [gen_append, gen_take_succ w ts j hj, List.append_assoc]

theorem LogChk.blk {hh : Nat} {a : Time} {c H : Nat} : ∀ (ts : List Time) (w : Wd),
    LogChk hh a c H w ts → ∀ j (hj : j < ts.length), BlkOk hh a c H (gen w (ts.take j)).1 ts[j]
  | [], _, _, _, hj => absurd hj (by simp)
  | t :: ts, w, h, 0, _ => by
    simp only [List.take_zero, gen, List.getElem_cons_zero]; exact h.1
  | t :: ts, w, h, j + 1, hj => by
    have := LogChk.blk ts _ h.2 j (by simp at hj; omega)
    simp only [List.take_succ_cons, gen, List.getElem_cons_succ]; exact this

/-! ## Logs of a block -/

theorem evLogs_length : ∀ (w : Wd) (E : List Ev), (evLogs w E).length = E.length
  | _, [] => rfl
  | w, e :: E => by simp only [evLogs, List.length_cons, evLogs_length _ E]

theorem evLogs_get : ∀ (E : List Ev) (w : Wd) (k : Nat) (hk : k < E.length),
    (evLogs w E)[k]? = some (actor E[k], evNL (simW w (E.take k)) E[k] (actor E[k]))
  | [], _, _, hk => absurd hk (by simp)
  | e :: E, w, 0, _ => rfl
  | e :: E, w, k + 1, hk => by
    simp only [evLogs, List.getElem?_cons_succ, List.getElem_cons_succ, List.take_succ_cons,
      simW_cons]
    exact evLogs_get E _ k (by simp at hk; omega)

theorem mem_evLogs {w : Wd} {E : List Ev} {p : VH × List PE} (hp : p ∈ evLogs w E) :
    ∃ k, ∃ hk : k < E.length,
      p = (actor E[k], evNL (simW w (E.take k)) E[k] (actor E[k])) := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
  rw [evLogs_length] at hk
  refine ⟨k, hk, ?_⟩
  have := evLogs_get E w k hk
  rw [List.getElem?_eq_getElem (by rw [evLogs_length]; exact hk)] at this
  exact Option.some.inj this

theorem evNL_actor {w : Wd} {e : Ev} {y : VH} {pe : PE} (h : pe ∈ evNL w e y) : y = actor e := by
  cases e with
  | tick v t =>
    dsimp only [evNL] at h
    by_cases hy : y = v
    · exact hy
    · rw [ite_eq_right hy] at h; exact absurd h List.not_mem_nil
  | deliver v o t =>
    dsimp only [evNL] at h
    by_cases hy : y = v
    · exact hy
    · rw [ite_eq_right hy] at h; exact absurd h List.not_mem_nil
  | restart v t => exact absurd h List.not_mem_nil

theorem mem_entriesOf {L : List (VH × List PE)} {y : VH} {pe : PE} :
    pe ∈ entriesOf L y ↔ ∃ p ∈ L, p.1 = y ∧ pe ∈ p.2 := by
  unfold entriesOf
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨p, hp, hpe⟩
    rw [List.mem_filter, beq_iff_eq] at hp
    exact ⟨p, hp.1, hp.2, hpe⟩
  · rintro ⟨p, hp, hpy, hpe⟩
    exact ⟨p, List.mem_filter.2 ⟨hp, beq_iff_eq.2 hpy⟩, hpe⟩

/-! ## Blocks of the run to `hz` -/

variable {hz : Nat}

/-- The world at the start of the `j`-th time of the run to `hz`. -/
noncomputable def bW (hz j : Nat) : Wd := (gen w0 ((timesTo hz).take j)).1
/-- The index of the first event of the `j`-th time. -/
noncomputable def bC (hz j : Nat) : Nat := (gen w0 ((timesTo hz).take j)).2.length
/-- The events of the `j`-th time. -/
noncomputable def bE (hz j : Nat) (hj : j < (timesTo hz).length) : List Ev :=
  (genT (bW hz j) (timesTo hz)[j]).2

theorem esOf_gen (hz : Nat) : esOf hz = (gen w0 (timesTo hz)).2 := rfl

theorem blk_idx {j : Nat} (hj : j < (timesTo hz).length) {k : Nat} (hk : k < (bE hz j hj).length) :
    (esOf hz)[bC hz j + k]? = some (bE hz j hj)[k] ∧
      simW w0 ((esOf hz).take (bC hz j + k)) = simW (bW hz j) ((bE hz j hj).take k) ∧
      evtTime (RHof hz) (bC hz j + k) = (timesTo hz)[j] ∧ bC hz j + k < (esOf hz).length := by
  obtain ⟨rest, he⟩ := gen_split w0 (timesTo hz) j hj
  rw [← esOf_gen] at he
  change esOf hz = (gen w0 ((timesTo hz).take j)).2 ++ (bE hz j hj ++ rest) at he
  have h1 : (esOf hz)[bC hz j + k]? = some (bE hz j hj)[k] := by
    rw [he, List.getElem?_append_right (by unfold bC; omega)]
    unfold bC
    rw [Nat.add_sub_cancel_left, List.getElem?_append_left hk, List.getElem?_eq_getElem hk]
  have hlt : bC hz j + k < (esOf hz).length := by
    rw [he]; unfold bC; simp only [List.length_append]; omega
  refine ⟨h1, ?_, ?_, hlt⟩
  · rw [he, List.take_append]
    unfold bC
    rw [List.take_of_length_le (by omega), Nat.add_sub_cancel_left,
      List.take_append_of_le_length hk.le, simW_append, gen_sim]
    rfl
  · obtain ⟨_, hget⟩ := List.getElem?_eq_some_iff.1 h1
    rw [evtTime_lt hlt, hget]
    exact genT_time _ _ _ (List.getElem_mem hk)

theorem blk_locate {i : Nat} (hi : i < (esOf hz).length) :
    ∃ j, ∃ hj : j < (timesTo hz).length, ∃ k, ∃ _ : k < (bE hz j hj).length, i = bC hz j + k :=
  let ⟨j, hj, k, hk, he⟩ := gen_locate (timesTo hz) w0 i hi
  ⟨j, hj, k, hk, he⟩

theorem pl_blk (h : HKOkOf hz) {j : Nat} (hj : j < (timesTo hz).length) {k : Nat}
    (hk : k < (bE hz j hj).length) (y : VH) :
    (eventLog (RHof hz) y (bC hz j + k)).map proj =
      evNL (simW (bW hz j) ((bE hz j hj).take k)) (bE hz j hj)[k] y := by
  obtain ⟨h1, h2, -, -⟩ := blk_idx hj hk
  rw [eventLog_kit h h1, h2]

/-- An entry of a node's log at an event is an entry of its block's logs. -/
theorem entries_of_pl (h : HKOkOf hz) {y : VH} {i : Nat} (hi : i < (esOf hz).length) {pe : PE}
    (hpe : pe ∈ (eventLog (RHof hz) y i).map proj) :
    ∃ j, ∃ hj : j < (timesTo hz).length, evtTime (RHof hz) i = (timesTo hz)[j] ∧
      pe ∈ entriesOf (evLogs (bW hz j) (bE hz j hj)) y := by
  obtain ⟨j, hj, k, hk, rfl⟩ := blk_locate hi
  refine ⟨j, hj, (blk_idx hj hk).2.2.1, ?_⟩
  rw [pl_blk h hj hk] at hpe
  have hy := evNL_actor hpe
  rw [mem_entriesOf]
  refine ⟨_, List.mem_of_getElem? (evLogs_get _ _ k hk), hy.symm, ?_⟩
  rw [← hy]; exact hpe

/-- An entry of a block's logs is an entry of a node's log at an event of that time. -/
theorem pl_of_entries (h : HKOkOf hz) {j : Nat} (hj : j < (timesTo hz).length) {y : VH}
    {pe : PE} (hpe : pe ∈ entriesOf (evLogs (bW hz j) (bE hz j hj)) y) :
    ∃ k < (esOf hz).length, evtTime (RHof hz) k = (timesTo hz)[j] ∧
      ∃ e ∈ eventLog (RHof hz) y k, proj e = pe := by
  obtain ⟨p, hp, hpy, hpe'⟩ := mem_entriesOf.1 hpe
  subst hpy
  obtain ⟨k, hk, hpk⟩ := mem_evLogs hp
  subst hpk
  obtain ⟨-, -, ht, hlt⟩ := blk_idx hj hk
  refine ⟨_, hlt, ht, ?_⟩
  have hpe2 : pe ∈ evNL (simW (bW hz j) ((bE hz j hj).take k)) (bE hz j hj)[k]
      (actor (bE hz j hj)[k]) := hpe'
  rw [← pl_blk h hj hk] at hpe2
  exact List.mem_map.1 hpe2

theorem holdsB_iff (A : State N) (m : Message N) : holdsB A m = true ↔ holdsC A m := by
  cases m <;> simp [holdsB, holdsC, mem_fst]

/-- What a node holds before the last event of a time, it holds at an event of that time. -/
theorem holds_last (h : HKOkOf hz) {j : Nat} (hj : j < (timesTo hz).length) {y : VH}
    {m : Message N} (hb : holdsB (simW (bW hz j) (bE hz j hj).dropLast y).S.ac m = true) :
    ∃ k < (esOf hz).length, evtTime (RHof hz) k = (timesTo hz)[j] ∧
      (epbsAC (Family.params (Reads.atCut (RHof hz) y k))).holdsMsg
        (Reads.atCut (RHof hz) y k).node.ac m := by
  have hn := genT_ne (bW hz j) (timesTo hz)[j]
  have hk : (bE hz j hj).length - 1 < (bE hz j hj).length := by unfold bE; omega
  obtain ⟨-, h2, ht, hlt⟩ := blk_idx hj hk
  refine ⟨_, hlt, ht, ?_⟩
  rw [atCut_eq h, h2, ← List.dropLast_eq_take]
  exact (holdsMsg_iff _ m).2 ((holdsB_iff _ m).1 hb)

/-! ## The log facts -/

theorem proj_cut_ac {e : LogEntry spH} {ℓ : ACLabel acH} (h : e.cut = .ac ℓ) :
    proj e = ⟨ownProp e.origin, .ac ℓ.call (ℓ.emits.map (·.msg)), newHeldC e.acPre e.acPost⟩ := by
  unfold proj; rw [h]

theorem proj_cut_fg {e : LogEntry spH} {ℓ : FGLabel spH.toParams (Header N)} (h : e.cut = .fg ℓ) :
    proj e = ⟨ownProp e.origin, .fg ℓ, []⟩ := by
  unfold proj; rw [h]

theorem cut_fg_of_proj {e : LogEntry spH} {ℓ : FGLabel spH.toParams (Header N)}
    (h : (proj e).cut = .fg ℓ) : e.cut = .fg ℓ := by
  unfold proj at h
  split at h
  · rename_i ℓ' hc; cases h; exact hc
  · cases h

theorem cut_ac_of_proj {e : LogEntry spH} {c : ACall} {es : List (Message N)}
    (h : (proj e).cut = .ac c es) :
    ∃ ℓ : ACLabel acH, e.cut = .ac ℓ ∧ ℓ.call = c ∧ ℓ.emits.map (·.msg) = es := by
  unfold proj at h
  split at h
  · cases h
  · rename_i ℓ hc; cases h; exact ⟨ℓ, hc, rfl, rfl⟩

theorem mem_accOf {pe : PE} {B : Blk} (h : B ∈ accOf pe) : pe.cut = .fg (.block B true) := by
  obtain ⟨own, cut, nh⟩ := pe
  rcases cut with ℓ | ⟨c, es⟩
  · rcases ℓ with ⟨B', acc⟩ | a | ⟨B', s⟩
    · cases acc
      · simp [accOf] at h
      · rw [List.eq_of_mem_singleton h]
    · simp [accOf] at h
    · simp [accOf] at h
  · simp [accOf] at h

theorem mem_signOf {pe : PE} {a : FG.Att N} (h : a ∈ signOf pe) :
    ∃ B, pe.cut = .fg (.attest B (some a)) := by
  obtain ⟨own, cut, nh⟩ := pe
  rcases cut with ℓ | ⟨c, es⟩
  · rcases ℓ with ⟨B', acc⟩ | a' | ⟨B', s⟩
    · simp [signOf] at h
    · simp [signOf] at h
    · rcases s with _ | a'
      · simp [signOf] at h
      · rw [List.eq_of_mem_singleton h]; exact ⟨B', rfl⟩
  · simp [signOf] at h

theorem mem_procOf {pe : PE} {a : FG.Att N} (h : a ∈ procOf pe) :
    pe.cut = .fg (.attestation a) ∨ ∃ B, pe.cut = .fg (.block B true) ∧ a ∈ B.fgPayload := by
  obtain ⟨own, cut, nh⟩ := pe
  rcases cut with ℓ | ⟨c, es⟩
  · rcases ℓ with ⟨B', acc⟩ | a' | ⟨B', s⟩
    · cases acc
      · simp [procOf] at h
      · exact Or.inr ⟨B', rfl, h⟩
    · rw [List.eq_of_mem_singleton h]; exact Or.inl rfl
    · simp [procOf] at h
  · simp [procOf] at h

theorem mem_callMsgs {pe : PE} {m : Message N} (h : m ∈ callMsgs pe) :
    ∃ c es, pe.cut = .ac c es ∧ (c = .message m ∨ m ∈ es) := by
  obtain ⟨own, cut, nh⟩ := pe
  rcases cut with ℓ | ⟨c, es⟩
  · simp [callMsgs] at h
  · refine ⟨c, es, rfl, ?_⟩
    cases c with
    | message m' =>
      rcases List.mem_cons.1 h with rfl | h
      · exact Or.inl rfl
      · exact Or.inr h
    | _ => exact Or.inr h

theorem logFacts_of (h : HKOkOf hz) {hh : Nat} {a : Time} {c H : Nat}
    (hc : LogChk hh a c H w0 (timesTo hz)) : LogFacts hz := by
  have hb := fun j hj => (LogChk.blk _ _ hc j hj).spec
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- message
    rintro x i m ⟨hnet, hi, e, he, ℓ, hℓ, hm⟩ y
    obtain ⟨j, hj, ht, hpe⟩ := entries_of_pl h hi (List.mem_map_of_mem (f := proj) he)
    obtain ⟨p, hp, rfl, hpe'⟩ := mem_entriesOf.1 hpe
    have hsend : m ∈ sendMsgs (proj e) := by
      rw [proj_cut_ac hℓ]
      unfold sendMsgs
      dsimp only
      rw [List.mem_filter]
      refine ⟨?_, by cases m <;> first | rfl | exact absurd hnet id⟩
      rcases hm with ⟨em, hem, rfl⟩ | ⟨hr, hpre, hpost⟩
      · exact List.mem_append_left _ (List.mem_map_of_mem hem)
      · refine List.mem_append_right _ ?_
        have hn : m ∈ newHeldC e.acPre e.acPost :=
          (mem_newHeldC hnet).2 ⟨fun h' => hpre ((holdsMsg_iff _ m).2 h'),
            (holdsMsg_iff _ m).1 hpost⟩
        cases hcall : ℓ.call <;> first | exact absurd hcall hr | exact hn
    rcases ((hb j hj).1 p hp (proj e) hpe').2.1 m hsend y with hcall | hhold
    · obtain ⟨pe', hpe'', hm'⟩ := List.mem_flatMap.1 hcall
      obtain ⟨k, hk, hkt, e', he', hpr⟩ := pl_of_entries h hj hpe''
      refine ⟨k, hk, by rw [hkt, ht], Or.inl ?_⟩
      obtain ⟨c, es, hcut, hm''⟩ := mem_callMsgs hm'
      rw [← hpr] at hcut
      obtain ⟨ℓ', hc', hcall', hes⟩ := cut_ac_of_proj hcut
      refine ⟨ℓ', ⟨hk, e', he', hc'⟩, ?_⟩
      rcases hm'' with rfl | hm''
      · exact Or.inl hcall'
      · rw [← hes] at hm''
        obtain ⟨em, hem, rfl⟩ := List.mem_map.1 hm''
        exact Or.inr ⟨em, hem, rfl⟩
    · obtain ⟨k, hk, hkt, hh'⟩ := holds_last h hj hhold
      exact ⟨k, hk, by rw [hkt, ht], Or.inr hh'⟩
  · -- block
    intro x i B hB y
    have hcases : ∃ e ∈ eventLog (RHof hz) x i, B ∈ blkOf (proj e) := by
      rcases hB with ⟨hi, e, he, hc⟩ | ⟨hi, e, he, o, i', s, acc, ho, -, -, hc⟩
      · refine ⟨e, he, ?_⟩
        rw [proj_cut_fg hc]; unfold blkOf; exact List.mem_singleton_self _
      · refine ⟨e, he, ?_⟩
        rw [proj_cut_fg hc, ho]; unfold blkOf; cases acc <;> exact List.mem_singleton_self _
    have hi : i < (esOf hz).length := by
      rcases hB with ⟨hi, -⟩ | ⟨hi, -⟩ <;> exact hi
    obtain ⟨e, he, hBe⟩ := hcases
    obtain ⟨j, hj, ht, hpe⟩ := entries_of_pl h hi (List.mem_map_of_mem (f := proj) he)
    obtain ⟨p, hp, rfl, hpe'⟩ := mem_entriesOf.1 hpe
    obtain ⟨pe', hpe'', hB'⟩ :=
      List.mem_flatMap.1 (((hb j hj).1 p hp (proj e) hpe').2.2.1 B hBe y)
    obtain ⟨k, hk, hkt, e', he', hpr⟩ := pl_of_entries h hj hpe''
    refine ⟨k, hk, by rw [hkt, ht], hk, e', he', ?_⟩
    have hcut := mem_accOf hB'
    rw [← hpr] at hcut
    exact cut_fg_of_proj hcut
  · -- signed
    rintro x i att ⟨B, hi, e, he, hc⟩ y
    obtain ⟨j, hj, ht, hpe⟩ := entries_of_pl h hi (List.mem_map_of_mem (f := proj) he)
    obtain ⟨p, hp, rfl, hpe'⟩ := mem_entriesOf.1 hpe
    have hs : att ∈ signOf (proj e) := by
      rw [proj_cut_fg hc]; exact List.mem_singleton_self _
    obtain ⟨pe', hpe'', ha'⟩ :=
      List.mem_flatMap.1 (((hb j hj).1 p hp (proj e) hpe').2.2.2.1 att hs y)
    obtain ⟨k, hk, hkt, e', he', hpr⟩ := pl_of_entries h hj hpe''
    refine ⟨k, hk, by rw [hkt, ht], ?_⟩
    rcases mem_procOf ha' with hcut | ⟨B', hcut, hB'⟩
    · rw [← hpr] at hcut
      exact Or.inl ⟨hk, e', he', cut_fg_of_proj hcut⟩
    · rw [← hpr] at hcut
      exact Or.inr ⟨B', ⟨hk, e', he', cut_fg_of_proj hcut⟩, hB'⟩
  · -- no restart
    rintro y k ⟨ℓ, ⟨hk, e, he, hc⟩, hr⟩
    obtain ⟨j, hj, -, hpe⟩ := entries_of_pl h hk (List.mem_map_of_mem (f := proj) he)
    obtain ⟨p, hp, rfl, hpe'⟩ := mem_entriesOf.1 hpe
    have := ((hb j hj).1 p hp (proj e) hpe').1
    rw [proj_cut_ac hc, hr] at this
    simp [isRst] at this

theorem resetFacts_of (h : HKOkOf hz) {hh : Nat} {a : Time} {c H : Nat}
    (hc : LogChk hh a c H w0 (timesTo hz)) {ja : Nat} (hja : ja < (timesTo hz).length)
    (ha : (timesTo hz)[ja] = a) : ResetFacts hz hh a := by
  have hb := fun j hj => (LogChk.blk _ _ hc j hj).spec
  refine ⟨?_, ?_⟩
  · obtain ⟨p, hp, pe, hpe, x, hx, hxh⟩ := (hb ja hja).2.1 ha
    have hpe' : pe ∈ entriesOf (evLogs (bW hz ja) (bE hz ja hja)) p.1 :=
      mem_entriesOf.2 ⟨p, hp, rfl, hpe⟩
    obtain ⟨k, hk, hkt, e, he, hpr⟩ := pl_of_entries h hja hpe'
    obtain ⟨B, hcut⟩ := mem_signOf hx
    rw [← hpr] at hcut
    exact ⟨p.1, k, x, ⟨B, hk, e, he, cut_fg_of_proj hcut⟩, hxh, by rw [hkt, ha]⟩
  · rintro y k att ⟨B, hk, e, he, hcut⟩ hatt
    obtain ⟨j, hj, ht, hpe⟩ := entries_of_pl h hk (List.mem_map_of_mem (f := proj) he)
    obtain ⟨p, hp, rfl, hpe'⟩ := mem_entriesOf.1 hpe
    rw [ht]
    by_contra hlt
    have hs : att ∈ signOf (proj e) := by
      rw [proj_cut_fg hcut]; exact List.mem_singleton_self _
    exact ((hb j hj).1 p hp (proj e) hpe').2.2.2.2 (lt_of_not_ge hlt) att hs hatt

theorem timesTo_take {c hz : Nat} (hc : c ≤ hz) : (timesTo hz).take (c + 1) = timesTo c := by
  unfold timesTo
  rw [← List.map_take, List.take_range, Nat.min_eq_left (by omega)]

/-- The heights the check reads at the end of time `c`. -/
theorem hmax_of {hh : Nat} {a : Time} {c H : Nat} (hc : LogChk hh a c H w0 (timesTo hz))
    (hcz : c ≤ hz) (v : VH) : (worldH c v).S.fg.hmax = H := by
  have hj : c < (timesTo hz).length := by unfold timesTo; simp; omega
  have ht : (timesTo hz)[c] = (c : Time) := by
    simp only [timesTo, List.getElem_map, List.getElem_range]; rfl
  have hb := ((LogChk.blk _ _ hc c hj).spec).2.2 ht v
  unfold worldH
  rw [← timesTo_take hcz, gen_take_succ w0 _ c hj]
  exact hb

end Consensus.EpbsGoldilocks.Healthy

end
