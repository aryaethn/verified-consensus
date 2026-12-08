module
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Dynasty.Valset
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.FG.Markers
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Binding.PolicyReplay
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Binding.Governing
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Binding.Stamps
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.SelectedSafety
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.Acceptance
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Service.Head
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Locks
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Change liveness from handoff windows

`changeLiveness_of_window`: a time-indexed handoff window of width below the dynasty's handoff
interval `H` and latency at most it, faithful stamps, comparable final logs, governing logs that
extend the final log, the dynasty pair schedule and governing tables that apply their whole log
give `Valset.ChangeLiveness` at the change latency `epochDuration + 3·H`.

Three windows, at `t₁ = max(cutTime k, heal) + epochDuration·ΔAC` and one and two intervals
later, give three distinct handoff entries in the ready reader's final log. The extra epoch puts
each marker's epoch past the request's, so the markers follow the request; comparable final
logs put the request in the reader's final log. The governing log extends that final log, so the
request's prefix ends before the first of three markers, and each installed capture of the pair
schedule ends at one of the last two markers (`capture_extends`).

On the dynasty adapter, `change_liveness_of_facts` supplies every premise but the handoff window:
faithful stamps and the governing roles from the binding lemmas, the registry's capture law
(`capture_law`), and comparable final logs inside the adopted log (`finalLogs_comparable`,
`finalLog_prefix_adopted`). -/

namespace Consensus.Goldilocks.Dynasty
open Shape

/-! ### List facts -/

private theorem split_at {α : Type} (L : List α) {a : Nat} {e : α} (h : L[a]? = some e) :
    L = L.take a ++ e :: L.drop (a + 1) := by
  obtain ⟨ha, rfl⟩ := List.getElem?_eq_some_iff.mp h
  rw [← List.drop_eq_getElem_cons ha, List.take_append_drop]

private theorem split_three {α : Type} (L : List α) {a b c : Nat} {ea eb ec : α}
    (hab : a < b) (hbc : b < c) (ha : L[a]? = some ea) (hb : L[b]? = some eb)
    (hc : L[c]? = some ec) :
    ∃ m₁ m₂ m₃ tail, L = m₁ ++ ea :: (m₂ ++ eb :: (m₃ ++ ec :: tail)) := by
  have h₁ := split_at L ha
  have hb' : (L.drop (a + 1))[b - a - 1]? = some eb := by
    rw [List.getElem?_drop, show a + 1 + (b - a - 1) = b by omega, hb]
  have h₂ := split_at _ hb'
  have hc' : ((L.drop (a + 1)).drop (b - a - 1 + 1))[c - b - 1]? = some ec := by
    rw [List.getElem?_drop, List.getElem?_drop,
      show a + 1 + (b - a - 1 + 1 + (c - b - 1)) = c by omega, hc]
  have h₃ := split_at _ hc'
  exact ⟨_, _, _, _, h₁.trans (congrArg (fun z => L.take a ++ ea :: z)
    (h₂.trans (congrArg (fun z => (L.drop (a + 1)).take (b - a - 1) ++ eb :: z) h₃)))⟩

/-- Three distinct positions of entries with a property split a list in position order. -/
private theorem split_three_of_ne {α : Type} (Q : α → Prop) (L : List α) {a b c : Nat}
    {ea eb ec : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : L[a]? = some ea) (hb : L[b]? = some eb) (hc : L[c]? = some ec)
    (qa : Q ea) (qb : Q eb) (qc : Q ec) :
    ∃ m₁ e₁ m₂ e₂ m₃ e₃ tail, L = m₁ ++ e₁ :: (m₂ ++ e₂ :: (m₃ ++ e₃ :: tail)) ∧
      Q e₁ ∧ Q e₂ ∧ Q e₃ := by
  rcases Nat.lt_or_gt_of_ne hab with h₁ | h₁ <;> rcases Nat.lt_or_gt_of_ne hac with h₂ | h₂ <;>
    rcases Nat.lt_or_gt_of_ne hbc with h₃ | h₃
  · obtain ⟨m₁, m₂, m₃, t, he⟩ := split_three L h₁ h₃ ha hb hc
    exact ⟨m₁, _, m₂, _, m₃, _, t, he, qa, qb, qc⟩
  · obtain ⟨m₁, m₂, m₃, t, he⟩ := split_three L h₂ h₃ ha hc hb
    exact ⟨m₁, _, m₂, _, m₃, _, t, he, qa, qc, qb⟩
  · omega
  · obtain ⟨m₁, m₂, m₃, t, he⟩ := split_three L h₂ h₁ hc ha hb
    exact ⟨m₁, _, m₂, _, m₃, _, t, he, qc, qa, qb⟩
  · obtain ⟨m₁, m₂, m₃, t, he⟩ := split_three L h₁ h₂ hb ha hc
    exact ⟨m₁, _, m₂, _, m₃, _, t, he, qb, qa, qc⟩
  · omega
  · obtain ⟨m₁, m₂, m₃, t, he⟩ := split_three L h₃ h₂ hb hc ha
    exact ⟨m₁, _, m₂, _, m₃, _, t, he, qb, qc, qa⟩
  · obtain ⟨m₁, m₂, m₃, t, he⟩ := split_three L h₃ h₁ hc hb ha
    exact ⟨m₁, _, m₂, _, m₃, _, t, he, qc, qb, qa⟩

private theorem prefix_getElem? {α : Type} {xs ys : List α} (h : xs.IsPrefix ys) {i : Nat}
    {e : α} (he : xs[i]? = some e) : ys[i]? = some e := by
  obtain ⟨tl, rfl⟩ := h
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp he).1, he]

/-! ### Marker captures -/

private theorem markers_append (A B : Valset.CommittedLog) :
    markers (A ++ B) = markers A + markers B := by
  simp [markers, List.filter_append]

private theorem markerPrefixes_snoc (L : Valset.CommittedLog) (e : Valset.Entry) :
    markerPrefixes (L ++ [e]) = markerPrefixes L ++
      (match e with | .handoff _ _ => [L ++ [e]] | _ => []) := by
  unfold markerPrefixes
  simp only [List.length_append, List.length_singleton, List.range_succ, List.filterMap_append]
  have he : (List.range L.length).filterMap (fun n =>
      match ((L ++ [e])[n]? : Option Valset.Entry) with
      | some (Valset.Entry.handoff _ _) => some ((L ++ [e]).take (n + 1))
      | _ => none) =
    (List.range L.length).filterMap (fun n =>
      match (L[n]? : Option Valset.Entry) with
      | some (Valset.Entry.handoff _ _) => some (L.take (n + 1))
      | _ => none) := by
    apply List.filterMap_congr
    intro n hn
    have hn' := List.mem_range.mp hn
    rw [List.getElem?_append_left hn']
    rw [List.take_append_of_le_length (by omega)]
  apply congrArg₂ List.append he
  cases e <;> simp

private theorem markerPrefixes_split (C R : Valset.CommittedLog) :
    markerPrefixes (C ++ R) = markerPrefixes C ++ (markerPrefixes R).map (C ++ ·) := by
  induction R using List.reverseRecOn with
  | nil => simp [markerPrefixes]
  | append_singleton R e ih =>
    rw [← List.append_assoc, markerPrefixes_snoc, ih, markerPrefixes_snoc]
    cases e <;> simp [List.map_append, List.append_assoc]

/-- A capture `C` ending in a marker extends into every later capture of a log it starts. -/
private theorem capture_extends (C R : Valset.CommittedLog)
    (hC : ∃ b h f, C = b ++ [.handoff h f]) (j : Nat) (hj : markers C ≤ j)
    (hjR : j ≤ markers (C ++ R)) : C <+: markerCapture (C ++ R) j := by
  obtain ⟨b, h, f, rfl⟩ := hC
  have hm : markers (b ++ [.handoff h f]) = markers b + 1 := by
    rw [markers_append]; rfl
  have hj0 : j ≠ 0 := by omega
  unfold markerCapture
  rw [ite_eq_right hj0, markerPrefixes_split, markerPrefixes_snoc]
  simp only [List.getD_eq_getElem?_getD]
  have hb := markerPrefixes_length b
  by_cases hjc : j = markers b + 1
  · subst hjc
    rw [List.getElem?_append_left (by simp [hb]), List.getElem?_append_right (by simp [hb])]
    simp [hb]
  · have hR := markerPrefixes_length R
    rw [markers_append, hm] at hjR
    rw [List.getElem?_append_right (by simp [hb]; omega), List.getElem?_map]
    have hlt : j - 1 - (markerPrefixes b ++ [b ++ [Valset.Entry.handoff h f]]).length <
        (markerPrefixes R).length := by
      simp only [List.length_append, List.length_singleton, hb, hR]; omega
    obtain ⟨c, hc⟩ : ∃ c, (markerPrefixes R)[j - 1 - (markerPrefixes b ++ [b ++
        [Valset.Entry.handoff h f]]).length]? = some c := ⟨_, List.getElem?_eq_getElem hlt⟩
    rw [hc]
    exact ⟨c, rfl⟩

/-- A prefix followed by three markers lies in both logs of the installed pair. -/
theorem prefix_installed_of_three_markers (P m₁ m₂ m₃ tail : Valset.CommittedLog)
    (h₁ f₁ h₂ f₂ h₃ f₃ : Nat) {L : Valset.CommittedLog}
    (hL : L = P ++ m₁ ++ [.handoff h₁ f₁] ++ m₂ ++ [.handoff h₂ f₂] ++ m₃ ++
      [.handoff h₃ f₃] ++ tail) :
    ∀ l ∈ (markerPair L).logs, P <+: l := by
  set C : Valset.CommittedLog := P ++ m₁ ++ [.handoff h₁ f₁]
  set R : Valset.CommittedLog := m₂ ++ [.handoff h₂ f₂] ++ m₃ ++ [.handoff h₃ f₃] ++ tail
  have hCR : L = C ++ R := by rw [hL]; simp [C, R]
  have hR : 2 ≤ markers R := by
    simp only [R, markers_append]
    have : ∀ h f, markers [Valset.Entry.handoff h f] = 1 := fun _ _ => rfl
    rw [this, this]; omega
  have hPC : P <+: C := ⟨m₁ ++ [.handoff h₁ f₁], by simp [C]⟩
  have hext := fun j hj hjR =>
    hPC.trans (capture_extends C R ⟨P ++ m₁, h₁, f₁, by simp [C]⟩ j hj hjR)
  have hm : markers (C ++ R) = markers C + markers R := markers_append C R
  intro l hl
  rw [hCR] at hl
  simp only [InstalledPair.logs, markerPair, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl
  · exact hext _ (by omega) (by omega)
  · exact hext _ (by omega) (by omega)

/-! ### Clocks and logs -/

/-- An entry at a time at least `a` whole epochs, and below the end of epoch `b`, has `a ≤ b`. -/
private theorem epoch_ge {a b E : Nat} {Δ τ : Time} (hΔ : 0 < Δ)
    (hlo : ((a * E : Nat) : Time) * Δ ≤ τ) (hhi : τ < (((b + 1) * E : Nat) : Time) * Δ) :
    a ≤ b := by
  have h := lt_of_mul_lt_mul_right (hlo.trans_lt hhi) hΔ.le
  have h' : a * E < (b + 1) * E := by exact_mod_cast h
  have := Nat.lt_of_mul_lt_mul_right h'
  omega

/-- In a log extending a request whose earlier entries have epoch at most the request's, a
handoff entry with a later epoch lies after the request. -/
private theorem marker_after {L pre rest : Valset.CommittedLog} {x : Tx} {t p a b : Nat}
    (hL : L = pre ++ .request x t :: rest) (hthrough : Valset.EpochsThrough pre t)
    (hp : L[p]? = some (.handoff a b)) (ha : t < a) : pre.length < p := by
  by_contra hle
  rcases Nat.lt_or_ge p pre.length with hlt | hge
  · rw [hL, List.getElem?_append_left hlt] at hp
    have := hthrough _ (List.mem_of_getElem? hp)
    change a ≤ t at this
    omega
  · have he : p = pre.length := by omega
    rw [hL, he, List.getElem?_append_right le_rfl, Nat.sub_self] at hp
    simp at hp

private theorem request_at {n : Nat} {L : Valset.CommittedLog} {j : Nat}
    (h : Valset.IsRequestAt n L j) : ∃ x t, L[j]? = some (.request x t) := by
  unfold Valset.IsRequestAt Valset.ownerAt at h
  rcases hj : L[j]? with _ | e
  · simp [hj] at h
  · cases e with
    | request x t => exact ⟨x, t, rfl⟩
    | handoff _ _ => simp [hj] at h

/-! ### Assembly -/

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **Change liveness from handoff windows.** On a dynamic system whose change latency is one
epoch plus three handoff intervals `H`, a handoff window narrower than `H` with latency at most
`H`, faithful stamps, comparable final logs, governing logs extending the final log, the dynasty
installed-capture logs for governing tables and governing tables that apply their whole log give
change liveness. -/
theorem changeLiveness_of_window (S : WSystem V) (I : Valset.Interface S) {Prog : Type}
    (X : Progress S.toSystem Prog) (K : Contract Prog) (D : Valset.Service K.Idx)
    (H W R : K.Idx → Nat)
    (hlat : ∀ idx, D.changeLatency idx = D.epochDuration + 3 * H idx)
    (hW : ∀ idx, W idx < H idx) (hR : ∀ idx, R idx ≤ H idx)
    (hwin : ∀ g, S.schema.output .final = some g → ∀ idx gst,
      S.Holds (fun r => S.Healthy X.toExternal K gst r ∧ Valset.FGObservationBudget S I r ∧
        S.prog X K .final idx (S.ready K gst r) (S.pt r).horizon r)
      (fun r => ∀ (t : Time) v i, i ≤ (S.trace r).cuts → S.heal K .final idx gst r ≤ t →
        t + (R idx : Time) * (S.pt r).env.ΔAC ≤ (S.trace r).cutTime i →
        (S.pt r).Ready (S.cDur K r) v ((S.trace r).cutTime i) →
        ∃ pre h f post, I.finalLog r g v i = pre ++ .handoff h f :: post ∧
          t ≤ I.entryTime r (I.readChain r g v i) pre.length ∧
          I.entryTime r (I.readChain r g v i) pre.length ≤
            t + (W idx : Time) * (S.pt r).env.ΔAC))
    (hst : ∀ gst, S.Holds
      (fun r => S.Healthy X.toExternal K gst r ∧ Valset.FGObservationBudget S I r)
      (Valset.FaithfulStamps S I D))
    (hcmp : ∀ g, S.schema.output .final = some g → ∀ r, S.Valid r → ¬ S.Excuse r →
      Valset.FGObservationBudget S I r → ∀ u k v i, k ≤ (S.trace r).cuts →
      i ≤ (S.trace r).cuts → (S.pt r).HonestAt u ((S.trace r).cutTime k) →
      (S.pt r).HonestAt v ((S.trace r).cutTime i) →
      _root_.Consensus.Compatible (I.finalLog r g u k) (I.finalLog r g v i))
    (hadopt : ∀ g, S.schema.output .final = some g → ∀ r, S.Valid r → ¬ S.Excuse r →
      ∀ v i, i ≤ (S.trace r).cuts → (S.pt r).HonestAt v ((S.trace r).cutTime i) →
      I.finalLog r g v i <+: I.commitLog r (I.adoptedChain r v i))
    (hinst : ∀ r, S.Valid r → ¬ S.Excuse r → ∀ v i, i ≤ (S.trace r).cuts →
      (S.pt r).HonestAt v ((S.trace r).cutTime i) → ∀ s ∈ I.governing r v i,
      s.log ∈ (markerPair (I.commitLog r (I.adoptedChain r v i))).logs)
    (hcap : ∀ r, S.Valid r → ¬ S.Excuse r → ∀ v i, i ≤ (S.trace r).cuts →
      (S.pt r).HonestAt v ((S.trace r).cutTime i) → ∀ s ∈ I.governing r v i,
      ∀ j < s.log.length, j ∈ s.applied) :
    Valset.ChangeLiveness S I X K D := by
  intro g hg idx gst r hval hA
  by_cases hex : S.Excuse r
  · exact Or.inr hex
  have hw := (hwin g hg idx gst r hval hA).resolve_right hex
  have hs := (hst gst r hval ⟨hA.1, hA.2.1⟩).resolve_right hex
  refine Or.inl ?_
  intro u k j hk hu hreq v i hi hready hdl s hsg
  have hvh : (S.pt r).HonestAt v ((S.trace r).cutTime i) := hready.1
  have hΔ : (0 : Time) < (S.pt r).env.ΔAC := (S.pt r).env.ΔAC_pos
  have hE := D.epochDuration_pos
  set Δ : Time := (S.pt r).env.ΔAC with hΔdef
  set E := D.epochDuration with hEdef
  set Hh := H idx with hHh
  set Lu := I.finalLog r g u k with hLudef
  set Lv := I.finalLog r g v i with hLvdef
  set stable := max ((S.trace r).cutTime k) (S.heal K .final idx gst r) with hstable
  set t₁ : Time := stable + (E : Time) * Δ with ht₁
  have hcD : (0 : Time) ≤ S.cDur K r := mul_nonneg (by positivity) hΔ.le
  have hdl0 : stable + ((D.changeLatency idx : Nat) : Time) * Δ + S.cDur K r ≤
      (S.trace r).cutTime i := hdl
  rw [hlat] at hdl0
  have hHΔ : (0 : Time) ≤ (Hh : Time) * Δ := mul_nonneg (by positivity) hΔ.le
  have hdl' : t₁ + 3 * ((Hh : Time) * Δ) ≤ (S.trace r).cutTime i := by
    have e : ((E + 3 * Hh : Nat) : Time) * Δ = (E : Time) * Δ + 3 * ((Hh : Time) * Δ) := by
      push_cast; ring
    rw [e] at hdl0
    linarith only [hdl0, hcD]
  have hRΔ : (R idx : Time) * Δ ≤ (Hh : Time) * Δ :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hR idx) hΔ.le
  have hWΔ : (W idx : Time) * Δ < (Hh : Time) * Δ :=
    mul_lt_mul_of_pos_right (by exact_mod_cast hW idx) hΔ
  have hEΔ : (0 : Time) ≤ (E : Time) * Δ := mul_nonneg (by positivity) hΔ.le
  have hheal : S.heal K .final idx gst r ≤ stable := le_max_right _ _
  have window : ∀ j : Nat, j ≤ 2 → ∃ pj aj bj qj, Lv = pj ++ .handoff aj bj :: qj ∧
      t₁ + (j : Time) * ((Hh : Time) * Δ) ≤ I.entryTime r (I.readChain r g v i) pj.length ∧
      I.entryTime r (I.readChain r g v i) pj.length ≤
        t₁ + (j : Time) * ((Hh : Time) * Δ) + (W idx : Time) * Δ := by
    intro j hj
    have hj' : (j : Time) ≤ 2 := by exact_mod_cast hj
    have hm := mul_le_mul_of_nonneg_right hj' hHΔ
    have h0 : (0 : Time) ≤ (j : Time) * ((Hh : Time) * Δ) := by positivity
    exact hw (t₁ + (j : Time) * ((Hh : Time) * Δ)) v i hi (by linarith only [hheal, hEΔ, h0])
      (by linarith only [hdl', hRΔ, hm]) hready
  obtain ⟨p₁, a₁, b₁, q₁, hs₁, hτ₁, hτ₁'⟩ := window 0 (by omega)
  obtain ⟨p₂, a₂, b₂, q₂, hs₂, hτ₂, hτ₂'⟩ := window 1 (by omega)
  obtain ⟨p₃, a₃, b₃, q₃, hs₃, hτ₃, hτ₃'⟩ := window 2 (by omega)
  -- the request and its clock in the honest final log at `k`
  obtain ⟨x, t, hLuj⟩ := request_at hreq
  have hjlen : j < Lu.length := (List.getElem?_eq_some_iff.mp hLuj).1
  set pre := Lu.take j with hpre
  have hprelen : pre.length = j := by simp [pre]; omega
  have hsu : Lu = pre ++ .request x t :: Lu.drop (j + 1) := split_at Lu hLuj
  have hpu : (pre ++ [Valset.Entry.request x t]) <+: Lu := ⟨Lu.drop (j + 1), by
    rw [List.append_assoc]; exact hsu.symm⟩
  have htake : Lu.take (j + 1) = pre ++ [.request x t] := by
    rw [List.prefix_iff_eq_take.mp hpu]
    simp [hprelen]
  obtain ⟨hreqlo, -, hreqcut, -, hthru⟩ := hs g u k hk hu pre _ _ hsu
  have hlow : (((t + 1) * E : Nat) : Time) * Δ ≤ t₁ := by
    have e : (((t + 1) * E : Nat) : Time) * Δ = ((t * E : Nat) : Time) * Δ + (E : Time) * Δ := by
      push_cast; ring
    have hks : (S.trace r).cutTime k ≤ stable := le_max_left _ _
    rw [e]
    have hreqlo' : ((t * E : Nat) : Time) * Δ ≤
        I.entryTime r (I.readChain r g u k) pre.length := hreqlo
    have hreqcut' : I.entryTime r (I.readChain r g u k) pre.length ≤
        (S.trace r).cutTime k := hreqcut
    linarith only [hreqlo', hreqcut', hks]
  -- each window's marker has an epoch past the request's
  have bounds : ∀ (j : Nat) (pj qj : Valset.CommittedLog) (aj bj : Nat),
      Lv = pj ++ .handoff aj bj :: qj →
      t₁ + (j : Time) * ((Hh : Time) * Δ) ≤ I.entryTime r (I.readChain r g v i) pj.length →
      t + 1 ≤ aj := by
    intro j pj qj aj bj hsj hτ
    have hj0 : (0 : Time) ≤ (j : Time) * ((Hh : Time) * Δ) := by positivity
    obtain ⟨-, hhi, -, -, -⟩ := hs g v i hi hvh pj _ qj hsj
    have hhi' : I.entryTime r (I.readChain r g v i) pj.length <
        (((aj + 1) * E : Nat) : Time) * Δ := hhi
    exact epoch_ge hΔ (by linarith only [hlow, hτ, hj0]) hhi'
  have ha₁ := bounds 0 p₁ q₁ a₁ b₁ hs₁ hτ₁
  have ha₂ := bounds 1 p₂ q₂ a₂ b₂ hs₂ hτ₂
  have ha₃ := bounds 2 p₃ q₃ a₃ b₃ hs₃ hτ₃
  -- the three markers are distinct entries
  have hn₁₂ : p₁.length ≠ p₂.length := by
    intro he; rw [he] at hτ₁'; push_cast at hτ₁' hτ₂; linarith only [hτ₁', hτ₂, hWΔ]
  have hn₂₃ : p₂.length ≠ p₃.length := by
    intro he; rw [he] at hτ₂'; push_cast at hτ₂' hτ₃; linarith only [hτ₂', hτ₃, hWΔ]
  have hn₁₃ : p₁.length ≠ p₃.length := by
    intro he; rw [he] at hτ₁'; push_cast at hτ₁' hτ₃; linarith only [hτ₁', hτ₃, hWΔ, hHΔ]
  have hidx : ∀ (pj qj : Valset.CommittedLog) (aj bj : Nat), Lv = pj ++ .handoff aj bj :: qj →
      Lv[pj.length]? = some (.handoff aj bj) := by
    intro pj qj aj bj h
    rw [h, List.getElem?_append_right le_rfl, Nat.sub_self]
    rfl
  -- the request precedes the markers in the reader's final log
  have hpv : (pre ++ [Valset.Entry.request x t]) <+: Lv := by
    rcases hcmp g hg r hval hex hA.2.1 u k v i hk hi hu hvh with h | h
    · exact hpu.trans h
    · by_cases hlen : (pre ++ [Valset.Entry.request x t]).length ≤ Lv.length
      · exact List.prefix_of_prefix_length_le hpu h hlen
      · exfalso
        have hlt : p₁.length < Lv.length :=
          (List.getElem?_eq_some_iff.mp (hidx p₁ q₁ a₁ b₁ hs₁)).1
        have hu' := prefix_getElem? h (hidx p₁ q₁ a₁ b₁ hs₁)
        have := marker_after hsu hthru hu' (by omega)
        simp only [List.length_append, List.length_singleton] at hlen
        omega
  obtain ⟨restv, hLv⟩ := hpv
  have hsv : Lv = pre ++ Valset.Entry.request x t :: restv := by simpa using hLv.symm
  obtain ⟨-, -, -, -, hthrv⟩ := hs g v i hi hvh pre _ restv hsv
  have hafter := fun (pj qj : Valset.CommittedLog) (aj bj : Nat) (h) (ha : t + 1 ≤ aj) =>
    marker_after (pre := pre) (rest := restv) hsv hthrv (hidx pj qj aj bj h) (by omega)
  have hg₁ := hafter p₁ q₁ a₁ b₁ hs₁ ha₁
  have hg₂ := hafter p₂ q₂ a₂ b₂ hs₂ ha₂
  have hg₃ := hafter p₃ q₃ a₃ b₃ hs₃ ha₃
  -- the adopted log extends the final log
  have hLvL := hadopt g hg r hval hex v i hi hvh
  obtain ⟨restL, hL⟩ := (show (pre ++ [Valset.Entry.request x t]) <+: Lv
    from ⟨restv, hLv⟩).trans hLvL
  have hrest : ∀ (pj qj : Valset.CommittedLog) (aj bj : Nat),
      Lv = pj ++ .handoff aj bj :: qj → pre.length < pj.length →
      restL[pj.length - (pre.length + 1)]? = some (.handoff aj bj) := by
    intro pj qj aj bj h hgt
    have hLg := prefix_getElem? hLvL (hidx pj qj aj bj h)
    rw [← hL, List.getElem?_append_right (by simp; omega)] at hLg
    simpa using hLg
  obtain ⟨m₁, e₁, m₂, e₂, m₃, e₃, tail, hsplit, ⟨c₁, d₁, rfl⟩, ⟨c₂, d₂, rfl⟩, ⟨c₃, d₃, rfl⟩⟩ :=
    split_three_of_ne (fun e => ∃ c d, e = Valset.Entry.handoff c d)
      restL (a := p₁.length - (pre.length + 1)) (b := p₂.length - (pre.length + 1))
      (c := p₃.length - (pre.length + 1)) (by omega) (by omega) (by omega)
      (hrest p₁ q₁ a₁ b₁ hs₁ hg₁) (hrest p₂ q₂ a₂ b₂ hs₂ hg₂) (hrest p₃ q₃ a₃ b₃ hs₃ hg₃)
      ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩ ⟨a₃, b₃, rfl⟩
  have hLeq : I.commitLog r (I.adoptedChain r v i) =
      (pre ++ [Valset.Entry.request x t]) ++ m₁ ++ [.handoff c₁ d₁] ++ m₂ ++
        [.handoff c₂ d₂] ++ m₃ ++ [.handoff c₃ d₃] ++ tail := by
    rw [← hL, hsplit]; simp
  -- every governing log is an installed capture, so it extends the request's prefix
  have hP := prefix_installed_of_three_markers _ m₁ m₂ m₃ tail c₁ d₁ c₂ d₂ c₃ d₃ hLeq _
    (hinst r hval hex v i hi hvh s hsg)
  rw [htake]
  refine ⟨hP, hcap r hval hex v i hi hvh s hsg j ?_⟩
  have := hP.length_le
  simp only [List.length_append, List.length_singleton, hprelen] at this
  omega

/-! ### Governing tables apply their whole log -/

/-- Every marker capture is empty or ends with a handoff marker. -/
private theorem markerCapture_ends (L : Valset.CommittedLog) (m : Nat) :
    markerCapture L m = [] ∨ ∃ b h f, markerCapture L m = b ++ [.handoff h f] := by
  unfold markerCapture
  split
  · exact Or.inl rfl
  · rw [List.getD_eq_getElem?_getD]
    rcases hc : (markerPrefixes L)[m - 1]? with _ | c
    · exact Or.inl rfl
    · right
      obtain ⟨n, -, hn⟩ := List.mem_filterMap.mp (List.mem_of_getElem? hc)
      rcases he : (L[n]? : Option Valset.Entry) with _ | e
      · simp [he] at hn
      · cases e with
        | request _ _ => simp [he] at hn
        | handoff h f =>
          simp only [he, Option.some.injEq] at hn
          refine ⟨L.take n, h, f, ?_⟩
          rw [Option.getD_some, ← hn, List.take_add_one, he]
          rfl

/-- **Governing tables apply their whole log**, given the canonical registry's capture law: a
replay whose committed log ends with a handoff marker applies every occurrence of that log. A
governing table whose log is an installed capture of the pair schedule then applies all of
it. -/
theorem governing_applies_log (S : AsChainShape.Setup) {V : Type} [Fintype V] [DecidableEq V]
    (epochOf : Nat → Nat)
    (hcapR : ∀ (base : FG.FGParams) chain st,
      replay { base with registry := canonicalRegistry base.n epochOf } chain = some st →
      ∀ b h f, (st.cfg.app : CanonApp).log = b ++ [.handoff h f] →
        (st.cfg.app : CanonApp).applied = Finset.range (st.cfg.app : CanonApp).log.length)
    (r : (WSys (AsChainShape.goldilocks S epochOf) V).Run) (v : V) (i : Nat)
    (hinst : ∀ s ∈ (AsChainShape.interface S epochOf).governing r v i,
      s.log ∈ (markerPair ((AsChainShape.interface S epochOf).commitLog r
        ((AsChainShape.interface S epochOf).adoptedChain r v i))).logs) :
    ∀ s ∈ (AsChainShape.interface S epochOf).governing r v i,
      ∀ j < s.log.length, j ∈ s.applied := by
  intro s hs j hj
  have hends : s.log = [] ∨ ∃ b h f, s.log = b ++ [.handoff h f] := by
    have hm := hinst s hs
    simp only [InstalledPair.logs, markerPair, List.mem_cons, List.not_mem_nil,
      or_false] at hm
    rcases hm with hm | hm <;> rw [hm] <;> exact markerCapture_ends _ _
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  change s ∈ AsChainShape.governingAt S epochOf r.1 r.2.key (r.2.stateBefore i v).st at hs
  rw [AsChainShape.governingAt, dite_eq_left hn] at hs
  obtain ⟨p, -, rfl⟩ := hs
  simp only [AsChainShape.reindexSource, AsChainShape.source, AsChainShape.committedLog,
    AsChainShape.committedApplied] at hj hends ⊢
  rcases hrep : replay _ _ with _ | st
  · simp [hrep] at hj
  · simp only [hrep, Option.map_some, Option.getD_some] at hj hends ⊢
    rcases hends with he | ⟨b, h, f, he⟩
    · simp [he] at hj
    · rw [hcapR _ _ st hrep b h f he]
      exact Finset.mem_range.mpr hj

/-- **The canonical registry's capture law.** A replay whose committed log ends with a handoff
marker applies every occurrence of that log: the handoff that appended the marker applied the
whole log (`Binding.transition_capture`), and a later block that appends no request and pops
nothing leaves log and applied set unchanged. -/
theorem capture_law (gp : FG.FGParams) (epochOf : Nat → Nat)
    {chain : List (FGBlock gp.n)} {st : ChainState gp.n CanonApp}
    (hr : replay ⟨gp, canonicalRegistry _ epochOf⟩ chain = some st) :
    ∀ b h f, st.cfg.app.log = b ++ [.handoff h f] →
      st.cfg.app.applied = Finset.range st.cfg.app.log.length := by
  apply replay_induction ⟨gp, canonicalRegistry _ epochOf⟩
    (P := fun _ s => ∀ (b : Valset.CommittedLog) (h f : Nat),
      (s.cfg.app : CanonApp).log = b ++ [Valset.Entry.handoff h f] →
      (s.cfg.app : CanonApp).applied = Finset.range (s.cfg.app : CanonApp).log.length)
    ?_ ?_ hr
  · intro b h f hl
    simp [initial, canonicalRegistry] at hl
  · intro c s B t _ ih ht
    by_cases hd : s.cfg.dynasty < t.cfg.dynasty
    · intro _ _ _ _
      exact (Binding.transition_capture gp epochOf ht hd).1
    · obtain ⟨_, rfl⟩ := (stateTransition_eq_some _).mp ht
      dsimp only at hd ⊢
      unfold rotate at hd ⊢
      split_ifs at hd ⊢
      · exact absurd (Nat.lt_succ_self _) hd
      · intro b h f hl
        simp only [canonicalRegistry] at hl ⊢
        rcases List.eq_nil_or_concat ((Blocks.decodeTxs B.input).map
            (fun x => Valset.Entry.request x (epochOf B.slot))) with he | ⟨L', y, he⟩
        · rw [he, List.append_nil] at hl ⊢
          exact ih b h f hl
        · exfalso
          have hy : y ∈ (Blocks.decodeTxs B.input).map
              (fun x => Valset.Entry.request x (epochOf B.slot)) := by simp [he]
          obtain ⟨x, -, rfl⟩ := List.mem_map.mp hy
          rw [he] at hl
          simp only [List.concat_eq_append, ← List.append_assoc] at hl
          obtain ⟨-, hl'⟩ := List.append_inj' hl rfl
          simp at hl'

/-! ### Final reads

Under the FG observation budget, the final read chains of two honest readers are comparable
(`final_reads_comparable`), and a reader's final read chain is a prefix of its adopted chain
(`readChain_final_prefix_adopted`); so are their logs. -/

section FinalReads
open Goldilocks.AsChainShape
open Consensus.Goldilocks.Dynasty.Simulation (stateAt)

/-- A stored ancestor's ancestry is a prefix of its descendant's. -/
private theorem chains_prefix_of_anc {P : Params} {ACP : Type} {R : Registry P.n}
    {encode : ACP → Nat} {acp₀ : ACP} {st : Store P ACP R}
    (hs : Store.Reachable encode acp₀ st) {X Y : NodeBlock P ACP}
    (h : st.toStore.Anc X Y) : (st.chains X.root).IsPrefix (st.chains Y.root) := by
  induction h with
  | refl => exact List.prefix_refl _
  | @tail Z Y _ edge ih =>
    have hYne : Y ≠ P.genesisBlock acp₀ := by
      intro he
      have hlt := (Store.tree_coherent hs).2.1.2 Z edge.1 Y edge.2.1 edge.2.2
      rw [he] at hlt
      exact Nat.not_lt_zero _ hlt
    obtain ⟨pr, hp, hc, _⟩ := (Store.chain_local hs edge.2.1).2.2.2.2.2 hYne
    have he : pr = Z.root := Option.some.inj (hp.symm.trans edge.2.2)
    rw [hc, he]
    exact ih.trans (List.prefix_append _ _)

variable (S : Setup) (epochOf : Nat → Nat)
  (run : (WSys (AsChainShape.goldilocks S epochOf) V).Run)

/-- One side of comparability: when the first reader's finalized height is at most the
second's, the first reader's final ancestry is comparable with the second's. -/
private theorem final_chains_comparable_of_le (hn : 1 ≤ Fintype.card V) (u v : V) (k i : Nat)
    (hk : k ≤ run.2.events.length) (hi : i ≤ run.2.events.length)
    (hv : run.2.ExecutionValid) (hcol : ¬ run.2.HashCollision)
    (hu : run.2.point.HonestAt u (run.2.cutTime k))
    (hw : run.2.point.HonestAt v (run.2.cutTime i))
    (hb : Valset.FGObservationBudget _ (AsChainShape.interface S epochOf) run)
    {Da Db : AsChainShape.Blk (S.params (Model.pubOf run.1) hn)}
    (hDa : Da ∈ (stateAt S epochOf run.2 hn u k).fg.tree)
    (hDb : Db ∈ (stateAt S epochOf run.2 hn v i).fg.tree)
    (hDaF : ((stateAt S epochOf run.2 hn u k).fg.σ Da.root).F =
      (stateAt S epochOf run.2 hn u k).fg.F.root)
    (hDbF : ((stateAt S epochOf run.2 hn v i).fg.σ Db.root).F =
      (stateAt S epochOf run.2 hn v i).fg.F.root)
    (hle : ((stateAt S epochOf run.2 hn u k).fg.σ Da.root).hF ≤
      ((stateAt S epochOf run.2 hn v i).fg.σ Db.root).hF) :
    Consensus.Compatible
      ((stateAt S epochOf run.2 hn u k).fg.chains
        (stateAt S epochOf run.2 hn u k).fg.F.root)
      ((stateAt S epochOf run.2 hn v i).fg.chains
        (stateAt S epochOf run.2 hn v i).fg.F.root) := by
  let a := (stateAt S epochOf run.2 hn u k).fg
  let b := (stateAt S epochOf run.2 hn v i).fg
  have ha := Simulation.engine_reachable S epochOf run.2 hn u k
  have hb' := Simulation.engine_reachable S epochOf run.2 hn v i
  have haF := (Store.cache_invariants ha).1
  have hbF := (Store.cache_invariants hb').1
  have bOrder := replay_ordered _ (Store.chains_replay hb' Db.root)
  have hlt : (a.σ Da.root).hF < (b.σ Db.root).h :=
    lt_of_le_of_lt (hle.trans bOrder.hF_le_hj) bOrder.hj_lt_h
  have hcover : b.toStore.Anc a.F Db :=
    selected_finalized_cover S epochOf run hn u v k i hk hi hv hcol hu hw hb hDa haF hDb
      hDaF.symm hlt
  have hFb : b.toStore.Anc b.F Db := by
    obtain ⟨X, hX, he, hh⟩ := (Store.checkpoint_anc hb' hDb).2.2
    exact (Store.tree_coherent hb').2.1.1 hX hbF (he.trans hDbF) ▸ hh
  have haFb : a.F ∈ b.toStore.tree := by
    by_cases he : a.F = Db
    · exact he ▸ hDb
    · exact (Goldilocks.Anc.mem hcover he).1
  have heq : a.chains a.F.root = b.chains a.F.root :=
    Simulation.chains_eq_of_shared ha hb' (fun X hX Y hY hr =>
      Simulation.held_root_injective S epochOf run.2 hn hv hcol u v k i hk hi
        hu hw hX hY hr) haF haFb
  change Consensus.Compatible (a.chains a.F.root) (b.chains b.F.root)
  rw [heq]
  rcases Goldilocks.Anc.total (Store.tree_coherent hb').2.1 hcover hFb with h | h
  · exact Or.inl (chains_prefix_of_anc hb' h)
  · exact Or.inr (chains_prefix_of_anc hb' h)

/-- **Final reads are comparable** under the FG observation budget: the final read chains of
two honest readers at any two engine cuts are comparable. -/
theorem final_reads_comparable (u v : V) (k i : Nat)
    (hk : k ≤ run.2.events.length) (hi : i ≤ run.2.events.length)
    (hv : run.2.ExecutionValid) (hcol : ¬ run.2.HashCollision)
    (hu : run.2.point.HonestAt u (run.2.cutTime k))
    (hw : run.2.point.HonestAt v (run.2.cutTime i))
    (hb : Valset.FGObservationBudget _ (AsChainShape.interface S epochOf) run) :
    Consensus.Compatible
      (AsChainShape.readChain S epochOf run .finalized u k)
      (AsChainShape.readChain S epochOf run .finalized v i) := by
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩
  simp only [AsChainShape.readChain, dite_eq_left hn]
  have ha := Simulation.engine_reachable S epochOf run.2 hn u k
  have hb' := Simulation.engine_reachable S epochOf run.2 hn v i
  obtain ⟨-, -, -, -, -, -, Da, hDa, hDaF⟩ := Store.cache_invariants ha
  obtain ⟨-, -, -, -, -, -, Db, hDb, hDbF⟩ := Store.cache_invariants hb'
  have hmap : ∀ {c d : List (AsChainShape.Blk (S.params (Model.pubOf run.1) hn))},
      Consensus.Compatible c d →
        Consensus.Compatible (c.map (·.root)) (d.map (·.root)) := fun h =>
    h.imp (fun h => h.map _) (fun h => h.map _)
  apply hmap
  by_cases hle : ((stateAt S epochOf run.2 hn u k).fg.σ Da.root).hF ≤
      ((stateAt S epochOf run.2 hn v i).fg.σ Db.root).hF
  · exact final_chains_comparable_of_le S epochOf run hn u v k i hk hi hv hcol hu hw hb hDa hDb hDaF
      hDbF hle
  · exact (final_chains_comparable_of_le S epochOf run hn v u i k hi hk hv hcol hw hu hb hDb hDa
      hDbF hDaF (by omega)).symm

/-- **The final read is a prefix of the adopted chain.** A reader's adopted chain is read
from its fork-choice head, which extends its finalized checkpoint. -/
theorem readChain_final_prefix_adopted (v : V) (i : Nat) :
    (AsChainShape.readChain S epochOf run .finalized v i).IsPrefix
      ((AsChainShape.interface S epochOf).adoptedChain run v i) := by
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  change _ <+: (AsChainShape.engineReadouts S epochOf V).adopted
    run.1 v (run.2.stateBefore i v).st
  simp only [AsChainShape.engineReadouts, AsChainShape.readChain, dite_eq_left hn]
  let st := (stateAt S epochOf run.2 hn v i).fg
  have hr := Simulation.engine_reachable S epochOf run.2 hn v i
  have hΦ := Store.frame_ok hr
  let sp := S.params (Model.pubOf run.1) hn
  let A := (stateAt S epochOf run.2 hn v i).envelope.node.ac
  let t := (stateAt S epochOf run.2 hn v i).envelope.now
  have hF : st.toStore.toFrame.F ∈ st.toStore.toFrame.tree :=
    ⟨(Store.cache_invariants hr).1, .refl⟩
  have hanchor := AC.finalized_anc_getAnchor hΦ A t
  have hhead : st.toStore.toFrame.Anc st.toStore.toFrame.F (AC.acHead sp A st.toStore.toFrame t) :=
    AC.anc_acHead hΦ hF (Or.inr hanchor) (Or.inl hanchor)
  have hanc : st.toStore.Anc st.F (AC.acHead sp A st.toStore.toFrame t) := by
    by_cases he : st.toStore.toFrame.F = AC.acHead sp A st.toStore.toFrame t
    · rw [← he]; exact .refl
    · exact ((Goldilocks.Anc.mem hhead he).2).2
  change ((st.chains st.F.root).map (·.root)).IsPrefix
    ((st.chains (AC.acHead sp A st.toStore.toFrame t).root).map (·.root))
  exact (chains_prefix_of_anc hr hanc).map _

private theorem prefix_flatMap {α β : Type} (f : α → List β) {c d : List α}
    (h : c <+: d) : c.flatMap f <+: d.flatMap f := by
  obtain ⟨tl, rfl⟩ := h
  rw [List.flatMap_append]
  exact List.prefix_append _ _

/-- Final logs of honest readers are comparable under the FG observation budget. -/
theorem finalLogs_comparable (u v : V) (k i : Nat)
    (hk : k ≤ run.2.events.length) (hi : i ≤ run.2.events.length)
    (hv : run.2.ExecutionValid) (hcol : ¬ run.2.HashCollision)
    (hu : run.2.point.HonestAt u (run.2.cutTime k))
    (hw : run.2.point.HonestAt v (run.2.cutTime i))
    (hb : Valset.FGObservationBudget _ (AsChainShape.interface S epochOf) run) :
    Consensus.Compatible ((AsChainShape.interface S epochOf).finalLog run .finalized u k)
      ((AsChainShape.interface S epochOf).finalLog run .finalized v i) :=
  (final_reads_comparable S epochOf run u v k i hk hi hv hcol hu hw hb).imp
    (prefix_flatMap _) (prefix_flatMap _)

/-- A reader's final log is a prefix of its adopted log. -/
theorem finalLog_prefix_adopted (v : V) (i : Nat) :
    (AsChainShape.interface S epochOf).finalLog run .finalized v i <+:
      (AsChainShape.interface S epochOf).commitLog run
        ((AsChainShape.interface S epochOf).adoptedChain run v i) :=
  prefix_flatMap _ (readChain_final_prefix_adopted S epochOf run v i)

end FinalReads

/-! ### The dynasty instance -/

/-- **Dynasty change liveness from its mechanism facts.** Under the dynamic premises, a handoff
window of width below the handoff bound and latency at most it gives change liveness at the
advertised latency `epochDuration + 3·handoffInterval`. Faithful stamps, the governing roles and
the registry's capture law come from the binding lemmas; comparable final logs and the adopted
prefix from `finalLogs_comparable` and `finalLog_prefix_adopted`. -/
theorem change_liveness_of_facts (S : AsChainShape.Setup) (A : ContractAssumptions S)
    {V : Type} [Fintype V] [DecidableEq V] (cfg : AsChainShape.AdapterConfig V)
    (K : DynamicContract S A) (H : DynamicPremises S A V cfg K)
    (W R : (goldilocksContract A (contract_coefficients S A)).Idx → Nat)
    (hW : ∀ idx, W idx < handoffBound S A idx) (hR : ∀ idx, R idx ≤ handoffBound S A idx)
    (hwin : ∀ g, AsChainShape.schema.output .final = some g → ∀ idx gst,
      (WSys (AsChainShape.goldilocks S cfg.epochOf) V).Holds
        (fun r => (WSys (AsChainShape.goldilocks S cfg.epochOf) V).Healthy
            (shapeProgress (Shape.unweighted (AsChainShape.goldilocks S cfg.epochOf)) V).toExternal
            K.toCapabilityContract.base gst r ∧
          Valset.FGObservationBudget _ (AsChainShape.interface S cfg.epochOf) r ∧
          (WSys (AsChainShape.goldilocks S cfg.epochOf) V).prog
            (shapeProgress (Shape.unweighted (AsChainShape.goldilocks S cfg.epochOf)) V)
            K.toCapabilityContract.base .final idx
            ((WSys (AsChainShape.goldilocks S cfg.epochOf) V).ready
              K.toCapabilityContract.base gst r)
            ((WSys (AsChainShape.goldilocks S cfg.epochOf) V).pt r).horizon r)
        (fun r => ∀ (t : Time) v i,
          i ≤ ((WSys (AsChainShape.goldilocks S cfg.epochOf) V).trace r).cuts →
          (WSys (AsChainShape.goldilocks S cfg.epochOf) V).heal K.toCapabilityContract.base
            .final idx gst r ≤ t →
          t + (R idx : Time) * ((WSys (AsChainShape.goldilocks S cfg.epochOf) V).pt r).env.ΔAC ≤
            ((WSys (AsChainShape.goldilocks S cfg.epochOf) V).trace r).cutTime i →
          ((WSys (AsChainShape.goldilocks S cfg.epochOf) V).pt r).Ready
            ((WSys (AsChainShape.goldilocks S cfg.epochOf) V).cDur K.toCapabilityContract.base r)
            v (((WSys (AsChainShape.goldilocks S cfg.epochOf) V).trace r).cutTime i) →
          ∃ pre h f post, (AsChainShape.interface S cfg.epochOf).finalLog r g v i =
              pre ++ .handoff h f :: post ∧
            t ≤ (AsChainShape.interface S cfg.epochOf).entryTime r
              ((AsChainShape.interface S cfg.epochOf).readChain r g v i) pre.length ∧
            (AsChainShape.interface S cfg.epochOf).entryTime r
                ((AsChainShape.interface S cfg.epochOf).readChain r g v i) pre.length ≤
              t + (W idx : Time) *
                ((WSys (AsChainShape.goldilocks S cfg.epochOf) V).pt r).env.ΔAC)) :
    Valset.ChangeLiveness (WSys (AsChainShape.dynamicAdapter S cfg).shape V)
      (AsChainShape.dynamicAdapter S cfg).interface
      (shapeProgress (Shape.unweighted (AsChainShape.dynamicAdapter S cfg).shape) V)
      K.toCapabilityContract.base K.service := by
  have hinst : ∀ r, (WSys (AsChainShape.goldilocks S cfg.epochOf) V).Valid r →
      ¬ (WSys (AsChainShape.goldilocks S cfg.epochOf) V).Excuse r → ∀ v i,
      i ≤ ((WSys (AsChainShape.goldilocks S cfg.epochOf) V).trace r).cuts →
      ((WSys (AsChainShape.goldilocks S cfg.epochOf) V).pt r).HonestAt v
        (((WSys (AsChainShape.goldilocks S cfg.epochOf) V).trace r).cutTime i) →
      ∀ s ∈ (AsChainShape.interface S cfg.epochOf).governing r v i,
      s.log ∈ (markerPair ((AsChainShape.interface S cfg.epochOf).commitLog r
        ((AsChainShape.interface S cfg.epochOf).adoptedChain r v i))).logs := by
    intro r hv hex v i hi hvh s hs
    obtain ⟨hgov, a, b, hroles, ha, hb, -, -⟩ :=
      Binding.governing_roles S cfg.epochOf r hv hex v i
    rw [hgov, hroles] at hs
    simp only [InstalledPair.logs, List.mem_cons, List.not_mem_nil, or_false]
    rcases hs with rfl | hs
    · exact Or.inl ha
    · rw [Set.mem_singleton_iff.mp hs]; exact Or.inr hb
  exact changeLiveness_of_window _ _ _ _ _ K.handoffInterval W R
    (fun idx => (H.latency idx).trans rfl) (fun idx => (hW idx).trans_le (H.handoff idx))
    (fun idx => (hR idx).trans (H.handoff idx)) hwin
    (fun _ r hv _ => by
      by_cases hex : (WSys (AsChainShape.goldilocks S cfg.epochOf) V).Excuse r
      · exact Or.inr hex
      · exact Or.inl (Binding.faithful_stamps S A cfg K H r hv hex))
    (fun g hg r hv hex hb u k v i hk hi hu hw => by
      obtain rfl : g = .finalized := (Option.some.inj hg).symm
      exact finalLogs_comparable S cfg.epochOf r u v k i hk hi hv hex hu hw hb)
    (fun g hg r _ _ v i _ _ => by
      obtain rfl : g = .finalized := (Option.some.inj hg).symm
      exact finalLog_prefix_adopted S cfg.epochOf r v i)
    hinst
    (fun r hv hex v i hi hvh => governing_applies_log S cfg.epochOf
      (fun base _ _ h => capture_law base cfg.epochOf h) r v i
      (hinst r hv hex v i hi hvh))

end Consensus.Goldilocks.Dynasty

end
