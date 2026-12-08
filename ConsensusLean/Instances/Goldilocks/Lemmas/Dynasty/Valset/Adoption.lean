module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Valset.AdoptionReads
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Binding.Bind
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Binding.Epochs
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Binding.Metadata
public import ConsensusLean.Lemmas.Problem.Valset.Markers
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Valset.HandoffLive
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Binding.Stamps
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Adoption from handoff windows

`adoption_of_window`: on the dynasty adapter, a time-indexed handoff window
(`Valset.HandoffWindow`) of width below the handoff interval and latency at most it, together
with faithful stamps, gives Adoption. Three windows after the request's stable point give three
distinct handoff entries in the ready reader's final log, all stamped past the request's delay;
the final reads are comparable, so the request precedes them; every governing chain extends the
final read, and `Valset.processed_of_markers` processes the request in both installed logs.
`adoption_of_fresh_final` instantiates the window from on-chain fresh finality
(`handoff_window_of_fresh_final`) and the stamps from `Binding.faithful_stamps`. -/

namespace Consensus.Goldilocks.Dynasty
open Shape Goldilocks.AsChainShape
open Consensus.Goldilocks.Dynasty.Simulation (stateAt)

/-! ### List facts -/

private theorem prefix_flatMap {α β : Type} (f : α → List β) {c d : List α}
    (h : c.IsPrefix d) : (c.flatMap f).IsPrefix (d.flatMap f) := by
  obtain ⟨tl, rfl⟩ := h
  rw [List.flatMap_append]
  exact List.prefix_append _ _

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

/-- An epoch bound from two clock readings: an entry at a time at least `a` whole epochs has an
epoch of at least `a` when its time is below the end of its epoch. -/
private theorem epoch_ge {a b E : Nat} {Δ τ : Time} (hΔ : 0 < Δ)
    (hlo : ((a * E : Nat) : Time) * Δ ≤ τ) (hhi : τ < (((b + 1) * E : Nat) : Time) * Δ) :
    a ≤ b := by
  have h := lt_of_mul_lt_mul_right (hlo.trans_lt hhi) hΔ.le
  have h' : a * E < (b + 1) * E := by exact_mod_cast h
  have := Nat.lt_of_mul_lt_mul_right h'
  omega

/-- In a log extending a request whose earlier entries have epoch at most the request's, a handoff
entry with a later epoch lies after the request. -/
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

/-! ### Native clocks and logs -/

variable (S : Setup) (A : ContractAssumptions S) {V : Type} [Fintype V] [DecidableEq V]
  (cfg : AsChainShape.AdapterConfig V) (C : Valset.Advertisement V) (K : DynamicContract S A)
  (M : Valset.Policy (Valset.Slot V))

/-- A finalized-entry time lies below the end of its finalized epoch. -/
private theorem entryFinalized_clock (H : DynamicPremises S A V cfg C K) (hM : M ∈ C.supports)
    (r : (WSys (AsChainShape.goldilocks S (fun n => (cfg.policies M n).toFGPolicy)) V).Run)
    (hn : 1 ≤ Fintype.card V) (roots : List Nat) (j : Nat) :
    (AsChainShape.interface S (cfg.policies M)).entryFinalizedTime r roots j <
      ((((AsChainShape.interface S (cfg.policies M)).entryFinalizedEpoch r roots j + 1) *
        K.service.epochDuration : Nat) : Time) * (Model.pubOf r.1).ΔAC := by
  have hE := K.service.epochDuration_pos
  have hΔ : (0 : Time) < (Model.pubOf r.1).ΔAC := (Model.pubOf r.1).ΔAC_pos
  have key : ∀ x : Nat, AsChainShape.blockTime S (cfg.policies M) r x <
      ((((AsChainShape.decoder S (cfg.policies M) r).epochOf
        ((AsChainShape.decoder S (cfg.policies M) r).slot x) + 1) *
          K.service.epochDuration : Nat) : Time) * (Model.pubOf r.1).ΔAC := by
    intro x
    rw [AsChainShape.blockTime, dite_eq_left hn]
    generalize (AsChainShape.decoder S (cfg.policies M) r).slot x = s
    change _ < ((((cfg.policies M (Fintype.card V)).epochOf s + 1) * _ : Nat) : Time) * _
    rw [H.epoch M hM s]
    have hhi : 4 * s < (4 * s / K.service.epochDuration + 1) * K.service.epochDuration := by
      rw [Nat.add_mul, one_mul, Nat.mul_comm (4 * s / _)]
      have h₁ := Nat.div_add_mod (4 * s) K.service.epochDuration
      have h₂ := Nat.mod_lt (4 * s) hE
      omega
    have hslot : (S.params (Model.pubOf r.1) hn).toParams.slotTime s =
        (((4 * s : Nat) : Time)) * (Model.pubOf r.1).ΔAC := by
      change 4 * (Model.pubOf r.1).ΔAC * (s : Time) = _
      push_cast; ring
    rw [hslot]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast hhi) hΔ
  exact key _

/-- A governing chain is the stored ancestry of one of the reader's blocks. -/
private theorem governing_chain_stored (P : ∀ n, PolicyConfig n)
    (r : (WSys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hn : 1 ≤ Fintype.card V) (v : V) (i : Nat) (s : Valset.Source V)
    (hs : s ∈ (AsChainShape.interface S P).governing r v i) :
    ∃ root, s.chain =
      ((stateAt S (fun n => (P n).toFGPolicy) r.2 hn v i).fg.chains root).map (·.root) := by
  change s ∈ AsChainShape.governing S (fun n => (P n).toFGPolicy) r v i at hs
  simp only [AsChainShape.governing, dite_eq_left hn] at hs
  obtain ⟨p, -, rfl⟩ := hs
  exact ⟨_, List.map_map⟩

/-- Every governing log is ordered by epoch. -/
private theorem governing_log_ordered (H : DynamicPremises S A V cfg C K)
    (hM : M ∈ C.supports)
    (r : (WSys (AsChainShape.goldilocks S (fun n => (cfg.policies M n).toFGPolicy)) V).Run)
    (hn : 1 ≤ Fintype.card V) (hv : r.2.ExecutionValid) (hcol : ¬ r.2.HashCollision)
    (v : V) (i : Nat) (hi : i ≤ r.2.events.length) (s : Valset.Source V)
    (hs : s ∈ (AsChainShape.interface S (cfg.policies M)).governing r v i) :
    Valset.LogOrdered ((AsChainShape.interface S (cfg.policies M)).commitLog r s.chain) := by
  obtain ⟨root, hroot⟩ := governing_chain_stored S (cfg.policies M) r hn v i s hs
  have hs' := Simulation.engine_reachable S (fun n => (cfg.policies M n).toFGPolicy) r.2 hn v i
  have ordered := (Binding.replay_epochs_ordered
    (S.params (Model.pubOf r.1) hn).toParams.fg (cfg.policies M _).toFGPolicy
    (Binding.epoch_mono S A cfg C K H M hM) (Store.chains_replay hs' root)).1
  change (s.chain.flatMap (AsChainShape.decoder S (cfg.policies M) r).entries).Pairwise _
  rw [hroot, ← Binding.stored_log_clean S (cfg.policies M) r hn hv hcol v i hi root]
  exact ordered

/-! ### Assembly -/

/-- **Adoption from handoff windows.** A time-indexed handoff window narrower than the handoff
interval with latency at most it, and faithful stamps on clean runs, give Adoption at every
supported policy. -/
theorem adoption_of_window (H : DynamicPremises S A V cfg C K) (hM : M ∈ C.supports)
    (W R : K.toCapabilityContract.base.Idx → Nat)
    (hW : ∀ idx, W idx < K.service.handoffInterval idx)
    (hR : ∀ idx, R idx ≤ K.service.handoffInterval idx)
    (hwin : Valset.HandoffWindow (WSys ((AsChainShape.dynamicAdapter S cfg C).shape M) V)
      ((AsChainShape.dynamicAdapter S cfg C).interface M)
      (shapeProgress (Shape.unweighted ((AsChainShape.dynamicAdapter S cfg C).shape M)) V)
      K.toCapabilityContract.base W R)
    (hst : ∀ r : (WSys ((AsChainShape.dynamicAdapter S cfg C).shape M) V).Run,
      r.2.ExecutionValid → ¬ r.2.HashCollision →
      Valset.FaithfulStamps (WSys ((AsChainShape.dynamicAdapter S cfg C).shape M) V)
        ((AsChainShape.dynamicAdapter S cfg C).interface M) K.service r) :
    Valset.Adoption (WSys ((AsChainShape.dynamicAdapter S cfg C).shape M) V) M (C.serves M hM)
      ((AsChainShape.dynamicAdapter S cfg C).interface M)
      (shapeProgress (Shape.unweighted ((AsChainShape.dynamicAdapter S cfg C).shape M)) V)
      K.toCapabilityContract.base K.service := by
  intro g hg idx gst r hval hA
  have hgF : g = Out.finalized :=
    (Option.some.inj (show (some Out.finalized : Option Out) = some g from hg)).symm
  subst hgF
  rcases (Valset.handoffWindow_iff _ _ _ _ _ _).mp hwin _ hg idx gst r hval hA with hw | hexc
  swap
  · exact Or.inr hexc
  by_cases hcol : r.2.HashCollision
  · exact Or.inr hcol
  refine Or.inl ?_
  have hv : r.2.ExecutionValid := hval
  intro pre x t k hdue v i hi hready hdl s hs
  obtain ⟨hk, hfresh, u, hu, hpu⟩ := hdue
  have hvh : r.2.point.HonestAt v (r.2.cutTime i) := hready.1
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  have hΔ : (0 : Time) < (Model.pubOf r.1).ΔAC := (Model.pubOf r.1).ΔAC_pos
  have hE := K.service.epochDuration_pos
  have h3 : K.service.adoptionHandoffs = 3 :=
    le_antisymm K.service.adoptionHandoffs_le_three K.service.adoptionHandoffs_ge_three
  set Δ : Time := (Model.pubOf r.1).ΔAC with hΔdef
  set E := K.service.epochDuration with hEdef
  set Hh := K.service.handoffInterval idx with hHh
  set bD := (C.serves M hM).baseDelay with hbD
  set stable := max (r.2.cutTime k)
    ((WSys ((AsChainShape.dynamicAdapter S cfg C).shape M) V).heal K.toCapabilityContract.base
      .final idx gst r) with hstable
  set t₁ : Time := stable + ((bD * E + E : Nat) : Time) * Δ with ht₁
  have hcD : (0 : Time) ≤ (WSys ((AsChainShape.dynamicAdapter S cfg C).shape M) V).cDur
      K.toCapabilityContract.base r := mul_nonneg (by positivity) hΔ.le
  have hdl0 : stable + ((bD * E + E + K.service.adoptionHandoffs * Hh : Nat) : Time) * Δ +
      (WSys ((AsChainShape.dynamicAdapter S cfg C).shape M) V).cDur
        K.toCapabilityContract.base r ≤ r.2.cutTime i := hdl
  rw [h3] at hdl0
  have hdl' : stable + ((bD * E + E + 3 * Hh : Nat) : Time) * Δ ≤ r.2.cutTime i := by
    linarith only [hdl0, hcD]
  have hHΔ : (0 : Time) ≤ (Hh : Time) * Δ := mul_nonneg (by positivity) hΔ.le
  have hbase : (0 : Time) ≤ ((bD * E + E : Nat) : Time) * Δ := mul_nonneg (by positivity) hΔ.le
  have hsplit3 : ((bD * E + E + 3 * Hh : Nat) : Time) * Δ =
      ((bD * E + E : Nat) : Time) * Δ + 3 * ((Hh : Time) * Δ) := by push_cast; ring
  rw [hsplit3] at hdl'
  have hRΔ : (R idx : Time) * Δ ≤ (Hh : Time) * Δ :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hR idx) hΔ.le
  have hWΔ : (W idx : Time) * Δ < (Hh : Time) * Δ :=
    mul_lt_mul_of_pos_right (by exact_mod_cast hW idx) hΔ
  have hheal : (WSys ((AsChainShape.dynamicAdapter S cfg C).shape M) V).heal
      K.toCapabilityContract.base .final idx gst r ≤ stable := le_max_right _ _
  have window := fun (j : Nat) (hj : j ≤ 2) =>
    hw (t₁ + (j : Time) * ((Hh : Time) * Δ)) v i hi
      (by have : (0 : Time) ≤ (j : Time) * ((Hh : Time) * Δ) := by positivity
          linarith only [hheal, hbase, this])
      (by change t₁ + (j : Time) * ((Hh : Time) * Δ) + (R idx : Time) * Δ ≤ r.2.cutTime i
          have : (j : Time) ≤ 2 := by exact_mod_cast hj
          have hm := mul_le_mul_of_nonneg_right this hHΔ
          linarith only [hdl', hRΔ, hm])
      hready
  have window' : ∀ j : Nat, j ≤ 2 → ∃ (pj : Valset.CommittedLog) (aj bj : Nat)
      (qj : Valset.CommittedLog),
      (AsChainShape.interface S (cfg.policies M)).finalLog r Out.finalized v i =
        pj ++ Valset.Entry.handoff aj bj :: qj ∧
      t₁ + (j : Time) * ((Hh : Time) * Δ) ≤
        (AsChainShape.interface S (cfg.policies M)).entryTime r
          ((AsChainShape.interface S (cfg.policies M)).readChain r Out.finalized v i) pj.length ∧
      (AsChainShape.interface S (cfg.policies M)).entryTime r
          ((AsChainShape.interface S (cfg.policies M)).readChain r Out.finalized v i) pj.length ≤
        t₁ + (j : Time) * ((Hh : Time) * Δ) + (W idx : Time) * Δ ∧
      bj = (AsChainShape.interface S (cfg.policies M)).entryFinalizedEpoch r
          ((AsChainShape.interface S (cfg.policies M)).readChain r Out.finalized v i) pj.length ∧
      t₁ + (j : Time) * ((Hh : Time) * Δ) ≤
        (AsChainShape.interface S (cfg.policies M)).entryFinalizedTime r
          ((AsChainShape.interface S (cfg.policies M)).readChain r Out.finalized v i) pj.length :=
    window
  obtain ⟨p₁, a₁, b₁, q₁, hs₁, hτ₁, hτ₁', hf₁, hφ₁⟩ := window' 0 (by omega)
  obtain ⟨p₂, a₂, b₂, q₂, hs₂, hτ₂, hτ₂', hf₂, hφ₂⟩ := window' 1 (by omega)
  obtain ⟨p₃, a₃, b₃, q₃, hs₃, hτ₃, hτ₃', hf₃, hφ₃⟩ := window' 2 (by omega)
  -- the request's own clock in the honest final log at `k`
  obtain ⟨restu, hLu⟩ := hpu
  have hsu : (AsChainShape.interface S (cfg.policies M)).finalLog r Out.finalized u k =
      pre ++ Valset.Entry.request x t :: restu := by
    have h : (AsChainShape.interface S (cfg.policies M)).finalLog r Out.finalized u k =
        pre ++ [Valset.Entry.request x t] ++ restu := hLu.symm
    simpa using h
  obtain ⟨hreqlo₀, -, hreqcut₀, -, hthru⟩ :=
    hst r hv hcol Out.finalized u k hk hu pre _ restu hsu
  have hreqlo : ((t * E : Nat) : Time) * Δ ≤ (AsChainShape.interface S (cfg.policies M)).entryTime
      r ((AsChainShape.interface S (cfg.policies M)).readChain r Out.finalized u k)
      pre.length := hreqlo₀
  have hreqcut : (AsChainShape.interface S (cfg.policies M)).entryTime
      r ((AsChainShape.interface S (cfg.policies M)).readChain r Out.finalized u k)
      pre.length ≤ r.2.cutTime k := hreqcut₀
  have hlow : (((t + bD + 1) * E : Nat) : Time) * Δ ≤ t₁ := by
    have e : (((t + bD + 1) * E : Nat) : Time) * Δ =
        ((t * E : Nat) : Time) * Δ + ((bD * E + E : Nat) : Time) * Δ := by push_cast; ring
    have hks : r.2.cutTime k ≤ stable := le_max_left _ _
    rw [e]
    linarith only [hreqlo, hreqcut, hks]
  -- each window's marker is stamped past the request's delay
  have bounds : ∀ (j : Nat) (pj qj : Valset.CommittedLog) (aj bj : Nat),
      (AsChainShape.interface S (cfg.policies M)).finalLog r Out.finalized v i =
        pj ++ .handoff aj bj :: qj →
      t₁ + (j : Time) * ((Hh : Time) * Δ) ≤
        (AsChainShape.interface S (cfg.policies M)).entryTime r
          ((AsChainShape.interface S (cfg.policies M)).readChain r Out.finalized v i)
          pj.length →
      bj = (AsChainShape.interface S (cfg.policies M)).entryFinalizedEpoch r
          ((AsChainShape.interface S (cfg.policies M)).readChain r Out.finalized v i)
          pj.length →
      t₁ + (j : Time) * ((Hh : Time) * Δ) ≤
        (AsChainShape.interface S (cfg.policies M)).entryFinalizedTime r
          ((AsChainShape.interface S (cfg.policies M)).readChain r Out.finalized v i)
          pj.length →
      t + bD + 1 ≤ aj ∧ t + bD + 1 ≤ bj := by
    intro j pj qj aj bj hsj hτ hfj hφ
    have hj0 : (0 : Time) ≤ (j : Time) * ((Hh : Time) * Δ) := by positivity
    obtain ⟨-, hhi₀, -, -, -⟩ := hst r hv hcol Out.finalized v i hi hvh pj _ qj hsj
    have hhi : (AsChainShape.interface S (cfg.policies M)).entryTime r
        ((AsChainShape.interface S (cfg.policies M)).readChain r Out.finalized v i) pj.length <
        (((aj + 1) * E : Nat) : Time) * Δ := hhi₀
    have hclock := entryFinalized_clock S A cfg C K M H hM r hn
      ((AsChainShape.interface S (cfg.policies M)).readChain r Out.finalized v i) pj.length
    rw [← hfj] at hclock
    exact ⟨epoch_ge hΔ (by linarith only [hlow, hτ, hj0]) hhi,
      epoch_ge hΔ (by linarith only [hlow, hφ, hj0]) hclock⟩
  obtain ⟨ha₁, hb₁⟩ := bounds 0 p₁ q₁ a₁ b₁ hs₁ hτ₁ hf₁ hφ₁
  obtain ⟨ha₂, hb₂⟩ := bounds 1 p₂ q₂ a₂ b₂ hs₂ hτ₂ hf₂ hφ₂
  obtain ⟨ha₃, hb₃⟩ := bounds 2 p₃ q₃ a₃ b₃ hs₃ hτ₃ hf₃ hφ₃
  -- the three markers are distinct entries
  have sep : ∀ (pj pj' : Valset.CommittedLog) (j : Nat),
      (AsChainShape.interface S (cfg.policies M)).entryTime r
          ((AsChainShape.interface S (cfg.policies M)).readChain r Out.finalized v i)
          pj.length ≤ t₁ + (j : Time) * ((Hh : Time) * Δ) + (W idx : Time) * Δ →
      t₁ + ((j + 1 : Nat) : Time) * ((Hh : Time) * Δ) ≤
        (AsChainShape.interface S (cfg.policies M)).entryTime r
          ((AsChainShape.interface S (cfg.policies M)).readChain r Out.finalized v i)
          pj'.length →
      pj.length ≠ pj'.length := by
    intro pj pj' j h h' he
    rw [he] at h
    push_cast at h'
    linarith only [h, h', hWΔ]
  have hn₁₂ := sep p₁ p₂ 0 hτ₁' (by push_cast at hτ₂ ⊢; linarith only [hτ₂])
  have hn₂₃ := sep p₂ p₃ 1 hτ₂' (by push_cast at hτ₃ ⊢; linarith only [hτ₃])
  have hn₁₃ : p₁.length ≠ p₃.length := by
    intro he
    rw [he] at hτ₁'
    push_cast at hτ₁' hτ₃
    linarith only [hτ₁', hτ₃, hWΔ, hHΔ]
  have hidx : ∀ (pj qj : Valset.CommittedLog) (aj bj : Nat),
      (AsChainShape.interface S (cfg.policies M)).finalLog r Out.finalized v i =
        pj ++ .handoff aj bj :: qj →
      ((AsChainShape.interface S (cfg.policies M)).finalLog r Out.finalized v i)[pj.length]? =
        some (.handoff aj bj) := by
    intro pj qj aj bj h
    rw [h, List.getElem?_append_right le_rfl, Nat.sub_self]
    rfl
  -- the request precedes the markers in the reader's final log
  have hcmp := final_reads_comparable S (cfg.policies M) r u v k i hk hi hv hcol hu hvh hA.2.1
  have hpv : (pre ++ [Valset.Entry.request x t]).IsPrefix
      ((AsChainShape.interface S (cfg.policies M)).finalLog r Out.finalized v i) := by
    rcases hcmp with h | h
    · exact (show (pre ++ [Valset.Entry.request x t]).IsPrefix
        ((AsChainShape.interface S (cfg.policies M)).finalLog r Out.finalized u k)
          from ⟨restu, hLu⟩).trans (prefix_flatMap _ h)
    · have h' := prefix_flatMap (AsChainShape.decoder S (cfg.policies M) r).entries h
      by_cases hlen : (pre ++ [Valset.Entry.request x t]).length ≤
          ((AsChainShape.interface S (cfg.policies M)).finalLog r Out.finalized v i).length
      · exact List.prefix_of_prefix_length_le ⟨restu, hLu⟩ h' hlen
      · exfalso
        have hlt : p₁.length <
            ((AsChainShape.interface S (cfg.policies M)).finalLog r Out.finalized v i).length :=
          (List.getElem?_eq_some_iff.mp (hidx p₁ q₁ a₁ b₁ hs₁)).1
        have hu' := prefix_getElem? h' (hidx p₁ q₁ a₁ b₁ hs₁)
        have := marker_after hsu hthru hu' (by omega)
        simp only [List.length_append, List.length_singleton] at hlen
        omega
  obtain ⟨restv, hLv⟩ := hpv
  have hsv : (AsChainShape.interface S (cfg.policies M)).finalLog r Out.finalized v i =
      pre ++ Valset.Entry.request x t :: restv := by simpa using hLv.symm
  obtain ⟨-, -, -, -, hthrv⟩ := hst r hv hcol Out.finalized v i hi hvh pre _ restv hsv
  have hafter := fun (pj qj : Valset.CommittedLog) (aj bj : Nat) (h) (ha : t + bD + 1 ≤ aj) =>
    marker_after (pre := pre) (rest := restv) hsv hthrv (hidx pj qj aj bj h) (by omega)
  have hg₁ := hafter p₁ q₁ a₁ b₁ hs₁ ha₁
  have hg₂ := hafter p₂ q₂ a₂ b₂ hs₂ ha₂
  have hg₃ := hafter p₃ q₃ a₃ b₃ hs₃ ha₃
  -- the governing log extends the final read
  have hLvL := prefix_flatMap (AsChainShape.decoder S (cfg.policies M) r).entries
    (readChain_final_prefix_adopted S (cfg.policies M) r v i s hs)
  obtain ⟨restL, hL⟩ := (show (pre ++ [Valset.Entry.request x t]).IsPrefix
    ((AsChainShape.interface S (cfg.policies M)).finalLog r Out.finalized v i)
      from ⟨restv, hLv⟩).trans hLvL
  have hrest : ∀ (pj qj : Valset.CommittedLog) (aj bj : Nat),
      (AsChainShape.interface S (cfg.policies M)).finalLog r Out.finalized v i =
        pj ++ .handoff aj bj :: qj → pre.length < pj.length →
      restL[pj.length - (pre.length + 1)]? = some (.handoff aj bj) := by
    intro pj qj aj bj h hg
    have hLg := prefix_getElem? hLvL (hidx pj qj aj bj h)
    change (s.chain.flatMap (AsChainShape.decoder S (cfg.policies M) r).entries)[pj.length]? = _
      at hLg
    rw [← hL, List.getElem?_append_right (by simp; omega)] at hLg
    simpa using hLg
  obtain ⟨m₁, e₁, m₂, e₂, m₃, e₃, tail, hsplit, ⟨c₁, d₁, rfl, hc₁, hd₁⟩, ⟨c₂, d₂, rfl, -, -⟩,
      ⟨c₃, d₃, rfl, -, -⟩⟩ :=
    split_three_of_ne (fun e => ∃ c d, e = Valset.Entry.handoff c d ∧ t + bD ≤ c ∧ t + bD ≤ d)
      restL (a := p₁.length - (pre.length + 1)) (b := p₂.length - (pre.length + 1))
      (c := p₃.length - (pre.length + 1)) (by omega) (by omega) (by omega)
      (hrest p₁ q₁ a₁ b₁ hs₁ hg₁) (hrest p₂ q₂ a₂ b₂ hs₂ hg₂) (hrest p₃ q₃ a₃ b₃ hs₃ hg₃)
      ⟨a₁, b₁, rfl, by omega, by omega⟩ ⟨a₂, b₂, rfl, by omega, by omega⟩
      ⟨a₃, b₃, rfl, by omega, by omega⟩
  have hLeq : s.chain.flatMap (AsChainShape.decoder S (cfg.policies M) r).entries =
      pre ++ [Valset.Entry.request x t] ++ m₁ ++ [.handoff c₁ d₁] ++ m₂ ++ [.handoff c₂ d₂] ++
        m₃ ++ [.handoff c₃ d₃] ++ tail := by
    rw [← hL, hsplit]; simp
  obtain ⟨B⟩ := K.serviceBinding V C H.advertisement M hM
  have hord₀ := governing_log_ordered S A cfg C K M H hM r hn hv hcol v i hi s hs
  have hord : Valset.LogOrdered
      (s.chain.flatMap (AsChainShape.decoder S (cfg.policies M) r).entries) := hord₀
  rw [hLeq] at hord
  have hinst := ((Binding.bind_clean S A V cfg C K H.advertisement M hM r hv hcol v i hi
    hvh).2.1 s hs).2.1
  have hmem : s.log ∈ (M.installedPair
      (s.chain.flatMap (AsChainShape.decoder S (cfg.policies M) r).entries)).logs := hinst
  rw [B.installedPairExact, hLeq] at hmem
  have hres := Valset.processed_of_markers B hfresh hord (by omega) (by omega) s.log hmem
  change _ ∧ (_ ∨ Valset.Processed M (C.serves M hM) pre x t s.log
    (s.chain.flatMap (AsChainShape.decoder S (cfg.policies M) r).entries))
  rw [hLeq]
  exact hres

/-- **Adoption from on-chain fresh finality**, the open input shared with handoff liveness:
with the fresh-final lag `D` and reader latency `R` inside the handoff bound, Adoption holds
at every supported policy. -/
theorem adoption_of_fresh_final (D R : {X : ℕ+ // DeepAdmits S A X} → Nat)
    (hF : OnChainFreshFinal S A V cfg C K D R)
    (hD : ∀ idx, 2 * D idx < handoffBound S A idx)
    (hb : ∀ idx, D idx + R idx ≤ handoffBound S A idx)
    (H : DynamicPremises S A V cfg C K) (hM : M ∈ C.supports) :
    Valset.Adoption (WSys ((AsChainShape.dynamicAdapter S cfg C).shape M) V) M (C.serves M hM)
      ((AsChainShape.dynamicAdapter S cfg C).interface M)
      (shapeProgress (Shape.unweighted ((AsChainShape.dynamicAdapter S cfg C).shape M)) V)
      K.toCapabilityContract.base K.service :=
  adoption_of_window S A cfg C K M H hM (fun idx => 2 * D idx) (fun idx => D idx + R idx)
    (fun idx => (hD idx).trans_le (H.handoff idx)) (fun idx => (hb idx).trans (H.handoff idx))
    (handoff_window_of_fresh_final D R hF H M hM)
    (fun r hv hcol => Binding.faithful_stamps S A cfg C K H M hM r hv hcol)

end Consensus.Goldilocks.Dynasty

end
