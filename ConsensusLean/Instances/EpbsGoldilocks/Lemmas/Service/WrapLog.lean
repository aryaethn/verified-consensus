module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.SeenLog
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.ItemLog
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.NetService
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Forwarding

public section

/-! # New block wrappers are logged acceptances that nest their parent's wrapper

A node queues a signed `forward` wrapper for every block it accepts from a processed item object
(`queueAccepted`), only when it holds its own wrapper of the block's non-genesis parent; the new
wrapper carries that parent wrapper and the processed object. So every wrapper a handler adds is
for a block whose acceptance is in the handler's call log, carries the item object that names
the block, and carries a wrapper of the parent that is in the node's wrapper map (`WrapNew`).
Stock Goldilocks forwards the same nested wrappers (its `forwardAtAcceptance`). -/

namespace Consensus.EpbsGoldilocks.CallLog

open Family Wire

variable {ep : EpbsParams} {p : Model.Public}

/-- `o` is a proposer-signed item object passing its own checks and naming the block `A` with its
digest by `hash`. -/
def ItemOf (hash : Item p.n → Nat) (o : Object p.n) (A : Beacon p.n) : Prop :=
  ∃ i key s, o.msg = .item i ∧ o.auth = .signed key (.proposer s) ∧ ItemCheck o i key s ∧
    i.beacon ep.genesisRoot (hash i) key = A

theorem itemOf_iff (hash : Item p.n → Nat) (o : Object p.n) (A : Beacon p.n) :
    ItemOf (ep := ep) hash o A ↔
      ∃ i key s, o.msg = .item i ∧ o.auth = .signed key (.proposer s) ∧ ItemCheck o i key s ∧
        i.beacon ep.genesisRoot (hash i) key = A := Iff.rfl

variable {hash : Item p.n → Nat}

/-- The wrapper entry `e` of `U`: for a block `A` accepted in `log`, a signed `forward` wrapper
carrying an item object naming `A` and a wrapper, in `U`'s map, of `A`'s non-genesis parent. -/
def WrapEntry (hash : Item p.n → Nat) (L U : Local ep p) (log : List (LogEntry (params L)))
    (e : Nat × Object p.n) : Prop :=
  ∃ A : Beacon p.n, A.root = e.1 ∧ (∃ le ∈ log, le.cut = .fg (.block A true)) ∧
    ∃ t parts, e.2 = .mk (.signed U.key .localDuty) (.data (.forward t)) parts ∧
      (∃ o ∈ parts, ItemOf (ep := ep) hash o A) ∧
      ∀ ρ, A.parent = some ρ → ρ ≠ ep.genesisRoot → ∃ W ∈ parts, (ρ, W) ∈ U.wrappers

theorem wrapEntry_iff (hash : Item p.n → Nat) (L U : Local ep p)
    (log : List (LogEntry (params L))) (e) :
    WrapEntry hash L U log e ↔ ∃ A : Beacon p.n, A.root = e.1 ∧
      (∃ le ∈ log, le.cut = .fg (.block A true)) ∧
      ∃ t parts, e.2 = .mk (.signed U.key .localDuty) (.data (.forward t)) parts ∧
        (∃ o ∈ parts, ItemOf (ep := ep) hash o A) ∧
        ∀ ρ, A.parent = some ρ → ρ ≠ ep.genesisRoot → ∃ W ∈ parts, (ρ, W) ∈ U.wrappers :=
  Iff.rfl

/-- `U`'s wrapper map extends `L`'s, with the same key, and every new entry is a `WrapEntry`. -/
def WrapNew (hash : Item p.n → Nat) (L U : Local ep p) (log : List (LogEntry (params L))) :
    Prop :=
  L.wrappers ⊆ U.wrappers ∧ U.key = L.key ∧
    ∀ e ∈ U.wrappers, e ∉ L.wrappers → WrapEntry hash L U log e

theorem wrapNew_iff (hash : Item p.n → Nat) (L U : Local ep p)
    (log : List (LogEntry (params L))) :
    WrapNew hash L U log ↔ L.wrappers ⊆ U.wrappers ∧ U.key = L.key ∧
      ∀ e ∈ U.wrappers, e ∉ L.wrappers → WrapEntry hash L U log e := Iff.rfl

theorem WrapEntry.mono {L U U' : Local ep p} {log log' : List (LogEntry (params L))} {e}
    (h : WrapEntry hash L U log e) (hw : U.wrappers ⊆ U'.wrappers) (hk : U'.key = U.key)
    (hl : log ⊆ log') : WrapEntry hash L U' log' e := by
  obtain ⟨A, hr, ⟨le, hle, hc⟩, t, parts, he, ho, hp⟩ := h
  exact ⟨A, hr, ⟨le, hl hle, hc⟩, t, parts, hk ▸ he, ho,
    fun ρ h1 h2 => (hp ρ h1 h2).imp fun W hW => ⟨hW.1, hw hW.2⟩⟩

theorem WrapNew.of_eq {L U : Local ep p} (hw : U.wrappers = L.wrappers) (hk : U.key = L.key)
    (log : List (LogEntry (params L))) : WrapNew hash L U log :=
  ⟨hw ▸ List.Subset.refl _, hk, fun _ he hn => absurd (hw ▸ he) hn⟩

theorem WrapNew.refl (L : Local ep p) (log : List (LogEntry (params L))) : WrapNew hash L L log :=
  .of_eq rfl rfl log

theorem WrapNew.trans {L M U : Local ep p} {l₁ l₂ : List (LogEntry (params L))}
    (h₁ : WrapNew hash L M l₁) (h₂ : WrapNew hash M U l₂) : WrapNew hash L U (l₁ ++ l₂) := by
  refine ⟨fun x hx => h₂.1 (h₁.1 hx), h₂.2.1.trans h₁.2.1, fun e he hn => ?_⟩
  by_cases hM : e ∈ M.wrappers
  · exact (h₁.2.2 e hM hn).mono h₂.1 h₂.2.1 (List.subset_append_left _ _)
  · obtain ⟨A, hr, ⟨le, hle, hc⟩, t, parts, he', ho, hp⟩ := h₂.2.2 e he hM
    exact ⟨A, hr, ⟨le, List.mem_append_right _ hle, hc⟩, t, parts, he', ho, hp⟩

theorem WrapNew.mono {L U : Local ep p} {l l' : List (LogEntry (params L))}
    (h : WrapNew hash L U l) (hl : l ⊆ l') : WrapNew hash L U l' :=
  ⟨h.1, h.2.1, fun e he hn => (h.2.2 e he hn).mono (List.Subset.refl _) rfl hl⟩

theorem WrapNew.pre {L L' U : Local ep p} (hw : L'.wrappers = L.wrappers) (hk : L'.key = L.key)
    {log : List (LogEntry (params L))} (h : WrapNew hash L' U log) : WrapNew hash L U log :=
  ⟨hw ▸ h.1, h.2.1.trans hk, fun e he hn => by
    obtain ⟨A, hr, hl, t, parts, he', ho, hp⟩ := h.2.2 e he (hw ▸ hn)
    exact ⟨A, hr, hl, t, parts, he', ho, hp⟩⟩

theorem WrapNew.post {L U U' : Local ep p} {log : List (LogEntry (params L))}
    (h : WrapNew hash L U log) (hw : U'.wrappers = U.wrappers) (hk : U'.key = U.key) :
    WrapNew hash L U' log :=
  ⟨hw ▸ h.1, hk.trans h.2.1, fun e he hn =>
    (h.2.2 e (hw ▸ he) hn).mono (hw ▸ List.Subset.refl _) hk (List.Subset.refl _)⟩

theorem WrapNew.ite {L : Local ep p} {c : Prop} [Decidable c]
    {a b : Local ep p × List (LogEntry (params L))} (ha : WrapNew hash L a.1 a.2)
    (hb : WrapNew hash L b.1 b.2) :
    WrapNew hash L (if c then a else b).1 (if c then a else b).2 := by
  split <;> assumption

private theorem lookup_mem_self {β : Type} :
    ∀ (l : List (Nat × β)) {a : Nat} {b : β}, l.lookup a = some b → (a, b) ∈ l
  | [], _, _, h => by cases h
  | (k, v) :: l, a, b, h => by
    simp only [List.lookup] at h
    split at h
    · rename_i hk
      cases h
      have : a = k := by simpa using hk
      subst this
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookup_mem_self l h)

/-- Queueing wrappers for accepted blocks of the processed object `o`. -/
private theorem foldl_queueAccepted (L : Local ep p) (o : Object p.n) (acc : List (Beacon p.n))
    (W : List (Nat × Object p.n) × List (Forward p.n)) :
    W.1 ⊆ (acc.foldl (queueAccepted L o) W).1 ∧
      ∀ e ∈ (acc.foldl (queueAccepted L o) W).1, e ∉ W.1 → ∃ A ∈ acc, A.root = e.1 ∧
        ∃ parts, e.2 = .mk (.signed L.key .localDuty) (.data (.forward L.time)) parts ∧
          o ∈ parts ∧ ∀ ρ, A.parent = some ρ → ρ ≠ ep.genesisRoot →
            ∃ X ∈ parts, (ρ, X) ∈ (acc.foldl (queueAccepted L o) W).1 := by
  classical
  induction acc generalizing W with
  | nil => exact ⟨List.Subset.refl _, fun e he hn => absurd he hn⟩
  | cons B acc ih =>
    simp only [List.foldl_cons]
    obtain ⟨ih₁, ih₂⟩ := ih (queueAccepted L o W B)
    have step : W.1 ⊆ (queueAccepted L o W B).1 ∧
        ∀ e ∈ (queueAccepted L o W B).1, e ∉ W.1 → e.1 = B.root ∧
          ∃ parts, e.2 = .mk (.signed L.key .localDuty) (.data (.forward L.time)) parts ∧
            o ∈ parts ∧ ∀ ρ, B.parent = some ρ → ρ ≠ ep.genesisRoot →
              ∃ X ∈ parts, (ρ, X) ∈ W.1 := by
      unfold queueAccepted
      dsimp only
      split
      · exact ⟨List.Subset.refl _, fun e he hn => absurd he hn⟩
      · rename_i q hq
        refine ⟨fun x hx => List.mem_cons_of_mem _ hx, fun e he hn => ?_⟩
        rcases List.mem_cons.mp he with rfl | he
        · refine ⟨rfl, _, rfl, List.mem_append_right _ List.mem_cons_self, fun ρ hρ hg => ?_⟩
          rw [hρ] at hq
          simp only [hg, ite_false] at hq
          obtain ⟨X, hl, rfl⟩ := Option.map_eq_some_iff.mp hq
          exact ⟨X, List.mem_append_left _ (by simp), lookup_mem_self _ hl⟩
        · exact absurd he hn
    refine ⟨fun x hx => ih₁ (step.1 hx), fun e he hn => ?_⟩
    by_cases hq : e ∈ (queueAccepted L o W B).1
    · obtain ⟨hr, parts, he', ho, hp⟩ := step.2 e hq hn
      exact ⟨B, List.mem_cons_self, hr.symm, parts, he', ho,
        fun ρ h1 h2 => (hp ρ h1 h2).imp fun X hX => ⟨hX.1, ih₁ (step.1 hX.2)⟩⟩
    · obtain ⟨A, hA, rest⟩ := ih₂ e he hq
      exact ⟨A, List.mem_cons_of_mem _ hA, rest⟩

/-- **Publishing a handler call's result** adds wrappers only for its accepted blocks, each named
by the processed object. -/
theorem publish_wrapNew (L : Local ep p) (origin : Option (Object p.n))
    (r : Goldilocks.NodeState (epbsAC (params L)) × List (Goldilocks.Cut (epbsAC (params L))))
    (o' : Origin p.n)
    (hB : ∀ o B, origin = some o → .fg (.block B true) ∈ r.2 → ItemOf (ep := ep) hash o B) :
    WrapNew hash L (publish L origin r) (entries L o' r) := by
  classical
  cases origin with
  | none => exact WrapNew.of_eq rfl rfl _
  | some o =>
    let acc : List (Beacon p.n) := r.2.filterMap fun c => match c with
      | .fg (.block B true) => some B
      | _ => none
    have hacc : ∀ B ∈ acc, .fg (.block B true) ∈ r.2 := by
      intro B hB'
      obtain ⟨c, hc, hcB⟩ := List.mem_filterMap.mp hB'
      cases c with
      | ac l => simp at hcB
      | fg l =>
        cases l with
        | block C b =>
          cases b with
          | false => simp at hcB
          | true =>
            obtain rfl : C = B := Option.some.inj hcB
            exact hc
        | attestation a => simp at hcB
        | attest C s => simp at hcB
    obtain ⟨h₁, h₂⟩ := foldl_queueAccepted L o acc (L.wrappers, L.forwards)
    refine ⟨h₁, rfl, fun e he hn => ?_⟩
    obtain ⟨A, hA, hr, parts, he', ho, hp⟩ := h₂ e he hn
    have hAr := hacc A hA
    exact ⟨A, hr, ⟨_, List.mem_map_of_mem hAr, rfl⟩, L.time, parts, he',
      ⟨o, ho, hB o A rfl hAr⟩, hp⟩

private theorem onBlock_accepted {sp : Goldilocks.AC.ACParams} (k : Fin sp.n)
    (st : Goldilocks.NodeState (epbsAC sp)) (t : Time) (B C : Beacon sp.n)
    (h : Goldilocks.Cut.fg (.block C true) ∈ (Goldilocks.Node.onBlock k st t B).2) : C = B := by
  unfold Goldilocks.Node.onBlock at h
  split at h
  · cases h
  split at h
  · rcases List.mem_singleton.mp h with h
    injection h with h
    injection h with _ h
  · rcases List.mem_cons.mp h with h | h
    · injection h with h
      injection h
    all_goals simp [Goldilocks.Node.acCall] at h

private theorem onMessage_noBlock {sp : Goldilocks.AC.ACParams} (k : Fin sp.n)
    (st : Goldilocks.NodeState (epbsAC sp)) (t : Time) (m) (C : Beacon sp.n) :
    Goldilocks.Cut.fg (.block C true) ∉ (Goldilocks.Node.onMessage k st t m).2 := by
  simp [Goldilocks.Node.onMessage, Goldilocks.Node.acCall]

open Classical in
/-- Ingesting, for any `hash` agreeing with the digests `ds` lists for `o`'s item. -/
theorem ingestLog_wrapNew_of (L : Local ep p) (o : Object p.n) (ds : List (Item p.n × Nat))
    (origin : Origin p.n) (hds : ∀ i dg, o.msg = .item i → ds.lookup i = some dg → dg = hash i) :
    WrapNew hash L (ingestLog L o ds origin).1 (ingestLog L o ds origin).2 := by
  classical
  unfold ingestLog
  by_cases fwd : Forwarding o
  · simp only [fwd, ite_true]; exact WrapNew.refl L _
  by_cases seen : o ∈ L.seen
  · simp only [fwd, seen, ite_true, ite_false]; exact WrapNew.refl L _
  by_cases fut : futureSlot L o
  · simp only [fwd, seen, fut, ite_true, ite_false]; exact WrapNew.refl L _
  by_cases dep : missingDependency L o
  · simp only [fwd, seen, fut, dep, ite_true, ite_false]; exact WrapNew.of_eq rfl rfl _
  simp only [fwd, seen, fut, dep, ite_false]
  split
  · rename_i m _
    split
    · refine WrapNew.pre ?_ ?_ (publish_wrapNew _ _ _ _
        fun o' B _ hB => absurd hB (onMessage_noBlock _ _ _ _ _))
      · rfl
      · rfl
    · exact WrapNew.of_eq rfl rfl _
  · split
    · exact WrapNew.of_eq rfl rfl _
    · exact WrapNew.of_eq rfl rfl _
  · exact WrapNew.of_eq rfl rfl _
  · rename_i i hm
    split
    · rename_i k s dg hauth hlook
      have hdg : dg = hash i := hds i dg hm hlook
      subst hdg
      split
      · rename_i hcond
        have hchk : ItemCheck o i k s := (itemCheck_iff _ _ _ _).mpr
          ⟨hcond.2.1, hcond.2.2.1, hcond.2.2.2.2.1, hcond.2.2.2.2.2⟩
        refine WrapNew.ite ?_ ?_
        · refine WrapNew.post (WrapNew.pre ?_ ?_ (publish_wrapNew _ (some o) _ origin ?_)) rfl rfl
          · rfl
          · rfl
          intro o' C ho hC
          cases ho
          obtain rfl := onBlock_accepted _ _ _ _ _ hC
          exact ⟨i, k, s, hm, hauth, hchk, rfl⟩
        · refine WrapNew.pre ?_ ?_ (publish_wrapNew _ (some o) _ origin ?_)
          · rfl
          · rfl
          intro o' C ho hC
          cases ho
          obtain rfl := onBlock_accepted _ _ _ _ _ hC
          exact ⟨i, k, s, hm, hauth, hchk, rfl⟩
      · exact WrapNew.of_eq rfl rfl _
    · exact WrapNew.refl L _

theorem ingestLog_wrapNew (L : Local ep p) (o : Object p.n) (ds : List (Item p.n × Nat))
    (origin : Origin p.n) (hds : DsFor hash o ds) :
    WrapNew hash L (ingestLog L o ds origin).1 (ingestLog L o ds origin).2 :=
  ingestLog_wrapNew_of L o ds origin fun i _ hm hl =>
    Option.some.inj (hl.symm.trans ((dsFor_iff _ _ _).mp hds i hm))

theorem release_wrappers_key (L : Local ep p) :
    (release L).wrappers = L.wrappers ∧ (release L).key = L.key := by
  unfold release
  dsimp only
  split <;> exact ⟨rfl, rfl⟩

theorem WrapNew.release {L U : Local ep p} {log : List (LogEntry (params L))}
    (h : WrapNew hash L U log) : WrapNew hash L (Family.release U) log :=
  h.post (release_wrappers_key U).1 (release_wrappers_key U).2

theorem retryLog_wrapNew (k : Nat) (L : Local ep p) (h : PendDs hash L) :
    WrapNew hash L (retryLog k L).1 (retryLog k L).2 := by
  classical
  induction k generalizing L with
  | zero => exact WrapNew.refl L _
  | succ k ih =>
    unfold retryLog
    split
    · exact WrapNew.refl L _
    · rename_i e he
      have hmem := List.mem_of_find?_eq_some he
      have hd : DsFor hash e.1 e.2 := (pendDs_iff L).mp h e hmem
      let L₁ : Local ep p := {L with pending := L.pending.erase e}
      have h₁ : PendDs hash L₁ := h.of_sub List.erase_subset
      have h₂ : WrapNew hash L (release (ingestLog L₁ e.1 e.2 (.retry e.1)).1)
          (ingestLog L₁ e.1 e.2 (.retry e.1)).2 :=
        (WrapNew.pre rfl rfl (ingestLog_wrapNew L₁ e.1 e.2 (.retry e.1) hd)).release
      have hp : PendDs hash (release (ingestLog L₁ e.1 e.2 (.retry e.1)).1) := by
        rw [ingestLog_state]; exact (h₁.ingest hd).release
      exact WrapNew.trans h₂ (ih _ hp)

theorem foldLog_wrapNew' {α β : Type} (st : β → Local ep p) (start : β)
    (f : β → α → β × List (LogEntry (params (st start))))
    (hf : ∀ u x, WrapNew hash (st u) (st (f u x).1) (f u x).2)
    (xs : List α) : WrapNew hash (st start) (st (foldLog f start xs).1) (foldLog f start xs).2 := by
  unfold foldLog
  suffices ∀ acc : β × List (LogEntry (params (st start))),
      WrapNew hash (st start) (st acc.1) acc.2 →
      WrapNew hash (st start) (st (xs.foldl (fun r x => let u := f r.1 x; (u.1, r.2 ++ u.2)) acc).1)
        (xs.foldl (fun r x => let u := f r.1 x; (u.1, r.2 ++ u.2)) acc).2 from
    this (start, []) (WrapNew.refl _ [])
  induction xs with
  | nil => intro acc h; exact h
  | cons x xs ih =>
    intro acc h
    exact ih _ (WrapNew.trans h (hf acc.1 x))

theorem processLog_wrapNew (L : Local ep p) (o : Object p.n) (ds) (origin : Origin p.n)
    (hds : ∀ x ∈ o.parts, DsFor hash x ds) (h : PendDs hash L) :
    WrapNew hash L (processLog L o ds origin).1 (processLog L o ds origin).2 := by
  unfold processLog
  have h0 : PendDs hash (noteProposals L o.parts ds) := (pendDs_iff _).mpr ((pendDs_iff L).mp h)
  refine WrapNew.pre (L' := noteProposals L o.parts ds) rfl rfl ?_
  unfold foldLog
  suffices ∀ (ys : List (Object p.n)), (∀ y ∈ ys, y ∈ o.parts) →
      ∀ acc : Local ep p × List (LogEntry (params (noteProposals L o.parts ds))),
      WrapNew hash (noteProposals L o.parts ds) acc.1 acc.2 → PendDs hash acc.1 →
      WrapNew hash (noteProposals L o.parts ds)
        (ys.foldl (fun r x => let u := (let a := ingestLog r.1 x ds origin
          let v := release a.1
          let b := retryLog v.pending.length v
          (b.1, a.2 ++ b.2)); (u.1, r.2 ++ u.2)) acc).1
        (ys.foldl (fun r x => let u := (let a := ingestLog r.1 x ds origin
          let v := release a.1
          let b := retryLog v.pending.length v
          (b.1, a.2 ++ b.2)); (u.1, r.2 ++ u.2)) acc).2 from
    this _ (fun y hy => List.mem_reverse.mp hy) (_, []) (WrapNew.refl _ []) h0
  intro ys
  induction ys with
  | nil => intro _ acc h _; exact h
  | cons y ys ih =>
    intro hys acc hacc hp
    have hdy := hds y (hys y List.mem_cons_self)
    have hp' : PendDs hash (release (ingestLog acc.1 y ds origin).1) := by
      rw [ingestLog_state]; exact (hp.ingest hdy).release
    refine ih (fun z hz => hys z (List.mem_cons_of_mem _ hz)) _
      (WrapNew.trans hacc (WrapNew.trans ((ingestLog_wrapNew acc.1 y ds origin hdy).release)
        (retryLog_wrapNew _ _ hp'))) ?_
    exact (retryLog_itemLogged _ _ hp').2

theorem recordOwnLog_wrapNew (L : Local ep p) (o : Object p.n) (ds) (d : Option Duty)
    (hds : DsFor hash o ds) (h : PendDs hash L) :
    WrapNew hash L (recordOwnLog L o ds d).1 (recordOwnLog L o ds d).2 := by
  classical
  unfold recordOwnLog
  dsimp only
  have h0 : PendDs hash (noteProposals L [o] ds) := (pendDs_iff _).mpr ((pendDs_iff L).mp h)
  have hA : WrapNew hash L (ingestLog (noteProposals L [o] ds) o ds (.own d o true)).1
      (ingestLog (noteProposals L [o] ds) o ds (.own d o true)).2 :=
    WrapNew.pre rfl rfl (ingestLog_wrapNew (noteProposals L [o] ds) o ds (.own d o true) hds)
  have hAp : PendDs hash (release (ingestLog (noteProposals L [o] ds) o ds (.own d o true)).1) := by
    rw [ingestLog_state]; exact (h0.ingest hds).release
  generalize ingestLog (noteProposals L [o] ds) o ds (.own d o true) = A at hA hAp ⊢
  generalize (if L.atTick = true then 0 else (release A.1).pending.length) = k
  have h₀ := WrapNew.trans hA.release (retryLog_wrapNew k (release A.1) hAp)
  have hRp := (retryLog_itemLogged (hash := hash) k (release A.1) hAp).2
  generalize retryLog k (release A.1) = R at h₀ hRp ⊢
  split
  · refine WrapNew.ite ?_ h₀
    refine (WrapNew.trans (WrapNew.trans h₀
      (publish_wrapNew R.1 none _ (.own d o false) (fun _ _ h => by cases h)))
      (retryLog_wrapNew _ _ (hRp.of_sub (fun _ h => h)))).mono ?_
    intro e he
    simp only [List.mem_append] at he ⊢
    tauto
  · exact h₀

theorem actLog_wrapNew (L : Local ep p) (d : Duty) (h : PendDs hash L) (hin : InboxDs hash L) :
    WrapNew hash L (actLog L d).1.1 (actLog L d).2 := by
  classical
  cases d with
  | retry => exact (retryLog_wrapNew _ _ h).post rfl rfl
  | receive t =>
    have h0 : PendDs hash ({L with time := t, inbox := []} : Local ep p) :=
      (pendDs_iff _).mpr ((pendDs_iff L).mp h)
    have hin' := (inboxDs_iff L).mp hin
    suffices ∀ (ys : List (Object p.n × List (Item p.n × Nat))), (∀ y ∈ ys, y ∈ L.inbox) →
        ∀ acc : Local ep p × List (LogEntry (params ({L with time := t, inbox := []} :
          Local ep p))),
        WrapNew hash {L with time := t, inbox := []} acc.1 acc.2 → PendDs hash acc.1 →
        WrapNew hash {L with time := t, inbox := []}
          (ys.foldl (fun r x => let u := processLog r.1 x.1 x.2 (.duty (.receive t));
            (u.1, r.2 ++ u.2)) acc).1
          (ys.foldl (fun r x => let u := processLog r.1 x.1 x.2 (.duty (.receive t));
            (u.1, r.2 ++ u.2)) acc).2 by
      have := this L.inbox (fun _ h => h) (_, []) (WrapNew.refl _ []) h0
      exact (WrapNew.pre rfl rfl this).post rfl rfl
    intro ys
    induction ys with
    | nil => intro _ acc h _; exact h
    | cons y ys ih =>
      intro hys acc hacc hp
      have hdy := hin' y (hys y List.mem_cons_self)
      exact ih (fun z hz => hys z (List.mem_cons_of_mem _ hz)) _
        (WrapNew.trans hacc (processLog_wrapNew _ _ _ _ hdy hp))
        (processLog_itemLogged _ _ _ _ hdy hp).2
  | tick t =>
    exact (publish_wrapNew L none _ _ (fun _ _ h => by cases h)).post rfl rfl
  | propose s =>
    simp only [actLog]
    split <;> exact WrapNew.of_eq rfl rfl _
  | offer s =>
    simp only [actLog, act]
    split <;> exact WrapNew.of_eq rfl rfl _
  | release => exact (WrapNew.refl L _).release.post rfl rfl
  | attest =>
    simp only [actLog]
    split
    · exact WrapNew.of_eq rfl rfl _
    · split
      · exact WrapNew.of_eq rfl rfl _
      · split <;> exact WrapNew.of_eq rfl rfl _

section Engine

variable {V : Type} [Fintype V] {E : Env V} (ρ : Model.Run (epbsFamily ep) E)

theorem releaseAllLog_wrapNew (y : V) (d : Option Duty) (nd : EngineNode ep E) (cs)
    (h : PendDs ρ.hash nd.st) :
    WrapNew ρ.hash nd.st (releaseAllLog ρ y d nd cs).1.1.st (releaseAllLog ρ y d nd cs).2 := by
  induction cs generalizing nd with
  | nil => exact WrapNew.refl _ _
  | cons c cs ih =>
    unfold releaseAllLog
    dsimp only
    split
    · have hds := dsFor_digests (hash := ρ.hash) c c (mem_parts_self c)
      exact WrapNew.trans (recordOwnLog_wrapNew nd.st c _ d hds h)
        (ih ⟨(recordOwnLog nd.st c (Model.digests ρ.hash c) d).1, nd.seen ++ [c]⟩
          (recordOwnLog_itemLogged nd.st c _ d hds h).2)
    · exact ih nd h

theorem dutyStepLog_wrapNew (y : V) (nd : EngineNode ep E) (d : Duty)
    (h : PendDs ρ.hash nd.st) (hin : InboxDs ρ.hash nd.st) :
    WrapNew ρ.hash nd.st (dutyStepLog ρ y nd d).1.1.st (dutyStepLog ρ y nd d).2 := by
  unfold dutyStepLog
  dsimp only
  split
  · exact WrapNew.trans (actLog_wrapNew nd.st d h hin)
      (releaseAllLog_wrapNew ρ y (some d) ⟨(actLog nd.st d).1.1, nd.seen⟩ _
        (actLog_itemLogged nd.st d h hin).2)
  · exact WrapNew.refl _ _

theorem runDutiesLog_wrapNew (y : V) (nd : EngineNode ep E) (ds : List Duty)
    (h : PendDs ρ.hash nd.st) (hin : InboxDs ρ.hash nd.st) :
    WrapNew ρ.hash nd.st (runDutiesLog ρ y nd ds).1.1.st (runDutiesLog ρ y nd ds).2 := by
  unfold runDutiesLog
  unfold foldLog
  suffices ∀ (acc : (EngineNode ep E × List (Model.protoOf (epbsFamily ep) E).Object) ×
      List (LogEntry (params nd.st))),
      WrapNew ρ.hash nd.st acc.1.1.st acc.2 → PendDs ρ.hash acc.1.1.st →
      InboxDs ρ.hash acc.1.1.st →
      WrapNew ρ.hash nd.st (ds.foldl (fun r x => let u := (let u := dutyStepLog ρ y r.1.1 x;
          ((u.1.1, r.1.2 ++ u.1.2), u.2)); (u.1, r.2 ++ u.2)) acc).1.1.st
        (ds.foldl (fun r x => let u := (let u := dutyStepLog ρ y r.1.1 x;
          ((u.1.1, r.1.2 ++ u.1.2), u.2)); (u.1, r.2 ++ u.2)) acc).2 from
    this ((nd, []), []) (WrapNew.refl _ []) h hin
  induction ds with
  | nil => intro acc h _ _; exact h
  | cons x xs ih =>
    intro acc hacc hp hi
    refine ih _ (WrapNew.trans hacc (dutyStepLog_wrapNew ρ y acc.1.1 x hp hi))
      (dutyStepLog_itemLogged ρ y acc.1.1 x hp hi).2 ?_
    have := dutyStep_inboxDs ρ y acc.1.1 x hi
    rw [← dutyStepLog_state] at this
    exact this

theorem tickLog_wrapNew (nd : EngineNode ep E) (y : V) (t : Time)
    (h : PendDs ρ.hash nd.st) (hin : InboxDs ρ.hash nd.st) :
    WrapNew ρ.hash nd.st (tickLog ρ nd y t).1.1.st (tickLog ρ nd y t).2 := by
  unfold tickLog
  dsimp only
  split
  · have h' : PendDs ρ.hash ((Model.protoOf (epbsFamily ep) E).clock nd.st t
        (Model.mempool ρ.inbox y t)) := (pendDs_iff _).mpr ((pendDs_iff nd.st).mp h)
    have hin₁ : InboxDs ρ.hash ((Model.protoOf (epbsFamily ep) E).clock nd.st t
        (Model.mempool ρ.inbox y t)) := (inboxDs_iff _).mpr ((inboxDs_iff nd.st).mp hin)
    have hr := runDutiesLog_wrapNew ρ y
      ⟨(Model.protoOf (epbsFamily ep) E).clock nd.st t (Model.mempool ρ.inbox y t), nd.seen⟩
      ((Model.protoOf (epbsFamily ep) E).duties t) h' hin₁
    have hp := (runDutiesLog_itemLogged ρ y
      ⟨(Model.protoOf (epbsFamily ep) E).clock nd.st t (Model.mempool ρ.inbox y t), nd.seen⟩
      ((Model.protoOf (epbsFamily ep) E).duties t) h' hin₁).2
    refine WrapNew.trans (WrapNew.pre ?_ ?_ hr) (releaseAllLog_wrapNew ρ y _ _ _ hp) <;> rfl
  · exact WrapNew.of_eq rfl rfl _

theorem deliverLog_wrapNew (nd : EngineNode ep E) (y : V) (o) (t : Time)
    (h : PendDs ρ.hash nd.st) (hin : InboxDs ρ.hash nd.st) :
    WrapNew ρ.hash nd.st (deliverLog ρ nd y o t).1.1.st (deliverLog ρ nd y o t).2 := by
  unfold deliverLog
  dsimp only
  have hin' : InboxDs ρ.hash ((Model.protoOf (epbsFamily ep) E).process nd.st o
      (Model.digests ρ.hash o)) := by
    refine (inboxDs_iff _).mpr fun e he => ?_
    change e ∈ nd.st.inbox ++ ([(o, Model.digests ρ.hash o)] :
      List (Object (Model.pubOf E).n × List (Item (Model.pubOf E).n × Nat))) at he
    rcases List.mem_append.mp he with he | he
    · exact (inboxDs_iff _).mp hin e he
    · obtain rfl := List.mem_singleton.mp he
      exact fun x hx => dsFor_digests o x hx
  have h' : PendDs ρ.hash ((Model.protoOf (epbsFamily ep) E).process nd.st o
      (Model.digests ρ.hash o)) := (pendDs_iff _).mpr ((pendDs_iff nd.st).mp h)
  have hr := runDutiesLog_wrapNew ρ y
    ⟨(Model.protoOf (epbsFamily ep) E).process nd.st o (Model.digests ρ.hash o), nd.seen ++ [o]⟩
    ((Model.protoOf (epbsFamily ep) E).deliverDuties t) h' hin'
  have hp := (runDutiesLog_itemLogged ρ y
    ⟨(Model.protoOf (epbsFamily ep) E).process nd.st o (Model.digests ρ.hash o), nd.seen ++ [o]⟩
    ((Model.protoOf (epbsFamily ep) E).deliverDuties t) h' hin').2
  refine WrapNew.trans (WrapNew.pre ?_ ?_ hr) (releaseAllLog_wrapNew ρ y _ _ _ hp) <;> rfl

theorem restartLog_wrapNew (nd : EngineNode ep E) (y : V) (t : Time) :
    WrapNew ρ.hash nd.st (restartLog ρ nd y t).1.st (restartLog ρ nd y t).2 :=
  WrapNew.of_eq rfl rfl _

end Engine

end Consensus.EpbsGoldilocks.CallLog

namespace Consensus.EpbsGoldilocks

open Family Wire CallLog

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

theorem eventLog_wrapNew (r : (epbsSystem ep V).Run) (y : V) (k : Nat) :
    WrapNew r.2.hash (Reads.atCut r y k) (Reads.atCut r y (k+1)) (eventLog r y k) := by
  have hinv := itemInv_atCut r y k
  unfold Reads.atCut eventLog at *
  cases he : r.2.events[k]? with
  | none =>
    have hw : r.2.stateBefore (k + 1) = r.2.stateBefore k := by
      simp [Model.Run.stateBefore, List.take_add_one, he]
    rw [hw]
    exact WrapNew.refl _ _
  | some e =>
    rw [r.2.stateBefore_succ he]
    cases e with
    | tick v t =>
      by_cases hy : y = v
      · subst hy
        simp only [Model.Run.step, Function.update_self, ite_true]
        rw [← tickLog_state]
        exact tickLog_wrapNew r.2 _ y t hinv.1 hinv.2
      · simp only [Model.Run.step, Function.update_of_ne hy, hy, ite_false]
        exact WrapNew.refl _ _
    | deliver v o t =>
      by_cases hy : y = v
      · subst hy
        simp only [Model.Run.step, Function.update_self, ite_true]
        rw [← deliverLog_state]
        exact deliverLog_wrapNew r.2 _ y o t hinv.1 hinv.2
      · simp only [Model.Run.step, Function.update_of_ne hy, hy, ite_false]
        exact WrapNew.refl _ _
    | restart v t =>
      by_cases hy : y = v
      · subst hy
        simp only [Model.Run.step, Function.update_self, ite_true]
        exact restartLog_wrapNew r.2 _ y t
      · simp only [Model.Run.step, Function.update_of_ne hy, hy, ite_false]
        exact WrapNew.refl _ _

end Consensus.EpbsGoldilocks

end
