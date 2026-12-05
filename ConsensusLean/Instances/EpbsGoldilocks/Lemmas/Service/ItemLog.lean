module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.SeenLog
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.NetService
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Forwarding
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Pending
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.Calls
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Provenance.Tick
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Handlers
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Entries

public section

/-! # A newly seen block item made a block call

A handler that adds a proposer-signed block item object to `seen` passed it through `ingest`'s
item branch with its parent stored. When the object's own checks hold, the parent is consistent
with the item's payload binding, and the digests it was ingested with name the item by `hash`,
the handler either finds the item's block already stored or logs an FG block call on it
(`ItemLogged`). Stored blocks persist through every handler. -/

namespace Consensus.EpbsGoldilocks.CallLog

open Family Wire

variable {ep : EpbsParams} {p : Model.Public}

open Classical in
/-- The digests `ds` name `o`'s item, if it is one, by `hash`. -/
def DsFor (hash : Item p.n → Nat) (o : Object p.n) (ds : List (Item p.n × Nat)) : Prop :=
  ∀ i, o.msg = .item i → ds.lookup i = some (hash i)

open Classical in
theorem dsFor_iff (hash : Item p.n → Nat) (o : Object p.n) (ds : List (Item p.n × Nat)) :
    DsFor hash o ds ↔ ∀ i, o.msg = .item i → ds.lookup i = some (hash i) := Iff.rfl

/-- The state-independent checks `ingest` makes on a proposer-signed item object. -/
def ItemCheck (o : Object p.n) (i : Item p.n) (key : Fin p.n) (s : Nat) : Prop :=
  i.slot = s ∧ i.header.bid.slot = s ∧
    (∀ a ∈ i.atts, a.WellFormed ∧ ∃ x ∈ o.parts, x.auth = .signed a.val .fg ∧
      x.msg = .data (.fg a)) ∧
    (i.header.bid.builder = key ∨ Family.backed o.parts (.bid i.header.bid))

theorem itemCheck_iff (o : Object p.n) (i : Item p.n) (key : Fin p.n) (s : Nat) :
    ItemCheck o i key s ↔ i.slot = s ∧ i.header.bid.slot = s ∧
      (∀ a ∈ i.atts, a.WellFormed ∧ ∃ x ∈ o.parts, x.auth = .signed a.val .fg ∧
        x.msg = .data (.fg a)) ∧
      (i.header.bid.builder = key ∨ Family.backed o.parts (.bid i.header.bid)) := Iff.rfl

/-- Stored blocks persist from `L` to `U`, and every item object newly seen in `U`, passing its
checks with a consistent stored parent, has its block stored in `U` or a block call in `log`. -/
def ItemLogged (hash : Item p.n → Nat) (L U : Local ep p) (log : List (LogEntry (params L))) :
    Prop :=
  (∀ ρ X, L.node.fg.blocks ρ = some X → U.node.fg.blocks ρ = some X) ∧
  ∀ o ∈ U.seen, o ∉ L.seen → ∀ i key s, o.msg = .item i → o.auth = .signed key (.proposer s) →
    ItemCheck o i key s →
    (∀ P, U.node.fg.blocks (parentRoot ep.genesisRoot i.parent) = some P →
      i.header.parentPayload = none ∨ i.header.parentPayload = some P.acPayload.bid.digest) →
    (∃ X, U.node.fg.blocks (i.beacon ep.genesisRoot (hash i) key).root = some X) ∨
      ∃ e ∈ log, ∃ acc, e.cut = .fg (.block (i.beacon ep.genesisRoot (hash i) key) acc)

theorem itemLogged_iff (hash : Item p.n → Nat) (L U : Local ep p)
    (log : List (LogEntry (params L))) : ItemLogged hash L U log ↔
      (∀ ρ X, L.node.fg.blocks ρ = some X → U.node.fg.blocks ρ = some X) ∧
      ∀ o ∈ U.seen, o ∉ L.seen → ∀ i key s, o.msg = .item i →
        o.auth = .signed key (.proposer s) → ItemCheck o i key s →
        (∀ P, U.node.fg.blocks (parentRoot ep.genesisRoot i.parent) = some P →
          i.header.parentPayload = none ∨
            i.header.parentPayload = some P.acPayload.bid.digest) →
        (∃ X, U.node.fg.blocks (i.beacon ep.genesisRoot (hash i) key).root = some X) ∨
          ∃ e ∈ log, ∃ acc, e.cut = .fg (.block (i.beacon ep.genesisRoot (hash i) key) acc) :=
  Iff.rfl

variable {hash : Item p.n → Nat}

theorem ItemLogged.of_eq {L U : Local ep p} (hb : ∀ ρ, U.node.fg.blocks ρ = L.node.fg.blocks ρ)
    (hs : U.seen = L.seen) (log : List (LogEntry (params L))) : ItemLogged hash L U log :=
  ⟨fun ρ _ h => (hb ρ).trans h, fun _ ho hn => absurd (hs ▸ ho) hn⟩

theorem ItemLogged.refl (L : Local ep p) (log : List (LogEntry (params L))) :
    ItemLogged hash L L log := .of_eq (fun _ => rfl) rfl log

theorem ItemLogged.trans {L M U : Local ep p} {l₁ l₂ : List (LogEntry (params L))}
    (h₁ : ItemLogged hash L M l₁) (h₂ : ItemLogged hash M U l₂) :
    ItemLogged hash L U (l₁ ++ l₂) := by
  refine ⟨fun ρ X h => h₂.1 ρ X (h₁.1 ρ X h), fun o ho hn i key s hm ha hc hp => ?_⟩
  by_cases hM : o ∈ M.seen
  · rcases h₁.2 o hM hn i key s hm ha hc (fun P hP => hp P (h₂.1 _ _ hP)) with ⟨X, hX⟩ | h
    · exact Or.inl ⟨X, h₂.1 _ _ hX⟩
    · obtain ⟨e, he, acc, hce⟩ := h
      exact Or.inr ⟨e, List.mem_append_left _ he, acc, hce⟩
  · rcases h₂.2 o ho hM i key s hm ha hc hp with h | ⟨e, he, acc, hce⟩
    · exact Or.inl h
    · exact Or.inr ⟨e, List.mem_append_right _ he, acc, hce⟩

theorem ItemLogged.mono {L U : Local ep p} {l l' : List (LogEntry (params L))}
    (h : ItemLogged hash L U l) (hl : l ⊆ l') : ItemLogged hash L U l' := by
  refine ⟨h.1, fun o ho hn i key s hm ha hc hp => ?_⟩
  rcases h.2 o ho hn i key s hm ha hc hp with h' | ⟨e, he, acc, hce⟩
  · exact Or.inl h'
  · exact Or.inr ⟨e, hl he, acc, hce⟩

theorem ItemLogged.pre {L L' U : Local ep p}
    (hb : ∀ ρ, L'.node.fg.blocks ρ = L.node.fg.blocks ρ) (hs : L'.seen = L.seen)
    {log : List (LogEntry (params L))} (h : ItemLogged hash L' U log) : ItemLogged hash L U log :=
  ⟨fun ρ X hX => h.1 ρ X ((hb ρ).trans hX), fun o ho hn => h.2 o ho (hs ▸ hn)⟩

theorem ItemLogged.ite {L : Local ep p} {c : Prop} [Decidable c]
    {a b : Local ep p × List (LogEntry (params L))} (ha : ItemLogged hash L a.1 a.2)
    (hb : ItemLogged hash L b.1 b.2) :
    ItemLogged hash L (if c then a else b).1 (if c then a else b).2 := by
  split <;> assumption

private theorem onBlock_blocks_mono {P : Goldilocks.Params} {ACP : Type}
    {st st' : Goldilocks.Store P ACP} {B : Goldilocks.NodeBlock P ACP}
    (h : st.onBlock B = some st') (ρ : Nat) (X) (hX : st.blocks ρ = some X) :
    st'.blocks ρ = some X := by
  obtain ⟨pr, σ', -, hnew, -, -, -, rfl⟩ := Goldilocks.Store.onBlock_eq_some h
  let ins : Goldilocks.Store P ACP := { st with
    blocks := Function.update st.blocks B.root (some B),
    σ := Function.update st.σ B.root σ' }
  obtain ⟨atts, he⟩ := Goldilocks.Store.addAtts_eq (ins.updateFinality σ') B.fgPayload
  change ((ins.updateFinality σ').addAtts B.fgPayload).blocks ρ = _
  rw [he]
  change (ins.updateFinality σ').blocks ρ = _
  rw [(Goldilocks.Store.updateFinality_spec ins σ').1]
  change Function.update st.blocks B.root (some B) ρ = _
  have hρ : ρ ≠ B.root := by rintro rfl; rw [hnew] at hX; cases hX
  simp [hρ, hX]

private theorem nodeOnBlock_mono {sp : Goldilocks.AC.ACParams} (k : Fin sp.n)
    (st : Goldilocks.NodeState (epbsAC sp)) (t : Time) (B : Beacon sp.n) (ρ : Nat) (X)
    (hX : st.fg.blocks ρ = some X) : (Goldilocks.Node.onBlock k st t B).1.fg.blocks ρ = some X := by
  unfold Goldilocks.Node.onBlock
  split
  · exact hX
  split
  · exact hX
  · rename_i fg' hfg
    exact onBlock_blocks_mono hfg ρ X hX

private theorem nodeOnBlock_logs {sp : Goldilocks.AC.ACParams} (k : Fin sp.n)
    (st : Goldilocks.NodeState (epbsAC sp)) (t : Time) (B : Beacon sp.n)
    (hs : ¬ sp.toParams.slotOf t < B.slot) :
    ∃ acc, Goldilocks.Cut.fg (.block B acc) ∈ (Goldilocks.Node.onBlock k st t B).2 := by
  unfold Goldilocks.Node.onBlock
  simp only [hs, ↓reduceIte]
  split
  · exact ⟨false, List.mem_singleton_self _⟩
  · exact ⟨true, List.mem_cons_self⟩

theorem ingestLog_itemLogged (L : Local ep p) (o : Object p.n) (ds : List (Item p.n × Nat))
    (origin : Origin p.n) (hds : DsFor hash o ds) :
    ItemLogged hash L (ingestLog L o ds origin).1 (ingestLog L o ds origin).2 := by
  classical
  -- only `o` can join `seen`, so a newly seen item is `o`'s
  have only : ∀ {U : Local ep p}, U.seen = o :: L.seen → ∀ o' ∈ U.seen, o' ∉ L.seen → o' = o :=
    fun hU o' ho hn => by rw [hU] at ho; exact (List.mem_cons.mp ho).resolve_right hn
  have notItem : ∀ {U : Local ep p}, U.seen = o :: L.seen → (∀ i, o.msg ≠ .item i) →
      (∀ ρ X, L.node.fg.blocks ρ = some X → U.node.fg.blocks ρ = some X) →
      ∀ (log : List (LogEntry (params L))), ItemLogged hash L U log :=
    fun hU hi hb log => ⟨hb, fun o' ho hn i _ _ hm => by
      obtain rfl := only hU o' ho hn
      exact absurd hm (hi i)⟩
  unfold ingestLog
  by_cases fwd : Forwarding o
  · simp only [fwd, ite_true]; exact ItemLogged.refl L _
  by_cases seen : o ∈ L.seen
  · simp only [fwd, seen, ite_true, ite_false]; exact ItemLogged.refl L _
  by_cases fut : futureSlot L o
  · simp only [fwd, seen, fut, ite_true, ite_false]; exact ItemLogged.refl L _
  by_cases dep : missingDependency L o
  · simp only [fwd, seen, fut, dep, ite_true, ite_false]
    exact ItemLogged.of_eq (fun _ => rfl) rfl _
  simp only [fwd, seen, fut, dep, ite_false]
  split
  · rename_i m hm
    split
    · refine notItem ?_ (fun i h => by rw [hm] at h; cases h) ?_ _
      · rfl
      · exact fun _ _ h => h
    · refine notItem ?_ (fun i h => by rw [hm] at h; cases h) ?_ _
      · rfl
      · exact fun _ _ h => h
  · rename_i a hm
    split
    · refine notItem ?_ (fun i h => by rw [hm] at h; cases h) (fun ρ X h => ?_) _
      · rfl
      change (L.node.fg.onAttestation a).blocks ρ = some X
      rw [(Goldilocks.Store.onAttestation_fields L.node.fg a).1]
      exact h
    · refine notItem ?_ (fun i h => by rw [hm] at h; cases h) ?_ _
      · rfl
      · exact fun _ _ h => h
  · rename_i b hb hm
    refine notItem ?_ (fun i h => by rw [hm] at h; cases h) ?_ _
    · rfl
    · exact fun _ _ h => h
  · rename_i i hm
    split
    · rename_i k s dg hauth hlook
      have hdg : dg = hash i := Option.some.inj (hlook.symm.trans (hds i hm))
      subst hdg
      have hslot : ¬ (params L).toParams.slotOf L.time < i.slot :=
        fun h => fut (Or.inr (Or.inr ⟨i, hm, h⟩))
      split
      · rename_i hcond
        refine ItemLogged.ite ?_ ?_
        all_goals
          refine ⟨fun ρ X h => nodeOnBlock_mono _ _ _ _ ρ X h, ?_⟩
          intro o' ho hn i' key' s' hm' ha' _ _
          have ho' := only rfl o' ho hn
          subst ho'
          rw [hm] at hm'
          cases hm'
          rw [hauth] at ha'
          cases ha'
          right
          refine ⟨_, List.mem_map_of_mem (nodeOnBlock_logs _ _ _ _ ?_).choose_spec, _, rfl⟩
          exact hslot
      · rename_i hcond
        refine ⟨fun _ _ h => h, fun o' ho hn i' key' s' hm' ha' hc hp => ?_⟩
        obtain rfl := only rfl o' ho hn
        rw [hm] at hm'; cases hm'; rw [hauth] at ha'; cases ha'
        left
        obtain ⟨P, hP⟩ : ∃ P, L.node.fg.blocks (parentRoot ep.genesisRoot i.parent) = some P := by
          cases hq : L.node.fg.blocks (parentRoot ep.genesisRoot i.parent) with
          | none => exact absurd ⟨i, hm, by rw [hq]; trivial⟩ dep
          | some P => exact ⟨P, rfl⟩
        cases hr : L.node.fg.blocks (i.beacon ep.genesisRoot (hash i) k).root with
        | some X => exact ⟨X, rfl⟩
        | none =>
          exfalso
          obtain ⟨h1, h2, h3, h4⟩ := hc
          exact hcond ⟨by rw [hr]; rfl, h1, h2, ⟨P, hP, hp P hP⟩, h3, h4⟩
    · rename_i hno
      refine ⟨fun _ _ h => h, fun o' ho hn i' key' s' hm' ha' _ _ => ?_⟩
      obtain rfl := only rfl o' ho hn
      rw [hm] at hm'; cases hm'
      exact absurd (hds i hm) (fun h => hno key' s' (hash i) ha' h)

/-- Every queued entry's digests name its item by `hash`. -/
def PendDs (hash : Item p.n → Nat) (L : Local ep p) : Prop :=
  ∀ e ∈ L.pending, DsFor hash e.1 e.2

theorem pendDs_iff (L : Local ep p) : PendDs hash L ↔ ∀ e ∈ L.pending, DsFor hash e.1 e.2 :=
  Iff.rfl

theorem PendDs.of_sub {L U : Local ep p} (h : PendDs hash L) (hq : U.pending ⊆ L.pending) :
    PendDs hash U := fun e he => h e (hq he)

theorem PendDs.ingest {L : Local ep p} (h : PendDs hash L) {o : Object p.n}
    {ds : List (Item p.n × Nat)} (hds : DsFor hash o ds) : PendDs hash (Family.ingest L o ds) := by
  classical
  by_cases hm : missingDependency L o
  · by_cases hw : Forwarding o
    · unfold Family.ingest; simp only [hw, ite_true]; exact h
    by_cases hs : o ∈ L.seen
    · unfold Family.ingest; simp only [hw, hs, ite_true, ite_false]; exact h
    by_cases hf : futureSlot L o
    · unfold Family.ingest; simp only [hw, hs, hf, ite_true, ite_false]; exact h
    unfold Family.ingest
    simp only [hw, hs, hf, hm, ite_true, ite_false]
    intro e he
    change e ∈ (if (o, ds) ∈ L.pending then L.pending else L.pending ++ [(o, ds)]) at he
    split at he
    · exact h e he
    · rcases List.mem_append.mp he with he | he
      · exact h e he
      · obtain rfl := List.mem_singleton.mp he
        exact hds
  · exact h.of_sub (by rw [ingest_pending_of_not_missing L ds hm])

theorem PendDs.release {L : Local ep p} (h : PendDs hash L) : PendDs hash (Family.release L) :=
  h.of_sub (by rw [release_pending])

theorem retryLog_itemLogged (k : Nat) (L : Local ep p) (h : PendDs hash L) :
    ItemLogged hash L (retryLog k L).1 (retryLog k L).2 ∧ PendDs hash (retryLog k L).1 := by
  classical
  induction k generalizing L with
  | zero => exact ⟨ItemLogged.refl L _, h⟩
  | succ k ih =>
    unfold retryLog
    split
    · exact ⟨ItemLogged.refl L _, h⟩
    · rename_i e he
      have hmem := List.mem_of_find?_eq_some he
      let L₁ : Local ep p := {L with pending := L.pending.erase e}
      have h₁ : PendDs hash L₁ := h.of_sub List.erase_subset
      have hi := ingestLog_itemLogged (hash := hash) L₁ e.1 e.2 (.retry e.1) (h e hmem)
      have hp : PendDs hash (release (ingestLog L₁ e.1 e.2 (.retry e.1)).1) := by
        rw [ingestLog_state]; exact (h₁.ingest (h e hmem)).release
      obtain ⟨h₃, h₄⟩ := ih _ hp
      have hrel : ItemLogged hash (ingestLog L₁ e.1 e.2 (.retry e.1)).1
          (release (ingestLog L₁ e.1 e.2 (.retry e.1)).1) [] :=
        ItemLogged.of_eq (fun ρ => by rw [(FGProjection.Calls.release_node _).1])
          (release_seen _) []
      refine ⟨?_, h₄⟩
      have := ItemLogged.trans (ItemLogged.trans
        (ItemLogged.of_eq (L := L) (U := L₁) (fun _ => rfl) rfl []) hi) (hrel.trans h₃)
      simpa only [List.nil_append] using this

theorem foldLog_itemLogged {α β : Type} (st : β → Local ep p) (start : β)
    (f : β → α → β × List (LogEntry (params (st start)))) (Q : β → Prop) (xs : List α)
    (h₀ : Q start)
    (hf : ∀ u x, x ∈ xs → Q u → ItemLogged hash (st u) (st (f u x).1) (f u x).2 ∧ Q (f u x).1) :
    ItemLogged hash (st start) (st (foldLog f start xs).1) (foldLog f start xs).2 ∧
      Q (foldLog f start xs).1 := by
  unfold foldLog
  suffices ∀ (ys : List α), (∀ y ∈ ys, y ∈ xs) → ∀ acc : β × List (LogEntry (params (st start))),
      ItemLogged hash (st start) (st acc.1) acc.2 → Q acc.1 →
      ItemLogged hash (st start)
        (st (ys.foldl (fun r x => let u := f r.1 x; (u.1, r.2 ++ u.2)) acc).1)
        (ys.foldl (fun r x => let u := f r.1 x; (u.1, r.2 ++ u.2)) acc).2 ∧
      Q (ys.foldl (fun r x => let u := f r.1 x; (u.1, r.2 ++ u.2)) acc).1 from
    this xs (fun _ h => h) (start, []) (ItemLogged.refl _ []) h₀
  intro ys
  induction ys with
  | nil => intro _ acc h hq; exact ⟨h, hq⟩
  | cons y ys ih =>
    intro hys acc h hq
    obtain ⟨h₁, h₂⟩ := hf acc.1 y (hys y List.mem_cons_self) hq
    exact ih (fun z hz => hys z (List.mem_cons_of_mem _ hz)) _ (ItemLogged.trans h h₁) h₂

theorem processLog_itemLogged (L : Local ep p) (o : Object p.n) (ds : List (Item p.n × Nat))
    (origin : Origin p.n) (hds : ∀ x ∈ o.parts, DsFor hash x ds) (h : PendDs hash L) :
    ItemLogged hash L (processLog L o ds origin).1 (processLog L o ds origin).2 ∧
      PendDs hash (processLog L o ds origin).1 := by
  unfold processLog
  have h0 : PendDs hash (noteProposals L o.parts ds) := h
  obtain ⟨h₁, h₂⟩ := foldLog_itemLogged (hash := hash) id (noteProposals L o.parts ds)
    (fun u x =>
      let a := ingestLog u x ds origin
      let v := release a.1
      let b := retryLog v.pending.length v
      (b.1, a.2 ++ b.2)) (PendDs hash) o.parts.reverse h0 (fun u x hx hu => by
      have hdx := hds x (List.mem_reverse.mp hx)
      have hi := ingestLog_itemLogged (hash := hash) u x ds origin hdx
      have hp : PendDs hash (release (ingestLog u x ds origin).1) := by
        rw [ingestLog_state]; exact (hu.ingest hdx).release
      obtain ⟨h₃, h₄⟩ := retryLog_itemLogged (release (ingestLog u x ds origin).1).pending.length _
        hp
      have hrel : ItemLogged hash (ingestLog u x ds origin).1
          (release (ingestLog u x ds origin).1) [] :=
        ItemLogged.of_eq (fun ρ => by rw [(FGProjection.Calls.release_node _).1])
          (release_seen _) []
      exact ⟨(ItemLogged.trans hi (hrel.trans h₃)).mono (by simp), h₄⟩)
  exact ⟨ItemLogged.trans (ItemLogged.of_eq (L := L) (fun _ => rfl) rfl []) h₁ |>.mono
    (by simp), h₂⟩

theorem recordOwnLog_itemLogged (L : Local ep p) (o : Object p.n) (ds : List (Item p.n × Nat))
    (d : Option Duty) (hds : DsFor hash o ds) (h : PendDs hash L) :
    ItemLogged hash L (recordOwnLog L o ds d).1 (recordOwnLog L o ds d).2 ∧
      PendDs hash (recordOwnLog L o ds d).1 := by
  classical
  unfold recordOwnLog
  dsimp only
  have h0 : PendDs hash (noteProposals L [o] ds) := h
  have hA := ItemLogged.trans (ItemLogged.of_eq (L := L) (U := noteProposals L [o] ds)
    (fun _ => rfl) rfl []) (ingestLog_itemLogged (hash := hash) (noteProposals L [o] ds) o ds
      (.own d o true) hds)
  have hAp : PendDs hash (release (ingestLog (noteProposals L [o] ds) o ds (.own d o true)).1) := by
    rw [ingestLog_state]; exact (h0.ingest hds).release
  generalize ingestLog (noteProposals L [o] ds) o ds (.own d o true) = A at hA hAp ⊢
  generalize (if L.atTick = true then 0 else (release A.1).pending.length) = k
  obtain ⟨hR, hRp⟩ := retryLog_itemLogged (hash := hash) k (release A.1) hAp
  have hrel : ItemLogged hash A.1 (release A.1) [] :=
    ItemLogged.of_eq (fun ρ => by rw [(FGProjection.Calls.release_node _).1]) (release_seen _) []
  have h₀ := (ItemLogged.trans hA (hrel.trans hR)).mono
    (l' := A.2 ++ (retryLog k (release A.1)).2) (by simp)
  generalize retryLog k (release A.1) = R at h₀ hRp ⊢
  split
  · rename_i ev hev
    split
    · have hpub : ItemLogged hash R.1 (publish R.1 none (Goldilocks.Node.onMessage R.1.key R.1.node
          R.1.time (.observation ⟨ev.slot, ev.root, ev.payload⟩))) [] :=
        ItemLogged.of_eq (fun _ => rfl) rfl []
      obtain ⟨h₅, h₆⟩ := retryLog_itemLogged (hash := hash) _ (publish R.1 none
        (Goldilocks.Node.onMessage R.1.key R.1.node R.1.time
          (.observation ⟨ev.slot, ev.root, ev.payload⟩))) (hRp.of_sub (fun _ h => h))
      refine ⟨ItemLogged.pre (L' := noteProposals L [o] ds) (fun _ => rfl) rfl
        ((ItemLogged.trans (ItemLogged.trans h₀ hpub) h₅).mono ?_), h₆⟩
      intro e he
      simp only [List.mem_append, List.append_nil] at he ⊢
      tauto
    · exact ⟨ItemLogged.pre (L' := noteProposals L [o] ds) (fun _ => rfl) rfl h₀, hRp⟩
  · exact ⟨ItemLogged.pre (L' := noteProposals L [o] ds) (fun _ => rfl) rfl h₀, hRp⟩

/-- Every inbox entry's digests name the items of its object by `hash`. -/
def InboxDs (hash : Item p.n → Nat) (L : Local ep p) : Prop :=
  ∀ e ∈ L.inbox, ∀ x ∈ e.1.parts, DsFor hash x e.2

theorem inboxDs_iff (L : Local ep p) :
    InboxDs hash L ↔ ∀ e ∈ L.inbox, ∀ x ∈ e.1.parts, DsFor hash x e.2 := Iff.rfl

theorem actLog_itemLogged (L : Local ep p) (d : Duty) (h : PendDs hash L) (hin : InboxDs hash L) :
    ItemLogged hash L (actLog L d).1.1 (actLog L d).2 ∧ PendDs hash (actLog L d).1.1 := by
  classical
  cases d with
  | retry =>
    obtain ⟨h₁, h₂⟩ := retryLog_itemLogged (hash := hash) L.pending.length L h
    exact ⟨⟨h₁.1, h₁.2⟩, h₂⟩
  | receive t =>
    have h0 : PendDs hash ({L with time := t, inbox := []} : Local ep p) := h
    obtain ⟨h₁, h₂⟩ := foldLog_itemLogged (hash := hash) id {L with time := t, inbox := []}
      (fun (u : Local ep p) (x : Object p.n × List (Item p.n × Nat)) =>
        processLog u x.1 x.2 (.duty (.receive t))) (PendDs hash) L.inbox h0
      (fun u x hx hu => processLog_itemLogged u x.1 x.2 _ (hin x hx) hu)
    exact ⟨⟨h₁.1, h₁.2⟩, h₂⟩
  | tick t => exact ⟨ItemLogged.of_eq (fun _ => rfl) rfl _, h⟩
  | propose s =>
    simp only [actLog]
    split
    · exact ⟨ItemLogged.of_eq (fun _ => rfl) rfl _, h⟩
    · exact ⟨ItemLogged.of_eq (fun _ => rfl) rfl _, h⟩
  | offer s =>
    simp only [actLog, act]
    split
    · exact ⟨ItemLogged.of_eq (fun _ => rfl) rfl _, h⟩
    · exact ⟨ItemLogged.of_eq (fun _ => rfl) rfl _, h⟩
  | release =>
    exact ⟨ItemLogged.of_eq (fun ρ => by rw [(FGProjection.Calls.release_node _).1])
      (release_seen _) _, h.release⟩
  | attest =>
    simp only [actLog]
    split
    · exact ⟨ItemLogged.of_eq (fun _ => rfl) rfl _, h⟩
    · split
      · exact ⟨ItemLogged.of_eq (fun _ => rfl) rfl _, h⟩
      · split
        · exact ⟨ItemLogged.of_eq (fun _ => rfl) rfl _, h⟩
        · exact ⟨ItemLogged.of_eq (fun _ => rfl) rfl _, h⟩

open Classical in
private theorem lookup_map_self {α : Type} (f : α → Nat) :
    ∀ (l : List α) {a : α}, a ∈ l → (l.map fun y => (y, f y)).lookup a = some (f a)
  | [], _, h => by cases h
  | b :: l, a, h => by
    simp only [List.map_cons, List.lookup]
    by_cases hab : a = b
    · subst hab; simp
    · have : (a == b) = false := by simpa using hab
      rw [this]
      exact lookup_map_self f l ((List.mem_cons.mp h).resolve_left hab)

/-- The engine's digests of an object name the items of all its parts. -/
theorem dsFor_digests (o x : Object p.n) (hx : x ∈ o.parts) :
    DsFor hash x ((o.parts.filterMap Model.Obj.item?).map fun y => (y, hash y)) := by
  classical
  intro i hi
  have hmem : i ∈ o.parts.filterMap Model.Obj.item? := by
    refine List.mem_filterMap.mpr ⟨x, hx, ?_⟩
    obtain ⟨a, m, cs⟩ := x
    simp only [Model.Obj.msg] at hi
    subst hi
    rfl
  convert lookup_map_self hash _ hmem

theorem mem_parts_self (o : Object p.n) : o ∈ o.parts := by
  obtain ⟨a, m, cs⟩ := o
  exact List.mem_cons_self

section Engine

variable {V : Type} [Fintype V] {E : Env V} (ρ : Model.Run (epbsFamily ep) E)

theorem releaseAllLog_itemLogged (y : V) (d : Option Duty) (nd : EngineNode ep E) (cs)
    (h : PendDs ρ.hash nd.st) :
    ItemLogged ρ.hash nd.st (releaseAllLog ρ y d nd cs).1.1.st (releaseAllLog ρ y d nd cs).2 ∧
      PendDs ρ.hash (releaseAllLog ρ y d nd cs).1.1.st := by
  induction cs generalizing nd with
  | nil => exact ⟨ItemLogged.refl _ _, h⟩
  | cons c cs ih =>
    unfold releaseAllLog
    dsimp only
    split
    · obtain ⟨h₁, h₂⟩ := recordOwnLog_itemLogged (hash := ρ.hash) nd.st c
        (Model.digests ρ.hash c) d (dsFor_digests c c (mem_parts_self c)) h
      obtain ⟨h₃, h₄⟩ := ih ⟨(recordOwnLog nd.st c (Model.digests ρ.hash c) d).1, nd.seen ++ [c]⟩ h₂
      exact ⟨ItemLogged.trans h₁ h₃, h₄⟩
    · exact ih nd h

theorem dutyStepLog_itemLogged (y : V) (nd : EngineNode ep E) (d : Duty)
    (h : PendDs ρ.hash nd.st) (hin : InboxDs ρ.hash nd.st) :
    ItemLogged ρ.hash nd.st (dutyStepLog ρ y nd d).1.1.st (dutyStepLog ρ y nd d).2 ∧
      PendDs ρ.hash (dutyStepLog ρ y nd d).1.1.st := by
  unfold dutyStepLog
  dsimp only
  split
  · obtain ⟨h₁, h₂⟩ := actLog_itemLogged nd.st d h hin
    obtain ⟨h₃, h₄⟩ := releaseAllLog_itemLogged ρ y (some d) ⟨(actLog nd.st d).1.1, nd.seen⟩ _ h₂
    exact ⟨ItemLogged.trans h₁ h₃, h₄⟩
  · exact ⟨ItemLogged.refl _ _, h⟩

end Engine

theorem InboxDs.of_inbox {L U : Local ep p} (h : InboxDs hash L) (hi : U.inbox = L.inbox) :
    InboxDs hash U := fun e he => h e (hi ▸ he)

theorem inboxDs_nil {U : Local ep p} (hi : U.inbox = []) : InboxDs hash U := by
  intro e he; rw [hi] at he; cases he

theorem recordOwn_inbox (L : Local ep p) (o : Object p.n) (ds : List (Item p.n × Nat)) :
    (Family.recordOwn L o ds).inbox = L.inbox :=
  (FGProjection.Calls.keeps_iff.mp (FGProjection.Calls.keeps_recordOwn L o ds)).2.1

theorem act_inbox (L : Local ep p) (d : Duty) :
    (Family.act L d).1.inbox = L.inbox ∨ (Family.act L d).1.inbox = [] := by
  cases d with
  | receive t => exact Or.inr (FGProjection.Calls.act_receive L t).2.1
  | _ => exact Or.inl (FGProjection.Calls.keeps_iff.mp
      (FGProjection.Calls.keeps_act L (fun t h => by cases h))).2.1

section Engine

variable {V : Type} [Fintype V] {E : Env V} (ρ : Model.Run (epbsFamily ep) E)

theorem releaseAll_inbox (k) (nd : EngineNode ep E) (cs) :
    (Model.releaseAll _ ρ.hash k nd cs).1.st.inbox = nd.st.inbox := by
  induction cs generalizing nd with
  | nil => rfl
  | cons c cs ih =>
    unfold Model.releaseAll
    dsimp only
    split
    · exact (ih _).trans (recordOwn_inbox nd.st c _)
    · exact ih nd

theorem dutyStep_inboxDs (y : V) (nd : EngineNode ep E) (d : Duty) (h : InboxDs ρ.hash nd.st) :
    InboxDs ρ.hash (ρ.dutyStep y nd d).1.st := by
  unfold Model.Run.dutyStep
  dsimp only
  split
  · have hr := releaseAll_inbox ρ (ρ.ownKey y) ⟨(Family.act nd.st d).1, nd.seen⟩
      (ρ.signedCandidate y d (Family.act nd.st d).2)
    have ha : InboxDs ρ.hash (Family.act nd.st d).1 := by
      rcases act_inbox nd.st d with hi | hi
      · exact h.of_inbox hi
      · exact inboxDs_nil hi
    exact ha.of_inbox hr
  · exact h

theorem runDutiesLog_itemLogged (y : V) (nd : EngineNode ep E) (ds : List Duty)
    (h : PendDs ρ.hash nd.st) (hin : InboxDs ρ.hash nd.st) :
    ItemLogged ρ.hash nd.st (runDutiesLog ρ y nd ds).1.1.st (runDutiesLog ρ y nd ds).2 ∧
      PendDs ρ.hash (runDutiesLog ρ y nd ds).1.1.st := by
  unfold runDutiesLog
  obtain ⟨h₁, h₂⟩ := foldLog_itemLogged (hash := ρ.hash)
    (fun r : EngineNode ep E × List (Model.protoOf (epbsFamily ep) E).Object => r.1.st) (nd, [])
    (fun r d => let u := dutyStepLog ρ y r.1 d; ((u.1.1, r.2 ++ u.1.2), u.2))
    (fun r => PendDs ρ.hash r.1.st ∧ InboxDs ρ.hash r.1.st) ds ⟨h, hin⟩
    (fun u x _ hu => by
      obtain ⟨h₃, h₄⟩ := dutyStepLog_itemLogged ρ y u.1 x hu.1 hu.2
      refine ⟨h₃, h₄, ?_⟩
      have := dutyStep_inboxDs ρ y u.1 x hu.2
      rw [← dutyStepLog_state] at this
      exact this)
  exact ⟨h₁, h₂.1⟩

theorem tickLog_itemLogged (nd : EngineNode ep E) (y : V) (t : Time)
    (h : PendDs ρ.hash nd.st) (hin : InboxDs ρ.hash nd.st) :
    ItemLogged ρ.hash nd.st (tickLog ρ nd y t).1.1.st (tickLog ρ nd y t).2 ∧
      PendDs ρ.hash (tickLog ρ nd y t).1.1.st := by
  unfold tickLog
  dsimp only
  split
  · obtain ⟨h₁, h₂⟩ := runDutiesLog_itemLogged ρ y
      ⟨(Model.protoOf (epbsFamily ep) E).clock nd.st t (Model.mempool ρ.inbox y t), nd.seen⟩
      ((Model.protoOf (epbsFamily ep) E).duties t) h hin
    obtain ⟨h₃, h₄⟩ := releaseAllLog_itemLogged ρ y none _ _ h₂
    exact ⟨ItemLogged.trans (ItemLogged.pre (fun _ => rfl) rfl h₁) h₃, h₄⟩
  · exact ⟨ItemLogged.of_eq (fun _ => rfl) rfl _, h⟩

theorem deliverLog_itemLogged (nd : EngineNode ep E) (y : V) (o) (t : Time)
    (h : PendDs ρ.hash nd.st) (hin : InboxDs ρ.hash nd.st) :
    ItemLogged ρ.hash nd.st (deliverLog ρ nd y o t).1.1.st (deliverLog ρ nd y o t).2 ∧
      PendDs ρ.hash (deliverLog ρ nd y o t).1.1.st := by
  unfold deliverLog
  dsimp only
  have hin' : InboxDs ρ.hash ((Model.protoOf (epbsFamily ep) E).process nd.st o
      (Model.digests ρ.hash o)) := by
    intro e he
    change e ∈ nd.st.inbox ++ ([(o, Model.digests ρ.hash o)] :
      List (Object (Model.pubOf E).n × List (Item (Model.pubOf E).n × Nat))) at he
    rcases List.mem_append.mp he with he | he
    · exact hin e he
    · obtain rfl := List.mem_singleton.mp he
      exact fun x hx => dsFor_digests o x hx
  obtain ⟨h₁, h₂⟩ := runDutiesLog_itemLogged ρ y
    ⟨(Model.protoOf (epbsFamily ep) E).process nd.st o (Model.digests ρ.hash o), nd.seen ++ [o]⟩
    ((Model.protoOf (epbsFamily ep) E).deliverDuties t) h hin'
  obtain ⟨h₃, h₄⟩ := releaseAllLog_itemLogged ρ y none _ _ h₂
  exact ⟨ItemLogged.trans (ItemLogged.pre (fun _ => rfl) rfl h₁) h₃, h₄⟩

end Engine

section Engine

variable {V : Type} [Fintype V] {E : Env V} (ρ : Model.Run (epbsFamily ep) E)

theorem runDuties_inboxDs (y : V) (nd : EngineNode ep E) (ds : List Duty)
    (h : InboxDs ρ.hash nd.st) : InboxDs ρ.hash (ρ.runDuties y nd ds).1.st := by
  induction ds generalizing nd with
  | nil => exact h
  | cons d ds ih =>
    rw (config := {transparency := .default}) [Model.Run.runDuties_cons]
    exact ih _ (dutyStep_inboxDs ρ y nd d h)

theorem tick_inv (nd : EngineNode ep E) (y : V) (t : Time) (h : PendDs ρ.hash nd.st)
    (hin : InboxDs ρ.hash nd.st) :
    PendDs ρ.hash (ρ.tick nd y t).1.st ∧ InboxDs ρ.hash (ρ.tick nd y t).1.st := by
  refine ⟨?_, ?_⟩
  · have := (tickLog_itemLogged ρ nd y t h hin).2
    rwa [tickLog_state] at this
  · have hc : InboxDs ρ.hash ((Model.protoOf (epbsFamily ep) E).clock nd.st t
        (Model.mempool ρ.inbox y t)) := hin
    cases hw : E.awake y t
    · rw [ρ.tick_of_asleep nd y t hw]; exact hc
    rw [ρ.tick_of_awake nd y t hw]
    exact (runDuties_inboxDs ρ y ⟨_, nd.seen⟩ _ hc).of_inbox (releaseAll_inbox ρ _ _ _)

theorem deliver_inv (nd : EngineNode ep E) (y : V) (o) (t : Time) (h : PendDs ρ.hash nd.st)
    (hin : InboxDs ρ.hash nd.st) :
    PendDs ρ.hash (ρ.deliver nd y o t).1.st ∧ InboxDs ρ.hash (ρ.deliver nd y o t).1.st := by
  refine ⟨?_, ?_⟩
  · have := (deliverLog_itemLogged ρ nd y o t h hin).2
    rwa [deliverLog_state] at this
  · have hin' : InboxDs ρ.hash ((Model.protoOf (epbsFamily ep) E).process nd.st o
        (Model.digests ρ.hash o)) := by
      intro e he
      change e ∈ nd.st.inbox ++ ([(o, Model.digests ρ.hash o)] :
        List (Object (Model.pubOf E).n × List (Item (Model.pubOf E).n × Nat))) at he
      rcases List.mem_append.mp he with he | he
      · exact hin e he
      · obtain rfl := List.mem_singleton.mp he
        exact fun x hx => dsFor_digests o x hx
    rw [ρ.deliver_eq nd y o t]
    exact (runDuties_inboxDs ρ y ⟨_, nd.seen ++ [o]⟩ _ hin').of_inbox (releaseAll_inbox ρ _ _ _)

end Engine

end Consensus.EpbsGoldilocks.CallLog

namespace Consensus.EpbsGoldilocks

open Family Wire CallLog

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

/-- Queued entries and the delivery queue carry digests naming their items, at every cut. -/
theorem itemInv_atCut (r : (epbsSystem ep V).Run) (y : V) (k : Nat) :
    PendDs r.2.hash (Reads.atCut r y k) ∧ InboxDs r.2.hash (Reads.atCut r y k) := by
  induction k with
  | zero => exact ⟨fun e he => (by cases he), fun e he => (by cases he)⟩
  | succ k ih =>
    unfold Reads.atCut at ih ⊢
    cases he : r.2.events[k]? with
    | none =>
      have hw : r.2.stateBefore (k + 1) = r.2.stateBefore k := by
        simp [Model.Run.stateBefore, List.take_add_one, he]
      rw [hw]
      exact ih
    | some e =>
      rw [r.2.stateBefore_succ he]
      cases e with
      | tick v t =>
        by_cases hy : y = v
        · subst hy
          simp only [Model.Run.step, Function.update_self]
          exact tick_inv r.2 _ y t ih.1 ih.2
        · simpa only [Model.Run.step, Function.update_of_ne hy] using ih
      | deliver v o t =>
        by_cases hy : y = v
        · subst hy
          simp only [Model.Run.step, Function.update_self]
          exact deliver_inv r.2 _ y o t ih.1 ih.2
        · simpa only [Model.Run.step, Function.update_of_ne hy] using ih
      | restart v t =>
        by_cases hy : y = v
        · subst hy
          simp only [Model.Run.step, Function.update_self]
          exact ⟨fun e he => (by cases he), fun e he => (by cases he)⟩
        · simpa only [Model.Run.step, Function.update_of_ne hy] using ih

/-- **Each event logs a block call for every proper item object it newly sees**, unless the
item's block is already stored. -/
theorem eventLog_itemLogged (r : (epbsSystem ep V).Run) (y : V) (k : Nat) :
    ItemLogged r.2.hash (Reads.atCut r y k) (Reads.atCut r y (k+1)) (eventLog r y k) := by
  have hinv := itemInv_atCut r y k
  unfold Reads.atCut eventLog at *
  cases he : r.2.events[k]? with
  | none =>
    have hw : r.2.stateBefore (k + 1) = r.2.stateBefore k := by
      simp [Model.Run.stateBefore, List.take_add_one, he]
    rw [hw]
    exact ItemLogged.refl _ _
  | some e =>
    rw [r.2.stateBefore_succ he]
    cases e with
    | tick v t =>
      by_cases hy : y = v
      · subst hy
        simp only [Model.Run.step, Function.update_self, ite_true]
        rw [← tickLog_state]
        exact (tickLog_itemLogged r.2 _ y t hinv.1 hinv.2).1
      · simp only [Model.Run.step, Function.update_of_ne hy, hy, ite_false]
        exact ItemLogged.refl _ _
    | deliver v o t =>
      by_cases hy : y = v
      · subst hy
        simp only [Model.Run.step, Function.update_self, ite_true]
        rw [← deliverLog_state]
        exact (deliverLog_itemLogged r.2 _ y o t hinv.1 hinv.2).1
      · simp only [Model.Run.step, Function.update_of_ne hy, hy, ite_false]
        exact ItemLogged.refl _ _
    | restart v t =>
      by_cases hy : y = v
      · subst hy
        simp only [Model.Run.step, Function.update_self, ite_true]
        exact ItemLogged.of_eq (fun _ => rfl) rfl _
      · simp only [Model.Run.step, Function.update_of_ne hy, hy, ite_false]
        exact ItemLogged.refl _ _

end Consensus.EpbsGoldilocks

end
