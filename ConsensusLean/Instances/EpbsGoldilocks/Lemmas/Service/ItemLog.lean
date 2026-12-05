module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.SeenLog
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Forwarding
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

end Consensus.EpbsGoldilocks.CallLog

end
