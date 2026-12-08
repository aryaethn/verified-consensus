module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.Engine
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Handlers
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Entries
import ConsensusLean.Lemmas.Model.Objects

public section

/-! # Where the blocks of a node's FG tree come from

`TreeFrom hash L`: every block of the node's FG tree is genesis or the beacon of an item object
the node has seen, signed in the proposer role of the item's slot, at the item's hash; and every
queued entry carries the hashes of its items. Every family and engine step keeps it, given that
the objects it admits come with their hashes. -/

namespace Consensus.EpbsGoldilocks.FGProjection.Calls

open Goldilocks Model Wire Consensus.EpbsGoldilocks.Family

variable {ep : EpbsParams} {p : Model.Public} (hn : 0 < p.n) (hash : Item p.n → Nat)

/-- The provenance of a block among the seen objects `S`: genesis, or the beacon of a seen item
object signed by the block's proposer for its slot, at the item's hash. -/
def Prov (ep : EpbsParams) (S : List (Object p.n)) (B : Beacon p.n) : Prop :=
  B = (clock ep p hn).toParams.genesisBlock (epbsAC (clock ep p hn)).genesisPayload ∨
    ∃ o ∈ S, ∃ i, o.msg = .item i ∧ o.auth = .signed B.proposer (.proposer B.slot) ∧
      B = i.beacon ep.genesisRoot (hash i) B.proposer ∧
      ∀ a ∈ B.fgPayload, ∃ x ∈ o.parts, x.auth = .signed a.val .fg ∧ x.msg = .data (.fg a)

variable {hn hash}

theorem prov_iff {S : List (Object p.n)} {B : Beacon p.n} : Prov hn hash ep S B ↔
    (B = (clock ep p hn).toParams.genesisBlock (epbsAC (clock ep p hn)).genesisPayload ∨
      ∃ o ∈ S, ∃ i, o.msg = .item i ∧ o.auth = .signed B.proposer (.proposer B.slot) ∧
        B = i.beacon ep.genesisRoot (hash i) B.proposer ∧
        ∀ a ∈ B.fgPayload, ∃ x ∈ o.parts, x.auth = .signed a.val .fg ∧ x.msg = .data (.fg a)) :=
  Iff.rfl

theorem Prov.mono {S S' : List (Object p.n)} {B : Beacon p.n} (h : Prov hn hash ep S B)
    (hs : S ⊆ S') : Prov hn hash ep S' B := by
  rcases h with h | ⟨o, ho, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨o, hs ho, h⟩

variable (hash) in
/-- The digests `ds` are the hashes of their items. -/
def DigestsOk (ds : List (Item p.n × Nat)) : Prop := ∀ x ∈ ds, x.2 = hash x.1

variable (hn hash) in
/-- The provenance invariant of a node. -/
def TreeFrom (L : Local ep p) : Prop :=
  (∀ B ∈ L.node.fg.tree, Prov hn hash ep L.seen B) ∧ ∀ e ∈ L.pending ++ L.inbox, DigestsOk hash e.2

theorem Prov.cases {S : List (Object p.n)} {B : Beacon p.n} (h : Prov hn hash ep S B) :
    B = (clock ep p hn).toParams.genesisBlock (epbsAC (clock ep p hn)).genesisPayload ∨
      ∃ o ∈ S, ∃ i, o.msg = .item i ∧ o.auth = .signed B.proposer (.proposer B.slot) ∧
        B = i.beacon ep.genesisRoot (hash i) B.proposer := by
  rcases h with h | ⟨o, ho, i, hm, ha, hb, _⟩
  · exact Or.inl h
  · exact Or.inr ⟨o, ho, i, hm, ha, hb⟩

/-- Each attestation in a held block is backed by a signed part of its admitted carrier. -/
theorem Prov.attestation {S : List (Object p.n)} {B : Beacon p.n} (h : Prov hn hash ep S B)
    {a : FG.Att p.n} (ha : a ∈ B.fgPayload) :
    ∃ o ∈ S, ∃ x ∈ o.parts, x.auth = .signed a.val .fg ∧ x.msg = .data (.fg a) := by
  rcases h with rfl | ⟨o, ho, _, _, _, _, h⟩
  · cases ha
  · exact ⟨o, ho, h a ha⟩

theorem TreeFrom.prov {L : Local ep p} (h : TreeFrom hn hash L) {B : Beacon p.n}
    (hB : B ∈ L.node.fg.tree) : Prov hn hash ep L.seen B := h.1 B hB

theorem TreeFrom.of {L L' : Local ep p} (h : TreeFrom hn hash L)
    (ht : L'.node.fg.tree ⊆ L.node.fg.tree) (hs : L.seen ⊆ L'.seen)
    (hq : ∀ e ∈ L'.pending ++ L'.inbox, e ∈ L.pending ++ L.inbox) : TreeFrom hn hash L' :=
  ⟨fun B hB => (h.1 B (ht hB)).mono hs, fun e he => h.2 e (hq e he)⟩

theorem TreeFrom.cert_ite {U : Local ep p} (h : TreeFrom hn hash U) {c : Prop} [Decidable c]
    (r : List (Object p.n)) (x : List (Nat × PaymentEvidence p.n)) (y : List (Bid p.n × Nat)) :
    TreeFrom hn hash (if c then {U with relay := r, certificates := x, reservations := y}
      else U) := by
  split
  · exact h
  · exact h

/-- The tree after `on_block(B)`: the tree before, and `B`. -/
theorem node_onBlock_tree {P : Goldilocks.Params} {A : NodeAC P} (self : Fin P.n)
    (st : NodeState A) (t : Time) (B : A.Blk) :
    (Node.onBlock self st t B).1.fg.tree ⊆ insert B st.fg.tree := by
  intro X hX
  unfold Node.onBlock at hX
  split at hX
  · exact Set.mem_insert_of_mem _ hX
  split at hX
  · exact Set.mem_insert_of_mem _ hX
  rename_i fg' hfg
  change fg'.blocks X.root = some X at hX
  obtain ⟨-, -, -, -, -, -, hb, -, -⟩ := Store.onBlock_fields hfg
  rw [hb] at hX
  by_cases hr : X.root = B.root
  · rw [hr, Function.update_self] at hX
    exact Or.inl (Option.some.inj hX).symm
  · rw [Function.update_of_ne hr] at hX
    exact Or.inr hX

theorem onAttestation_tree {P : Goldilocks.Params} {ACP : Type} (st : Store P ACP)
    (a : FG.Att P.n) : (st.onAttestation a).tree = st.tree := by
  obtain ⟨atts, he⟩ := st.onAttestation_eq a
  rw [he]
  rfl

theorem TreeFrom.ingest {L : Local ep p} (h : TreeFrom hn hash L) (o : Object p.n)
    {ds : List (Item p.n × Nat)} (hds : DigestsOk hash ds) :
    TreeFrom hn hash (ingest L o ds) := by
  classical
  have hsub : L.seen ⊆ o :: L.seen := fun x hx => List.mem_cons_of_mem _ hx
  unfold Family.ingest
  split
  · exact h
  split
  · exact h
  split
  · exact h
  split
  · refine ⟨h.1, fun e he => ?_⟩
    have he' : e ∈ L.pending ++ L.inbox ∨ e = (o, ds) := by
      change e ∈ (if (o, ds) ∈ L.pending then L.pending else L.pending ++ [(o, ds)]) ++ L.inbox
        at he
      split at he <;> simp only [List.mem_append, List.mem_singleton] at he ⊢ <;> tauto
    rcases he' with he' | rfl
    · exact h.2 e he'
    · exact hds
  dsimp only
  split
  · split
    · exact h.of (fun _ hX => hX) hsub (fun e he => he)
    · exact h.of (fun _ hX => hX) hsub (fun e he => he)
  · split
    · refine h.of ?_ hsub (fun e he => he)
      intro X hX
      change X ∈ (L.node.fg.onAttestation _).tree at hX
      erw [onAttestation_tree] at hX
      exact hX
    · exact h.of (fun _ hX => hX) hsub (fun e he => he)
  · exact h.of (fun _ hX => hX) hsub (fun e he => he)
  · rename_i i hi
    split
    · rename_i k s dg ha hd
      split
      · rename_i accepted
        have hdg : dg = hash i := by
          have hmem : (i, dg) ∈ ds := by
            obtain ⟨l₁, l₂, hEq, _⟩ := List.lookup_eq_some_iff.mp hd
            rw [hEq]
            exact List.mem_append_right _ List.mem_cons_self
          exact hds _ hmem
        have hprov : Prov hn hash ep (o :: L.seen) (i.beacon ep.genesisRoot dg k) := by
          refine Or.inr ⟨o, List.mem_cons_self, i, hi, ?_, ?_, ?_⟩
          · simpa only [Wire.Item.beacon, accepted.2.1] using ha
          · rw [hdg]; rfl
          · exact fun a h => (accepted.2.2.2.2.1 a h).2
        have hW : ∀ U : Local ep p, U.node.fg.tree ⊆
            insert (i.beacon ep.genesisRoot dg k) L.node.fg.tree → U.seen = o :: L.seen →
            U.pending = L.pending → U.inbox = L.inbox → TreeFrom hn hash U := by
          intro U hU hs hp hi'
          refine ⟨fun B hB => ?_, fun e he => h.2 e (by rw [hp, hi'] at he; exact he)⟩
          rw [hs]
          rcases hU hB with rfl | hB
          · exact hprov
          · exact (h.1 B hB).mono hsub
        refine TreeFrom.cert_ite ?_ _ _ _
        exact hW _ (node_onBlock_tree _ _ _ _) rfl rfl rfl
      · exact h.of (fun _ hX => hX) hsub (fun e he => he)
    · exact h.of (fun _ hX => hX) hsub (fun e he => he)


theorem TreeFrom.release {L : Local ep p} (h : TreeFrom hn hash L) :
    TreeFrom hn hash (release L) := by
  classical
  unfold Family.release
  dsimp only
  split <;> exact h

theorem TreeFrom.retry (k : Nat) {L : Local ep p} (h : TreeFrom hn hash L) :
    TreeFrom hn hash (retry k L) := by
  classical
  induction k generalizing L with
  | zero => exact h
  | succ k ih =>
    unfold Family.retry
    split
    · exact h
    · rename_i e he
      have he' : e ∈ L.pending := List.mem_of_find?_eq_some he
      have h' : TreeFrom hn hash {L with pending := L.pending.erase e} :=
        h.of (fun _ hX => hX) (fun _ hx => hx) (fun f hf => by
          rcases List.mem_append.mp hf with hf | hf
          · exact List.mem_append_left _ (List.mem_of_mem_erase hf)
          · exact List.mem_append_right _ hf)
      exact ih ((h'.ingest e.1 (h.2 e (List.mem_append_left _ he'))).release)

theorem TreeFrom.noteProposals {L : Local ep p} (h : TreeFrom hn hash L)
    (xs : List (Object p.n)) (ds : List (Item p.n × Nat)) :
    TreeFrom hn hash (noteProposals L xs ds) := h

theorem TreeFrom.process {L : Local ep p} (h : TreeFrom hn hash L) (o : Object p.n)
    {ds : List (Item p.n × Nat)} (hds : DigestsOk hash ds) :
    TreeFrom hn hash (process L o ds) := by
  unfold Family.process
  apply List.foldlRecOn (motive := TreeFrom hn hash) _ _ (h.noteProposals _ _)
  intro U hU x _
  exact ((hU.ingest x hds).release).retry _

theorem TreeFrom.transition {L : Local ep p} (h : TreeFrom hn hash L)
    (r : Goldilocks.NodeState (epbsAC (params L)) × List (Goldilocks.Cut (epbsAC (params L))))
    (hr : r.1.fg.tree ⊆ L.node.fg.tree) : TreeFrom hn hash (transition L r) :=
  h.of hr (fun _ hx => hx) (fun _ he => he)

theorem TreeFrom.publish {L : Local ep p} (h : TreeFrom hn hash L) (origin : Option (Object p.n))
    (r : Goldilocks.NodeState (epbsAC (params L)) × List (Goldilocks.Cut (epbsAC (params L))))
    (hr : r.1.fg.tree ⊆ L.node.fg.tree) : TreeFrom hn hash (publish L origin r) :=
  h.of hr (fun _ hx => hx) (fun _ he => he)

theorem TreeFrom.recordOwn {L : Local ep p} (h : TreeFrom hn hash L) (o : Object p.n)
    {ds : List (Item p.n × Nat)} (hds : DigestsOk hash ds) :
    TreeFrom hn hash (recordOwn L o ds) := by
  classical
  have hU := (((h.noteProposals [o] ds).ingest o hds).release).retry
    (if L.atTick then 0 else
      (Family.release (Family.ingest (Family.noteProposals L [o] ds) o ds)).pending.length)
  unfold Family.recordOwn
  dsimp only
  have hite : ∀ {c : Prop} [Decidable c] {A B : Local ep p}, TreeFrom hn hash A →
      TreeFrom hn hash B → TreeFrom hn hash (if c then A else B) := by
    intro c _ A B hA hB; split; exacts [hA, hB]
  split
  · exact hite ((hU.publish _ _ (fun _ hX => hX)).retry _) hU
  · exact hU

theorem TreeFrom.act {L : Local ep p} (h : TreeFrom hn hash L) (d : Duty) :
    TreeFrom hn hash (act L d).1 := by
  classical
  cases d with
  | retry => exact h.retry _
  | receive t =>
    have h' : TreeFrom hn hash {L with time := t, inbox := []} :=
      h.of (fun _ hX => hX) (fun _ hx => hx) (fun e he => by
        simp only [List.append_nil] at he
        exact List.mem_append_left _ he)
    have hf := List.foldlRecOn (motive := TreeFrom hn hash) L.inbox
      (fun W (o, ds) => Family.process W o ds) h' (fun W hw e he =>
        hw.process e.1 (h.2 e (List.mem_append_right _ he)))
    exact hf
  | tick t => exact h.of (fun _ hX => hX) (fun _ hx => hx) (fun _ he => he)
  | propose s =>
    simp only [Family.act]
    split <;> exact h
  | offer s =>
    simp only [Family.act]
    split <;> exact h
  | release => exact h.release
  | attest =>
    simp only [Family.act]
    split
    · exact h
    split
    · exact h
    split
    · exact h
    · exact h


/-! ## Engine steps -/

section Engine

variable {V : Type} [Fintype V] {E : Env V}
  (rho : Model.Run (epbsFamily ep) E) {hn' : 0 < (pubOf E).n}

theorem digests_ok (o : Object (pubOf E).n) : DigestsOk rho.hash (digests rho.hash o) := by
  intro x hx
  obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
  rfl

theorem TreeFrom.releaseAll {nd : Model.Node (Pr ep E)} (h : TreeFrom hn' rho.hash nd.st)
    (k : Key (pubOf E)) (cs : List (Pr ep E).Object) :
    TreeFrom hn' rho.hash (releaseAll (Pr ep E) rho.hash k nd cs).1.st := by
  induction cs generalizing nd with
  | nil => exact h
  | cons c cs ih =>
    unfold Model.releaseAll
    split
    · exact ih (h.recordOwn c (digests_ok rho c))
    · exact ih h

theorem TreeFrom.dutyStep {nd : Model.Node (Pr ep E)} (h : TreeFrom hn' rho.hash nd.st) (v : V)
    (d : (Pr ep E).Duty) : TreeFrom hn' rho.hash (rho.dutyStep v nd d).1.st := by
  rw [Run.dutyStep_eq]
  split
  · exact TreeFrom.releaseAll rho (nd := ⟨((Pr ep E).act nd.st d).1, nd.seen⟩) (h.act d) _ _
  · exact h

theorem TreeFrom.runDuties {nd : Model.Node (Pr ep E)} (h : TreeFrom hn' rho.hash nd.st) (v : V)
    (ds : List (Pr ep E).Duty) : TreeFrom hn' rho.hash (rho.runDuties v nd ds).1.st := by
  induction ds generalizing nd with
  | nil => exact h
  | cons d ds ih =>
    rw [Run.runDuties_cons]
    exact ih (h.dutyStep rho v d)

theorem TreeFrom.tick {nd : Model.Node (Pr ep E)} (h : TreeFrom hn' rho.hash nd.st) (v : V)
    (t : Time) : TreeFrom hn' rho.hash (rho.tick nd v t).1.st := by
  have h₁ : TreeFrom hn' rho.hash ((Pr ep E).clock nd.st t (mempool rho.inbox v t)) :=
    h.of (fun _ hX => hX) (fun _ hx => hx) (fun _ he => he)
  cases hw : E.awake v t
  · rw [Run.tick_of_asleep rho nd v t hw]
    exact h₁
  · rw [Run.tick_of_awake rho nd v t hw]
    exact TreeFrom.releaseAll rho (TreeFrom.runDuties rho (nd := ⟨_, nd.seen⟩) h₁ v _) _ _

theorem TreeFrom.deliver {nd : Model.Node (Pr ep E)} (h : TreeFrom hn' rho.hash nd.st) (v : V)
    (o : (Pr ep E).Object) (t : Time) : TreeFrom hn' rho.hash (rho.deliver nd v o t).1.st := by
  have h₁ : TreeFrom hn' rho.hash ((Pr ep E).process nd.st o (digests rho.hash o)) := by
    refine ⟨h.1, fun e he => ?_⟩
    rcases List.mem_append.mp he with he | he
    · exact h.2 e (List.mem_append_left _ he)
    · rcases List.mem_append.mp he with he | he
      · exact h.2 e (List.mem_append_right _ he)
      · obtain rfl := List.mem_singleton.mp he
        exact digests_ok rho o
  rw [Run.deliver_eq]
  exact TreeFrom.releaseAll rho (TreeFrom.runDuties rho (nd := ⟨_, nd.seen ++ [o]⟩) h₁ v _) _ _

variable [DecidableEq V] in
/-- Every node of the run keeps the provenance invariant. -/
theorem treeFrom_stateBefore (e : Nat) (v : V) :
    TreeFrom hn' rho.hash (rho.stateBefore e v).st := by
  induction e generalizing v with
  | zero =>
    refine ⟨fun B hB => Or.inl ?_, fun e he => ?_⟩
    swap
    · change e ∈ ([] : List (Object (pubOf E).n × List (Item (pubOf E).n × Nat))) ++ [] at he
      simp at he
    change (Store.init _).blocks B.root = some B at hB
    simp only [Store.init] at hB
    split at hB
    · exact (Option.some.inj hB).symm
    · cases hB
  | succ e ih =>
    cases he : rho.events[e]? with
    | none =>
      have h : rho.events.length ≤ e := List.getElem?_eq_none_iff.mp he
      simp only [Run.stateBefore, List.take_of_length_le h,
        List.take_of_length_le (by omega : rho.events.length ≤ e + 1)] at ih ⊢
      exact ih v
    | some ev =>
      rw [Run.stateBefore_succ rho he]
      by_cases hv : v = ev.node
      · subst hv
        cases ev with
        | tick w t =>
          simp only [Event.node, Run.step, Function.update_self]
          exact (ih w).tick rho w t
        | deliver w o t =>
          simp only [Event.node, Run.step, Function.update_self]
          exact (ih w).deliver rho w o t
        | restart w t =>
          simp only [Event.node, Run.step, Function.update_self]
          refine (ih w).of (fun _ hX => hX) (fun _ hx => hx) (fun e he => ?_)
          change e ∈ ([] : List (Object (pubOf E).n × List (Item (pubOf E).n × Nat))) ++ [] at he
          simp at he
      · rw [step_other rho (rho.stateBefore e) ev hv]
        exact ih v

end Engine

end Consensus.EpbsGoldilocks.FGProjection.Calls

end
