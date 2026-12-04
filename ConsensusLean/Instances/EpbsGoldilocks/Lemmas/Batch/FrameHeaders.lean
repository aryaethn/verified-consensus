module
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Protocol
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AttestDuty
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FullParentSample
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Model.Objects

/-! # Accepted FG headers are retained at the output boundary -/

public section

namespace Consensus.EpbsGoldilocks.Family

open Goldilocks Model Wire

variable {ep : EpbsParams} {p : Public}

def Covered (L : Local ep p) : Prop :=
  (∀ B ∈ L.node.ac.blocks.map Prod.fst, eraseBlock B = B) ∧
  ∀ B : Beacon p.n, L.node.fg.blocks B.root = some B ↔ B ∈ L.node.ac.blocks.map Prod.fst

theorem Covered.erase {L : Local ep p} (h : Covered L) :
    (eraseState L.node.ac).blocks = L.node.ac.blocks := by
  change L.node.ac.blocks.map (Prod.map eraseBlock id) = _
  conv_rhs => rw [← List.map_id L.node.ac.blocks]
  apply List.map_congr_left
  rintro ⟨B,u⟩ hm
  change (eraseBlock B,u) = (B,u)
  rw [h.1 B (List.mem_map_of_mem (f := Prod.fst) hm)]

theorem Covered.keep {L U : Local ep p} (h : Covered L)
    (hf : U.node.fg.blocks = L.node.fg.blocks)
    (ha : U.node.ac.blocks = L.node.ac.blocks ∨ U.node.ac.blocks = (eraseState L.node.ac).blocks) :
    Covered U := by
  have ha := ha.elim id (·.trans h.erase)
  unfold Covered
  rwa [hf, ha]

theorem optimistic_blocks (sp : AC.ACParams) (A : State sp.n) (Φ : Frame sp.n) (t : Time) :
    (EpbsGoldilocks.AC.optimistic sp A Φ t).blocks = A.blocks := by
  classical
  unfold EpbsGoldilocks.AC.optimistic EpbsGoldilocks.AC.record
  dsimp only
  split <;> split_ifs <;> rfl

theorem receive_blocks (sp : AC.ACParams) (A : State sp.n) (t : Time) (m : Message sp.n) :
    (EpbsGoldilocks.AC.receive sp A t m).blocks = A.blocks := by
  cases m <;> dsimp only [EpbsGoldilocks.AC.receive] <;> (try split_ifs) <;> rfl

open EpbsGoldilocks.AC in
theorem tryHead_blocks (sp : Goldilocks.AC.ACParams) (A : State sp.n) (Φ : Frame sp.n)
    (t : Time) (k : Fin sp.n) : (tryHead sp A Φ t k).1.blocks = A.blocks := by
  unfold tryHead
  dsimp only
  generalize hw : walk sp A Φ t false = w
  obtain ⟨U, x, d⟩ := w
  have hU : U.blocks = A.blocks := by
    rw [← show (walk sp A Φ t false).1.blocks = A.blocks from rfl, hw]
  split
  · rfl
  split
  · rfl
  split
  · exact hU
  rw [optimistic_blocks, receive_blocks, hU]

open EpbsGoldilocks.AC in
theorem tick_blocks (sp : Goldilocks.AC.ACParams) (A : State sp.n) (Φ : Frame sp.n)
    (t : Time) (k : Fin sp.n) : (tick sp A Φ t k).1.blocks = A.blocks := by
  unfold tick
  dsimp only
  split
  · rfl
  split
  · exact tryHead_blocks ..
  split
  · have hU : (if sp.slot t = 0 then A else regular sp A Φ t (sp.slot t - 1)).blocks =
        A.blocks := by
      split
      · rfl
      · unfold regular record
        dsimp only
        split <;> (try split_ifs) <;> rfl
    generalize (if sp.slot t = 0 then A else regular sp A Φ t (sp.slot t - 1)) = U at hU
    split
    · rw [receive_blocks, hU]
    · exact hU
  · rfl

theorem Covered.onMessage {L : Local ep p} (h : Covered L) (m : Message p.n) :
    Covered (transition L (Goldilocks.Node.onMessage L.key L.node L.time m)) := by
  let U := transition L (Goldilocks.Node.onMessage L.key L.node L.time m)
  refine h.keep (U := U) rfl (Or.inr ?_)
  let Φ := eraseFrame (show Frame p.n from Goldilocks.Node.frame L.node)
  let A := EpbsGoldilocks.AC.receive (params L) (eraseState L.node.ac) L.time m
  change (EpbsGoldilocks.AC.tryHead (params L)
    (EpbsGoldilocks.AC.optimistic (params L) A Φ L.time) Φ L.time L.key).1.blocks = _
  exact (tryHead_blocks ..).trans ((optimistic_blocks ..).trans (receive_blocks ..))

private theorem Covered.onMessage_publish {L : Local ep p} {origin : Option (Wire.Object p.n)}
    (h : Covered L) (m : Message p.n) :
    Covered (publish L origin (Goldilocks.Node.onMessage L.key L.node L.time m)) :=
  Covered.keep (h.onMessage m) rfl (Or.inl rfl)

theorem Covered.onBlock {L : Local ep p} (h : Covered L) (B : Beacon p.n)
    (hErase : eraseBlock B = B) :
    Covered {L with node := (Goldilocks.Node.onBlock L.key L.node L.time B).1} := by
  classical
  unfold Goldilocks.Node.onBlock
  split
  · exact h
  split
  · exact h
  rename_i fg hf
  obtain ⟨hnew, hstore⟩ := store_onBlock_blocks hf
  let A := eraseState L.node.ac
  let Φ := eraseFrame (show Frame p.n from Goldilocks.Node.frame {L.node with fg := fg})
  let W := if ∃ C u, (C,u) ∈ A.blocks ∧ C.root = (eraseBlock B).root then A else
    {A with blocks := (eraseBlock B,L.time) :: A.blocks}
  have hblocks :
      (Goldilocks.Node.acCall L.key {L.node with fg := fg} L.time (.block B)).1.ac.blocks =
        W.blocks := by
    change (EpbsGoldilocks.AC.tryHead (params L)
      (EpbsGoldilocks.AC.optimistic (params L) W Φ L.time) Φ L.time L.key).1.blocks = _
    exact (tryHead_blocks ..).trans (optimistic_blocks ..)
  change (∀ C ∈ _, eraseBlock C = C) ∧ (∀ C, fg.blocks C.root = some C ↔ C ∈ _)
  rw [hblocks]
  have fresh (C : Beacon p.n) (hr : C.root = B.root) : C ∉ L.node.ac.blocks.map Prod.fst := by
    intro hm
    have hb := (h.2 C).mpr hm
    rw [hr, hnew] at hb
    cases hb
  have hnone : ¬ ∃ C u, (C,u) ∈ A.blocks ∧ C.root = (eraseBlock B).root := by
    rintro ⟨C,u,hm,hr⟩
    exact fresh C hr (List.mem_map_of_mem (f := Prod.fst) (h.erase ▸ hm))
  have hw : W.blocks = (B,L.time) :: L.node.ac.blocks := by
    change (if _ then A else {A with blocks := _}).blocks = _
    rw [ite_eq_right hnone]
    change (eraseBlock B,L.time) :: (eraseState L.node.ac).blocks = _
    rw [hErase, h.erase]
  rw [hw]
  let retained : List (Beacon p.n) := L.node.ac.blocks.map Prod.fst
  change (∀ C : Beacon p.n, C ∈ B :: retained → eraseBlock C = C) ∧
    (∀ C : Beacon p.n, fg.blocks C.root = some C ↔ C ∈ B :: retained)
  constructor
  · intro C hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact hErase
    · exact h.1 C hc
  · intro (C : Beacon p.n)
    rw [List.mem_cons, hstore]
    by_cases hr : C.root = B.root
    · have hnot : C ∉ retained := fresh C hr
      rw [hr, Function.update_self, or_iff_left hnot]
      exact Option.some_inj.trans eq_comm
    · rw [Function.update_of_ne hr, or_iff_right (fun he => hr (congrArg Block.root he))]
      exact h.2 C

/-- **An FG-accepted block enters the AC path log at the call time.** -/
theorem Covered.onBlock_admits {L : Local ep p} (h : Covered L) (B : Beacon p.n)
    (hErase : eraseBlock B = B) (hslot : ¬ (params L).toParams.slotOf L.time < B.slot)
    {fg : Goldilocks.Store (params L).toParams (Header p.n)} (hf : L.node.fg.onBlock B = some fg) :
    (B, L.time) ∈ (Goldilocks.Node.onBlock L.key L.node L.time B).1.ac.blocks := by
  classical
  obtain ⟨hnew, -⟩ := store_onBlock_blocks hf
  unfold Goldilocks.Node.onBlock
  rw [ite_eq_right_of_eq_false _ _ (eq_false hslot), hf]
  dsimp only
  let A := eraseState L.node.ac
  let Φ := eraseFrame (show Frame p.n from Goldilocks.Node.frame {L.node with fg := fg})
  let W := if ∃ C u, (C,u) ∈ A.blocks ∧ C.root = (eraseBlock B).root then A else
    {A with blocks := (eraseBlock B,L.time) :: A.blocks}
  have hblocks :
      (Goldilocks.Node.acCall L.key {L.node with fg := fg} L.time (.block B)).1.ac.blocks =
        W.blocks := by
    change (EpbsGoldilocks.AC.tryHead (params L)
      (EpbsGoldilocks.AC.optimistic (params L) W Φ L.time) Φ L.time L.key).1.blocks = _
    exact (tryHead_blocks ..).trans (optimistic_blocks ..)
  rw [hblocks]
  have hnone : ¬ ∃ C u, (C,u) ∈ A.blocks ∧ C.root = (eraseBlock B).root := by
    rintro ⟨C,u,hm,hr⟩
    have hb := (h.2 C).mpr (List.mem_map_of_mem (f := Prod.fst) (h.erase ▸ hm))
    rw [hr, hErase, hnew] at hb
    cases hb
  change (B, L.time) ∈ (if _ then A else {A with blocks := _}).blocks
  rw [ite_eq_right hnone]
  change (B, L.time) ∈ (eraseBlock B, L.time) :: A.blocks
  rw [hErase]
  exact List.mem_cons_self

theorem Covered.ingest {L : Local ep p} (h : Covered L) (o : Object p.n)
    (ds : List (Item p.n × Nat)) : Covered (Family.ingest L o ds) := by
  classical
  unfold Family.ingest
  dsimp only
  split
  · exact h
  split
  · exact h
  split
  · exact h
  split
  · exact h
  split
  · rename_i m hm
    split
    · exact Covered.onMessage_publish (origin := some o) h m
    · exact h
  · split
    · refine h.keep ?_ (Or.inl rfl)
      change (Store.onAttestation L.node.fg _).blocks = _
      unfold Store.onAttestation
      split <;> rfl
    · exact h
  · exact h
  · rename_i i hi
    split
    · rename_i k s dg ha hd
      split
      · let B := i.beacon ep.genesisRoot dg k
        let held := i.header.heads.held.filter fun v => v.slot + 1 = s
        let decl := Function.update L.node.ac.declarations B.root
          (⟨held, i.header.heads.support ∩ held⟩ : Declaration p.n Node)
        let U : Local ep p := {L with
          seen := o :: L.seen
          relay := if o.auth = .none then L.relay else o :: L.relay
          node := {L.node with ac := {L.node.ac with declarations := decl}}}
        let W := publish U (some o) (Goldilocks.Node.onBlock U.key U.node U.time B)
        have hw : Covered W := Covered.onBlock (L := U) h B rfl
        change Covered (if W.node.fg.blocks B.root = some B then _ else W)
        split <;> exact hw
      · exact h
    · exact h

private def HoldsBlock (B : Beacon p.n) (t : Time) (U : Local ep p) : Prop :=
  (B, t) ∈ U.node.ac.blocks

open Classical in
/-- **An admitted honest item enters the AC path log at its ingest time.** The item passes the
seen, future-slot and dependency guards and the header checks, and the FG store accepts it. -/
theorem Covered.ingest_admits {L : Local ep p} (h : Covered L) {o : Object p.n}
    {ds : List (Item p.n × Nat)} {i : Item p.n} {k : Fin p.n} {s dg : Nat}
    (hm : o.msg = .item i) (ha : o.auth = .signed k (.proposer s)) (hd : ds.lookup i = some dg)
    (hseen : o ∉ L.seen) (hfut : ¬ futureSlot L o) (hmiss : ¬ missingDependency L o)
    (hc : (L.node.fg.blocks (i.beacon ep.genesisRoot dg k).root).isNone ∧ i.slot = s ∧
      i.header.bid.slot = s ∧
      (∃ P, L.node.fg.blocks (parentRoot ep.genesisRoot i.parent) = some P ∧
        (i.header.parentPayload = none ∨ i.header.parentPayload = some P.acPayload.bid.digest)) ∧
      (∀ a ∈ i.atts, a.WellFormed ∧ ∃ x ∈ o.parts,
        x.auth = .signed a.val .fg ∧ x.msg = .data (.fg a)) ∧
      (i.header.bid.builder = k ∨ backed o.parts (.bid i.header.bid)))
    (hslot : ¬ (params L).toParams.slotOf L.time < (i.beacon ep.genesisRoot dg k).slot)
    {fg : Goldilocks.Store (params L).toParams (Header p.n)}
    (hf : L.node.fg.onBlock (i.beacon ep.genesisRoot dg k) = some fg) :
    (i.beacon ep.genesisRoot dg k, L.time) ∈ (Family.ingest L o ds).node.ac.blocks := by
  classical
  change HoldsBlock _ _ _
  unfold Family.ingest
  rw [ite_eq_right_of_eq_false _ _
      (eq_false (by rintro ⟨_, h | ⟨_, h⟩⟩ <;> rw [hm] at h <;> cases h)),
    ite_eq_right_of_eq_false _ _ (eq_false hseen), ite_eq_right_of_eq_false _ _ (eq_false hfut),
    ite_eq_right_of_eq_false _ _ (eq_false hmiss)]
  dsimp only
  split
  · rename_i h'; rw [hm] at h'; cases h'
  · rename_i h'; rw [hm] at h'; cases h'
  · rename_i h'; rw [hm] at h'; cases h'
  rename_i i' hi'
  have hii : i' = i := by rw [hm] at hi'; cases hi'; rfl
  subst hii
  split
  · rename_i k' s' dg' ha' hd'
    obtain ⟨rfl, rfl⟩ : k' = k ∧ s' = s := by
      rw [ha] at ha'; cases ha'; exact ⟨rfl, rfl⟩
    obtain rfl : dg' = dg := Option.some.inj (hd'.symm.trans hd)
    split
    · let B := i'.beacon ep.genesisRoot dg' k'
      let held := i'.header.heads.held.filter fun v => v.slot + 1 = s'
      let decl := Function.update L.node.ac.declarations B.root
        (⟨held, i'.header.heads.support ∩ held⟩ : Declaration p.n Node)
      let U : Local ep p := {L with
        seen := o :: L.seen
        relay := if o.auth = .none then L.relay else o :: L.relay
        node := {L.node with ac := {L.node.ac with declarations := decl}}}
      have hU : Covered U := h.keep rfl (Or.inl rfl)
      have hw := Covered.onBlock_admits (L := U) hU B rfl hslot hf
      let W := publish U (some o) (Goldilocks.Node.onBlock U.key U.node U.time B)
      change HoldsBlock B L.time (if W.node.fg.blocks B.root = some B then _ else W)
      split <;> exact hw
    · rename_i hn; exact (hn hc).elim
  · rename_i hn
    exact (hn k s dg ha hd).elim

theorem Covered.release {L : Local ep p} (h : Covered L) : Covered (Family.release L) := by
  unfold Family.release
  dsimp only
  split <;> exact h

theorem Covered.retry (k : Nat) {L : Local ep p} (h : Covered L) :
    Covered (Family.retry k L) := by
  classical
  induction k generalizing L with
  | zero => exact h
  | succ k ih =>
    simp only [Family.retry]
    split
    · exact h
    · rename_i e he
      have h' : Covered {L with pending := L.pending.erase e} := h
      exact ih ((h'.ingest e.1 e.2).release)

theorem Covered.process {L : Local ep p} (h : Covered L) (o : Object p.n)
    (ds : List (Item p.n × Nat)) : Covered (Family.process L o ds) := by
  unfold Family.process
  have hn : Covered (Family.noteProposals L o.parts ds) := h
  apply List.foldlRecOn (motive := Covered) _ _ hn
  intro U hu x _
  exact ((hu.ingest x ds).release).retry _

theorem Covered.recordOwn {L : Local ep p} (h : Covered L) (o : Object p.n)
    (ds : List (Item p.n × Nat)) : Covered (Family.recordOwn L o ds) := by
  have hn : Covered (Family.noteProposals L [o] ds) := h
  let v := Family.release (Family.ingest (Family.noteProposals L [o] ds) o ds)
  have hu : Covered (Family.retry (if L.atTick then 0 else v.pending.length) v) :=
    ((hn.ingest o ds).release).retry _
  unfold Family.recordOwn
  dsimp only
  generalize Family.retry (if L.atTick then 0 else v.pending.length) v = U at hu ⊢
  split
  · split
    · exact (hu.onMessage_publish _).retry _
    · exact hu
  · exact hu

theorem Covered.act {L : Local ep p} (h : Covered L) (d : Duty) :
    Covered (Family.act L d).1 := by
  classical
  cases d with
  | retry => exact h.retry _
  | receive t =>
    apply (show ∀ U, Covered U → Covered {U with outbox := []} from fun _ hu => hu)
    have h' : Covered {L with time := t, inbox := []} := h
    apply List.foldlRecOn (motive := Covered) _ _ h'
    intro U hu e _
    exact hu.process e.1 e.2
  | release => exact h.release
  | tick t => exact h.keep rfl (Or.inr (tick_blocks ..))
  | propose s =>
    simp only [Family.act]
    split <;> refine h.keep rfl (Or.inr ?_) <;> (
      change (EpbsGoldilocks.AC.proposal (params L) (eraseState L.node.ac)
        (eraseFrame (show Frame p.n from Goldilocks.Node.frame L.node)) L.time).1.blocks = _
      unfold EpbsGoldilocks.AC.proposal
      dsimp only
      split <;> rfl)
  | offer s =>
    simp only [Family.act]
    split <;> exact h
  | attest =>
    by_cases hp : (params L).toParams.IsPublic L.time
    · rw [Family.act_attest_of_public L hp]
      dsimp only
      split
      · exact h.keep rfl (Or.inr rfl)
      · split <;> exact h.keep rfl (Or.inr rfl)
    · rw [Family.act_attest_of_not_public L hp]
      exact h

theorem Covered.init (k : Fin p.n) (own : Role → Bool) :
    Covered (Family.init ep p k own) := by
  let a := epbsAC (clock ep p (Nat.zero_lt_of_lt k.isLt))
  let G := (clock ep p (Nat.zero_lt_of_lt k.isLt)).toParams.genesisBlock a.genesisPayload
  change (∀ B ∈ [G], eraseBlock B = B) ∧
    ∀ B, (if B.root = ep.genesisRoot then some G else none) = some B ↔ B ∈ [G]
  refine ⟨?_, ?_⟩
  · intro B hB
    obtain rfl := List.mem_singleton.mp hB
    rfl
  · intro B
    rw [List.mem_singleton]
    constructor
    · split
      · exact fun h => (Option.some.inj h).symm
      · intro h; cases h
    · rintro rfl
      exact ite_eq_left rfl

theorem covered_atCut {V : Type} [Fintype V] [DecidableEq V]
    (r : (epbsSystem ep V).Run) (v : V) (i : Nat) : Covered (Reads.atCut r v i) := by
  induction i with
  | zero => exact Covered.init _ _
  | succ i ih =>
    unfold Reads.atCut at ih ⊢
    cases he : r.2.events[i]? with
    | none =>
      simpa only [Run.stateBefore, List.take_add_one, he, Option.toList_none, List.append_nil]
        using ih
    | some e =>
      rw [r.2.stateBefore_succ he]
      by_cases hw : e.node = v
      · cases e with
        | tick w t =>
          change w = v at hw
          subst w
          simp only [Run.step, Function.update_self]
          exact r.2.tick_invariant Covered _ v t (fun s d _ hs => hs.act d)
            (fun s o ds _ hs => hs.recordOwn o ds) ih
        | deliver w o t =>
          change w = v at hw
          subst w
          simp only [Run.step, Function.update_self]
          exact r.2.deliver_invariant Covered _ v o t (fun s d _ hs => hs.act d)
            (fun s x ds _ hs => hs.recordOwn x ds) ih
        | restart w t =>
          change w = v at hw
          subst w
          simp only [Run.step, Function.update_self]
          exact ih.keep rfl (Or.inr rfl)
      · cases e <;> simp only [Event.node] at hw <;>
          simpa only [Run.step, Function.update_of_ne (Ne.symm hw)] using ih

/-- Every header in the current FG frame is retained in the AC path log. -/
theorem frame_header_retained {V : Type} [Fintype V] [DecidableEq V]
    (r : (epbsSystem ep V).Run) (v : V) (i : Nat) :
    let L := Reads.atCut r v i
    ∀ B ∈ (Goldilocks.Node.frame L.node).tree, B ∈ L.node.ac.blocks.map Prod.fst := by
  intro L B hB
  exact ((covered_atCut r v i).2 B).mp hB.1

/-- The FG store and the AC path log hold the same headers, pruned or not. -/
theorem store_header_retained {V : Type} [Fintype V] [DecidableEq V]
    (r : (epbsSystem ep V).Run) (v : V) (i : Nat) (B : Beacon (Fintype.card V)) :
    (Reads.atCut r v i).node.fg.blocks B.root = some B ↔
      B ∈ (Reads.atCut r v i).node.ac.blocks.map Prod.fst :=
  (covered_atCut r v i).2 B

end Consensus.EpbsGoldilocks.Family

end
