module
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Protocol
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.OwnHeadProvenance
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.SeenKnown
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Lemmas.Model.Protection
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # A ready proposer proposes its mempool

At the start of a positive slot, a proposer ready then ticks, has joined (its last
restart is more than a catch-up before), and releases an item. The released beacon
carries the mempool read by that tick's clock: no handler before the proposal duty
rewrites the AC input. -/

public section

namespace Consensus.EpbsGoldilocks

open Model

section Input

variable {ep : EpbsParams} {p : Model.Public}

private theorem input_optimistic (sp : Goldilocks.AC.ACParams) (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) : (AC.optimistic sp A Φ t).input = A.input := by
  unfold AC.optimistic
  dsimp only
  split <;> split <;> (try rfl) <;> simp only [AC.record] <;> split <;> rfl

private theorem input_tryHead (sp : Goldilocks.AC.ACParams) (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) (k : Fin sp.n) :
    (AC.tryHead sp A Φ t k).1.input = A.input := by
  unfold AC.tryHead
  dsimp only
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  rw [input_optimistic]
  unfold AC.receive
  rfl

private theorem input_message (L : Family.Local ep p) (m : Message p.n) :
    (Goldilocks.Node.onMessage L.key L.node L.time m).1.ac.input = L.node.ac.input := by
  change (AC.tryHead _
    (AC.optimistic _ (AC.receive _ (eraseState L.node.ac) _ m) _ _) _ _ _).1.input = _
  rw (config := {transparency := .default}) [input_tryHead, input_optimistic]
  cases m <;> simp only [AC.receive] <;> (first | rfl | split <;> rfl)

private theorem input_block (L : Family.Local ep p) (B : Beacon p.n) :
    (Goldilocks.Node.onBlock L.key L.node L.time B).1.ac.input = L.node.ac.input := by
  classical
  unfold Goldilocks.Node.onBlock
  split <;> try rfl
  split <;> try rfl
  change (AC.tryHead _
    (AC.optimistic _ (if _ then eraseState L.node.ac else _) _ _) _ _ _).1.input = _
  rw (config := {transparency := .default}) [input_tryHead, input_optimistic]
  split <;> rfl

private theorem input_tick (sp : Goldilocks.AC.ACParams) (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) (k : Fin sp.n) :
    (AC.tick sp A Φ t k).1.input = A.input := by
  have hr (s : Nat) : (AC.regular sp A Φ t s).input = A.input := by
    unfold AC.regular
    dsimp only
    split <;> (try rfl)
    split <;> (try rfl)
    unfold AC.record
    split <;> rfl
  unfold AC.tick
  dsimp only
  split <;> try rfl
  split
  · exact input_tryHead ..
  split <;> try rfl
  split <;> dsimp only [AC.receive] <;> split <;> first | rfl | exact hr _

private def localInput (L : Family.Local ep p) : Nat := L.node.ac.input

set_option backward.isDefEq.respectTransparency false in
private theorem input_ingest (L : Family.Local ep p) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) :
    localInput (Family.ingest L o ds) = localInput L := by
  classical
  unfold Family.ingest
  dsimp only
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split
  next =>
    split
    · exact input_message ..
    · rfl
  next => split <;> rfl
  next => rfl
  next =>
    rename_i i _
    split
    next =>
      rename_i k s dg _ _
      split
      · let B := i.beacon ep.genesisRoot dg k
        let held := i.header.heads.held.filter fun v => v.slot + 1 = s
        let decl := Function.update L.node.ac.declarations B.root
          ⟨held, i.header.heads.support ∩ held⟩
        let W : Family.Local ep p := {L with
          seen := o :: L.seen, relay := if o.auth = .none then L.relay else o :: L.relay
          node := {L.node with ac := {L.node.ac with declarations := decl}}}
        generalize hU :
          Family.publish W (some o) (Goldilocks.Node.onBlock W.key W.node W.time B) = U
        have he : localInput U = localInput L := by
          rw [← hU]
          exact input_block W B
        split <;> exact he
      · rfl
    next => rfl

private theorem input_release (L : Family.Local ep p) :
    localInput (Family.release L) = localInput L := by
  simp only [Family.release]
  split <;> rfl

private theorem input_retry (L : Family.Local ep p) (k : Nat) :
    localInput (Family.retry k L) = localInput L := by
  induction k generalizing L with
  | zero => rfl
  | succ k ih =>
    simp only [Family.retry]
    split
    · rfl
    · rw [ih, input_release, input_ingest]
      rfl

set_option backward.isDefEq.respectTransparency false in
private theorem input_recordOwn (L : Family.Local ep p) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) :
    (Family.recordOwn L o ds).node.ac.input = L.node.ac.input := by
  change localInput _ = localInput L
  let R := Family.release (Family.ingest (Family.noteProposals L [o] ds) o ds)
  let U := Family.retry (if L.atTick then 0 else R.pending.length) R
  have hR : localInput U = localInput L := by
    unfold U
    rw [input_retry, input_release, input_ingest]
    rfl
  simp only [Family.recordOwn]
  cases hm : o.msg with
  | item _ => exact hR
  | data a =>
    cases a with
    | fg | forwarded | forward | messageForward => exact hR
    | ac m =>
      cases m <;> try exact hR
      rename_i e
      let m := Message.observation (n := p.n) ⟨e.slot, e.root, e.payload⟩
      let W := Family.publish U none (Goldilocks.Node.onMessage U.key U.node U.time m)
      have hW : localInput (Family.retry (if L.atTick then 0 else W.pending.length) W) =
          localInput L :=
        (input_retry W _).trans ((input_message U m).trans hR)
      by_cases hg : e.signer = L.key ∧ Wire.authentic o (.envelope e) ∧
          (∃ B u, (B, u) ∈ U.node.ac.blocks ∧ e.Binds B id)
      · exact (congrArg localInput (ite_eq_left hg)).trans hW
      · exact (congrArg localInput (ite_eq_right hg)).trans hR

private theorem input_act_tick (L : Family.Local ep p) (t : Time) :
    (Family.act L (.tick t)).1.node.ac.input = L.node.ac.input :=
  input_tick (Family.params L) (eraseState L.node.ac)
    (eraseFrame (Goldilocks.Node.frame L.node)) t L.key

end Input

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]
  {r : (epbsSystem ep V).Run}

theorem Proposed.evtTime_eq {i : Nat} {B : Beacon (Fintype.card V)} (h : Proposed ep r i B) :
    evtTime r i = 4 * r.1.ΔAC * B.slot := by
  simp only [evtTime, Model.Run.cutTime, h.1]
  rfl

private theorem slot_at_start (ep : EpbsParams) (p : Model.Public) (hn : 0 < p.n) (s : Nat) :
    (clock ep p hn).slot (4 * p.ΔAC * s) = s := by
  change Nat.findGreatest (fun j => 4 * p.ΔAC * j ≤ 4 * p.ΔAC * s)
    (4 * p.ΔAC * (s : Int)).toNat = s
  have hpos : 0 < 4 * p.ΔAC := Int.mul_pos (by decide) p.ΔAC_pos
  rw [Nat.findGreatest_eq_iff]
  refine ⟨?_, fun _ => le_rfl, fun j hj _ h => ?_⟩
  · have h := Int.mul_le_mul_of_nonneg_right (show 1 ≤ 4 * p.ΔAC from hpos)
      (Int.natCast_nonneg s)
    exact (Int.le_toNat (Int.mul_nonneg hpos.le (Int.natCast_nonneg s))).2 (by simpa using h)
  · exact (Int.mul_lt_mul_of_pos_left (Int.ofNat_lt.mpr hj) hpos).not_ge h

omit [DecidableEq V] in
private theorem duties_at_slot (E : Env V) (s : Nat) (hs : 0 < s) :
    (protoOf (epbsFamily ep) E).duties (4 * E.ΔAC * s) =
      [.tick (4 * E.ΔAC * s), .propose s, .receive (4 * E.ΔAC * s), .release, .attest,
        .retry] := by
  have hΔ : 0 < 4 * E.ΔAC := Int.mul_pos (by decide) E.ΔAC_pos
  have ht := Int.mul_pos hΔ (show 0 < (s : Int) by omega)
  have h₂ : (0 : Int) ≠ 2 * E.ΔAC := ne_of_lt (Int.mul_pos (by decide) E.ΔAC_pos)
  change [.tick (4 * E.ΔAC * s)] ++
      (if 4 * E.ΔAC * s > 0 ∧ (4 * E.ΔAC * s) % (4 * E.ΔAC) = 0 then
        [Duty.propose ((4 * E.ΔAC * s) / (4 * E.ΔAC)).toNat] else []) ++
      (if (4 * E.ΔAC * s) % (4 * E.ΔAC) = 2 * E.ΔAC then
        [Duty.offer (((4 * E.ΔAC * s) / (4 * E.ΔAC)).toNat + 1)] else []) ++ _ = _
  simp [Int.mul_emod_right, Int.mul_ediv_cancel_left _ hΔ.ne', ht, h₂]
  rfl

/-- The stored restart time is the time of an earlier restart event, if any. -/
theorem restartTime_atCut (v : V) (i : Nat) :
    (Reads.atCut r v i).node.ac.restartTime = ⊥ ∨
      ∃ k < i, ∃ u, r.2.events[k]? = some (.restart v u) ∧
        (Reads.atCut r v i).node.ac.restartTime = u := by
  change (r.2.stateBefore i v).st.node.ac.restartTime = ⊥ ∨
    ∃ k < i, ∃ u, r.2.events[k]? = some (.restart v u) ∧
      (r.2.stateBefore i v).st.node.ac.restartTime = u
  induction i with
  | zero => exact Or.inl rfl
  | succ i ih =>
    have lift : ((r.2.stateBefore i v).st.node.ac.restartTime = ⊥ ∨
        ∃ k < i, ∃ u, r.2.events[k]? = some (.restart v u) ∧
          (r.2.stateBefore i v).st.node.ac.restartTime = u) →
        ∀ R, R = (r.2.stateBefore i v).st.node.ac.restartTime →
        (R = ⊥ ∨ ∃ k < i + 1, ∃ u, r.2.events[k]? = some (.restart v u) ∧ R = u) := by
      rintro (h | ⟨k, hk, u, he, h⟩) R rfl
      · exact Or.inl h
      · exact Or.inr ⟨k, by omega, u, he, h⟩
    cases ht : r.2.events[i]? with
    | none =>
      have hlen : r.2.events.length ≤ i := List.getElem?_eq_none_iff.mp ht
      have hs : r.2.stateBefore (i + 1) v = r.2.stateBefore i v := by
        unfold Run.stateBefore
        rw [List.take_of_length_le (hlen.trans (Nat.le_succ i)), List.take_of_length_le hlen]
      rw [hs]
      exact lift ih _ rfl
    | some e =>
      rw [r.2.stateBefore_succ ht]
      by_cases hw : e.node = v
      · let Q := fun L : Family.Local ep (pubOf r.1) =>
          L.node.ac.restartTime = (r.2.stateBefore i v).st.node.ac.restartTime
        have ha (L : Family.Local ep (pubOf r.1)) d (h : Q L) : Q (Family.act L d).1 := by
          unfold Q at h ⊢; rwa [act_restartTime]
        have hr (L : Family.Local ep (pubOf r.1)) o ds (h : Q L) :
            Q (Family.recordOwn L o ds) := by
          unfold Q at h ⊢; rwa [recordOwn_restartTime]
        cases e with
        | tick w t =>
          change w = v at hw; subst w
          rw [Run.step, Function.update_self]
          exact lift ih _ (r.2.tick_invariant Q _ v t (fun L d _ => ha L d)
            (fun L o ds _ => hr L o ds) rfl)
        | deliver w o t =>
          change w = v at hw; subst w
          rw [Run.step, Function.update_self]
          exact lift ih _ (r.2.deliver_invariant Q _ v o t
            (fun L d _ => ha L d) (fun L x ds _ => hr L x ds) rfl)
        | restart w t =>
          change w = v at hw; subst w
          rw [Run.step, Function.update_self]
          exact Or.inr ⟨i, Nat.lt_succ_self i, t, ht, rfl⟩
      · have hs : (Run.step r.2 (r.2.stateBefore i) e v) = r.2.stateBefore i v := by
          cases e <;> simp only [Event.node] at hw <;>
            rw [Run.step, Function.update_of_ne (Ne.symm hw)]
        rw [hs]
        exact lift ih _ rfl

/-- **A ready proposer proposes at its slot start**, with its mempool as input. -/
theorem ready_proposer_proposes (hv : (epbsSystem ep V).Valid r) {s : Nat} (hs : 0 < s)
    {k : Fin (Fintype.card V)} (hk : k ∈ r.2.sel (.proposer s))
    (hready : ReadyRead ep r (r.2.key k) (4 * r.1.ΔAC * s)) :
    ∃ i B, Proposed ep r i B ∧ B.proposer = k ∧ B.slot = s ∧
      B.input = Blocks.encodeTxs (Model.mempool r.2.inbox (r.2.key k) (4 * r.1.ΔAC * s)) := by
  classical
  let P := protoOf (epbsFamily ep) r.1
  let v := r.2.key k
  let t : Time := 4 * r.1.ΔAC * s
  have hkv : r.2.ownKey v = k := r.2.key.symm_apply_apply k
  have hΔ := r.1.ΔAC_pos
  obtain ⟨ht0, hth, hhon, hawk⟩ := hready
  have hc : (epbsSystem ep V).cDur (epbsContract ep) r = 19 * r.1.ΔAC := rfl
  have hawake : r.1.awake v t = true := hawk t (max_le ht0 (by rw [hc]; linarith)) le_rfl
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp (hv.tick_total v t ht0 hth hhon hawake)
  let nd := r.2.stateBefore i v
  let X := Blocks.encodeTxs (mempool r.2.inbox v t)
  let pre : Model.Node P := ⟨P.clock nd.st t (mempool r.2.inbox v t), nd.seen⟩
  let mid := (r.2.dutyStep v pre (.tick t)).1
  have hmid : mid = (r.2.runDuties v pre [.tick t]).1 := rfl
  -- the proposal duty sees the clock's input, time and restart stamp
  let Q : P.State → Prop := fun L => L.node.ac.input = X ∧ L.time = t ∧
    L.node.ac.restartTime = nd.st.node.ac.restartTime
  have hQ : Q mid.st := by
    rw [hmid]
    refine r.2.runDuties_invariant Q v [.tick t] pre ?_ ?_ ⟨rfl, rfl, rfl⟩
    · intro L d hd hL
      obtain rfl := List.mem_singleton.mp hd
      exact ⟨(input_act_tick L t).trans hL.1,
        (congrArg Prod.snd (Family.act_key_time L (.tick t))).trans hL.2.1,
        (act_restartTime L _).trans hL.2.2⟩
    · intro L o ds _ hL
      exact ⟨(input_recordOwn L o ds).trans hL.1,
        (congrArg Prod.snd (Family.recordOwn_key_time L o ds)).trans hL.2.1,
        (recordOwn_restartTime L o ds).trans hL.2.2⟩
  obtain ⟨hinput, htime, hrestart⟩ := hQ
  have hjoin : AC.joined (Family.params mid.st) (eraseState mid.st.node.ac) mid.st.time := by
    change mid.st.node.ac.restartTime ≤ (((Family.params mid.st).ts
      (((Family.params mid.st).slot mid.st.time : Nat) - 1 : Int) : Time) : WithBot Time)
    rw [htime, hrestart, slot_at_start]
    change (Reads.atCut r v i).node.ac.restartTime ≤
      ((4 * r.1.ΔAC * (((s : Nat) : Int) - 1) : Time) : WithBot Time)
    rcases restartTime_atCut (r := r) v i with h | ⟨j, hj, u, he, h⟩
    · rw [h]; exact bot_le
    rw [h, WithBot.coe_le_coe]
    have hmem : Event.restart v u ∈ r.2.events := List.mem_of_getElem? he
    obtain ⟨hu0, hwk, hsl⟩ := hv.restart_at_wake v u hmem
    obtain ⟨hil, e2⟩ := List.getElem?_eq_some_iff.mp hi
    obtain ⟨hjl, e1⟩ := List.getElem?_eq_some_iff.mp he
    have hut : u ≤ t := by
      have hkey := List.pairwise_iff_getElem.mp hv.sorted j i hjl hil hj
      rw [e1, e2] at hkey
      rcases hkey with h | h
      · exact h.le
      · exact h.1.le
    have hlt : u - 1 < max 0 (t - 19 * r.1.ΔAC - 1) := by
      by_contra hge
      have h2 : r.1.awake v (u - 1) = true :=
        hawk (u - 1) (by rw [hc]; exact not_lt.mp hge) (by linarith)
      rw [h2] at hsl
      exact Bool.noConfusion hsl
    have hlt' := Int.add_one_le_of_lt hlt
    have : u - 1 < t - 19 * r.1.ΔAC - 1 := by
      rcases max_cases 0 (t - 19 * r.1.ΔAC - 1) with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm] at hlt' <;>
        linarith
    change u ≤ 4 * r.1.ΔAC * (((s : Nat) : Int) - 1)
    have : (t : Int) = 4 * r.1.ΔAC * (s : Int) := rfl
    nlinarith
  -- the proposal duty emits one item, of slot `s`, carrying the clock's input
  obtain ⟨dh, hdh⟩ : ∃ dh, (Goldilocks.Node.acProposal mid.st.node mid.st.time).2.2 = some dh := by
    cases hp : (Goldilocks.Node.acProposal mid.st.node mid.st.time).2.2 with
    | some dh => exact ⟨dh, rfl⟩
    | none =>
      exfalso
      change (AC.proposal (Family.params mid.st) (eraseState mid.st.node.ac)
        (eraseFrame (Goldilocks.Node.frame mid.st.node)) mid.st.time).2 = none at hp
      unfold AC.proposal at hp
      rw [ite_eq_right (not_not.mpr hjoin)] at hp
      cases hp
  obtain ⟨d, h⟩ := dh
  let cs := mid.st.seen.filter fun o => o.auth ≠ .none
  let ev := AC.proposalEvidence (Family.params mid.st) (eraseState mid.st.node.ac)
    (eraseFrame (Goldilocks.Node.frame mid.st.node)) mid.st.time
  let it : Wire.Item (Fintype.card V) := ⟨Wire.parentRef ep.genesisRoot d.head.root, s,
    mid.st.node.ac.input, mid.st.node.fg.proposalAttestations d.head,
    {h with paymentEvidence := ev}⟩
  have hact : (Family.act mid.st (.propose s)).2 = [(.item it, cs)] := by
    simp only [Family.act, hdh]
    rfl
  let obj : Wire.Object (Fintype.card V) := .mk (.signed k (.proposer s)) (.item it) cs
  have hsel : r.2.ownKey v ∈ r.2.sel (P.role (.propose s)) := by rw [hkv]; exact hk
  have hcand : r.2.signedCandidate v (.propose s) (P.act mid.st (.propose s)).2 = [obj] := by
    have hsel' : r.2.ownKey v ∈ r.2.sel (P.candidateRole (.propose s) (.item it)) := by
      rw [hkv]; exact hk
    unfold Run.signedCandidate
    rw [ite_eq_left hsel]
    change List.filterMap _ (Family.act mid.st (.propose s)).2 = _
    rw [hact]
    have hc : P.candidateRole (.propose s) (.item it) = .proposer s := rfl
    simp only [hkv]
    dsimp only [List.filterMap]
    split
    · rename_i hh
      split at hh
      · cases hh
      · rename_i hn; exact absurd hk hn
    · rename_i b hh
      split at hh
      · cases hh; rfl
      · cases hh
  have hknown : SeenKnown r mid := seenKnown_runDuties r v pre [.tick t]
    (SeenKnown.clock r (seenKnown_atCut r v i) t _)
  have hrel : releasable mid.seen obj = true := by
    refine List.all_eq_true.mpr fun z hz => decide_eq_true ?_
    have hz' : z ∈ mid.st.seen := (List.mem_filter.mp hz).1
    exact SeenKnown.seen_closure r hknown hz'
  have hstep : obj ∈ (r.2.dutyStep v mid (.propose s)).2 := by
    rw (config := {transparency := .default}) [r.2.dutyStep_eq, ite_eq_left hsel, hcand]
    simp only [releaseAll, hrel]
    exact List.mem_cons_self
  have hrelease : obj ∈ r.2.releasesAt i := by
    simp only [Run.releasesAt, hi]
    rw (config := {transparency := .default}) [r.2.tick_of_awake _ v t hawake,
      duties_at_slot r.1 s hs, r.2.runDuties_cons, r.2.runDuties_cons]
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ hstep))
  refine ⟨i, it.beacon ep.genesisRoot (r.2.hash it) k, ⟨?_, obj, hrelease, it, rfl, rfl, rfl⟩,
    rfl, rfl, hinput⟩
  exact hi

end Consensus.EpbsGoldilocks

end
