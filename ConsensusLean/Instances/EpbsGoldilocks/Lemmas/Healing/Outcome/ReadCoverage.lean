module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.AfterReset
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.HealedSources
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OptimisticWriteLock
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.WalkHeadCast
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ReadProtection
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.ArmedLock
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.SettledCut
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.FrameHeaders
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextComparable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Output
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.RunFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.HealedCarryPrior
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.HealedSameSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointStatus
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LocalPath
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PreBaseTip
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordCovers
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordHeld
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordTransport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusVote
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReady
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.ReadHeadReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.OptimisticFull
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.OwnHeadProvenance
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.TallyIndex
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

private theorem confirmed_read_below_floor_of_genesis_record {y : V} {j : Nat}
    (hgen : (Reads.atCut r y j).node.ac.latestConfirmed = ⟨ep.genesisRoot, .pending⟩) :
    Extends (Goldilocks.Node.frame (Reads.atCut r y j).node)
      (confirmedReadAtCut r y j) ⟨(Reads.atCut r y j).node.fg.F.root, .pending⟩ := by
  obtain ⟨hfx, hx | hx⟩ := confirmedReadAtCut_record_or_floor r y j
  · rw [hx]
    exact .refl
  -- The path to genesis must start at genesis: genesis has no parent.
  have hF := (blockCorrespondence_iff.mp (blockCorrespondence_atCut r y j)).2.2.2
  have hf : (Goldilocks.Node.frame (Reads.atCut r y j).node).F ∈
      (Goldilocks.Node.frame (Reads.atCut r y j).node).tree := ⟨hF, .refl⟩
  obtain ⟨G, hG, hGr⟩ := root_of_extends ⟨_, hf, rfl⟩ (hfx.trans hx)
  have hreach := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y j)).1
  have hstore := Goldilocks.Store.accepted_tree _ _ _ _ hreach
  have heq : G = (Family.params (Reads.atCut r y j)).toParams.genesisBlock
      (epbsAC (Family.params (Reads.atCut r y j))).genesisPayload := by
    apply hstore.2.1.1 hG.1 hstore.2.2.1
    exact hGr.trans (congrArg Node.root hgen)
  have hparent : G.parent = none := by rw [heq]; rfl
  have hFG := hG.2
  have hFeq : (Reads.atCut r y j).node.fg.F = G := by
    rcases hFG.cases_tail with h | ⟨P, _, hPG⟩
    · exact h.symm
    · exact absurd (hparent.symm.trans hPG.2.2) (by simp)
  have hgf : (⟨(Reads.atCut r y j).node.fg.F.root, .pending⟩ : Node) =
      (Reads.atCut r y j).node.ac.latestConfirmed := by rw [hFeq, hGr, hgen]
  rw [hgf]
  exact hx

/-- At an honest read, the finalized floor or a specific earlier confirmation
event covers the exposed node. An unwritten genesis record is already below the
floor; it is not a confirmation event. -/
theorem confirmed_read_below_floor_or_event (hv : (epbsSystem ep V).Valid r)
    {y : V} {j : Nat} (hj : HonestCut r y j) :
    let x := confirmedReadAtCut r y j
    let f : Node := ⟨(Reads.atCut r y j).node.fg.F.root, .pending⟩
    RunExtends r x f ∨ ∃ c, EventWithin r j c ∧ RunExtends r x c := by
  intro x f
  obtain ⟨_, hx | hx⟩ := confirmedReadAtCut_record_or_floor r y j
  · exact Or.inl (runExtends_of_honestCut hv hj (by
      change Extends _ (confirmedReadAtCut r y j) f
      rw [hx]; exact .refl))
  rcases confirmed_record_eventWithin hv le_rfl hj with hgen | hwrite
  · exact Or.inl (runExtends_of_honestCut hv hj (confirmed_read_below_floor_of_genesis_record hgen))
  · exact Or.inr ⟨_, hwrite, runExtends_of_honestCut hv hj hx⟩

/-- Every exposed read other than the floor is below the result of an honest,
slot-indexed confirmation that wrote its record strictly before the read cut. -/
theorem confirmed_read_writer (hv : (epbsSystem ep V).Valid r) {y : V} {j : Nat}
    (hj : HonestCut r y j)
    (hne : confirmedReadAtCut r y j ≠ ⟨(Reads.atCut r y j).node.fg.F.root, .pending⟩) :
    ∃ a < j, ∃ p m, r.2.point.HonestAt y (evtTime r a) ∧
      ConfirmedEventAt r y a p (Reads.atCut r y j).node.ac.latestConfirmed m ∧
      RunExtends r (confirmedReadAtCut r y j) (Reads.atCut r y j).node.ac.latestConfirmed := by
  obtain ⟨hF, h | hrec⟩ := confirmedReadAtCut_record_or_floor r y j
  · exact (hne h).elim
  rcases Compat.latestConfirmed_writer r hv y j with hgen | ⟨a, ha, p, e, he, ℓ, hc, hw⟩
  · exfalso
    have ⟨hr, _⟩ := AC.nodeChain_iff.mp (Family.nodeChain_atCut r y j)
    have hs := Goldilocks.Store.accepted_tree _ _ _ _ hr
    exact hne (extends_antisymm (Φ := Goldilocks.Node.frame (Reads.atCut r y j).node)
      (hs.1.subset (fun _ h => h.1))
      (fun _ hx _ hy he => hs.2.1.1 hx.1 hy.1 he)
      (confirmed_read_below_floor_of_genesis_record hgen) hF)
  have ht : evtTime r a ≤ r.2.cutTime j := cutTime_le hv (by omega) hj.1
  have hon : r.2.point.HonestAt y (evtTime r a) :=
    fun hf => hj.2 (r.2.point.faultyAt_mono ht hf)
  have hevent : ConfirmedEvent r y a p (Reads.atCut r y j).node.ac.latestConfirmed := by
    refine ⟨e, he, ℓ, hc, ?_⟩
    rcases (Compat.recordWrite_iff.mp hw).2 with ⟨U, hU, hsel, -⟩ | ⟨q, hq, hk, -, hsel, -, -⟩
    · exact Or.inr ⟨U, hU, hsel⟩
    · exact Or.inl ⟨q, hq, hk, hsel⟩
  obtain ⟨m, hm⟩ := hevent.at
  exact ⟨a, ha, p, m, hon, hm, runExtends_of_honestCut hv hj hrec⟩

open Family Goldilocks in
/-- In the score window of `s`, a local confirmation is either from an older slot or
an optimistic selection no more than one batch behind the later cut's slot. At the
right boundary only the reader's own events are required to precede the next update. -/
theorem healed_writer_in_score_window (hv : (epbsSystem ep V).Valid r)
    {y : V} {e p k s m : Nat} {q : Node} (hek : e < k)
    (write : ConfirmedEventAt r y e p q m)
    (hcut : r.2.cutTime k ≤ 4 * r.1.ΔAC * (s + 1 : Nat) + 2 * r.1.ΔAC)
    (h0 : 0 ≤ r.2.cutTime k)
    (before : ∀ i < k, ∀ ev, r.2.events[i]? = some ev → ev.node = y →
      ev.time < 4 * r.1.ΔAC * (s + 1 : Nat) + 2 * r.1.ΔAC) :
    m < s ∨
      (let sp := params (Reads.atCut r y e)
      let t := evtTime r e
      (params (Reads.atCut r y k)).slot (r.2.cutTime k) ≤ m + 1 ∧
        ∃ (en : LogEntry sp) (ℓ : ACLabel (epbsAC sp)), ∃ U,
          (eventLog r y e)[p]? = some en ∧ en.cut = .ac ℓ ∧
          sp.slot t = m ∧ OptimisticInput en ℓ t U ∧
          Confirmation.optimisticSelect sp (eraseFrame ℓ.frame) t (AC.joined sp U t)
            (AC.veto sp U (eraseFrame ℓ.frame) t)
            (U.headView (eraseFrame ℓ.frame) (sp.slot t) ⊤) = some q) := by
  by_cases hm : m < s
  · exact Or.inl hm
  obtain ⟨en, hen, ℓ, hc, casesWrite⟩ := confirmedEventAt_iff.mp write
  have hms : (s : Int) ≤ m := by exact_mod_cast not_lt.mp hm
  have hΔms := mul_nonneg (le_of_lt r.1.ΔAC_pos) (sub_nonneg.mpr hms)
  refine Or.inr ⟨?_, ?_⟩
  · by_contra! h
    have ht := (ProtocolBlocks.ts_le_iff_le_slot (params (Reads.atCut r y k)) h0
      ((m + 2 : Nat) : Int)).mpr (by omega)
    change 4 * r.1.ΔAC * ((m + 2 : Nat) : Int) ≤ _ at ht
    push_cast at ht hcut
    nlinarith only [ht, hcut, r.1.ΔAC_pos, hΔms]
  · rcases casesWrite with hr | ⟨hslot, U, hU, hsel⟩
    · obtain ⟨ev, hev, hnode⟩ : ∃ ev, r.2.events[e]? = some ev ∧ ev.node = y := by
        unfold eventLog at hen
        cases h : r.2.events[e]? with
        | none => simp [h] at hen
        | some ev =>
          refine ⟨ev, rfl, ?_⟩
          cases ev <;> simp only [h] at hen <;> split_ifs at hen with hy
          all_goals first | exact hy.symm | simp at hen
      have hbefore := before e hek ev hev hnode
      rw [← evtTime_of hev] at hbefore
      obtain ⟨w, hw, hkind, hslot, _⟩ := hr
      have hw' : w ∈ Reads.talliesAt r y e :=
        (mem_talliesAt_iff hv).mpr ⟨p, en, hen, by rwa [tallyDelta_eq]⟩
      have ht := ((tallyRead_timing hv (List.getElem?_eq_some_iff.mp hev).1 hw').1 hkind).1
      rw [hslot] at ht
      push_cast at hbefore
      nlinarith only [ht, hbefore, hΔms]
    · exact ⟨en, ℓ, U, hen, hc, hslot, hU, hsel⟩

/-- A prefix is covered at the read cut if it is already finalized or the raw
head extends it in the current frame. The first case also allows pruning. -/
def HealedHeadCovers (r : (epbsSystem ep V).Run) (y : V) (k : Nat) (x : Node) : Prop :=
  let Φ := Goldilocks.Node.frame (Reads.atCut r y k).node
  RunExtends r x ⟨Φ.F.root, .pending⟩ ∨ Extends Φ x (headReadAtCut r y k)

theorem healedHeadCovers_iff {y : V} {k : Nat} {x : Node} : HealedHeadCovers r y k x ↔
    let Φ := Goldilocks.Node.frame (Reads.atCut r y k).node
    RunExtends r x ⟨Φ.F.root, .pending⟩ ∨ Extends Φ x (headReadAtCut r y k) := Iff.rfl

open Family Goldilocks in
open Classical in
/-- Replay retention in the actual logged call, with opposition checked only for an older
lock and in the actual unlock input. The prefix must still be in the call's domain. -/
theorem logged_call_keeps_healed_lock (hv : (epbsSystem ep V).Valid r) {y : V} {j p : Nat}
    {e : LogEntry (params (Reads.atCut r y j))} (he : (eventLog r y j)[p]? = some e)
    {ℓ : ACLabel (epbsAC (params (Reads.atCut r y j)))} (hc : e.cut = .ac ℓ)
    {x : Node} {l : Lock} :
    let sp := params (Reads.atCut r y j)
    let Φ := eraseFrame ℓ.frame
    let t := evtTime r j
    Extends Φ ⟨Φ.F.root, .pending⟩ x → AC.domain sp e.acPre Φ Φ.tree x →
    l ∈ e.acPre.locks → sp.slot t ≤ l.expiry → Extends Φ x l.target →
    (∀ U, ((U = eraseState e.acPre ∧ ℓ.call = .tick ∧ t = sp.ts (sp.slot t) + sp.Δ) ∨
        ∃ self, AC.tryHead sp U Φ t self = (e.acPost, ℓ.emits)) → l.slot < sp.slot t - 1 →
      let D := AC.views sp U Φ t false
      2 * (D.participants.filter fun v => 1 < (D.held.filter fun b => b.signer = v).card ∨
        ∃ b ∈ D.support, b.signer = v ∧ ¬ Extends Φ x b.target ∧ ¬ Extends Φ b.target x).card <
          sp.committeeSize) →
    ∃ w, { l with target := w } ∈ e.acPost.locks ∧ Extends Φ x w := by
  intro sp Φ t hF hx hl hexp hpath hcount
  obtain ⟨self, hstep⟩ := eventLog_ac_step r hv (List.mem_of_getElem? he) hc
  have hr := reachable_fgBeforeCall (r := r) y j p
  have hf : eraseFrame ℓ.frame = eraseFrame (fgBeforeCall r y j p).toFrame :=
    congrArg eraseFrame (acCall_frame_eq_replay he hc)
  have h := AC.step_keeps_armed_lock (pre := e.acPre) (t := t) self ℓ.call
    (hf.symm ▸ AC.erase_finite hr) (hf.symm ▸ AC.erase_injOn hr) (hf.symm ▸ AC.erase_F_mem hr)
    hF hx hl hexp hpath (fun U hU => hcount U (hU.imp id fun h => ⟨self, h.trans hstep⟩))
  rw [hstep] at h
  exact h.imp fun _ hw => hw.symm

open Family Goldilocks in
/-- The writer's own optimistic lock seeds the protected-prefix carry at the end of the
writing event. The regular branch needs a local lock witness of its own; a lock held by
some other reset source cannot substitute for it. -/
theorem healed_seed_of_writer (clean : CleanRun r) {y : V} {j p m : Nat} {x q : Node}
    (hon : r.2.point.HonestAt y (evtTime r j)) (hx : RunExtends r x q)
    (write : ConfirmedEventAt r y j p q m)
    (regular : ∀ (e : LogEntry (params (Reads.atCut r y j))), (eventLog r y j)[p]? = some e →
      ∀ ℓ : ACLabel (epbsAC (params (Reads.atCut r y j))), e.cut = .ac ℓ →
      (∃ w ∈ e.acPost.tallies.take (e.acPost.tallies.length - e.acPre.tallies.length),
        w.kind = .regular ∧ w.slot = m ∧ Confirmation.getConfirmation w.frame w.slot w.heads =
          some q) →
      ∃ l ∈ (Reads.atCut r y (j + 1)).node.ac.locks,
        l.slot = m ∧ RunExtends r q l.target)
    (stable : SelectionStable r y j p q) (domain : WriteDomain r y j p q)
    (clip : DeadlineClip r y j p q)
    (frames : ∀ p' (e' : LogEntry (params (Reads.atCut r y j))) ℓ', p ≤ p' →
      (eventLog r y j)[p']? = some e' → e'.cut = .ac ℓ' →
      ∃ X ∈ (eraseFrame ℓ'.frame).tree,
        (eraseFrame ℓ'.frame).Anc (eraseFrame ℓ'.frame).F X ∧ X.root = q.root) :
    ∃ l ∈ (Reads.atCut r y (j + 1)).node.ac.locks, l.slot = m ∧ RunExtends r x l.target := by
  obtain ⟨e, he, ℓ, hc, hr | ⟨hm, U, hU, hsel⟩⟩ := confirmedEventAt_iff.mp write
  · obtain ⟨l, hl, hs, hq⟩ := regular e he ℓ hc hr
    exact ⟨l, hl, hs, runExtends_trans hx hq⟩
  · obtain ⟨l, hl, _, hs, hq, -⟩ :=
      optimistic_select_held clean.1 clean.2 he hc hon hU hsel stable domain clip frames
    exact ⟨l, hl, hs.trans hm, runExtends_trans hx hq⟩

open Family Goldilocks in
open Classical in
/-- Carry a stored lock above `x` across a reader's event interval, or stop when the finalized
floor covers `x`. The witness keeps its slot, fast flag and expiry, not necessarily its target.
The one-call retention premise is local to the erased AC frame and is needed only in events
whose post-event floor does not cover `x`. -/
theorem floor_or_stored_lock_of_retention (clean : CleanRun r) {y : V} {i k : Nat}
    (hik : i ≤ k) (hk : HonestCut r y k) {x : Node} {seed : Lock}
    (hseed : seed ∈ (Reads.atCut r y i).node.ac.locks) (hx : RunExtends r x seed.target)
    (calls : ∀ j, i ≤ j → j < k →
      ¬ RunExtends r x ⟨(Reads.atCut r y (j + 1)).node.fg.F.root, .pending⟩ →
      ∀ (p : Nat) (e : LogEntry (params (Reads.atCut r y j))), (eventLog r y j)[p]? = some e →
      ∀ ℓ : ACLabel (epbsAC (params (Reads.atCut r y j))), e.cut = .ac ℓ →
      ∀ z, {seed with target := z} ∈ e.acPre.locks → RunExtends r x z →
        ∃ w, {seed with target := w} ∈ e.acPost.locks ∧ Extends (eraseFrame ℓ.frame) x w) :
    RunExtends r x ⟨(Reads.atCut r y k).node.fg.F.root, .pending⟩ ∨
      ∃ z, {seed with target := z} ∈ (Reads.atCut r y k).node.ac.locks ∧ RunExtends r x z := by
  let retained (ls : List Lock) := ∃ z, {seed with target := z} ∈ ls ∧ RunExtends r x z
  have carry (j : Nat) (hij : i ≤ j) (hjk : j ≤ k) :
      RunExtends r x ⟨(Reads.atCut r y j).node.fg.F.root, .pending⟩ ∨
        retained (Reads.atCut r y j).node.ac.locks := by
    induction j, hij using Nat.le_induction with
    | base => exact Or.inr ⟨seed.target, hseed, hx⟩
    | succ j hij ih =>
      have hj := honestCut_of_le clean.1 hjk hk
      rcases ih (Nat.le_of_succ_le hjk) with hF | h0
      · exact Or.inl (runExtends_trans hF
          (finalized_pending_runExtends clean.1 clean.2 (Nat.le_succ j) hj))
      by_cases hF : RunExtends r x ⟨(Reads.atCut r y (j + 1)).node.fg.F.root, .pending⟩
      · exact Or.inl hF
      refine Or.inr (eventLog_locks_forward (P := fun _ => retained) h0 ?_).1
      intro p e he hpre
      have hm := List.mem_of_getElem? he
      cases hc : e.cut with
      | fg f => rw [eventLog_fg_locks hm hc]; exact hpre
      | ac ℓ =>
        obtain ⟨z, hz, hxz⟩ := hpre
        obtain ⟨w, hw, hxw⟩ := calls j hij (by omega) hF p e he ℓ hc z hz hxz
        rw [acCall_frame_eq_replay he hc] at hxw
        have hr := reachable_fgBeforeCall (r := r) y j p
        let st := fgBeforeCall r y j p
        have hsub : st.tree ⊆ HonestBlocks r := fun _ h =>
          store_subset_honestBlocks clean.1 hj.1 hj.2 ((fgBeforeCall_tree_bounds y j p).2 h)
        have hFr := (Store.cache_invariants _ _ _ _ hr).1
        exact ⟨w, hw, st.F, hsub hFr, extends_of_erase (Ψ := st.toFrame) (fun _ h => hsub h.1) hxw⟩
  exact carry k hik le_rfl

open Family Goldilocks in
private theorem healed_lock_root_in_frame (clean : CleanRun r) {L : Local ep (Model.pubOf r.1)}
    {st : Store (params L).toParams (Header (Fintype.card V))} {acp₀ : Header (Fintype.card V)}
    (reach : st.Reachable acp₀) (honest : st.tree ⊆ HonestBlocks r)
    {x z : Node} (hxz : RunExtends r x z) (hx : ∃ X ∈ st.toFrame.tree, X.root = x.root)
    (hz : ∃ Z ∈ st.tree, Z.root = z.root) : ∃ Z ∈ st.toFrame.tree, Z.root = z.root := by
  obtain ⟨X, ⟨hX, hFX⟩, hXr⟩ := hx
  obtain ⟨Z, hZ, hZr⟩ := hz
  obtain ⟨G, _, hpath⟩ := hxz
  have hpath : Extends ⟨HonestBlocks r, G, ∅⟩ ⟨x.root, x.status⟩ z := hpath
  rw [← hXr] at hpath
  obtain ⟨hinj, horder⟩ := heldBlocks_coherent clean.1 clean.2
  have hcoh : Coherent (HonestBlocks r) := ⟨hinj.mono honestBlocks_subset_held,
    fun _ hA _ hB => horder _ (honestBlocks_subset_held hA) _ (honestBlocks_subset_held hB)⟩
  obtain ⟨W, hW, hWr, hXW⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, G, ∅⟩)
    hcoh.1 (honest hX) hpath
  have hWZ := hcoh.1 hW (honest hZ) (hWr.trans hZr.symm)
  exact ⟨Z, ⟨hZ, hFX.trans (Store.anc_of_honest hcoh reach honest (hWZ ▸ hXW) hZ)⟩, hZr⟩

open Family Goldilocks in
/-- Turn the retention result into raw-head coverage at the same reader. For an unexpired
lock the store invariant and the prefix's domain put the target in the current frame.
No quorum in the read view is required. -/
theorem healedHeadCovers_of_floor_or_stored_lock (clean : CleanRun r) {y : V} {k : Nat}
    (hk : HonestCut r y k) {x : Node} {seed : Lock}
    (retained : RunExtends r x ⟨(Reads.atCut r y k).node.fg.F.root, .pending⟩ ∨
      ∃ z, { seed with target := z } ∈ (Reads.atCut r y k).node.ac.locks ∧ RunExtends r x z)
    (live : let L := Reads.atCut r y k
      let Φ := Goldilocks.Node.frame L.node
      ∀ z, { seed with target := z } ∈ L.node.ac.locks → RunExtends r x z →
        (Family.params L).slot L.time ≤ seed.expiry ∧
          AC.domain (Family.params L) L.node.ac Φ Φ.tree x) :
    HealedHeadCovers r y k x := by
  rw [healedHeadCovers_iff]
  rcases retained with hF | ⟨z, hz, hxz⟩
  · exact Or.inl hF
  obtain ⟨hexp, hdom⟩ := live z hz hxz
  let L := Reads.atCut r y k
  have hchain := AC.nodeChain_iff.mp (nodeChain_atCut r y k)
  have hr := hchain.1
  have hsub : L.node.fg.tree ⊆ HonestBlocks r :=
    fun _ h => store_subset_honestBlocks clean.1 hk.1 hk.2 h
  have hxroot : ∃ B ∈ L.node.fg.toFrame.tree, B.root = x.root := by
    obtain ⟨B, hB, hBr, _⟩ := hdom
    exact ⟨B, hB.1, hBr⟩
  have hroot := healed_lock_root_in_frame clean (L := L) hr hsub hxz hxroot (hchain.2.2.1 _ hz)
  have hpath := runExtends_to_frame clean.1 clean.2 (L := L) hr hsub hxroot hroot hxz
  exact Or.inr (headReadAtCut_extends_of_stored_lock
    ⟨hdom, hz, hexp, hroot, extends_of_erase subset_rfl hpath⟩)

open Family Goldilocks in
/-- From a prefix of a stored writer lock, a read before the first unlock batch strictly after
that lock's slot does not need ballot opposition evidence. Domain is still required at each
call and at the read: later projections can shorten the lock even without unlock. -/
theorem healedHeadCovers_of_recent_lock (clean : CleanRun r) {y : V} {i k : Nat}
    (hik : i ≤ k) (hk : HonestCut r y k) {x : Node} {seed : Lock}
    (hseed : seed ∈ (Reads.atCut r y i).node.ac.locks)
    (hx : RunExtends r x seed.target)
    (expiry : (params (Reads.atCut r y k)).slot (r.2.cutTime k) ≤ seed.expiry)
    (batch : (params (Reads.atCut r y k)).slot (r.2.cutTime k) ≤ seed.slot + 1)
    (calls : ∀ j, i ≤ j → j < k →
      ¬ RunExtends r x ⟨(Reads.atCut r y (j + 1)).node.fg.F.root, .pending⟩ →
      ∀ (p : Nat) (e : LogEntry (params (Reads.atCut r y j))), (eventLog r y j)[p]? = some e →
      ∀ ℓ : ACLabel (epbsAC (params (Reads.atCut r y j))), e.cut = .ac ℓ →
      ∀ z, { seed with target := z } ∈ e.acPre.locks → RunExtends r x z →
        let E := eraseFrame ℓ.frame
        let sp := params (Reads.atCut r y j)
        AC.domain sp e.acPre E E.tree x)
    (live : let L := Reads.atCut r y k
      let Φ := Goldilocks.Node.frame L.node
      ∀ z, { seed with target := z } ∈ L.node.ac.locks → RunExtends r x z →
        AC.domain (params L) L.node.ac Φ Φ.tree x) :
    HealedHeadCovers r y k x := by
  refine healedHeadCovers_of_floor_or_stored_lock clean hk
    (floor_or_stored_lock_of_retention clean hik hk hseed hx ?_)
    (fun z hz hxz => ⟨(params_slot_mono (Reads.atCut r y k)
      (key_time_queuedHeads r clean.1 y hk.1).2.2.1).trans expiry, live z hz hxz⟩)
  intro j hij hjk hnf p e he ℓ hc z hz hxz
  have hd := calls j hij hjk hnf p e he ℓ hc z hz hxz
  let st := fgBeforeCall r y j p
  have hr := reachable_fgBeforeCall (r := r) y j p
  have hFrame : ℓ.frame = st.toFrame := acCall_frame_eq_replay he hc
  have hj := honestCut_of_le clean.1 (Nat.succ_le_of_lt hjk) hk
  have hsub : st.tree ⊆ HonestBlocks r := fun _ h =>
    store_subset_honestBlocks clean.1 hj.1 hj.2 ((fgBeforeCall_tree_bounds y j p).2 h)
  have hxroot : ∃ C ∈ ℓ.frame.tree, C.root = x.root := by
    obtain ⟨C, hC, hCr, _⟩ := hd
    obtain ⟨Q, hQ, rfl⟩ := hC.1
    exact ⟨Q, hQ, hCr⟩
  have hroot := healed_lock_root_in_frame clean (L := Reads.atCut r y j) hr hsub hxz
    (hFrame ▸ hxroot) (entry_lock_held clean.1 y j p e he _ hz)
  have hfloor : Extends (eraseFrame ℓ.frame) ⟨(eraseFrame ℓ.frame).F.root, .pending⟩ x := by
    have hbound := (AC.nodeChain_iff.mp (nodeChain_atCut r y (j + 1))).2.1
    have hmono := (fgBeforeCall_tree_bounds (r := r) y j p).2
    rw [hFrame] at hxroot ⊢
    exact AC.erase_anchored (boundTree_iff.mpr fun C hC P hP =>
      boundTree_iff.mp hbound C (hmono hC) P (hmono hP)) x (by
        obtain ⟨C, hC, hCr⟩ := hxroot
        exact ⟨eraseBlock C, ⟨C, hC, rfl⟩, hCr⟩)
  have hpath : Extends (eraseFrame ℓ.frame) x z := by
    rw [hFrame] at hxroot ⊢
    exact runExtends_to_frame clean.1 clean.2 (L := Reads.atCut r y j) hr hsub hxroot hroot hxz
  have hσ := params_slot_mono (Reads.atCut r y j) (cutTime_le clean.1 (Nat.succ_le_of_lt hjk) hk.1)
  have hb : (params (Reads.atCut r y j)).slot (evtTime r j) ≤ seed.slot + 1 := hσ.trans batch
  refine logged_call_keeps_healed_lock (l := { seed with target := z }) clean.1 he hc hfloor hd
    hz (hσ.trans expiry) hpath (fun _ _ h => by
      change seed.slot < (params (Reads.atCut r y j)).slot (evtTime r j) - 1 at h
      omega)

/-- Split the raw-head obligation by the writer's time relative to the confirmation
base, not the earlier read's time. A write exactly at the base is pre-base. -/
theorem healedHeadCovers_of_writer_cases (hv : (epbsSystem ep V).Valid r)
    {b : Time} {y : V} {j k : Nat} (hj : HonestCut r y j)
    (pre : (∀ e < j, ∀ p m,
      ConfirmedEventAt r y e p (Reads.atCut r y j).node.ac.latestConfirmed m →
        evtTime r e ≤ b) → HealedHeadCovers r y k (confirmedReadAtCut r y j))
    (post : ∀ e < j, ∀ p m, b < evtTime r e → r.2.point.HonestAt y (evtTime r e) →
      ConfirmedEventAt r y e p (Reads.atCut r y j).node.ac.latestConfirmed m →
      HealedHeadCovers r y k (confirmedReadAtCut r y j)) :
    HealedHeadCovers r y k (confirmedReadAtCut r y j) := by
  classical
  by_cases h : ∃ e < j, ∃ p m, b < evtTime r e ∧
      ConfirmedEventAt r y e p (Reads.atCut r y j).node.ac.latestConfirmed m
  · obtain ⟨e, hej, p, m, he, hw⟩ := h
    have ht : evtTime r e ≤ r.2.cutTime j := cutTime_le hv (by omega) hj.1
    exact post e hej p m he (fun hf => hj.2 (r.2.point.faultyAt_mono ht hf)) hw
  · apply pre
    intro e hej p m hw
    exact le_of_not_gt fun he => h ⟨e, hej, p, m, he, hw⟩

/-- Choose the source of a nonfloor confirmed read. For a strict post-base writer use
its actual indexed confirmation. Otherwise the latest write is at or before the base,
so `PreBaseTipCovered` supplies the source, without assuming the reader held its lock. -/
theorem healedQ_of_nonfloor_read (hv : (epbsSystem ep V).Valid r)
    {g b d z : Time} {y : V} {j : Nat} (pre : PreBaseTipCovered r g b z d (fun _ _ => True))
    (ready : ReadyCut r y j) (hd : d < r.2.cutTime j) (hjz : r.2.cutTime j ≤ z)
    (hne : confirmedReadAtCut r y j ≠ ⟨(Reads.atCut r y j).node.fg.F.root, .pending⟩) :
    ∃ q, HealedQ r g b z (fun _ _ => True) q ∧ RunExtends r (confirmedReadAtCut r y j) q := by
  have hj : HonestCut r y j := ⟨ready.1, ready.2.1⟩
  have pre' := preBaseTipCovered_iff.mp pre y j ready hd hjz hne
  rcases Compat.latestConfirmed_writer r hv y j with hgen | ⟨a, ha, p, e, he, ℓ, hc, hw⟩
  · exact pre' (Or.inl hgen)
  by_cases hda : b < evtTime r a
  · have hw' : ConfirmedEvent r y a p (Reads.atCut r y j).node.ac.latestConfirmed := by
      refine ⟨e, he, ℓ, hc, ?_⟩
      rcases (Compat.recordWrite_iff.mp hw).2 with ⟨U, hU, hsel, -⟩ | ⟨w, hw, hk, -, hsel, -, -⟩
      · exact Or.inr ⟨U, hU, hsel⟩
      · exact Or.inl ⟨w, hw, hk, hsel⟩
    obtain ⟨m, hm⟩ := hw'.at
    have ht := cutTime_le hv (Nat.succ_le_of_lt ha) hj.1
    have hon : r.2.point.HonestAt y (evtTime r a) :=
      fun hf => hj.2 (r.2.point.faultyAt_mono ht hf)
    have hpath := (confirmedReadAtCut_record_or_floor r y j).2.resolve_left hne
    exact ⟨_, healedQ_iff.mpr (Or.inr (confRecord_iff.mpr
      ⟨y, a, p, m, hm, hda, ht.trans hjz, hon, trivial⟩)), runExtends_of_honestCut hv hj hpath⟩
  · exact pre' (Or.inr ⟨a, ha, le_of_not_gt hda, p, e, he, ℓ, hc, hw⟩)

/-- Compare the earlier nonfloor tip with a reader lock by following it back to its writer.
Only locks written at or before the confirmation base need a separate carrier. -/
theorem readTip_comparable_of_lock_origin (clean : CleanRun r) {g aR b d z : Time} {u : Nat}
    (drained : DrainedAt ep r g aR u z) (status : EffStatusCarried r (ResetSources r g z) z)
    (carry : CarriedOn r g z b z (fun _ _ => True))
    (same : SameSlotConfirmationsComparable r b z (fun _ _ => True))
    (pre : PreBaseTipCovered r g b z d (fun _ _ => True))
    {y : V} {j k : Nat} (hjk : j ≤ k) (hj : ReadyCut r y j) (hk : HonestCut r y k)
    (hd : d < r.2.cutTime j) (hkz : r.2.cutTime k ≤ z)
    (hne : confirmedReadAtCut r y j ≠ ⟨(Reads.atCut r y j).node.fg.F.root, .pending⟩)
    {l : Lock} {i p : Nat} {w : Node} (hik : i < k)
    (write : ConfirmedEventAt r y i p w l.slot) (hlw : RunExtends r l.target w)
    (old : evtTime r i ≤ b → ∃ q, HealedQ r g b z (fun _ _ => True) q ∧ RunExtends r l.target q) :
    CompatibleNodes r (confirmedReadAtCut r y j) l.target := by
  have : Nonempty V := ⟨y⟩
  have hcarrier : ∃ q, HealedQ r g b z (fun _ _ => True) q ∧ RunExtends r l.target q := by
    by_cases hb : b < evtTime r i
    · have ht := cutTime_le clean.1 (Nat.succ_le_of_lt hik) hk.1
      have hon : r.2.point.HonestAt y (evtTime r i) :=
        fun hf => hk.2 (r.2.point.faultyAt_mono ht hf)
      exact ⟨w, healedQ_iff.mpr (Or.inr
        (confRecord_iff.mpr ⟨y, i, p, l.slot, write, hb, ht.trans hkz, hon, trivial⟩)), hlw⟩
    · exact old (le_of_not_gt hb)
  obtain ⟨q, hq, hxq⟩ := healedQ_of_nonfloor_read clean.1 pre hj hd
    ((cutTime_le clean.1 hjk hk.1).trans hkz) hne
  obtain ⟨q', hq', hlq'⟩ := hcarrier
  apply nodesComparable_iff.mp
  rcases healedQ_compatible clean.1 clean.2 drained status carry same hq hq' with hqq' | hq'q
  · exact nodesComparable_of_common clean.1 clean.2 (runExtends_trans hxq hqq') hlq'
  · exact nodesComparable_of_common clean.1 clean.2 hxq (runExtends_trans hlq' hq'q)

/-- Opening protection supplies a healed carrier for the opening itself, even when its
batch-end floor already covers the opening. The carrier, not the opening, is in `HealedQ`. -/
theorem opening_carrier_of_batch_protection (clean : CleanRun r) {g aR z : Time}
    {B : Beacon (Fintype.card V)} (drained : DrainedAt ep r g aR B.slot z)
    (hB : B ∈ HonestBlocks r) {y : V} (hdz : slotStart r B.slot + 6 * r.1.ΔAC ≤ z)
    (ready : ReadyRead ep r y (slotStart r B.slot + 6 * r.1.ΔAC)) :
    let d := slotStart r B.slot + 6 * r.1.ΔAC
    ProtectedPrefixAt r y (((epbsSystem ep V).trace r).endCut d) ⟨B.root, .pending⟩ →
    ∃ q, HealedQ r g (slotStart r B.slot - 1) z (fun _ _ => True) q ∧
      RunExtends r ⟨B.root, .pending⟩ q := by
  intro d hprotect
  have : Nonempty V := ⟨y⟩
  obtain ⟨hcut, ht⟩ := honestCut_endCut_of_readyRead ready
  have hz := ht.trans hdz
  rcases protectedPrefixAt_iff.mp hprotect with hfloor | ⟨-, hrecord, -⟩
  · obtain ⟨l, n, hl, hpath⟩ := effSourceOf_iff.mp
      (floor_refinedSource clean.1 clean.2 drained hcut.1 hcut.2 hz)
    exact ⟨effTarget r l, healedQ_iff.mpr (Or.inl (effSourceOf_iff.mpr
      ⟨l, n, hl, (by obtain ⟨F, hF, _⟩ := hpath; exact ⟨F, hF, .refl⟩)⟩)),
      runExtends_trans hfloor hpath⟩
  · have hrun := runExtends_of_honestCut clean.1 hcut hrecord
    exact ⟨_, preRecordCovered_iff.mp (preRecordCovered_of_drained clean.1 clean.2 drained hB)
      y _ hcut hz (fun _ hi => (cutTime_le clean.1 (Nat.succ_le_of_lt hi) hcut.1).trans ht)
      hrun, hrun⟩

/-- A lock traced to before the opening cannot be above the opening: the writer's
held target would then require the opening's slot to have started already. -/
theorem prebase_lock_below_opening (clean : CleanRun r) {B : Beacon (Fintype.card V)}
    (hB : B ∈ HonestBlocks r) {y : V} {i : Nat} (hi : i < r.2.events.length)
    (hon : r.2.point.HonestAt y (evtTime r i)) (early : evtTime r i < slotStart r B.slot)
    {l L : Lock} (hL : L ∈ (Reads.atCut r y (i + 1)).node.ac.locks)
    (origin : RunExtends r l.target L.target)
    (cmp : CompatibleNodes r ⟨B.root, .pending⟩ l.target) :
    RunExtends r l.target ⟨B.root, .pending⟩ := by
  rcases cmp with h | h
  · exfalso
    obtain ⟨C, hC, hCr⟩ := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y (i + 1))).2.2.1 L hL
    have hCH := store_subset_honestBlocks clean.1 (Nat.succ_le_of_lt hi) hon hC
    obtain ⟨G, _, hpath⟩ := runExtends_trans h origin
    have hInj := (heldBlocks_coherent clean.1 clean.2).1.mono
      (honestBlocks_subset_held (r := r))
    obtain ⟨D, hD, hDr, hBD⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, G, ∅⟩) hInj hB hpath
    rw [hInj hD hCH (hDr.trans hCr.symm)] at hBD
    have hBC := slot_le_of_frame_anc (fun hp => by
      rcases honestChildBinds_iff.mp (honestChildBinds clean.1 clean.2) _ hp.1 _ hp.2.1 hp.2.2
        with h' | h' <;> exact h'.2.1) hBD
    have hs := hBC.trans (store_slot_le clean.1 y hi le_rfl hC)
    have h0 : 0 ≤ evtTime r i := (clean.1.in_horizon _ (List.getElem_mem hi)).1.trans_eq
      (Family.evtTime_of (List.getElem?_eq_getElem hi)).symm
    exact (not_le_of_gt early) ((ProtocolBlocks.ts_le_iff_le_slot
      (Family.params (Reads.atCut r y (i + 1))) h0 (B.slot : Int)).mpr (by exact_mod_cast hs))
  · exact h

/-- Both kinds of healed source carry their exact refined prefixes to honest
ballots strictly after the source slot. This does not claim that a particular
reader has admitted enough of those ballots into its output view. -/
theorem healedSource_later_ballots (hv : (epbsSystem ep V).Valid r) [Nonempty V]
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR d z : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z) {avail : PayloadId → Time → Prop} (hAdm : Admissible ep r avail)
    (carry : CarriedOn r g z d z (fun _ _ => True)) {x q : Node} {s : Nat}
    (hx : RunExtends r x q)
    (hq : (∃ l n, ResetSources r g z l n ∧ RunExtends r q (effTarget r l) ∧ l.slot < s) ∨
      ∃ v e p m, ConfirmedEventAt r v e p q m ∧ d < evtTime r e ∧ evtTime r e ≤ z ∧
        r.2.point.HonestAt v (evtTime r e) ∧ m < s) :
    ∀ c i, EmittedAt r c i → c.slot = s → r.2.cutTime (i + 1) ≤ z →
      RunExtends r x c.target := by
  intro c i hc hs hiz
  rcases hq with hreset | hconf
  · obtain ⟨l, n, hl, hql, hls⟩ := hreset
    obtain ⟨R, hR, hRr⟩ := hl.root hv
    exact runExtends_trans (runExtends_trans (runExtends_trans hx hql)
      (effTarget_runExtends hR hRr)) (resetSource_below_ballot hv hnc hD hAdm hl hc hiz (hs ▸ hls))
  · obtain ⟨v, e, p, m, hw, hd, hez, hon, hms⟩ := hconf
    have hcarry := (carriedOn_iff.mp carry v e p q m hw hd hez hon trivial).2.1
    exact runExtends_trans hx (hcarry c i hc (hs ▸ hms) hiz)

open Family in
/-- Recover the path to the actual cast walk head for a PENDING prefix.
Viability must hold for the same emitting state supplied by `presented`.
Presentation can change the tip to EMPTY, which need not be on the raw walk. -/
theorem emitted_prefix_on_walk (hv : (epbsSystem ep V).Valid r) {g : Time}
    (healthy : (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r)
    (presented : HonestHeadPresented r g)
    {c : HeadVote (Fintype.card V)} {i : Nat} (hc : EmittedAt r c i)
    (hg : g ≤ 4 * r.1.ΔAC * (c.slot - 1 : Nat)) (hs : 0 < c.slot)
    {x : Node} (hx : x.status = .pending)
    (path : ∀ q ∈ Reads.talliesAt r (r.2.key c.signer) i, q.emittedHead = some c →
      Extends q.frame x c.target)
    (viable : ∀ q ∈ Reads.talliesAt r (r.2.key c.signer) i, q.emittedHead = some c →
      r.2.point.HonestAt (r.2.key c.signer) q.time →
      let sp := params (Reads.atCut r (r.2.key c.signer) i)
      ∀ A, (∃ self em, em ∈ (AC.tryHead sp A q.frame q.time self).2 ∧ em.msg = .head c) →
      let H := (AC.walk sp A q.frame q.time false).2.1
      c.target = AC.present H ((AC.beacon sp q.frame H).slot == sp.slot q.time) →
      AC.beacon sp q.frame H ∈ q.frame.viableHeads ∨ ∃ C ∈ q.frame.viableHeads,
        C.parent = some (AC.beacon sp q.frame H).root ∧ C.slot = sp.slot q.time) :
    ∃ q ∈ Reads.talliesAt r (r.2.key c.signer) i, q.emittedHead = some c ∧
      let sp := params (Reads.atCut r (r.2.key c.signer) i)
      ∃ A, (∃ self em, em ∈ (AC.tryHead sp A q.frame q.time self).2 ∧ em.msg = .head c) ∧
        Extends q.frame x (AC.walk sp A q.frame q.time false).2.1 ∧
        AC.domain sp A q.frame q.frame.tree x := by
  obtain ⟨q, hq, hqcast, hon⟩ := emittedAt_iff.mp hc
  obtain ⟨A, hA, _, htarget⟩ := honestHeadPresented_iff.mp presented
    healthy _ i q c hq hqcast hon hg hs
  have hViable := viable q hq hqcast hon A hA htarget
  let sp := params (Reads.atCut r (r.2.key c.signer) i)
  let H := (AC.walk sp A q.frame q.time false).2.1
  let B := AC.beacon sp q.frame H
  obtain ⟨st, hst, -, -, -, hRoot, hF, hanchored⟩ := castFrame_facts hv hq hqcast
  have hHeads : q.frame.viableHeads ⊆ q.frame.tree := by
    rw [hst]
    rintro _ ⟨D, hD, rfl⟩
    exact ⟨D, ⟨hD.1, hD.2.1⟩, rfl⟩
  have hpath : Extends q.frame x H := extends_of_present hx (htarget ▸ path q hq hqcast)
  have hH := walk_root_mem A q.frame q.time hF false
  obtain ⟨hB, hBr⟩ := AC.beacon_spec (sp := sp) hH
  obtain ⟨X, hX, hXr⟩ := root_of_extends_left hH hpath
  obtain ⟨D, hD, hDr, hFX⟩ := anc_of_extends hRoot hF (hanchored x ⟨X, hX, hXr⟩)
  rw [hRoot hD hX (hDr.trans hXr.symm)] at hFX
  have hXP : Extends q.frame ⟨X.root, .pending⟩ H := by
    rw [hXr, ← hx]
    exact hpath
  obtain ⟨E, hE, hEr, hXE⟩ := anc_of_extends hRoot hX hXP
  rw [hRoot hE hB (hEr.trans hBr.symm)] at hXE
  refine ⟨q, hq, hqcast, A, hA, hpath, X, ⟨hX, hFX, ?_⟩, hXr, Or.inl hx⟩
  rcases hViable with hV | ⟨C, hC, hParent, _⟩
  · exact ⟨B, hB, hV, hXE⟩
  · exact ⟨C, hHeads hC, hC, hXE.tail ⟨hB, hHeads hC, hParent⟩⟩

open Family Goldilocks in
/-- A score window after a source of the earlier read supplies raw-head
coverage. It suffices to find one source strictly older than the score slot:
other sources of the same tip need not be older. The reader's tick at or after
`ts(s) + 2Δ` supplies receipt evidence, including before the freeze tick. -/
theorem healedHeadCovers_of_later_window (clean : CleanRun r) {g aR b z : Time} {u : Nat}
    (drained : DrainedAt ep r g aR u z) {avail : PayloadId → Time → Prop}
    (adm : Admissible ep r avail)
    (carry : CarriedOn r g z b z (fun _ _ => True))
    {y : V} {i k s : Nat} {x : Node}
    (hg : g ≤ 4 * r.1.ΔAC * (s - 1 : Nat))
    {τ : Time} (htick : r.2.events[i]? = some (.tick y τ))
    (htickTime : 4 * r.1.ΔAC * s + 2 * r.1.ΔAC ≤ τ)
    (hik : i < k) (hk : HonestCut r y k) (hkz : r.2.cutTime k ≤ z)
    (older : ∃ q, RunExtends r x q ∧
      ((∃ l n, ResetSources r g z l n ∧ RunExtends r q (effTarget r l) ∧ l.slot < s) ∨
        ∃ v e p m, ConfirmedEventAt r v e p q m ∧ b < evtTime r e ∧ evtTime r e ≤ z ∧
          r.2.point.HonestAt v (evtTime r e) ∧ m < s)) :
    (¬ RunExtends r x ⟨(Reads.atCut r y k).node.fg.F.root, .pending⟩ →
      let L := Reads.atCut r y k
      let sp := params L
      let Φ := Goldilocks.Node.frame L.node
      let a := AC.anchor sp L.node.ac Φ L.time
      RunExtends r ⟨Φ.F.root, .pending⟩ x ∧ (∃ X ∈ Φ.tree, X.root = x.root) ∧
        sp.ts (s : Int) + 2 * sp.Δ ≤ L.time ∧ L.time < sp.ts ((s + 1 : Nat) : Int) + 2 * sp.Δ ∧
        (Extends Φ x a ∨ Extends Φ a x) ∧
        (∀ w, Extends Φ a w → Extends Φ w x → AC.domain sp L.node.ac Φ Φ.tree w) ∧
        (∀ C ∈ Φ.tree, ∀ st, st ≠ .pending → Extends Φ a ⟨C.root, st⟩ →
          Extends Φ ⟨C.root, st⟩ x → C.slot < sp.slot L.time ∧
          (sp.slot L.time = C.slot + 1 → st = .full → FullHeld L.node.ac.holds id C))) →
    HealedHeadCovers r y k x := by
  intro frame
  rw [healedHeadCovers_iff]
  by_cases hF : RunExtends r x ⟨(Reads.atCut r y k).node.fg.F.root, .pending⟩
  · exact Or.inl hF
  obtain ⟨hFx, hx, walk⟩ := frame hF
  have : Nonempty V := ⟨y⟩
  obtain ⟨q, hxq, source⟩ := older
  have casts := healedSource_later_ballots clean.1 clean.2 drained adm carry hxq source
  have positive : 0 < s := by
    rcases source with ⟨l, n, hl, hpath, hs⟩ | ⟨v, e, p, m, hw, hde, hez, hon, hs⟩ <;> omega
  have hreceipt := htickTime.trans ((evtTime_of htick).symm.trans_le
    ((cutTime_le clean.1 hik hk.1).trans hkz))
  have onTime (a : HeadVote (Fintype.card V)) (j : Nat) (he : EmittedAt r a j)
      (hs : a.slot = s) : r.2.cutTime (j + 1) ≤ z := by
    have ht := (emittedAt_time clean.1 he).2
    rw [hs] at ht
    linarith only [ht, hreceipt, r.1.ΔAC_pos]
  cases s with
  | zero => omega
  | succ s =>
    exact Or.inr (headReadAtCut_extends_of_drained_tick clean drained hg htick htickTime hik hk hkz
      hFx hx (fun a j he hs _ => casts a j he hs (onTime a j he hs)) walk)

/-- A prefix of the raw head need not lie below the anchor. Comparability of
the intervening writes preserves the record independently of that head path. -/
theorem node_forward_of_comparable_writes (hclean : CleanRun r) {y : V} {j k : Nat} {x : Node}
    (hjk : j ≤ k) (hk : HonestCut r y k)
    (seed : RunExtends r x (Reads.atCut r y j).node.ac.latestConfirmed ∨
      RunExtends r x ⟨(Reads.atCut r y j).node.fg.F.root, .pending⟩)
    (hcmp : ∀ i, j ≤ i → i < k → ∀ p a, ConfirmedEvent r y i p a → NodesComparable r x a)
    (head : HealedHeadCovers r y k x) : RunExtends r x (confirmedReadAtCut r y k) := by
  let L := Reads.atCut r y k
  let Φ := Goldilocks.Node.frame L.node
  let F : Node := ⟨Φ.F.root, .pending⟩
  have hsub : Φ.tree ⊆ HonestBlocks r :=
    fun _ h => store_subset_honestBlocks hclean.1 hk.1 hk.2 h.1
  have hF : Φ.F ∈ Φ.tree :=
    ⟨(blockCorrespondence_iff.mp (blockCorrespondence_atCut r y k)).2.2.2, .refl⟩
  have lift {a b : Node} (h : Extends Φ a b) : RunExtends r a b :=
    ⟨Φ.F, hsub hF, extends_mono hsub h⟩
  have floor (h : RunExtends r x F) : RunExtends r x (confirmedReadAtCut r y k) :=
    source_extends_confirmed_of_honestCut hclean.1 hk (Or.inl h)
  rcases healedHeadCovers_iff.mp head with h | hhead
  · exact floor h
  rcases recordOrF_mono_of_compat hclean.1 hclean.2 hjk hk seed hcmp with hrec | hfin
  · have hheadPath : Extends Φ (AC.anchor (Family.params L) L.node.ac Φ L.time)
        (headReadAtCut r y k) := outputHead_extends_anchor hF
    obtain ⟨A, hA, hAr⟩ := AC.anchor_root (sp := Family.params L) (A := L.node.ac) (t := L.time) hF
    have hb := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y k)).2.1
    have hFh : Extends Φ F (headReadAtCut r y k) :=
      (anchored_of_bound (Φ := Φ) (fun C hC => Goldilocks.Anc.restrict .refl hC.2)
        (boundTree_iff.mpr fun C hC P hP => boundTree_iff.mp hb C hC.1 P hP.1)
        ⟨A, hA, hAr⟩).trans hheadPath
    rcases recordCover_frame hclean.1 hclean.2 hk (Or.inr hrec)
        (nodesComparable_of_common hclean.1 hclean.2 (lift hhead) (lift hFh))
        (record_held_atCut hclean.1 y k) with h | ⟨hxF, hxrec⟩
    · exact floor h
    classical
    have held := Family.frame_header_retained r y k
    let retained := (L.node.ac.blocks.map Prod.fst).toFinset
    have finite : Φ.tree.Finite := (Finset.finite_toSet retained).subset
      (fun C hC => List.mem_toFinset.mpr (held C hC))
    have root : Set.InjOn (fun C => C.root) Φ.tree := fun C hC D hD h =>
      (Family.retained_headers r y k).2 C (held C hC) D (held D hD) h
    let good := fun n => Extends Φ F n ∧ Extends Φ n L.node.ac.latestConfirmed ∧
      Extends Φ n (headReadAtCut r y k)
    have hx : good x := ⟨hxF, hxrec, hhead⟩
    obtain ⟨m, hm⟩ := Confirmation.deepest_exists finite hx
      (fun _ h => root_of_extends ⟨Φ.F, hF, rfl⟩ h.1)
    have heq : confirmedReadAtCut r y k = m := by
      change (Confirmation.deepest Φ good).getD F = m
      rw [hm]; rfl
    rw [heq]
    exact lift (Confirmation.extends_deepest finite root hm hx
      (extends_total root hhead (Confirmation.deepest_spec hm).1.2.2))
  · exact floor hfin

/-- Forward transport seeded by the earlier confirmed read's record or floor. -/
theorem confirmed_forward_of_comparable_writes (hclean : CleanRun r) {y : V} {j k : Nat}
    (hjk : j ≤ k) (hk : HonestCut r y k)
    (hcmp : ∀ i, j ≤ i → i < k → ∀ p x, ConfirmedEvent r y i p x →
      NodesComparable r (confirmedReadAtCut r y j) x)
    (head : HealedHeadCovers r y k (confirmedReadAtCut r y j)) :
    RunExtends r (confirmedReadAtCut r y j) (confirmedReadAtCut r y k) := by
  have hj := honestCut_of_le hclean.1 hjk hk
  refine node_forward_of_comparable_writes hclean hjk hk ?_ hcmp head
  rcases (confirmedReadAtCut_record_or_floor r y j).2 with h | h
  · exact Or.inr (runExtends_of_honestCut hclean.1 hj (h ▸ .refl))
  · exact Or.inl (runExtends_of_honestCut hclean.1 hj h)

/-- The finalized floor can only advance for one reader. A source already
covered by that floor stays covered, without a new record or live lock. -/
theorem floor_coverage_mono (hclean : CleanRun r) {y : V} {j k : Nat}
    (hjk : j ≤ k) (hk : HonestCut r y k) {x : Node}
    (hx : RunExtends r x ⟨(Reads.atCut r y j).node.fg.F.root, .pending⟩) :
    RunExtends r x ⟨(Reads.atCut r y k).node.fg.F.root, .pending⟩ := by
  let F := (Reads.atCut r y j).node.fg.F
  have hsub := store_subset_honestBlocks hclean.1 hk.1 hk.2
  have hF : F ∈ (Reads.atCut r y k).node.fg.tree :=
    Family.fg_blocks_mono hclean.1 y hjk
      (blockCorrespondence_iff.mp (blockCorrespondence_atCut r y j)).2.2.2
  exact runExtends_trans hx (runExtends_pending_of_anc (honestChildBinds hclean.1 hclean.2)
    (hsub hF) ((Family.F_anc_le hclean.1 y hjk).mono hsub) .pending)

/-- Anchor coverage at an honest cut suffices: the anchor either is the finalized floor
or sits below a rooted stored lock, which the current record already covers. -/
theorem source_extends_confirmed_of_anchor (hv : (epbsSystem ep V).Valid r)
    {y : V} {k : Nat} {x : Node} (hk : HonestCut r y k) :
    let L := Reads.atCut r y k
    let Φ := Goldilocks.Node.frame L.node
    (RunExtends r x ⟨Φ.F.root, .pending⟩ ∨
      Extends Φ x (AC.anchor (Family.params L) L.node.ac Φ L.time)) →
    RunExtends r x (confirmedReadAtCut r y k) := by
  intro L Φ h
  apply source_extends_confirmed_of_honestCut hv hk
  rcases h with h | hA
  · exact Or.inl h
  rcases AC.anchor_cases (sp := Family.params L) (A := L.node.ac) (Φ := Φ) (t := L.time) with
      ha | ⟨l, hl, hla⟩
  · rw [ha] at hA
    have hF := store_subset_honestBlocks hv hk.1 hk.2
      ((blockCorrespondence_iff.mp (blockCorrespondence_atCut r y k)).2.2.2)
    have hsub : Φ.tree ⊆ HonestBlocks r := fun _ hB => store_subset_honestBlocks hv hk.1 hk.2 hB.1
    exact Or.inl ⟨Φ.F, hF, extends_mono hsub hA⟩
  have hxl : Extends Φ x l.target := hla ▸ hA
  have hx := root_of_extends_left (AC.live_root hl) hxl
  obtain ⟨m, hm, _, ⟨B, hB, hBr⟩, _, _, _, _, hlm⟩ := AC.mem_live hl
  have hb := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y k)).2.1
  refine Or.inr ⟨anchored_of_bound (Φ := Φ) (fun C hC => Goldilocks.Anc.restrict .refl hC.2)
    (boundTree_iff.mpr fun C hC P hP => boundTree_iff.mp hb C hC.1 P hP.1) hx, ?_, hA⟩
  exact extends_of_erase (Ψ := Φ) subset_rfl
    (recordCovers_atCut (v := y) (k := k) m hm ⟨eraseBlock B, ⟨B, hB, rfl⟩, hBr⟩
      (extends_erase_map (hxl.trans hlm)))

/-- Only non-floor reads need a live forward transfer. In particular a
finalized read can cross a restart without replaying its old confirmation. -/
theorem confirmed_forward_of_nonfloor (hclean : CleanRun r) {y : V} {j k : Nat}
    (hjk : j ≤ k) (hk : HonestCut r y k)
    (live : let L := Reads.atCut r y k
      let Φ := Goldilocks.Node.frame L.node
      let x := confirmedReadAtCut r y j
      x ≠ ⟨(Reads.atCut r y j).node.fg.F.root, .pending⟩ →
      RunExtends r x ⟨Φ.F.root, .pending⟩ ∨
        Extends Φ x (AC.anchor (Family.params L) L.node.ac Φ L.time)) :
    RunExtends r (confirmedReadAtCut r y j) (confirmedReadAtCut r y k) := by
  apply source_extends_confirmed_of_anchor hclean.1 hk
  by_cases h : confirmedReadAtCut r y j = ⟨(Reads.atCut r y j).node.fg.F.root, .pending⟩
  · have hF := store_subset_honestBlocks hclean.1 hk.1 hk.2
      ((blockCorrespondence_iff.mp (blockCorrespondence_atCut r y k)).2.2.2)
    exact Or.inl (floor_coverage_mono hclean hjk hk (h ▸ ⟨_, hF, .refl⟩))
  · exact live h

/-- A drain at `u` gives `max g 0 + 10Δ < ts u` (the drained slot is `2k + 8` past the GST's). -/
private theorem gst_margin_of_drained {g aR z : Time} {u : Nat} (hD : DrainedAt ep r g aR u z) :
    max g 0 + 10 * r.1.ΔAC < slotStart r u := by
  have hΔ := r.1.ΔAC_pos
  have hgk := gstSlot_add_le_of_drained hD
  have hk := ep.two_le_k
  have hq0 : 0 ≤ max g 0 / (4 * r.1.ΔAC) := Int.ediv_nonneg (le_max_right g 0) (by linarith)
  have hmod := Int.emod_lt_of_pos (max g 0) (show (0 : Time) < 4 * r.1.ΔAC by linarith)
  have hdiv := Int.emod_add_mul_ediv (max g 0) (4 * r.1.ΔAC)
  have hslot : (((max g 0 / (4 * r.1.ΔAC)).toNat : Nat) : Time) + 2 * ep.k + 8 ≤ u := by
    exact_mod_cast hgk
  have hto : (((max g 0 / (4 * r.1.ΔAC)).toNat : Nat) : Time) = max g 0 / (4 * r.1.ΔAC) :=
    Int.toNat_of_nonneg hq0
  have hmod0 := Int.emod_nonneg (max g 0) (show (4 * r.1.ΔAC : Time) ≠ 0 by linarith)
  change max g 0 + 10 * r.1.ΔAC < 4 * r.1.ΔAC * (u : Time)
  have hkt : (2 : Time) ≤ ep.k := by exact_mod_cast hk
  nlinarith

/-- The three conclusions of `HealthyReadPoint.healed`, using `ts(B.slot) − 1` as the base of
the confirmation family (after `max g 0 + 10Δ` by the drain), so that every record above the
opening is a post-base confirmation output; a record written at or before the base uses the
pre-base input. The same raw-head coverage condition serves both forward reads and
the opening prefix; opening confirmation transport is supplied separately. -/
theorem healed_read_of_healedQ (hclean : CleanRun r) {g aR z : Time} {i : Nat}
    {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B)
    (margin : max g 0 + 4 * r.1.ΔAC ≤ evtTime r i)
    (deadline : evtTime r i + 6 * r.1.ΔAC ≤ z)
    (hD : DrainedAt ep r g aR B.slot z) {avail : PayloadId → Time → Prop}
    (hAdm : Admissible ep r avail) :
    let d := slotStart r B.slot + 6 * r.1.ΔAC
    PreBaseTipCovered r g (slotStart r B.slot - 1) z d (fun _ _ => True) →
    ((∀ y j k, j ≤ k → d < r.2.cutTime j → r.2.cutTime k ≤ z →
      ReadyCut r y j → ReadyCut r y k →
      confirmedReadAtCut r y j ≠ ⟨(Reads.atCut r y j).node.fg.F.root, .pending⟩ →
      HealedHeadCovers r y k (confirmedReadAtCut r y j)) ∧
      (∀ y t, d ≤ t → t ≤ z → ReadyRead ep r y t →
        HealedHeadCovers r y (((epbsSystem ep V).trace r).endCut t) ⟨B.root, .pending⟩)) →
    (∀ y t, d ≤ t → t ≤ z → ReadyRead ep r y t →
      HealedHeadCovers r y (((epbsSystem ep V).trace r).endCut t) ⟨B.root, .pending⟩ →
      RunExtends r ⟨B.root, .pending⟩ (confirmedRead r y t)) →
    (∀ y w j k, evtTime r i + 6 * r.1.ΔAC < r.2.cutTime j →
      evtTime r i + 6 * r.1.ΔAC < r.2.cutTime k → r.2.cutTime j ≤ z → r.2.cutTime k ≤ z →
      ReadyCut r y j → ReadyCut r w k →
      CompatibleNodes r (confirmedReadAtCut r y j) (confirmedReadAtCut r w k)) ∧
    (∀ y j k, j ≤ k → evtTime r i + 6 * r.1.ΔAC < r.2.cutTime j → r.2.cutTime k ≤ z →
      ReadyCut r y j → ReadyCut r y k →
      RunExtends r (confirmedReadAtCut r y j) (confirmedReadAtCut r y k)) ∧
    ∀ y t, evtTime r i + 6 * r.1.ΔAC ≤ t → t ≤ z → ReadyRead ep r y t →
      RunExtends r ⟨B.root, .pending⟩ (confirmedRead r y t) := by
  intro d pre head opening
  have : Nonempty V := ⟨r.2.key B.proposer⟩
  have htime := proposed_evtTime hB.1
  have hslotMargin : max g 0 + 4 * r.1.ΔAC ≤ slotStart r B.slot := by
    simpa only [htime] using margin
  have hb : max g 0 + 10 * r.1.ΔAC ≤ slotStart r B.slot - 1 :=
    Int.le_sub_one_of_lt (gst_margin_of_drained hD)
  have hbu : 4 * r.1.ΔAC * B.slot ≤ slotStart r B.slot - 1 + 1 := by
    rw [sub_add_cancel]; rfl
  have hbd : slotStart r B.slot - 1 ≤ d := by
    dsimp only [d]
    linarith only [r.1.ΔAC_pos]
  have hdz : d ≤ z := by simpa only [htime] using deadline
  have hmargin : g + 6 * r.1.ΔAC ≤ slotStart r B.slot - 1 := by
    linarith only [le_max_left g 0, r.1.ΔAC_pos, hb]
  refine ⟨?_, ?_, ?_⟩
  · intro y w j k hj hk hjz hkz hy hw
    rw [htime] at hj hk
    exact healedReads_compatible_drained hclean.1 hclean.2 hD hAdm hb hbu hbd hdz pre
      hy hw hj hk hjz hkz
  · intro y j k hjk hj hkz hy hk
    rw [htime] at hj
    have hon : HonestCut r y k := ⟨hk.1, hk.2.1⟩
    by_cases hf : confirmedReadAtCut r y j = ⟨(Reads.atCut r y j).node.fg.F.root, .pending⟩
    · apply source_extends_confirmed_of_honestCut hclean.1 hon
      rw [hf]
      exact Or.inl (finalized_pending_runExtends hclean.1 hclean.2 hjk hon)
    have carried := carriedOn_confLock_drained hclean.1 hclean.2 hD hAdm hb hbu
    have same := sameSlotConfirmationsComparable_of_drained hclean.1 hclean.2 hD hmargin
      (fun _ _ => True)
    exact confirmed_forward_of_comparable_writes hclean hjk hon
      (confirmedEvents_comparable_of_healedQ hclean.1 hclean.2 hD
        (effStatusCarried_of_drained hclean.1 hclean.2 hD hAdm)
        (confirmationCarried_iff.mpr (carried.mono hbd le_rfl)) (carried.mono le_rfl hdz) same
        (fun _ _ _ _ _ _ _ _ _ => trivial) pre hbd hjk hy hk hj hkz)
      (head.1 y j k hjk hj hkz hy hk hf)
  · intro y t ht hz hy
    have hdt : d ≤ t := by simpa only [htime] using ht
    exact opening y t hdt hz hy (head.2 y t hdt hz hy)

end Consensus.EpbsGoldilocks

end
