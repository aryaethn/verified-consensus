module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.FullDomain
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Agree
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.DomainLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposerCover
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OlderFastRun
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposerStatusLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposerLocks
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.LineViable
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.CutStore
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Lemmas.Model.Laws
import Mathlib.Tactic.Ring

/-! # The proposer walk's domain on a node's line after a reset

The per-lock domain input of `proposal_extends_prevSlot_lock` (`hDom`): every node at or below a
node `x` is in the proposer walk's domain over its erased read frame, given `x`'s block on a
viable line with a child binding `x`'s status after a line reset (`viable_line_at_read_erase` at
the proposer's cut) and the FULL edges of `x`'s line ready in the read state (as
`proposalRead_line_ready` supplies them), by `AC.domain_on_line_tree`. -/

public section

namespace Consensus.EpbsGoldilocks

open Family

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **The proposer walk's domain below `x` after a reset.** Let the proposal `C` of slot `s + 1`
be read at the proposer's cut `i`, `x`'s block `b` be held there above the finalized block at
state height above the reset height, every honest attestation since the reset name a block at
or below `b` or at or above a child of `b` binding `x`'s status (`hCst`), and the FULL edges of
`x`'s line be ready in the erased read state (`hReady`). Then every node at or below `x` is in the
proposer walk's domain over the erased read frame. -/
theorem proposerRead_domain_on_line (hv : (epbsSystem ep V).Valid r)
    {g a : Time} {u : Nat} {z : Time} (hD : DrainedAt ep r g a u z)
    {i s : Nat} {C : Beacon (Fintype.card V)} (hs : C.slot = s + 1)
    (hi : i ≤ r.2.events.length) {x : Node} {b : Beacon (Fintype.card V)}
    (hbx : b.root = x.root)
    (hCst : ∀ j < i, ∀ w t o, r.2.SendsAt w j t → o ∈ r.2.releasesAt j →
      r.2.point.HonestAt w r.2.horizon →
      ∀ a : Goldilocks.FG.Att (Fintype.card V), o.msg = .data (.fg a) → resetHeight r g < a.h →
        ∀ z k, k ≤ r.2.events.length → let st := (Reads.atCut r z k).node.fg
          ∀ X ∈ st.tree, X.root = a.T → b ∈ st.tree →
            st.Anc X b ∨ ∃ D ∈ st.tree, ChildBinds b D x.status ∧ st.Anc D X)
    (hbk : b ∈ (Reads.atCut r (r.2.key C.proposer) i).node.fg.tree)
    (hFb : (Reads.atCut r (r.2.key C.proposer) i).node.fg.Anc
      (Reads.atCut r (r.2.key C.proposer) i).node.fg.F b)
    (hh : resetHeight r g + 1 ≤ ((Reads.atCut r (r.2.key C.proposer) i).node.fg.σ b.root).h)
    (hReady : let L := proposalRead ep r i (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot)
      ∀ B ∈ (eraseFrame (Goldilocks.Node.frame L.node)).tree,
        Extends (eraseFrame (Goldilocks.Node.frame L.node)) ⟨B.root, .full⟩ x →
        ReadyPayload B (eraseState L.node.ac).holds (eraseState L.node.ac).sampled id) :
    let L := proposalRead ep r i (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot)
    ∀ y, Extends (eraseFrame (Goldilocks.Node.frame L.node)) y x →
      AC.domain (Family.params L) (eraseState L.node.ac)
        (eraseFrame (Goldilocks.Node.frame L.node)) (eraseFrame (Goldilocks.Node.frame L.node)).tree
        y := by
  intro L
  have hfg : L.node.fg = (Reads.atCut r (r.2.key C.proposer) i).node.fg := by
    have h := proposalRead_fg_eq_atCut r (r.2.key C.proposer) i s
    rw [show slotStart r (s + 1) = 4 * r.1.ΔAC * C.slot by rw [hs]; rfl] at h
    exact h
  have hrL : L.node.fg.Reachable
      (epbsAC (Family.params (Reads.atCut r (r.2.key C.proposer) i))).genesisPayload := by
    rw [hfg]; exact (AC.nodeChain_iff.mp (Family.nodeChain_atCut r (r.2.key C.proposer) i)).1
  obtain ⟨hbV, hTop⟩ := viable_line_at_read_erase hv hD hi hCst hbk hFb hh hfg
  refine AC.domain_on_line_tree (AC.erase_injOn hrL) ?_ hbV hbx.symm hReady fun _ => hTop
  rintro _ ⟨B, ⟨-, hFB⟩, rfl⟩
  exact anc_erase (Goldilocks.Anc.restrict .refl hFB)


/-- **The proposer walk's domain below `x` after a reset, with the line condition read in the
proposer's store** (as `proposerRead_domain_on_line`). Let the proposal `C` of slot `s + 1`
be read at the proposer's cut `i`, `x`'s block `b` be held there above the finalized block at
state height above the reset height, every honest attestation since the reset name a block at
or below `b` or at or above a child of `b` binding `x`'s status (`hCst`), and the FULL edges of
`x`'s line be ready in the erased read state (`hReady`). Then every node at or below `x` is in the
proposer walk's domain over the erased read frame. -/
theorem proposerRead_domain_on_store (hv : (epbsSystem ep V).Valid r)
    {g a : Time} {u : Nat} {z : Time} (hD : DrainedAt ep r g a u z)
    {i s : Nat} {C : Beacon (Fintype.card V)} (hs : C.slot = s + 1)
    {x : Node} {b : Beacon (Fintype.card V)}
    (hbx : b.root = x.root)
    (hCst : ∀ j < i, ∀ w t o, r.2.SendsAt w j t → o ∈ r.2.releasesAt j →
      r.2.point.HonestAt w r.2.horizon →
      ∀ a : Goldilocks.FG.Att (Fintype.card V), o.msg = .data (.fg a) → resetHeight r g < a.h →
        let st := (Reads.atCut r (r.2.key C.proposer) i).node.fg
        ∀ X ∈ st.tree, X.root = a.T →
          st.Anc X b ∨ ∃ D ∈ st.tree, ChildBinds b D x.status ∧ st.Anc D X)
    (hbk : b ∈ (Reads.atCut r (r.2.key C.proposer) i).node.fg.tree)
    (hFb : (Reads.atCut r (r.2.key C.proposer) i).node.fg.Anc
      (Reads.atCut r (r.2.key C.proposer) i).node.fg.F b)
    (hh : resetHeight r g + 1 ≤ ((Reads.atCut r (r.2.key C.proposer) i).node.fg.σ b.root).h)
    (hReady : let L := proposalRead ep r i (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot)
      ∀ B ∈ (eraseFrame (Goldilocks.Node.frame L.node)).tree,
        Extends (eraseFrame (Goldilocks.Node.frame L.node)) ⟨B.root, .full⟩ x →
        ReadyPayload B (eraseState L.node.ac).holds (eraseState L.node.ac).sampled id) :
    let L := proposalRead ep r i (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot)
    ∀ y, Extends (eraseFrame (Goldilocks.Node.frame L.node)) y x →
      AC.domain (Family.params L) (eraseState L.node.ac)
        (eraseFrame (Goldilocks.Node.frame L.node)) (eraseFrame (Goldilocks.Node.frame L.node)).tree
        y := by
  intro L
  have hfg : L.node.fg = (Reads.atCut r (r.2.key C.proposer) i).node.fg := by
    have h := proposalRead_fg_eq_atCut r (r.2.key C.proposer) i s
    rw [show slotStart r (s + 1) = 4 * r.1.ΔAC * C.slot by rw [hs]; rfl] at h
    exact h
  have hrL : L.node.fg.Reachable
      (epbsAC (Family.params (Reads.atCut r (r.2.key C.proposer) i))).genesisPayload := by
    rw [hfg]; exact (AC.nodeChain_iff.mp (Family.nodeChain_atCut r (r.2.key C.proposer) i)).1
  obtain ⟨hbV, hTop⟩ := viable_line_at_store_erase hv hD hCst hbk hFb hh hfg
  refine AC.domain_on_line_tree (AC.erase_injOn hrL) ?_ hbV hbx.symm hReady fun _ => hTop
  rintro _ ⟨B, ⟨-, hFB⟩, rfl⟩
  exact anc_erase (Goldilocks.Anc.restrict .refl hFB)


open Classical in
/-- **An honest supporter of an optimistic writer's quorum emitted its ballot.** The quorum is
three quarters of the slot's committee and fewer than half of the seats are faulty by the
horizon, so a supporter's signer is honest by the horizon; its pooled ballot was emitted
(`pool_ballot_emitted`). -/
theorem optimisticSupporter_emitted (hv : (epbsSystem ep V).Valid r) {s : Nat}
    (hHalf : 2 * ((r.2.sel (.c1 s)).filter fun k =>
      ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon).card < min (Fintype.card V) ep.headSeats)
    {v₁ : V} {j₁ : Nat} {q : Tally (Fintype.card V)} {x' : Node}
    (hk : q.kind = .optimistic) (hqs : q.slot = s) (hj₁ : j₁ < r.2.events.length)
    (hp : ReadPooled r v₁ j₁ q) (hc : Compat.Confirms (Family.params (Reads.atCut r v₁ j₁)) q x') :
    ∃ a ∈ optimisticSupporters q x', ∃ ja, EmittedAt r a ja ∧ a.slot = s := by
  set seats := r.2.sel (.c1 s)
  set F := seats.filter fun k => ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon
  set S := (optimisticSupporters q x').image Ballot.signer
  obtain ⟨hQq, hQs⟩ := optimistic_quorum hk hc
  have hSseats : S ⊆ seats := by
    intro k hk'
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hk'
    have := hp.seated hv b (Finset.mem_union_right _ (hQs b hb).1)
    rw [hqs] at this
    exact this
  have hQ' : 3 * min (Fintype.card V) ep.headSeats ≤ 4 * S.card := hQq
  obtain ⟨k, hkS, hkF⟩ : ∃ k ∈ S, k ∉ F := by
    by_contra hall
    push Not at hall
    have := Finset.card_le_card (show S ⊆ F from hall)
    omega
  have hkh : r.2.point.HonestAt (r.2.key k) r.2.horizon := by
    by_contra h
    exact hkF (Finset.mem_filter.mpr ⟨hSseats hkS, h⟩)
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hkS
  obtain ⟨hasl, u, hu⟩ := readPooled_iff.mp hp a (Finset.mem_union_right _ (hQs a ha).1)
  have hτ : r.2.cutTime (j₁ + 1) ≤ r.2.horizon := by
    have hv' : r.2.ExecutionValid := hv
    simp only [Model.Run.cutTime, List.getElem?_eq_getElem hj₁]
    exact (hv'.in_horizon _ (List.getElem_mem hj₁)).2
  obtain ⟨ja, -, he⟩ := pool_ballot_emitted hv (Nat.succ_le_of_lt hj₁) hu
    (fun hf => hkh (r.2.point.faultyAt_mono hτ hf))
  exact ⟨a, ha, ja, he, hasl.trans hqs⟩

open Classical in
/-- **`NextSlotFastCarry` from the proposer-walk cover after a reset, with the domain from the
FG attestations.** As `nextSlotFastCarry_of_frameDomain`, in a run drained at `uR` with the GST
`g ≤ ts(s)` serving the network, the committees and the payloads (`ServiceR`, `SampleSound`). The
per-lock domain is discharged at a target block `R` held above the proposer's finalized block:
its height above the reset height (`HighAt`, transported to the proposer's store), and either
the line condition of `proposerDomain_of_read` at `R` for the target's status, or, for a PENDING
target, every honest attestation on `R`'s line (`HonestTargetsOnLineBefore`, which puts `R` in
the viable tree). The readiness of FULL edges comes from an honest supporter of the lock's
writer (`optimisticSupporter_emitted`, `proposerDomain_of_viable`). -/
theorem nextSlotFastCarry_of_read (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r)
    {avail : PayloadId → Time → Prop} (hS : ServiceR r avail) (hSS : SampleSound r avail)
    {g aR : Time} {uR : Nat} {z : Time} (hD : DrainedAt ep r g aR uR z)
    {i s : Nat} {C : Beacon (Fintype.card V)}
    (hC : Proposed ep r i C) (hs : C.slot = s + 1)
    (hy : r.2.point.HonestAt (r.2.key C.proposer) (slotStart r C.slot + r.1.ΔAC))
    (hz : evtTime r i ≤ z)
    (hrs : ∀ k ≤ i, RestartAt r (r.2.key C.proposer) k → evtTime r k ≤ 4 * r.1.ΔAC * s)
    (hg : g ≤ 4 * r.1.ΔAC * s) (hE : HonestEmitsOnce r)
    (hHalf : 2 * ((r.2.sel (.c1 s)).filter fun k =>
      ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon).card < min (Fintype.card V) ep.headSeats)
    (hF : ∀ (q : Tally (Fintype.card V)) (v₁ : V) (j₁ : Nat), q ∈ Reads.talliesAt r v₁ j₁ →
      q.slot = s → ∀ a ∈ q.heads.support, (∀ D ∈ HonestBlocks r, D.root = a.target.root →
        Goldilocks.Anc (HonestBlocks r) (Reads.atCut r (r.2.key C.proposer) i).node.fg.F D) ∨
        RunExtends r a.target ⟨(Reads.atCut r (r.2.key C.proposer) i).node.fg.F.root, .pending⟩)
    (hlock : ∀ (w : V) (n : Nat) (l : Lock), n ≤ r.2.events.length →
      r.2.point.HonestAt w (r.2.cutTime n) → r.2.cutTime n < slotStart r C.slot →
      l ∈ (Reads.atCut r w n).node.ac.locks → l.slot + 1 = C.slot →
      ((∀ D ∈ HonestBlocks r, D.root = l.target.root →
        Goldilocks.Anc (HonestBlocks r) (Reads.atCut r (r.2.key C.proposer) i).node.fg.F D) ∨
        RunExtends r l.target ⟨(Reads.atCut r (r.2.key C.proposer) i).node.fg.F.root, .pending⟩) ∧
      ∀ R ∈ (Reads.atCut r (r.2.key C.proposer) i).node.fg.tree, R.root = l.target.root →
        (Reads.atCut r (r.2.key C.proposer) i).node.fg.Anc
          (Reads.atCut r (r.2.key C.proposer) i).node.fg.F R →
        HighAt r (resetHeight r g) l.target.root ∧
        ((∀ j < i, ∀ w t o, r.2.SendsAt w j t → o ∈ r.2.releasesAt j →
            r.2.point.HonestAt w r.2.horizon →
            ∀ a : Goldilocks.FG.Att (Fintype.card V), o.msg = .data (.fg a) →
              resetHeight r g < a.h →
              ∀ z k, k ≤ r.2.events.length → let st := (Reads.atCut r z k).node.fg
                ∀ X ∈ st.tree, X.root = a.T → R ∈ st.tree →
                  st.Anc X R ∨ ∃ D ∈ st.tree, ChildBinds R D l.target.status ∧ st.Anc D X) ∨
          (l.target.status = .pending ∧ HonestTargetsOnLineBefore r (resetHeight r g) R i))) :
    NextSlotFastCarry r C := by
  have hpos : 0 < C.slot := by omega
  have hnet := hD.2.2.2.1.1
  have hcall := proposal_isCall hC hpos
  have hil : i < r.2.events.length := hcall.1
  have hmono := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
  have ht : evtTime r i = slotStart r C.slot := by
    simp only [evtTime, Model.Run.cutTime, hC.1]
    rfl
  have hyi : r.2.point.HonestAt (r.2.key C.proposer) (evtTime r i) := fun hf =>
    hy (r.2.faultyAt_mono (ht ▸ le_add_of_nonneg_right r.1.ΔAC_pos.le) hf)
  have hgw : g ≤ slotStart r (C.slot - 1) := by
    rw [show C.slot - 1 = s by omega]; exact hg
  set y := r.2.key C.proposer
  set K := (Reads.atCut r y i).node.fg with hK
  have hrK := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y i)).1
  have hyc : r.2.point.HonestAt y (r.2.cutTime i) := fun hf => hyi (r.2.point.faultyAt_mono
    (hmono i (i + 1) (Nat.le_succ i) hil) hf)
  have hfg : (proposalRead ep r i y (4 * r.1.ΔAC * C.slot)).node.fg = K := by
    have h := proposalRead_fg_eq_atCut r y i s
    rw [show slotStart r (s + 1) = 4 * r.1.ΔAC * C.slot by rw [hs]; rfl] at h
    exact h
  refine nextSlotFastCarry_of_frameDomain hv hnc hnet hC hs hy hz hrs hg hE hHalf hD.2.2.1 hg hF
    fun w n l hn hwn hnt hl hls => ⟨(hlock w n l hn hwn hnt hl hls).1, ?_⟩
  rintro ⟨R, hR, hRr, hFR⟩
  obtain ⟨hHigh, hline⟩ := (hlock w n l hn hwn hnt hl hls).2 R hR hRr hFR
  -- an honest slot-`s` ballot above the target: a supporter of the lock's writer
  obtain ⟨v₁, j₁, q, x', hW, -⟩ := lock_writer_atCut hv hn hwn hl
  obtain ⟨hjn, hj₁, hh₁, hq, hqs, hp, hc, hxx'⟩ := writtenBy_iff.mp hW
  have hk : q.kind = .optimistic := writtenBy_optimistic_of_early hv hW (by
    have := hmono (j₁ + 1) n (by omega) hn
    change r.2.cutTime (j₁ + 1) ≤ r.2.cutTime n at this
    have hls' : l.slot + 1 = C.slot := hls
    rw [hls']; exact lt_of_le_of_lt this (lt_of_lt_of_le hnt (by
      change 4 * r.1.ΔAC * (C.slot : Time) ≤ _
      linarith [r.1.ΔAC_pos])))
  obtain ⟨a, ha, ja, hae, has⟩ := optimisticSupporter_emitted hv hHalf hk
    (by rw [hqs]; omega) hj₁ hp hc
  have hxa : RunExtends r l.target a.target := runExtends_trans hxx'
    (runExtends_of_tally hv hj₁ hh₁ hq (mem_optimisticSupporters.mp ha).2.1)
  have has' : a.slot = C.slot - 1 := by omega
  -- the target's height above the reset height, in the proposer's store
  have hh : resetHeight r g + 1 ≤ (K.σ R.root).h := by
    obtain ⟨x, j, hj, hxj, X, hX, hXr, hXh⟩ := highAt_iff.mp hHigh
    have hcoh := heldBlocks_coherent hv hnc
    have hheld (w : V) (m : Nat) :
        (Reads.atCut r w m).node.fg.tree ⊆ FGProjection.RunCuts.HeldBlocks r :=
      fun _ h => FGProjection.RunCuts.mem_heldBlocks.mpr ⟨w, m, h⟩
    obtain rfl : X = R := hcoh.1 (hheld x j hX) (hheld y i hR) (hXr.trans hRr.symm)
    rw [ProtocolBlocks.σ_eq_of_mem (AC.nodeChain_iff.mp (Family.nodeChain_atCut r x j)).1 hrK
      hcoh.1 (hheld x j) (hheld y i) hX hR] at hXh
    exact hXh
  rcases hline with hCst | ⟨hpend, hTL⟩
  · exact proposerDomain_of_read hv hnc hS hSS hD hC hpos hyi hcall hz hgw hae has' hxa hRr hCst hR
      hFR hh
  · -- a PENDING target: `R` is in the viable tree
    have hn' : 0 < (Model.pubOf r.1).n := Fintype.card_pos_iff.mpr ⟨y⟩
    have hT : ∀ Y ∈ K.tree, ∀ a ∈ Y.fgPayload,
        a.val ∈ ({x | r.2.point.HonestAt (r.2.key x) r.2.horizon} :
          Set (Fin (Fintype.card V))) → resetHeight r g < a.h →
        ∀ E ∈ K.tree, E.root = a.T → K.Anc E R ∨ K.Anc R E := by
      intro Y hY a ha haH hH E hE hEr
      obtain ⟨j, hj, t, o, hs', ho, hom⟩ := held_att_released hv hn' hY ha haH
      exact honestTargetsOnLineBefore_iff.mp hTL j hj _ t o hs' ho haH a hom hH y i hil.le E hE
        hEr R hR rfl
    obtain ⟨hRt, hFRf, W, hW, hWv, hRW⟩ := ProtocolBlocks.mem_viableTree_of_line hrK
      (drained_faulty_lt_q hD (Reads.atCut r y i)) (resetHeight r g) hT hR hFR .refl hh
    have hΨ : Goldilocks.Node.frame (proposalRead ep r i y (4 * r.1.ΔAC * C.slot)).node =
        K.toFrame := by
      change (proposalRead ep r i y (4 * r.1.ΔAC * C.slot)).node.fg.toFrame = _
      rw [hfg]
    have hbx : eraseBlock R ∈ (eraseFrame (Goldilocks.Node.frame
        (proposalRead ep r i y (4 * r.1.ΔAC * C.slot)).node)).viableTree
        (eraseFrame (Goldilocks.Node.frame (proposalRead ep r i y
          (4 * r.1.ΔAC * C.slot)).node)).tree := by
      rw [hΨ]
      exact ⟨⟨R, ⟨hRt, hFR⟩, rfl⟩, anc_erase hFRf, eraseBlock W, ⟨W, ⟨hW, hWv.2.1⟩, rfl⟩,
        ⟨W, hWv, rfl⟩, anc_erase hRW⟩
    exact proposerDomain_of_viable hv hnc hS hSS hnet hD.2.2.1 hC hpos hyi hcall hz hgw hae has'
      hxa hbx hRr.symm (fun h => absurd hpend h)

open Classical in
/-- **`NextSlotFastCarry` from the proposer-walk cover after a reset, with the domain from the
held status line** (`nextSlotFastCarry_of_read` with Refined's `HeldStatusLine` at the target
block for the line condition, `proposerDomain_of_statusLine`; it covers PENDING targets too). -/
theorem nextSlotFastCarry_of_statusLine (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r)
    {avail : PayloadId → Time → Prop} (hS : ServiceR r avail) (hSS : SampleSound r avail)
    {g aR : Time} {uR : Nat} {z : Time} (hD : DrainedAt ep r g aR uR z)
    {i s : Nat} {C : Beacon (Fintype.card V)}
    (hC : Proposed ep r i C) (hs : C.slot = s + 1)
    (hy : r.2.point.HonestAt (r.2.key C.proposer) (slotStart r C.slot + r.1.ΔAC))
    (hz : evtTime r i ≤ z)
    (hrs : ∀ k ≤ i, RestartAt r (r.2.key C.proposer) k → evtTime r k ≤ 4 * r.1.ΔAC * s)
    (hg : g ≤ 4 * r.1.ΔAC * s) (hE : HonestEmitsOnce r)
    (hHalf : 2 * ((r.2.sel (.c1 s)).filter fun k =>
      ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon).card < min (Fintype.card V) ep.headSeats)
    (hF : ∀ (q : Tally (Fintype.card V)) (v₁ : V) (j₁ : Nat), q ∈ Reads.talliesAt r v₁ j₁ →
      q.slot = s → ∀ a ∈ q.heads.support, (∀ D ∈ HonestBlocks r, D.root = a.target.root →
        Goldilocks.Anc (HonestBlocks r) (Reads.atCut r (r.2.key C.proposer) i).node.fg.F D) ∨
        RunExtends r a.target ⟨(Reads.atCut r (r.2.key C.proposer) i).node.fg.F.root, .pending⟩)
    (hlock : ∀ (w : V) (n : Nat) (l : Lock), n ≤ r.2.events.length →
      r.2.point.HonestAt w (r.2.cutTime n) → r.2.cutTime n < slotStart r C.slot →
      l ∈ (Reads.atCut r w n).node.ac.locks → l.slot + 1 = C.slot →
      ((∀ D ∈ HonestBlocks r, D.root = l.target.root →
        Goldilocks.Anc (HonestBlocks r) (Reads.atCut r (r.2.key C.proposer) i).node.fg.F D) ∨
        RunExtends r l.target ⟨(Reads.atCut r (r.2.key C.proposer) i).node.fg.F.root, .pending⟩) ∧
      ∀ R ∈ (Reads.atCut r (r.2.key C.proposer) i).node.fg.tree, R.root = l.target.root →
        (Reads.atCut r (r.2.key C.proposer) i).node.fg.Anc
          (Reads.atCut r (r.2.key C.proposer) i).node.fg.F R →
        HighAt r (resetHeight r g) l.target.root ∧
        HeldStatusLine r (resetHeight r g) R l.target.status i) :
    NextSlotFastCarry r C := by
  have hpos : 0 < C.slot := by omega
  have hnet := hD.2.2.2.1.1
  have hcall := proposal_isCall hC hpos
  have hil : i < r.2.events.length := hcall.1
  have hmono := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
  have ht : evtTime r i = slotStart r C.slot := by
    simp only [evtTime, Model.Run.cutTime, hC.1]
    rfl
  have hyi : r.2.point.HonestAt (r.2.key C.proposer) (evtTime r i) := fun hf =>
    hy (r.2.faultyAt_mono (ht ▸ le_add_of_nonneg_right r.1.ΔAC_pos.le) hf)
  have hgw : g ≤ slotStart r (C.slot - 1) := by
    rw [show C.slot - 1 = s by omega]; exact hg
  set y := r.2.key C.proposer
  set K := (Reads.atCut r y i).node.fg with hK
  have hrK := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y i)).1
  have hyc : r.2.point.HonestAt y (r.2.cutTime i) := fun hf => hyi (r.2.point.faultyAt_mono
    (hmono i (i + 1) (Nat.le_succ i) hil) hf)
  have hfg : (proposalRead ep r i y (4 * r.1.ΔAC * C.slot)).node.fg = K := by
    have h := proposalRead_fg_eq_atCut r y i s
    rw [show slotStart r (s + 1) = 4 * r.1.ΔAC * C.slot by rw [hs]; rfl] at h
    exact h
  refine nextSlotFastCarry_of_frameDomain hv hnc hnet hC hs hy hz hrs hg hE hHalf hD.2.2.1 hg hF
    fun w n l hn hwn hnt hl hls => ⟨(hlock w n l hn hwn hnt hl hls).1, ?_⟩
  rintro ⟨R, hR, hRr, hFR⟩
  obtain ⟨hHigh, hline⟩ := (hlock w n l hn hwn hnt hl hls).2 R hR hRr hFR
  -- an honest slot-`s` ballot above the target: a supporter of the lock's writer
  obtain ⟨v₁, j₁, q, x', hW, -⟩ := lock_writer_atCut hv hn hwn hl
  obtain ⟨hjn, hj₁, hh₁, hq, hqs, hp, hc, hxx'⟩ := writtenBy_iff.mp hW
  have hk : q.kind = .optimistic := writtenBy_optimistic_of_early hv hW (by
    have := hmono (j₁ + 1) n (by omega) hn
    change r.2.cutTime (j₁ + 1) ≤ r.2.cutTime n at this
    have hls' : l.slot + 1 = C.slot := hls
    rw [hls']; exact lt_of_le_of_lt this (lt_of_lt_of_le hnt (by
      change 4 * r.1.ΔAC * (C.slot : Time) ≤ _
      linarith [r.1.ΔAC_pos])))
  obtain ⟨a, ha, ja, hae, has⟩ := optimisticSupporter_emitted hv hHalf hk
    (by rw [hqs]; omega) hj₁ hp hc
  have hxa : RunExtends r l.target a.target := runExtends_trans hxx'
    (runExtends_of_tally hv hj₁ hh₁ hq (mem_optimisticSupporters.mp ha).2.1)
  have has' : a.slot = C.slot - 1 := by omega
  -- the target's height above the reset height, in the proposer's store
  have hh : resetHeight r g + 1 ≤ (K.σ R.root).h := by
    obtain ⟨x, j, hj, hxj, X, hX, hXr, hXh⟩ := highAt_iff.mp hHigh
    have hcoh := heldBlocks_coherent hv hnc
    have hheld (w : V) (m : Nat) :
        (Reads.atCut r w m).node.fg.tree ⊆ FGProjection.RunCuts.HeldBlocks r :=
      fun _ h => FGProjection.RunCuts.mem_heldBlocks.mpr ⟨w, m, h⟩
    obtain rfl : X = R := hcoh.1 (hheld x j hX) (hheld y i hR) (hXr.trans hRr.symm)
    rw [ProtocolBlocks.σ_eq_of_mem (AC.nodeChain_iff.mp (Family.nodeChain_atCut r x j)).1 hrK
      hcoh.1 (hheld x j) (hheld y i) hX hR] at hXh
    exact hXh
  exact proposerDomain_of_statusLine hv hnc hS hSS hD hC hpos hyi hz hgw hae has' hxa hRr hline hR
    hFR hh

open Classical in
/-- **`NextSlotFastCarry` for high locks after a reset** (`nextSlotFastCarry_of_statusLine`): when
every next-slot fast lock is a high lock of the reset family (`HighLock` from `slot(g) + 3` at the
reset height), its target is high and its held status line is `heldStatusLine_of_highLock`. -/
theorem nextSlotFastCarry_of_highLock (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r)
    {avail : PayloadId → Time → Prop} (hAdm : Admissible ep r avail)
    {g aR : Time} {uR : Nat} {z : Time} (hD : DrainedAt ep r g aR uR z)
    {i s : Nat} {C : Beacon (Fintype.card V)}
    (hC : Proposed ep r i C) (hs : C.slot = s + 1)
    (hy : r.2.point.HonestAt (r.2.key C.proposer) (slotStart r C.slot + r.1.ΔAC))
    (hz : evtTime r i ≤ z)
    (hrs : ∀ k ≤ i, RestartAt r (r.2.key C.proposer) k → evtTime r k ≤ 4 * r.1.ΔAC * s)
    (hg : g ≤ 4 * r.1.ΔAC * s) (hE : HonestEmitsOnce r)
    (hHalf : 2 * ((r.2.sel (.c1 s)).filter fun k =>
      ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon).card < min (Fintype.card V) ep.headSeats)
    (hF : ∀ (q : Tally (Fintype.card V)) (v₁ : V) (j₁ : Nat), q ∈ Reads.talliesAt r v₁ j₁ →
      q.slot = s → ∀ a ∈ q.heads.support, (∀ D ∈ HonestBlocks r, D.root = a.target.root →
        Goldilocks.Anc (HonestBlocks r) (Reads.atCut r (r.2.key C.proposer) i).node.fg.F D) ∨
        RunExtends r a.target ⟨(Reads.atCut r (r.2.key C.proposer) i).node.fg.F.root, .pending⟩)
    (hlock : ∀ (w : V) (n : Nat) (l : Lock), n ≤ r.2.events.length →
      r.2.point.HonestAt w (r.2.cutTime n) → r.2.cutTime n < slotStart r C.slot →
      l ∈ (Reads.atCut r w n).node.ac.locks → l.slot + 1 = C.slot →
      ((∀ D ∈ HonestBlocks r, D.root = l.target.root →
        Goldilocks.Anc (HonestBlocks r) (Reads.atCut r (r.2.key C.proposer) i).node.fg.F D) ∨
        RunExtends r l.target ⟨(Reads.atCut r (r.2.key C.proposer) i).node.fg.F.root, .pending⟩) ∧
      HighLock r ((g / (4 * r.1.ΔAC)).toNat + 3) (resetHeight r g) l n) :
    NextSlotFastCarry r C := by
  have : Nonempty V := ⟨r.2.key C.proposer⟩
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hmono := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
  have hpos : 0 < C.slot := by omega
  have hil : i < r.2.events.length := (proposal_isCall hC hpos).1
  have ht : evtTime r i = slotStart r C.slot := by
    simp only [evtTime, Model.Run.cutTime, hC.1]
    rfl
  have hiz : r.2.cutTime i ≤ z := (hmono i (i + 1) (Nat.le_succ i) hil).trans hz
  have hyi : r.2.point.HonestAt (r.2.key C.proposer) (r.2.cutTime i) := fun hf =>
    hy (r.2.faultyAt_mono (((hmono i (i + 1) (Nat.le_succ i) hil).trans_eq ht).trans
      (le_add_of_nonneg_right hΔ.le)) hf)
  refine nextSlotFastCarry_of_statusLine hv hnc hAdm.2.2.1 hAdm.2.2.2 hD hC hs hy hz hrs hg hE
    hHalf hF fun w n l hn hwn hnt hl hls => ⟨(hlock w n l hn hwn hnt hl hls).1, ?_⟩
  intro R hR hRr _
  have hL := (hlock w n l hn hwn hnt hl hls).2
  have hnz : r.2.cutTime n ≤ z := by
    have : r.2.cutTime n < evtTime r i := by rw [ht]; exact hnt
    exact this.le.trans hz
  have hsz : 4 * r.1.ΔAC * l.slot + 3 * r.1.ΔAC ≤ z := by
    have h1 : (4 * r.1.ΔAC * l.slot : Time) + 4 * r.1.ΔAC = evtTime r i := by
      rw [ht]
      change _ = 4 * r.1.ΔAC * ((C.slot : Nat) : Time)
      rw [← (show l.slot + 1 = C.slot from hls)]
      push_cast; ring
    linarith
  exact ⟨(highLock_iff.mp hL).2, heldStatusLine_of_highLock hv hnc hD hAdm hL hn hnz hsz
    (store_subset_honestBlocks hv hil.le hyi hR) hRr hil.le hiz⟩

end Consensus.EpbsGoldilocks

end
