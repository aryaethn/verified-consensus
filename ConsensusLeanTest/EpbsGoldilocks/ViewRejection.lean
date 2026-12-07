module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.AC

@[expose] public section

/-! # Rejections of the ballot views behind the payload split

Kind (r), rejection tests (CONTRIBUTING "Statements"), of the role-separated ballot views and
the slot-`s+1` split (`specs/epbs-goldilocks/tex/spec.tex` §Votes and views, §Fork choice), on
the Spec's pure functions with concrete counts:

* `root_filtered_flips_1_3_to_1_1`: the split's denominator keeps off-root PTC ballots. One YES
  among three participants is no majority; dropping the two off-root ballots would make it 1/1.
* `late_ptc_yes_ignored` (B5): under the default binding rule, a sole PTC YES received at the
  joint freeze opens no split, while the same ballot received before the freeze does.
* `false_yes_orphans_child` (F1-3): a 2/3 PTC YES majority does not open FULL for a node that
  does not hold the exact signed envelope; a node that holds it takes FULL. With
  `full_outside_domain_without_envelope`, the FULL-binding child of the second node is outside
  the first node's domain. So a false YES majority orphans that child, which is why G4(c) is
  bounded by the PTC sampling oracle.
* `sample_at_deadline_not_ready` (F1-2): a self-builder's sample observed exactly at the HEAD
  deadline cannot justify an inherited FULL; one tick earlier it can.

The section `Cast` builds the declarations of the concrete traces: `castDecl slot targets` is
the declaration in which signer `i` casts exactly the ballots on `targets i`, all resolved.
`castDecl_participants` and `castDecl_score` reduce its counts to filters over the roster. The
section `Single` gives the one-beacon frame, in which a status node extends only itself. The
other ePBS rejection files reuse both sections. -/

namespace Consensus.EpbsGoldilocks.Test

open Finset

/-- A second received root prevents any unique proposal and therefore any FULL waiver,
even without any assumption that the second block appears in the admitted frame. -/
theorem received_pair_cancels_binding (sp : Goldilocks.AC.ACParams) (A : State sp.n)
    (Φ : Frame sp.n) (s r u : Nat) (hr : (s, r) ∈ A.proposalReceipts)
    (hu : (s, u) ∈ A.proposalReceipts) (hne : r ≠ u) :
    (∀ B, ¬ AC.fullBound sp A Φ s B) ∧ (∀ C, ¬ AC.uniqueProposal sp A Φ s C) := by
  have no (C) : ¬ AC.uniqueProposal sp A Φ s C := fun h =>
    hne ((h.2.2 r hr).trans (h.2.2 u hu).symm)
  exact ⟨fun _ ⟨C,h,_⟩ => no C h, no⟩

/-- A late pair admits a different declared HEAD name to the view, not the pair itself. -/
theorem head_pair_counts_unsigned_name {n : Nat} (k : Fin n) (s : Nat) (t : Time) :
    let a : HeadVote n := ⟨k,s,⟨1,.pending⟩⟩
    let b : HeadVote n := ⟨k,s,⟨2,.pending⟩⟩
    let c : HeadVote n := ⟨k,s,⟨3,.pending⟩⟩
    let pool : Pool n Node := [(a,t),(b,t)]
    c ∉ pool.map Prod.fst ∧
      ((⟨∅,∅⟩ : Declaration n Node).merge s [⟨{c},{c}⟩] pool.counts (fun _ => True)).held =
        {c} := by
  classical
  intro a b c pool
  have hc : pool.counts c := Or.inr ⟨a, by simp [pool], b, by simp [pool], by simp [a, b],
    rfl, rfl, rfl, rfl⟩
  simp [Declaration.merge, hc, pool, a, b, c]

section Cast

variable {n : Nat} {α : Type} [DecidableEq α]

/-- Signer `i` casts exactly the slot-`slot` ballots on `targets i`, all resolved. -/
def castDecl (slot : Nat) (targets : Fin n → Finset α) : Declaration n α :=
  let held := univ.biUnion fun i => (targets i).image fun x => (⟨i, slot, x⟩ : Ballot n α)
  ⟨held, held⟩

theorem mem_castDecl_held {slot : Nat} {targets : Fin n → Finset α} {v : Ballot n α} :
    v ∈ (castDecl slot targets).held ↔ v.slot = slot ∧ v.target ∈ targets v.signer := by
  rcases v with ⟨i, s, x⟩
  simp only [castDecl, mem_biUnion, mem_univ, mem_image, true_and, Ballot.mk.injEq]
  constructor
  · rintro ⟨j, y, hy, rfl, rfl, rfl⟩
    exact ⟨rfl, hy⟩
  · rintro ⟨rfl, hx⟩
    exact ⟨i, x, hx, rfl, rfl, rfl⟩

theorem castDecl_support (slot : Nat) (targets : Fin n → Finset α) :
    (castDecl slot targets).support = (castDecl slot targets).held := rfl

theorem castDecl_participants (slot : Nat) (targets : Fin n → Finset α) :
    (castDecl slot targets).participants = univ.filter fun i => (targets i).Nonempty := by
  ext i
  simp only [Declaration.participants, mem_image, mem_castDecl_held, mem_filter, mem_univ,
    true_and]
  constructor
  · rintro ⟨v, ⟨-, hv⟩, rfl⟩
    exact ⟨_, hv⟩
  · rintro ⟨x, hx⟩
    exact ⟨⟨i, slot, x⟩, ⟨rfl, hx⟩, rfl⟩

theorem castDecl_own (slot : Nat) (targets : Fin n → Finset α) (i : Fin n) :
    (castDecl slot targets).held.filter (fun v => v.signer = i) =
      (targets i).image fun x => (⟨i, slot, x⟩ : Ballot n α) := by
  ext ⟨j, s, x⟩
  simp only [mem_filter, mem_castDecl_held, mem_image, Ballot.mk.injEq]
  constructor
  · rintro ⟨⟨rfl, hx⟩, rfl⟩
    exact ⟨x, hx, rfl, rfl, rfl⟩
  · rintro ⟨y, hy, rfl, rfl, rfl⟩
    exact ⟨⟨rfl, hy⟩, rfl⟩

open Classical in
/-- A signer with two ballots scores only as a wildcard; a signer with one ballot scores when
that ballot is positive. -/
theorem castDecl_score (slot : Nat) (targets : Fin n → Finset α) (P : α → Prop) (w : Bool) :
    (castDecl slot targets).score P w = (univ.filter fun i => (targets i).Nonempty ∧
      if 1 < (targets i).card then w = true else ∃ x ∈ targets i, P x).card := by
  have hinj (i : Fin n) : Function.Injective fun x => (⟨i, slot, x⟩ : Ballot n α) :=
    fun x y h => by simpa using h
  unfold Declaration.score
  rw [castDecl_participants, filter_filter]
  congr 1
  ext i
  simp only [mem_filter, mem_univ, true_and, castDecl_own, card_image_of_injective _ (hinj i),
    castDecl_support]
  refine and_congr_right fun _ => ?_
  split_ifs
  · rfl
  · constructor
    · rintro ⟨v, hv, -, hp⟩
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hv
      exact ⟨x, hx, hp⟩
    · rintro ⟨x, hx, hp⟩
      exact ⟨_, mem_image_of_mem _ hx, mem_castDecl_held.mpr ⟨rfl, hx⟩, hp⟩

/-- `castDecl_score` with a decidable positive predicate, so that `decide` can count. -/
theorem castDecl_score_dec (slot : Nat) (targets : Fin n → Finset α) (P : α → Prop)
    [DecidablePred P] (w : Bool) :
    (castDecl slot targets).score P w = (univ.filter fun i => (targets i).Nonempty ∧
      if 1 < (targets i).card then w = true else ∃ x ∈ targets i, P x).card := by
  rw [castDecl_score]
  congr

/-- Exact signers of `B` among the ballots of a cast declaration, over the whole roster. -/
theorem exactSigners_castDecl (B : Beacon n) (slot : Nat) (hs : slot = B.slot)
    (targets : Fin n → Finset Node) :
    exactSigners B univ (fun _ => True) (castDecl slot targets).held =
      univ.filter fun i => ∃ x ∈ targets i, x.root = B.root := by
  subst hs
  ext i
  simp only [exactSigners, mem_filter, mem_univ, true_and, mem_castDecl_held]
  constructor
  · rintro ⟨v, ⟨-, hv⟩, rfl, -, hr⟩
    exact ⟨_, hv, hr⟩
  · rintro ⟨x, hx, hr⟩
    exact ⟨⟨i, B.slot, x⟩, ⟨rfl, hx⟩, rfl, rfl, hr⟩

end Cast

section Single

variable {n : Nat}

/-- A beacon carrying only the fields the rejection tests read. -/
def beacon (n root slot : Nat) (proposer builder : Fin n) (digest : Nat)
    (parent : Option Nat := none) (parentPayload : Option Nat := none) (value : Nat := 0) :
    Beacon n :=
  ⟨root, parent, slot, proposer, 0, [], ⟨parentPayload, ⟨slot, builder, digest, value⟩, ⟨∅, ∅⟩, []⟩⟩

/-- The frame holding the beacon `B` alone, with no viable head. -/
def single (B : Beacon n) : Frame n := ⟨{B}, B, ∅⟩

/-- A split with no participating PTC seats. -/
def emptyCount (B : Beacon n) : PtcCount n := ⟨⟨B.root, B.acPayload.bid.digest, true⟩, ∅, 0⟩

/-- An origin status ballot remains held but cannot supply support even when its target
has arrived. A proposer cannot turn it into support by declaring it resolved. -/
theorem origin_status_not_support (B : Beacon n) (i : Fin n) (s : Status) (hs : s ≠ .pending)
    (A : State n) (t : Time) :
    let v : HeadVote n := ⟨i, B.slot, ⟨B.root, s⟩⟩
    let localView := ({A with heads := [(v,t)]}).headView (single B) B.slot ⊤
    let merged := Declaration.merge (⟨∅,∅⟩ : Declaration n Node) B.slot [⟨{v},{v}⟩]
      (fun _ => True) (fun w => A.headStamp (single B) w < ⊤)
    v ∈ localView.held ∧ v ∉ localView.support ∧ v ∈ merged.held ∧ v ∉ merged.support := by
  classical
  intro v localView merged
  have blocked (S : State n) : S.headStamp (single B) v = ⊤ := by
    simp [State.headStamp, single, v, hs]
  simp [localView, merged, State.headView, Pool.read, Declaration.merge, blocked, v,
    Goldilocks.AC.ETime.of]
  exact WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top t)

theorem no_edge_from_status (B : Beacon n) {s : Status} (hs : s ≠ .pending) (y : Node) :
    ¬ RefinedEdge (single B) ⟨B.root, s⟩ y := by
  rintro ⟨C, hC, -, (⟨h, -⟩ | ⟨-, D, hD, -, hb⟩)⟩
  · exact hs h
  · simp only [single, Set.mem_singleton_iff] at hC hD
    subst hC hD
    exact lt_irrefl _ hb.2.1

/-- In the one-beacon frame a status node extends only itself. -/
theorem extends_status_iff (B : Beacon n) {s : Status} (hs : s ≠ .pending) (x : Node) :
    Extends (single B) ⟨B.root, s⟩ x ↔ x = ⟨B.root, s⟩ := by
  constructor
  · intro h
    rcases h.cases_head with h | ⟨c, hc, -⟩
    · exact h.symm
    · exact (no_edge_from_status B hs c hc).elim
  · rintro rfl
    exact Relation.ReflTransGen.refl

open Classical in
/-- From slot `B.slot + 2` on, the status choice is rule (b′) alone. -/
theorem chooseStatus_of_two_le {Φ : Frame n} {anchor : Node} {slot : Nat} {B : Beacon n}
    {heads : Declaration n Node} {ptc : PtcCount n} {viable : Node → Prop}
    {signed : Envelope n → Prop} {digest : Nat → Nat} (h : B.slot + 2 ≤ slot) :
    chooseStatus Φ anchor slot B heads ptc viable signed digest =
      ForkChoice.olderStatus Φ heads B viable := by
  have h1 : ¬ slot ≤ B.slot := by omega
  have h2 : slot ≠ B.slot + 1 := by omega
  simp [chooseStatus, h1, h2]

end Single

/-! ## The off-root denominator -/

/-- External `B` (root 1, digest 7). One PTC YES on `B`, one YES on another root and one NO on a
third root: 1/3 is no majority, while a root-filtered pool would read 1/1. -/
theorem root_filtered_flips_1_3_to_1_1 :
    let B := beacon 3 1 1 0 1 7
    let pool : PtcPool 3 := [(⟨0, 1, ⟨1, 7, true⟩⟩, 0), (⟨1, 1, ⟨2, 7, true⟩⟩, 0),
      (⟨2, 1, ⟨3, 7, false⟩⟩, 0)]
    let count := fun p => ptcCount p 1 ⟨1, 7, true⟩ 1 false false
    let ptc := count pool
    ptc.participants.card = 3 ∧ ptc.score (· = ⟨1, 7, true⟩) = 1 ∧ ¬ directMajority B ptc ∧
      directMajority B (count (pool.filter fun e => e.1.target.root == B.root)) := by
  intro B pool count ptc
  simp only [directMajority, PtcCount.score, B, beacon, ptc, count, pool]
  decide

/-! ## Late ballots -/

open Goldilocks.AC in
/-- Without a unique FULL binding, a sole PTC YES contributes nothing at the freeze but
is a 1/1 majority if received strictly earlier. -/
theorem late_ptc_yes_ignored (sp : ACParams) (B : Beacon sp.n)
    (i : Fin sp.n) :
    let yes : PtcVote sp.n := ⟨i, B.slot, ⟨B.root, B.acPayload.bid.digest, true⟩⟩
    let cut := freeze sp (B.slot + 1)
    let count := fun t => ptcCount [(yes, t)] B.slot yes.target cut false false
    (count cut).participants = ∅ ∧ ¬ directMajority B (count cut) ∧
      ∀ t < cut, directMajority B (count t) := by
  intro yes cut count
  have seat (t : Time) (k : Fin sp.n) :
      ptcSeat [(yes, t)] B.slot yes.target k cut false false =
        if i = k ∧ t < cut then some true else none := by
    have one : ([yes] : List (PtcVote sp.n)).eraseDups = [yes] := rfl
    by_cases h : i = k <;> simp [ptcSeat, h, show yes.signer = i from rfl,
      show yes.slot = B.slot from rfl, one]
  have late : count cut = ⟨yes.target, ∅, 0⟩ := by
    simp [count, ptcCount, seat]
  refine ⟨congrArg PtcCount.participants late, ?_, fun t ht => ?_⟩
  · simp [late, directMajority, PtcCount.score]
  · have h (k : Fin sp.n) : ptcSeat [(yes, t)] B.slot yes.target k cut false false =
        if k = i then some true else none := by simp [seat, ht, eq_comm]
    have participants : (count t).participants = {i} := by
      ext k
      by_cases hk : k = i <;> simp [count, ptcCount, h, hk]
    have votes : (count t).yes = 1 := by
      have he : (univ.filter fun k => ptcSeat [(yes,t)] B.slot yes.target k cut false false =
          some true) = {i} := by
        ext k
        by_cases hk : k = i <;> simp [h, hk]
      simp [count, ptcCount, he]
    have target : (count t).target = ⟨B.root, B.acPayload.bid.digest, true⟩ := rfl
    simp [directMajority, PtcCount.score, target, participants, votes]

/-! ## A false YES majority -/

/-- External `B` (root 1, digest 7, slot 1) with a 2/3 PTC YES majority. A node without the
exact signed envelope takes EMPTY at slot 2; a node holding an envelope that binds `B` takes
FULL. -/
theorem false_yes_orphans_child (Φ : Frame 3) (anchor : Node) (heads : Declaration 3 Node)
    (digest : Nat → Nat) (P : Envelope 3) (hP : P.Binds (beacon 3 1 1 0 1 7) digest) :
    let B := beacon 3 1 1 0 1 7
    let ptc := ptcCount [(⟨0, 1, ⟨1, 7, true⟩⟩, 0), (⟨1, 1, ⟨1, 7, true⟩⟩, 0),
      (⟨2, 1, ⟨1, 7, false⟩⟩, 0)] 1 ⟨1, 7, true⟩ 1 false false
    chooseStatus Φ anchor 2 B heads ptc (fun _ => True) (fun _ => False) digest ⟨∅, ∅⟩ = .empty ∧
      chooseStatus Φ anchor 2 B heads ptc (fun _ => True) (· = P) digest ⟨∅, ∅⟩ = .full := by
  intro B ptc
  have hslot : B.slot = 1 := rfl
  have hmaj : directMajority B ptc := by
    simp only [directMajority, B, beacon, PtcCount.score, ptc]
    decide
  have held : FullHeld (· = P) digest B := ⟨P, rfl, hP⟩
  have missing : ¬ FullHeld (fun _ => False) digest B := fun ⟨_, h, _⟩ => h
  simp [chooseStatus, hslot, held, missing, hmaj, Declaration.score]

/-- A node that holds no envelope has no FULL node in its domain, so a child that binds FULL
is not a viable descendant for it. -/
theorem full_outside_domain_without_envelope (sp : Goldilocks.AC.ACParams) (A : State sp.n)
    (hA : A.envelopes = []) (Φ : Frame sp.n) (S : Set (Beacon sp.n)) (root : Nat) :
    ¬ AC.domain sp A Φ S ⟨root, .full⟩ := by
  rintro ⟨B, -, -, h⟩
  rcases h with h | ⟨hfull, -⟩
  · exact Status.noConfusion h
  · obtain ⟨P, ⟨t, ht⟩, -⟩ := hfull rfl
    simp [hA] at ht

/-! ## The sample deadline -/

/-- Even in the full-tree fallback, an EMPTY binding cannot let a late own sample win
the fresh split. This reads the domain recorded by the actual voter walk. -/
theorem late_sample_excludes_fresh_full (sp : Goldilocks.AC.ACParams) (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) (B : Beacon sp.n) (hb : B ∈ Φ.tree)
    (hs : B.slot + 1 = sp.slot t) (hroot : Set.InjOn Goldilocks.Block.root Φ.tree)
    (hslots : ∀ C ∈ Φ.tree, C.slot ≤ sp.slot t)
    (empty : ∀ C ∈ Φ.tree, C.slot = sp.slot t → ¬ ChildBinds B C .full)
    (late : ∀ o ∈ A.observations, o.1 = payloadId B → Goldilocks.AC.freeze sp (sp.slot t) ≤ o.2)
    {q : Tally sp.n} (hq : (AC.walk sp A Φ t false).1.tallies = q :: A.tallies)
    {a dom} (hd : q.walkDomain = some (a, dom)) (p : PtcCount sp.n) :
    chooseStatus Φ a (sp.slot t) B q.heads p dom A.holds id ≠ .full := by
  classical
  have he := (List.cons.inj hq).1
  subst q
  have hdom := congrArg Prod.snd (Option.some.inj hd)
  change _ = dom at hdom
  have no : ¬dom ⟨B.root,.full⟩ := by
    rw [← hdom]
    intro h
    rcases h.2 with h' | h' | hr | ⟨hfz, -, hnE⟩
    · cases h'
    · cases h'
    swap
    · beta_reduce at hfz
      obtain ⟨B', hB'v, hr', hst'⟩ := hfz.1
      have hB't : B' ∈ Φ.tree := by
        have h' := hB'v.1
        split at h'
        · exact h'
        · exact h'.1
      obtain rfl := hroot hB't hb hr'
      rcases hst' with h' | ⟨-, hv | ⟨D, hD, hBD⟩⟩
      · cases h'
      · exact hnE ⟨B', hB'v, rfl, Or.inr ⟨nofun, Or.inl hv⟩⟩
      · have hDt : D ∈ Φ.tree := by
          have h' := hD.1
          split at h'
          · exact h'
          · exact h'.1
        have hDs : D.slot = sp.slot t := le_antisymm (hslots D hDt) (by have := hBD.2.1; omega)
        exact empty D hDt hDs hBD
    rcases hr B hb hs rfl with ⟨C,⟨hC,hslot,_⟩,hbind⟩ | ⟨_,_,_,_,_,o,ho,hid,hcut⟩
    · exact empty C hC hslot hbind
    · exact (not_lt_of_ge (late o ho hid)) hcut
  simp [chooseStatus, ← hs, no]
  split <;> decide

/-- The premises of `late_sample_excludes_fresh_full` hold together: for every seat, every
positive slot and every state with no sample observation, the one-beacon frame of a beacon of
the previous slot satisfies all of them, including the recorded voter tally. -/
theorem late_sample_excludes_fresh_full_inhabited (sp : Goldilocks.AC.ACParams) (k : Fin sp.n)
    (t : Time) (ht : 0 < sp.slot t) (A : State sp.n) (hA : A.observations = []) :
    let B := beacon sp.n 1 (sp.slot t - 1) k k 0
    let Φ := single B
    B ∈ Φ.tree ∧ B.slot + 1 = sp.slot t ∧ Set.InjOn Goldilocks.Block.root Φ.tree ∧
      (∀ C ∈ Φ.tree, C.slot ≤ sp.slot t) ∧
      (∀ C ∈ Φ.tree, C.slot = sp.slot t → ¬ ChildBinds B C .full) ∧
      (∀ o ∈ A.observations, o.1 = payloadId B → Goldilocks.AC.freeze sp (sp.slot t) ≤ o.2) ∧
      ∃ q a dom, (AC.walk sp A Φ t false).1.tallies = q :: A.tallies ∧
        q.walkDomain = some (a, dom) := by
  intro B Φ
  have hBs : B.slot = sp.slot t - 1 := rfl
  refine ⟨rfl, by omega, Set.injOn_singleton _ _, ?_, ?_, by simp [hA], _, _, _, rfl, rfl⟩
  · rintro C rfl
    omega
  · rintro C rfl h
    omega

/-- A self-build `B` whose exact envelope is held. A sample observed exactly at the HEAD
deadline `d` does not count for inherited FULL readiness; observed at `d - 1` it does. -/
theorem sample_at_deadline_not_ready {n : Nat} (k : Fin n) (root slot digest : Nat)
    (d : Time) :
    let B := beacon n root slot k k digest
    let P : Envelope n := ⟨k, slot, root, digest⟩
    let obs := fun u : Time => [((⟨slot, root, digest⟩ : SampleObs), u)]
    let observed := fun (u : Time) (p : Envelope n) =>
      ∃ v < d, ((⟨p.slot, p.root, p.payload⟩ : SampleObs), v) ∈ obs u
    ¬ ReadyPayload B (· = P) (observed d) id ∧
      ReadyPayload B (· = P) (observed (d - 1)) id := by
  intro B P obs observed
  have hbinds : P.Binds B id := ⟨rfl, rfl, rfl, rfl⟩
  have hlate : ¬ ReadyPayload B (· = P) (observed d) id := by
    rintro ⟨Q, rfl, -, v, hv, hmem⟩
    simp only [obs, List.mem_singleton, Prod.mk.injEq] at hmem
    exact lt_irrefl _ (hmem.2 ▸ hv)
  have hearly : ReadyPayload B (· = P) (observed (d - 1)) id :=
    ⟨P, rfl, hbinds, d - 1, sub_one_lt d, List.mem_singleton.mpr rfl⟩
  exact ⟨hlate, hearly⟩

end Consensus.EpbsGoldilocks.Test

end
