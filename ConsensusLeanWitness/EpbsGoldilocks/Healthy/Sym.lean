module
public import ConsensusLeanWitness.EpbsGoldilocks.Healthy.FGChain

@[expose] public section

/-! # Healthy kit: symbolic node states

`Sym`: a node state with an explicit frame chain `c` and viable roots `hr`, and without its
release-check log, which is the only part of a node state that no handler reads (`Sym.loc`).
`Sym.Ok`: the store's frame is the chain frame of `c`. The AC calls of the node are then the
kernel-evaluable copies of `Healthy/Calls`. -/

namespace Consensus.EpbsGoldilocks.Healthy

open Goldilocks Model

/-- A symbolic node state. -/
structure Sym where
  key : Fin spH.n
  ac : State spH.n
  fg : StoreH
  record : FG.Record
  time : Time
  seen : List Obj
  outbox : List (Family.Candidate N)
  released : List (Bid N)
  offered : List (Bid N × Nat)
  relay : List Obj
  certificates : List (Nat × PaymentEvidence N)
  /-- The frame chain. -/
  c : List Blk
  /-- The viable roots. -/
  hr : List Nat
  /-- The finalized tip. -/
  F : Blk
  /-- The full chain the store holds, from genesis. -/
  cc : List Blk
  /-- The position of the finalized tip in `cc`. -/
  fi : Nat
  atTick : Bool := false
  /-- Own signed block wrappers by node root. -/
  wrappers : List (Nat × Obj) := []
  /-- Queued signed forwarding wrappers. -/
  forwards : List (Family.Forward N) := []

/-- The node state, with release-check log `rc`. -/
noncomputable def Sym.loc (S : Sym) (rc : List (Family.ReleaseCheck N)) : Loc where
  key := S.key
  node := ⟨S.fg, S.ac, S.record⟩
  time := S.time
  seen := S.seen
  outbox := S.outbox
  releaseChecks := rc
  released := S.released
  offered := S.offered
  relay := S.relay
  certificates := S.certificates
  atTick := S.atTick
  wrappers := S.wrappers
  forwards := S.forwards

/-- Proposal roots are recorded even when the proposing item is not admitted. -/
def noteProposalsS (S : Sym) (os : List Obj) : Sym :=
  let receipts := os.foldl (fun acc o => match o.auth, o.msg with
    | .signed _ (.proposer s), .item i =>
      if i.slot = s then acc.insert (s, Wire.taggedRoot epH.genesisRoot i.slot) else acc
    | _, _ => acc) S.ac.proposalReceipts
  {S with ac := {S.ac with proposalReceipts := receipts}}

/-! ## Proposal receipts of a carried tree

`noteProposalsS S o.parts` folds the unshared parts list of `o`, which grows exponentially along a
run (every honest object carries what its sender has seen). Inserting a receipt that is already
held changes nothing, so the fold depends only on the receipts in order of first occurrence:
`rcPart o` lists them, by structural recursion, so the kernel evaluates each shared subtree once,
and `noteProposalsS_parts` replaces the fold by one over that short list. -/

/-- The receipt an object records, if it is a proposal of its own slot. -/
def noteRc (o : Obj) : Option (Nat × Nat) := match o.auth, o.msg with
  | .signed _ (.proposer s), .item i =>
    if i.slot = s then some (s, Wire.taggedRoot epH.genesisRoot i.slot) else none
  | _, _ => none

/-- `l₁`, then the members of `l₂` not in `l₁`. -/
def mergeRc (l₁ l₂ : List (Nat × Nat)) : List (Nat × Nat) := l₁ ++ l₂.filter (· ∉ l₁)

mutual
/-- The receipts of the parts of an object, in order of first occurrence. -/
def rcPart : Obj → List (Nat × Nat)
  | .mk a m cs => mergeRc (noteRc (.mk a m cs)).toList (rcParts cs)

/-- The receipts of the parts of the objects of a carried list, in order of first occurrence. -/
def rcParts : List Obj → List (Nat × Nat)
  | [] => []
  | c :: cs => mergeRc (rcPart c) (rcParts cs)
end

/-- Record the receipts `l`. -/
def noteRcS (S : Sym) (l : List (Nat × Nat)) : Sym :=
  let receipts := l.foldl (fun acc r => acc.insert r) S.ac.proposalReceipts
  {S with ac := {S.ac with proposalReceipts := receipts}}

/-- Inserting the receipts of `l` into `acc`. -/
abbrev insRc (acc l : List (Nat × Nat)) : List (Nat × Nat) := l.foldl (fun a r => a.insert r) acc

theorem insRc_append (acc l₁ l₂ : List (Nat × Nat)) :
    insRc acc (l₁ ++ l₂) = insRc (insRc acc l₁) l₂ := List.foldl_append ..

theorem mem_insRc_left {acc : List (Nat × Nat)} : ∀ (l : List (Nat × Nat)) {x : Nat × Nat},
    x ∈ acc → x ∈ insRc acc l
  | [], _, h => h
  | r :: l, _, h => mem_insRc_left (acc := acc.insert r) l (List.mem_insert_of_mem h)

theorem mem_insRc_right : ∀ {acc : List (Nat × Nat)} (l : List (Nat × Nat)) {x : Nat × Nat},
    x ∈ l → x ∈ insRc acc l
  | _, r :: l, _, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact mem_insRc_left l List.mem_insert_self
    · exact mem_insRc_right l h

/-- Receipts already held are skipped. -/
theorem insRc_filter (l₁ : List (Nat × Nat)) : ∀ (acc l₂ : List (Nat × Nat)),
    (∀ x ∈ l₁, x ∈ acc) → insRc acc l₂ = insRc acc (l₂.filter (· ∉ l₁))
  | _, [], _ => rfl
  | acc, r :: l₂, h => by
    have h' : ∀ x ∈ l₁, x ∈ acc.insert r := fun x hx => List.mem_insert_of_mem (h x hx)
    by_cases hr : r ∈ l₁
    · rw [List.filter_cons_of_neg (by simpa using hr)]
      change insRc (acc.insert r) l₂ = _
      rw [List.insert_of_mem (h r hr)]
      exact insRc_filter l₁ acc l₂ h
    · rw [List.filter_cons_of_pos (by simpa using hr)]
      exact insRc_filter l₁ (acc.insert r) l₂ h'

theorem insRc_merge (acc l₁ l₂ : List (Nat × Nat)) :
    insRc acc (mergeRc l₁ l₂) = insRc acc (l₁ ++ l₂) := by
  unfold mergeRc
  rw [insRc_append, insRc_append,
    ← insRc_filter l₁ _ l₂ (fun _ hx => mem_insRc_right l₁ hx)]

mutual
theorem insRc_rcPart : ∀ (o : Obj) (acc : List (Nat × Nat)),
    insRc acc (rcPart o) = insRc acc (o.parts.filterMap noteRc)
  | .mk a m cs, acc => by
    rw [rcPart, insRc_merge]
    change _ = insRc acc ((Obj.mk a m cs :: Obj.parts.partsList cs).filterMap noteRc)
    rw [List.filterMap_cons]
    cases noteRc (.mk a m cs) <;>
      simp only [Option.toList_none, Option.toList_some, List.nil_append, List.singleton_append,
        insRc, List.foldl_cons] <;>
      exact insRc_rcParts cs _

theorem insRc_rcParts : ∀ (cs : List Obj) (acc : List (Nat × Nat)),
    insRc acc (rcParts cs) = insRc acc ((Obj.parts.partsList cs).filterMap noteRc)
  | [], _ => rfl
  | c :: cs, acc => by
    rw [rcParts, insRc_merge, insRc_append, insRc_rcPart c]
    change _ = insRc acc ((c.parts ++ Obj.parts.partsList cs).filterMap noteRc)
    rw [List.filterMap_append, insRc_append, insRc_rcParts cs]
end

theorem noteProposalsS_eq (S : Sym) (os : List Obj) :
    noteProposalsS S os = noteRcS S (os.filterMap noteRc) := by
  unfold noteProposalsS noteRcS
  congr 2
  generalize S.ac.proposalReceipts = acc
  induction os generalizing acc with
  | nil => rfl
  | cons o os ih =>
    obtain ⟨a, m, cs⟩ := o
    rw [List.foldl_cons, List.filterMap_cons, ih]
    generalize List.filterMap noteRc os = L
    unfold noteRc
    split <;> (try split) <;> simp_all

/-- The receipts fold over the parts of `o` is the fold over its first-occurrence receipts. -/
theorem noteProposalsS_parts (S : Sym) (o : Obj) :
    noteProposalsS S o.parts = noteRcS S (rcPart o) := by
  rw [noteProposalsS_eq]
  unfold noteRcS
  rw [show List.foldl _ S.ac.proposalReceipts (rcPart o) =
    insRc S.ac.proposalReceipts (rcPart o) from rfl, insRc_rcPart]

@[simp] theorem params_eq (L : Loc) : Family.params L = spH := rfl

/-- The frame data of a node: the store holds the chain `cc` from genesis, its finalized tip is
`cc[fi]`, the AC frame is the erased suffix `c` from it, and `hr` are its viable roots. -/
structure FrameOk (st : StoreH) (c : List Blk) (F : Blk) (hr : List Nat) (cc : List Blk)
    (fi : Nat) :
    Prop where
  chain : Chain cc
  store : StoreChain st cc
  fidx : cc[fi]? = some st.F
  hJ : st.J ∈ cc
  cmap : c = (cc.drop fi).map eraseBlock
  Fmap : F = eraseBlock st.F
  viable : ∀ B ∈ cc.drop fi, viableC st B ↔ B.root ∈ hr

/-- A symbolic state's frame data are consistent. -/
def Sym.Ok (S : Sym) : Prop := FrameOk S.fg S.c S.F S.hr S.cc S.fi

theorem Sym.Ok.frameOk {S : Sym} (h : S.Ok) : FrameOk S.fg S.c S.F S.hr S.cc S.fi := h

deriving instance DecidableEq for Message

/-- Whether a message is a signed forwarding wrapper body, computably. -/
def fwdB {I : Type} : Model.Msg I (Wire.Body N) → Bool
  | .data (.forward _) => true
  | .data (.messageForward _ _) => true
  | _ => false

theorem forwarding_iff (o : Obj) : Wire.Forwarding o ↔ fwdB o.msg = true := by
  obtain ⟨a, m, cs⟩ := o
  change (∃ t, m = _ ∨ ∃ x, m = _) ↔ fwdB m = true
  rcases m with i | (_ | _ | _ | t | ⟨t, x⟩) <;> simp [fwdB]

/-- The signed objects of a list, computably. -/
def signedOf (l : List Obj) : List Obj := l.filter fun o => o.auth != .none

theorem filter_signed (l : List Obj) (inst : ∀ o : Obj, Decidable (o.auth ≠ .none)) :
    (l.filter fun o => @decide (o.auth ≠ .none) (inst o)) = signedOf l := by
  unfold signedOf
  congr 1
  funext o
  rw [Bool.eq_iff_iff, decide_eq_true_iff, bne_iff_ne]


/-! ## Frames from frame data -/

theorem eraseBlock_root (B : Blk) : (eraseBlock B).root = B.root := rfl
theorem eraseBlock_slot (B : Blk) : (eraseBlock B).slot = B.slot := rfl
theorem eraseBlock_parent (B : Blk) : (eraseBlock B).parent = B.parent := rfl
theorem eraseBlock_idem (B : Blk) : eraseBlock (eraseBlock B) = eraseBlock B := rfl

theorem chain_drop {cc : List Blk} (hc : Chain cc) (k : Nat) : Chain (cc.drop k) where
  nodup := by rw [List.map_drop]; exact hc.nodup.sublist (List.drop_sublist _ _)
  link i h := by
    simp only [List.length_drop] at h
    have := hc.link (k + i) (by omega)
    simpa [List.getElem_drop, Nat.add_assoc] using this
  first h B hB hp := by
    obtain ⟨j, hj, hjB⟩ := mem_index hB
    simp only [List.length_drop] at hj h
    simp only [List.getElem_drop, Nat.add_zero] at hjB hp
    subst hjB
    cases k with
    | zero => exact hc.first (by omega) _ (List.getElem_mem _) (by simpa using hp)
    | succ k' =>
      have hl := (hc.link k' (by omega)).1
      rw [hp, Option.some.injEq] at hl
      have := hc.root_inj (i := k') (j := k' + 1 + j) (by omega) (by omega) hl.symm
      omega

theorem chain_map {cc : List Blk} (hc : Chain cc) : Chain (cc.map eraseBlock) where
  nodup := by rw [List.map_map]; exact hc.nodup
  link i h := by
    simp only [List.length_map] at h
    simp only [List.getElem_map]
    exact hc.link i h
  first h B hB := by
    simp only [List.getElem_map, List.mem_map] at hB ⊢
    obtain ⟨B', hB', rfl⟩ := hB
    exact hc.first (by simpa using h) B' hB'

theorem eraseFrame_map (l : List Blk) (F : Blk) (hr : List Nat) :
    eraseFrame (chainFrame l F hr) = chainFrame (l.map eraseBlock) (eraseBlock F) hr := by
  unfold eraseFrame chainFrame
  congr 1
  · ext B; simp [List.mem_map]
  · ext B
    simp only [Set.mem_image, Set.mem_ofPred_eq, List.mem_map]
    constructor
    · rintro ⟨B', ⟨hB', hr'⟩, rfl⟩; exact ⟨⟨B', hB', rfl⟩, hr'⟩
    · rintro ⟨⟨B', hB', rfl⟩, hr'⟩; exact ⟨B', ⟨hB', hr'⟩, rfl⟩

namespace FrameOk

variable {st : StoreH} {c : List Blk} {F : Blk} {hr : List Nat} {cc : List Blk} {fi : Nat}

theorem fi_lt (h : FrameOk st c F hr cc fi) : fi < cc.length :=
  (List.getElem?_eq_some_iff.1 h.fidx).1

theorem F_eq (h : FrameOk st c F hr cc fi) : cc[fi]'h.fi_lt = st.F :=
  (List.getElem?_eq_some_iff.1 h.fidx).2

theorem hF (h : FrameOk st c F hr cc fi) : st.F ∈ cc := h.F_eq ▸ List.getElem_mem _

theorem mem_drop (h : FrameOk st c F hr cc fi) {B : Blk} :
    B ∈ cc.drop fi ↔ B ∈ cc ∧ st.F.slot ≤ B.slot := by
  constructor
  · intro hB
    obtain ⟨j, hj, rfl⟩ := mem_index hB
    simp only [List.length_drop, List.getElem_drop] at hj ⊢
    refine ⟨List.getElem_mem _, ?_⟩
    rw [← h.F_eq]
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simp
    · exact (h.chain.slot_lt (by omega) (by omega)).le
  · rintro ⟨hB, hs⟩
    obtain ⟨j, hj, rfl⟩ := mem_index hB
    have : fi ≤ j := by
      by_contra hlt
      rw [← h.F_eq] at hs
      exact absurd hs (not_le.2 (h.chain.slot_lt (by omega) h.fi_lt))
    rw [List.mem_iff_getElem]
    exact ⟨j - fi, by simp; omega, by simp [List.getElem_drop, Nat.add_sub_cancel' this]⟩

theorem rawFrame (h : FrameOk st c F hr cc fi) : st.toFrame = chainFrame (cc.drop fi) st.F hr := by
  have hanc : ∀ B, B ∈ st.tree ∧ st.Anc st.F B ↔ B ∈ cc.drop fi := by
    intro B
    have hm := h.mem_drop (B := B)
    have ht : B ∈ st.tree ↔ B ∈ cc := (h.store B.root B).trans (and_iff_left rfl)
    constructor
    · rintro ⟨hB, ha⟩
      have hB' := ht.1 hB
      exact hm.2 ⟨hB', (h.store.anc h.chain h.hF hB').1 ha⟩
    · intro hB
      obtain ⟨hB', hs⟩ := hm.1 hB
      exact ⟨ht.2 hB', (h.store.anc h.chain h.hF hB').2 hs⟩
  unfold Store.toFrame chainFrame
  congr 1
  · ext B; exact hanc B
  · ext B
    change (B ∈ st.tree ∧ st.Anc st.F B ∧ st.IsViable B) ↔ (B ∈ cc.drop fi ∧ B.root ∈ hr)
    rw [← and_assoc, hanc B]
    constructor
    · rintro ⟨hB, hv⟩
      exact ⟨hB, (h.viable B hB).1 ((h.store.viable_iff h.chain h.hJ
          (List.mem_of_mem_drop hB)).1 hv)⟩
    · rintro ⟨hB, hv⟩
      exact ⟨hB, (h.store.viable_iff h.chain h.hJ (List.mem_of_mem_drop hB)).2
          ((h.viable B hB).2 hv)⟩

theorem eframe (h : FrameOk st c F hr cc fi) : eraseFrame st.toFrame = chainFrame c F hr := by
  refine (congrArg eraseFrame h.rawFrame).trans ((eraseFrame_map (cc.drop fi) st.F hr).trans ?_)
  rw [← h.cmap, ← h.Fmap]

theorem rooted (h : FrameOk st c F hr cc fi) : Rooted c F := by
  refine ⟨h.cmap ▸ chain_map (chain_drop h.chain fi), ?_⟩
  rw [h.cmap, h.Fmap]
  simp [List.getElem?_drop, h.fidx]
  rfl

theorem erase (h : FrameOk st c F hr cc fi) : ∀ B ∈ c, eraseBlock B = B := by
  intro B hB
  rw [h.cmap, List.mem_map] at hB
  obtain ⟨B', -, rfl⟩ := hB
  rfl

end FrameOk

theorem Sym.Ok.rooted {S : Sym} (h : S.Ok) : Rooted S.c S.F := FrameOk.rooted h
theorem Sym.Ok.erase {S : Sym} (h : S.Ok) : ∀ B ∈ S.c, eraseBlock B = B := FrameOk.erase h
theorem Sym.Ok.eframe {S : Sym} (h : S.Ok) : eraseFrame S.fg.toFrame = chainFrame S.c S.F S.hr :=
  FrameOk.eframe h

theorem Sym.Ok.eloc {S : Sym} (h : S.Ok) (rc : List (Family.ReleaseCheck N)) :
    eraseFrame (Node.frame (S.loc rc).node) = chainFrame S.c S.F S.hr := h.eframe

end Consensus.EpbsGoldilocks.Healthy

end
