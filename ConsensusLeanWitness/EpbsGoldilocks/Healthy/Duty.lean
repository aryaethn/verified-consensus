module
public import ConsensusLeanWitness.EpbsGoldilocks.Healthy.Fam

@[expose] public section

/-! # Healthy kit: duties and engine events on symbolic states

The engine runs a node as `⟨S.loc rc, seen⟩`. This file gives the duty actions (`act_*`), the
release of a node's own candidates (`releaseAll_*`), and the gossip step, so that a tick and a
delivery reduce to a symbolic state and the released objects. -/

namespace Consensus.EpbsGoldilocks.Healthy

open Goldilocks Model

/-- An engine node built from a symbolic state. -/
noncomputable def Sym.nd (S : Sym) (rc : List (Family.ReleaseCheck N)) (es : List PH.Object) :
    Model.Node PH := ⟨S.loc rc, es⟩

/-! ## Clock and gossip -/

/-- The clock step: time, empty relay, the empty input. -/
noncomputable def clockS (S : Sym) (t : Time) : Sym :=
  {S with time := t, relay := [], atTick := true, ac := {S.ac with input := Blocks.encodeTxs []}}

theorem Sym.Ok.clock {S : Sym} (h : S.Ok) (t : Time) : (clockS S t).Ok := h

theorem clock_eq (S : Sym) (rc : List (Family.ReleaseCheck N)) (v : VH) (t : Time) :
    PH.clock (S.loc rc) t (mempool baseH.inbox v t) = (clockS S t).loc rc := by
  rw [mempool_nil]; rfl

/-- The gossip candidates of a symbolic state. -/
theorem gossip_eq (S : Sym) (rc : List (Family.ReleaseCheck N)) (t : Time) :
    gossipCandidates PH (S.loc rc) t =
      if S.relay.isEmpty then [] else [.mk .none (.data .forwarded) S.relay] := by
  unfold gossipCandidates
  change ((if S.relay.isEmpty then [] else [(Msg.data Wire.Body.forwarded, S.relay)]) :
    List (Family.Candidate N)).map _ = _
  split <;> rfl

/-! ## Recording an own object -/

theorem recordOwn_plain {S S' : Sym} (hS' : S'.Ok) (rc : List (Family.ReleaseCheck N)) (o : Obj)
    (ds : List (Wire.Item N × Nat))
    (he : Family.ingest (Family.noteProposals (S.loc rc) [o] ds) o ds = S'.loc rc)
    (hm : ∀ e : Envelope N, o.msg ≠ .data (.ac (.envelope e))) :
    Family.recordOwn (S.loc rc) o ds = (releaseS S').loc (releaseChecksS S' ++ rc) := by
  unfold Family.recordOwn
  dsimp only
  rw [he, release_eq hS']
  simp only [loc_pending, List.length_nil, ite_self, Family.retry.eq_1]

/-! ## Duties -/

theorem act_release {S : Sym} (hS : S.Ok) (rc : List (Family.ReleaseCheck N)) :
    Family.act (S.loc rc) .release = (({releaseS S with outbox := [], forwards := []} : Sym).loc
      (releaseChecksS S ++ rc),
      (releaseS S).outbox ++ (releaseS S).forwards.map Family.forwardCandidate) := by
  unfold Family.act
  rw [release_eq hS]
  rfl

theorem act_receive {S S' : Sym} (rc rc' : List (Family.ReleaseCheck N)) (t : Time) (o : Obj)
    (ds : List (Wire.Item N × Nat))
    (hp : Family.process (({S with relay := [], time := t} : Sym).loc rc) o ds = S'.loc rc') :
    Family.act ({S.loc rc with relay := [], inbox := [(o, ds)]}) (.receive t) =
      (({S' with outbox := [], forwards := []} : Sym).loc rc',
        S'.outbox ++ S'.forwards.map Family.forwardCandidate) := by
  unfold Family.act
  dsimp only
  rw [List.foldl_cons, List.foldl_nil]
  change ({Family.process (({S with relay := [], time := t} : Sym).loc rc) o ds with
      outbox := [], forwards := []},
    (Family.process (({S with relay := [], time := t} : Sym).loc rc) o ds).outbox ++
      (Family.process (({S with relay := [], time := t} : Sym).loc rc) o ds).forwards.map
        Family.forwardCandidate) = _
  rw [hp]
  rfl

theorem act_receive_tick (S : Sym) (rc : List (Family.ReleaseCheck N)) (t : Time) :
    Family.act (S.loc rc) (.receive t) =
      (({S with time := t, outbox := [], forwards := []} : Sym).loc rc,
        S.outbox ++ S.forwards.map Family.forwardCandidate) := rfl

theorem step_tick (L : Loc) {c : List Blk} {hr : List Nat} {F : Blk} (hc : Rooted c F)
    {Φ : Frame spH.n} (hΦ : eraseFrame Φ = chainFrame c F hr) (k : Fin spH.n) (A : State spH.n)
    (t : Time) :
    (epbsAC (Family.params L)).step k A Φ t .tick = tickC spH (eraseState A) c F hr t k := by
  change AC.tick spH (eraseState A) (eraseFrame Φ) t k = _
  rw [hΦ, hc.tick_eq]

theorem act_tick {S : Sym} (hS : S.Ok) (rc : List (Family.ReleaseCheck N)) (t : Time) :
    Family.act (S.loc rc) (.tick t) =
      (({ S with
          ac := (tickC spH (eraseState S.ac) S.c S.F S.hr t S.key).1
          outbox := []
          forwards := [] } : Sym).loc rc,
        S.outbox ++ emitC S.seen (tickC spH (eraseState S.ac) S.c S.F S.hr t S.key).2 ++
          (S.forwards ++ fwdC S.seen S.key S.time S.ac
            (tickC spH (eraseState S.ac) S.c S.F S.hr t S.key).1 []
            ((tickC spH (eraseState S.ac) S.c S.F S.hr t S.key).2.map (·.msg)) none).map
            Family.forwardCandidate) := by
  unfold Family.act Goldilocks.Node.acCall
  dsimp only
  erw [step_tick (S.loc rc) hS.rooted (hS.eloc rc)]
  erw [publish_ac, transition_ac S rc]
  rfl

theorem act_offer_none (S : Sym) (rc : List (Family.ReleaseCheck N)) (s : Nat)
    (h : ¬ epH.bidValue S.key.val ≤ epH.collateral S.key.val) :
    Family.act (S.loc rc) (.offer s) = (S.loc rc, []) := by
  unfold Family.act
  exact ite_eq_right h

/-- The bid of an offer duty. -/
def bidOf (S : Sym) (s : Nat) : Bid N := ⟨s, S.key, S.ac.input, epH.bidValue S.key.val⟩

theorem act_offer (S : Sym) (rc : List (Family.ReleaseCheck N)) (s : Nat)
    (h : epH.bidValue S.key.val ≤ epH.collateral S.key.val) :
    Family.act (S.loc rc) (.offer s) =
      (({S with offered := (bidOf S s, S.ac.input) :: S.offered} : Sym).loc rc,
        [(.data (.ac (.bid (bidOf S s))), [])]) := by
  unfold Family.act
  exact ite_eq_left h

theorem toFG_loc {S : Sym} (hS : S.Ok) (rc : List (Family.ReleaseCheck N)) :
    (epbsAC (Family.params (S.loc rc))).toFG S.ac (Goldilocks.Node.frame (S.loc rc).node) S.time =
      (eraseState S.ac, sourceC spH (eraseState S.ac) S.c S.F S.hr S.time) := by
  change (eraseState S.ac, _) = _
  congr 1
  rw [hS.eloc rc, ← hS.rooted.source_eq]
  inst_congr

theorem act_attest_none {S : Sym} (hS : S.Ok) (rc : List (Family.ReleaseCheck N))
    (h : sourceC spH (eraseState S.ac) S.c S.F S.hr S.time = none) :
    Family.act (S.loc rc) .attest = (({S with ac := eraseState S.ac} : Sym).loc rc, []) := by
  unfold Family.act
  dsimp only
  split
  · rename_i hp; exact absurd (one_dvd _) hp
  unfold Goldilocks.Node.acToFG
  dsimp only
  erw [toFG_loc hS rc]
  dsimp only
  rw [h]
  rfl

theorem act_attest_some {S : Sym} (hS : S.Ok) (rc : List (Family.ReleaseCheck N)) {B : Blk}
    (h : sourceC spH (eraseState S.ac) S.c S.F S.hr S.time = some B) {a : FG.Att N}
    {record : FG.Record} (ha : S.fg.attest S.record S.key B = some (a, record)) :
    Family.act (S.loc rc) .attest = (({S with ac := eraseState S.ac, record} : Sym).loc rc,
      [(.data (.fg a), [])]) := by
  unfold Family.act
  dsimp only
  split
  · rename_i hp; exact absurd (one_dvd _) hp
  unfold Goldilocks.Node.acToFG
  dsimp only
  erw [toFG_loc hS rc]
  dsimp only
  rw [h]
  dsimp only
  erw [ha]
  rfl

theorem act_attest_abstain {S : Sym} (hS : S.Ok) (rc : List (Family.ReleaseCheck N)) {B : Blk}
    (h : sourceC spH (eraseState S.ac) S.c S.F S.hr S.time = some B)
    (ha : S.fg.attest S.record S.key B = none) :
    Family.act (S.loc rc) .attest = (({S with ac := eraseState S.ac} : Sym).loc rc, []) := by
  unfold Family.act
  dsimp only
  split
  · rename_i hp; exact absurd (one_dvd _) hp
  unfold Goldilocks.Node.acToFG
  dsimp only
  erw [toFG_loc hS rc]
  dsimp only
  rw [h]
  dsimp only
  erw [ha]
  rfl

end Consensus.EpbsGoldilocks.Healthy

end
