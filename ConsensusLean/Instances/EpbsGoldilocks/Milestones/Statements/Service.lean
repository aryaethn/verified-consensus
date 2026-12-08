module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Relayed
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Agree

@[expose] public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] (ep : EpbsParams)

variable {ep} (r : (epbsSystem ep V).Run)

/-- FG immediately before entry `p`, replaying only the store-writing cuts. Attesting
changes the signing record, not the store. A following AC block call sees the new FG. -/
noncomputable def fgBeforeCall (y : V) (i p : Nat) :=
  ((eventLog r y i).take p).foldl (fun fg e => match e.cut with
    | .fg (.block B true) => (fg.onBlock B).getD fg
    | .fg (.attestation a) => fg.onAttestation a
    | _ => fg) (Reads.atCut r y i).node.fg

def Earlier (i p j q : Nat) := i < j ∨ (i = j ∧ p < q)

/-- Which messages this entry reads. A walk records the preceding slot in `q.slot`;
the PTC duty additionally reads current-slot HEADs. A refused proposal is not a bid read. -/
def Consumes {sp : Goldilocks.AC.ACParams} (e : LogEntry sp) (t : Time) (m : Message sp.n) :=
  ∃ ℓ, e.cut = .ac ℓ ∧ AC.joined sp e.acPre t ∧
    let rows := e.acPost.tallies.take (e.acPost.tallies.length - e.acPre.tallies.length)
    match m with
    | .head v => (∃ q ∈ rows, q.slot = v.slot) ∨ (∃ em ∈ ℓ.emits, ∃ w, em.msg = .ptc w ∧
        w.slot = v.slot)
    | .ptc v => ∃ q ∈ rows, (q.kind = .proposer ∨ q.kind = .voter) ∧ q.slot = v.slot ∧
        v.slot + 1 = sp.slot t
    | .bid b => ℓ.call = .proposal ∧ b.slot = sp.slot t ∧ b.builder ≠ e.acPre.proposerKey
    | .envelope env => (rows ≠ [] ∨ ℓ.call = .toFG) ∧ ∃ B ∈ ℓ.frame.tree, env.Binds B id
    | .observation _ => False

/-- Test the stamps still in the consuming pool. Two timely conflicting ballots from
the same seat prove equivocation, not support for a particular target. PTC still reads
the actual pool with `ptcSeat`; it never imports names from a declaration. -/
def RetainedBefore {n} (A : State n) (m : Message n) (d : Time) := match m with
  | .head v => Pool.counts (A.heads.filter fun e => e.2 < d) v
  | .ptc v => Pool.counts (A.ptc.filter fun e => e.2 < d) v
  | .envelope env => ∃ t < d, (env,t) ∈ A.envelopes
  | .bid b => b ∈ A.offers
  | .observation _ => False

/-- Processing is timely at the witness, not retroactively timely at use. A refused ballot
whose seat the witness pool already counts stays processed across a later restart. Only a
consuming entry needs stamped evidence in its current state. -/
def ServedBy (y : V) (j q : Nat) (sent effective : Time) (m : Message (Fintype.card V)) :=
  ∃ use, (eventLog r y j)[q]? = some use ∧
    ∃ k p e, Earlier k p j q ∧ (eventLog r y k)[p]? = some e ∧
      ((sent ≤ evtTime r k ∧ ∃ ℓ, e.cut = .ac ℓ ∧ ℓ.call = .message m) ∨
        (epbsAC (Family.params (Reads.atCut r y k))).holdsMsg e.acPost m ∨
        ((match m with | .head _ | .ptc _ => True | _ => False) ∧
          (∃ ℓ, e.cut = .ac ℓ ∧ (ℓ.call = .message m ∨ ∃ em ∈ ℓ.emits, em.msg = m)) ∧
          RetainedBefore e.acPost m (deadline r y k effective r.1.ΔAC))) ∧
      let d := deadline r y k effective r.1.ΔAC
      evtTime r k < d ∧ (Consumes use (evtTime r j) m → RetainedBefore use.acPre m d)

def AcceptedBy (y : V) (j q : Nat) (effective : Time) (B : Beacon (Fintype.card V)) :=
  ∃ k p e, Earlier k p j q ∧ (eventLog r y k)[p]? = some e ∧ e.cut = .fg (.block B true) ∧
    evtTime r k < deadline r y k effective r.1.ΔAC

/-- Pre-stop service cuts off at the recipient deadline, not at the call's time.
Only messages require an AC call. Neither row imposes signed FG service. -/
structure ACServiceBefore (b : Time) : Prop where
  deltaF : 0 < r.1.ΔFG
  message : ∀ x i m, r.2.point.HonestAt x (evtTime r i) → SendOrAdmitAt r x i m →
    0 ≤ evtTime r i → ∀ y j q e ℓ, r.2.point.HonestAt y (evtTime r j) →
    (eventLog r y j)[q]? = some e → e.cut = .ac ℓ →
    deadline r y j (evtTime r i) r.1.ΔAC ≤ b → deadline r y j (evtTime r i) r.1.ΔAC ≤ evtTime r j →
    ServedBy r y j q (evtTime r i) (evtTime r i) m
  relay : ∀ x i B, r.2.point.HonestAt x (evtTime r i) → AcceptAt r x i B →
    0 ≤ evtTime r i → ∀ y j q, r.2.point.HonestAt y (evtTime r j) → q < (eventLog r y j).length →
    deadline r y j (evtTime r i) r.1.ΔAC ≤ b → deadline r y j (evtTime r i) r.1.ΔAC ≤ evtTime r j →
    Goldilocks.Anc (HonestBlocks r) (fgBeforeCall r y j q).F B →
    AcceptedBy r y j q (evtTime r i) B

/-- Post-stop service includes pre-stop sends and acceptances. The receiver's last
restart shifts the deadline at the actual call; no awake-through-deadline premise. -/
structure PostStopService (g : Time) : Prop where
  message : ∀ x i m, r.2.point.HonestAt x (evtTime r i) → SendOrAdmitAt r x i m →
    ∀ y j q, r.2.point.HonestAt y (evtTime r j) → q < (eventLog r y j).length →
    deadline r y j (max (evtTime r i) g) r.1.ΔAC ≤ evtTime r j →
    ServedBy r y j q (evtTime r i) (max (evtTime r i) g) m
  relay : ∀ x i B, r.2.point.HonestAt x (evtTime r i) → AcceptAt r x i B →
    ∀ y j q, r.2.point.HonestAt y (evtTime r j) → q < (eventLog r y j).length →
    deadline r y j (max (evtTime r i) g) r.1.ΔAC ≤ evtTime r j →
    Goldilocks.Anc (HonestBlocks r) (fgBeforeCall r y j q).F B →
    AcceptedBy r y j q (max (evtTime r i) g) B

variable (ep)

/-- In a fully post-GST slot, an honest ready next proposer sees each HEAD admitted
by a then-honest node strictly before the freeze, or two equivocations by its signer.
Read the proposer's actual declaration; it need not have resolved the target or obtained
its envelope and sample. PTC counts come from the pool, not from this declaration. -/
def AdmissionService : Prop := ∀ (r : (epbsSystem ep V).Run) gst s,
  let S := epbsSystem ep V
  let t : Time := 4 * r.1.ΔAC * (s + 1 : Nat)
  S.Valid r → ¬ S.Excuse r → S.Healthy (epbsProgress ep V).toExternal (epbsContract ep) gst r →
  gst ≤ 4 * r.1.ΔAC * s → ∀ i B, Proposed ep r i B → B.slot = s + 1 →
  let p := r.2.key B.proposer
  ReadyRead ep r p t → ∀ q ∈ Reads.talliesAt r p i, q.kind = .proposer → q.time = t →
    AdmissionSync ep r s State.heads q.heads

/-- One actual admitted HEAD, accepted block and signed row followed by a distinct
recipient call exercise Healthy service. Outage instead needs pre-stop deadlines and
post-stop calls, including a recipient that restarted. -/
structure RegimeService (ep : EpbsParams) (V : Type) [Fintype V] [DecidableEq V] : Prop where
  healthy : ∀ (r : (epbsSystem ep V).Run) g, (epbsSystem ep V).Valid r →
    ¬ (epbsSystem ep V).Excuse r → (∃ avail, Relayed r avail) →
    (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r →
    NetService r g r.2.horizon
  sleepy : ∀ (r : (epbsSystem ep V).Run), (epbsSystem ep V).Valid r →
    ¬ (epbsSystem ep V).Excuse r → (∃ avail, Relayed r avail) →
    (epbsSystem ep V).Sleepy (epbsProgress ep V).toExternal (epbsContract ep) r →
    ACServiceBefore r r.2.horizon
  outage : ∀ (r : (epbsSystem ep V).Run) T b₀ b₁, (epbsSystem ep V).Valid r →
    ¬ (epbsSystem ep V).Excuse r → (∃ avail, Relayed r avail) →
    (epbsSystem ep V).Outage (epbsProgress ep V).toExternal (epbsContract ep) T b₀ b₁ r →
    ACServiceBefore r b₀ ∧ PostStopService r b₁
  admission : AdmissionService (V := V) ep

end Consensus.EpbsGoldilocks

end
