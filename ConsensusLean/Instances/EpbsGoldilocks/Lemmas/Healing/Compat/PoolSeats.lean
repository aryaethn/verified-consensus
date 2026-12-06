module
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Protocol
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LockLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.HonestBallots
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LockMove

/-! # HEAD pool ballots have assigned signers

Every HEAD ballot in an honest-run node's pool, at every cut and at every duty prefix of a tick,
is signed by a seat of its slot's committee: a received ballot by its authentic carrier
(`disclosed_head_assigned`), the node's own by its HEAD permission, which is its seat
(`Family.init`, kept by every call and restart). -/

public section

namespace Consensus.EpbsGoldilocks.Compat

open Goldilocks.AC (ACParams)

section AC

variable {sp : ACParams}

theorem receive_mayHead (A : State sp.n) (t : Time) (m : Message sp.n) :
    (AC.receive sp A t m).mayHead = A.mayHead := by
  cases m <;> simp only [AC.receive] <;> (try split) <;> rfl

theorem optimistic_mayHead (A : State sp.n) (Φ : Frame sp.n) (t : Time) :
    (AC.optimistic sp A Φ t).mayHead = A.mayHead := by
  classical
  unfold AC.optimistic AC.record
  dsimp only
  split <;> split_ifs <;> rfl

theorem tryHead_mayHead (A : State sp.n) (Φ : Frame sp.n) (t : Time) (k : Fin sp.n) :
    (AC.tryHead sp A Φ t k).1.mayHead = A.mayHead := by
  unfold AC.tryHead
  dsimp -zeta only
  generalize hw : AC.walk sp A Φ t false = w
  obtain ⟨U, H, d⟩ := w
  have hU : U.mayHead = A.mayHead := by
    rw [← show (AC.walk sp A Φ t false).1.mayHead = A.mayHead from rfl, hw]
  extract_lets
  split
  · rfl
  split
  · rfl
  split
  · exact hU
  rw [optimistic_mayHead, receive_mayHead]
  exact hU

theorem tick_mayHead (A : State sp.n) (Φ : Frame sp.n) (t : Time) (k : Fin sp.n) :
    (AC.tick sp A Φ t k).1.mayHead = A.mayHead := by
  classical
  have hreg : (if sp.slot t = 0 then A else AC.regular sp A Φ t (sp.slot t - 1)).mayHead =
      A.mayHead := by
    split
    · rfl
    · unfold AC.regular
      dsimp only
      split
      · rfl
      · simp only [AC.record]
        split_ifs <;> rfl
  unfold AC.tick
  dsimp only
  split
  · rfl
  split
  · exact tryHead_mayHead A Φ t k
  split
  · generalize (if sp.slot t = 0 then A else AC.regular sp A Φ t (sp.slot t - 1)) = U at hreg
    split
    · exact (receive_mayHead _ _ _).trans hreg
    · exact hreg
  · rfl

/-- `tryHead` emits only the node's own HEAD, for a slot it may vote in. -/
theorem tryHead_emits (A : State sp.n) (Φ : Frame sp.n) (t : Time) (k : Fin sp.n) :
    ∀ e ∈ (AC.tryHead sp A Φ t k).2, ∃ a, e.msg = .head a ∧ a.signer = k ∧
      A.mayHead a.slot = true := by
  classical
  intro e he
  unfold AC.tryHead at he
  dsimp only at he
  split at he
  · cases he
  split at he
  · cases he
  split at he
  · cases he
  rename_i hmay
  rw [List.mem_singleton] at he
  subst he
  exact ⟨_, rfl, rfl, by simpa using hmay⟩

/-- A HEAD ballot signed by a seat of its slot; other messages carry no HEAD ballot. -/
private def SeatQ (seats : Nat → Finset (Fin sp.n)) : Message sp.n → Prop
  | .head a => a.signer ∈ seats a.slot
  | _ => True

private theorem poolBacked_seatQ {seats : Nat → Finset (Fin sp.n)} {A : State sp.n} :
    PoolBacked A (SeatQ seats) ↔ ∀ e ∈ A.heads, e.1.signer ∈ seats e.1.slot :=
  ⟨fun h e he => (poolBacked_iff.mp h).1 e he,
    fun h => poolBacked_iff.mpr ⟨fun e he => h e he, fun _ _ => trivial⟩⟩

private theorem tryHead_seated {seats : Nat → Finset (Fin sp.n)} {A : State sp.n}
    (Φ : Frame sp.n) (t : Time) (self : Fin sp.n)
    (hmay : ∀ s, A.mayHead s = true → self ∈ seats s) (hA : PoolBacked A (SeatQ seats)) :
    PoolBacked (AC.tryHead sp A Φ t self).1 (SeatQ seats) := by
  refine PoolBacked.tryHead sp hA fun e he => ?_
  obtain ⟨a, hm, rfl, ha⟩ := tryHead_emits A Φ t self e he
  rw [hm]
  exact hmay _ ha

/-- **Every AC call but a restart keeps the HEAD pool seated** and the HEAD permissions, given a
seated received ballot and permissions only for seats. -/
theorem step_seated (seats : Nat → Finset (Fin sp.n)) (A : State sp.n) (Ψ : Frame sp.n)
    (t : Time) (self : Fin sp.n) (c : (epbsAC sp).Call) (hc : c ≠ .restart)
    (hmay : ∀ s, A.mayHead s = true → self ∈ seats s)
    (hA : ∀ e ∈ A.heads, e.1.signer ∈ seats e.1.slot)
    (hm : ∀ a, c = .message (.head a) → a.signer ∈ seats a.slot) :
    ((epbsAC sp).step self A Ψ t c).1.mayHead = A.mayHead ∧
      ∀ e ∈ ((epbsAC sp).step self A Ψ t c).1.heads, e.1.signer ∈ seats e.1.slot := by
  classical
  have hE : PoolBacked (eraseState A) (SeatQ seats) := poolBacked_seatQ.mpr hA
  have hopt : ∀ X : State sp.n, PoolBacked X (SeatQ seats) →
      PoolBacked (AC.optimistic sp X (eraseFrame Ψ) t) (SeatQ seats) :=
    fun X h => poolBacked_seatQ.mpr fun e he => poolBacked_seatQ.mp h e (AC.optimistic_pool ▸ he)
  cases c with
  | tick =>
    refine ⟨tick_mayHead _ _ _ _, poolBacked_seatQ.mp ?_⟩
    refine PoolBacked.tick sp hE fun e he => ?_
    unfold AC.tick at he
    dsimp only at he
    split at he
    · cases he
    split at he
    · obtain ⟨a, hm', rfl, ha⟩ := tryHead_emits _ _ _ _ e he
      rw [hm']
      exact hmay _ ha
    split at he
    · generalize (if sp.slot t = 0 then eraseState A else
        AC.regular sp (eraseState A) (eraseFrame Ψ) t (sp.slot t - 1)) = U at he
      split at he
      · obtain rfl := List.mem_singleton.mp he
        trivial
      · cases he
    · cases he
  | proposal =>
    change (AC.proposal sp (eraseState A) (eraseFrame Ψ) t).1.mayHead = A.mayHead ∧
      ∀ e ∈ (AC.proposal sp (eraseState A) (eraseFrame Ψ) t).1.heads, e.1.signer ∈ seats e.1.slot
    unfold AC.proposal
    dsimp only
    split <;> exact ⟨rfl, hA⟩
  | toFG => exact ⟨rfl, hA⟩
  | restart => exact absurd rfl hc
  | message m =>
    have hR : PoolBacked (AC.receive sp (eraseState A) t m) (SeatQ seats) := by
      refine PoolBacked.receive sp hE ?_
      cases m with
      | head a => exact hm a rfl
      | _ => trivial
    refine ⟨(tryHead_mayHead _ _ _ _).trans
      ((optimistic_mayHead _ _ _).trans (receive_mayHead _ _ _)), poolBacked_seatQ.mp ?_⟩
    refine tryHead_seated _ _ _ (fun s hs => hmay s ?_) (hopt _ hR)
    rw [optimistic_mayHead] at hs
    exact (congrArg (fun f => f s) (receive_mayHead (eraseState A) t m)).symm.trans hs
  | block B =>
    have key : ∀ U : State sp.n, U.heads = A.heads → U.mayHead = A.mayHead →
        (AC.tryHead sp (AC.optimistic sp U (eraseFrame Ψ) t) (eraseFrame Ψ) t self).1.mayHead =
          A.mayHead ∧
        ∀ e ∈ (AC.tryHead sp (AC.optimistic sp U (eraseFrame Ψ) t) (eraseFrame Ψ) t self).1.heads,
          e.1.signer ∈ seats e.1.slot := by
      intro U hh hmh
      refine ⟨(tryHead_mayHead _ _ _ _).trans ((optimistic_mayHead _ _ _).trans hmh),
        poolBacked_seatQ.mp (tryHead_seated _ _ _ (fun s hs => hmay s ?_)
          (hopt U (poolBacked_seatQ.mpr fun e he => hA e (hh ▸ he))))⟩
      rwa [optimistic_mayHead, hmh] at hs
    exact key _ (by split <;> rfl) (by split <;> rfl)

end AC

section Run

open Family

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

/-- HEAD permissions only for seats of the node's key, and every pool HEAD ballot seated. -/
def Seated (r : (epbsSystem ep V).Run) (L : Local ep (Model.pubOf r.1)) : Prop :=
  (∀ s, L.node.ac.mayHead s = true → L.key ∈ r.2.sel (.c1 s)) ∧
    ∀ e ∈ L.node.ac.heads, e.1.signer ∈ r.2.sel (.c1 e.1.slot)

theorem seated_iff {r : (epbsSystem ep V).Run} {L : Local ep (Model.pubOf r.1)} :
    Seated r L ↔ (∀ s, L.node.ac.mayHead s = true → L.key ∈ r.2.sel (.c1 s)) ∧
      ∀ e ∈ L.node.ac.heads, e.1.signer ∈ r.2.sel (.c1 e.1.slot) := Iff.rfl

/-- **`Seated` lifts through node events** but restarts. -/
theorem seated_step {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    (G : Time → Prop) :
    NodeStepOn (fun x => ∃ w τ o, (r.2.releases w o τ ∨ r.2.receives w o τ) ∧ x ∈ o.parts) G
      (Seated r) := by
  have acStep : ∀ (L : Local ep (Model.pubOf r.1)) (nd : Goldilocks.NodeState (epbsAC (params L)))
      (t : Time) (c : (epbsAC (params L)).Call), c ≠ .restart → nd.ac = L.node.ac → Seated r L →
      (∀ a, c = .message (.head a) → a.signer ∈ r.2.sel (.c1 a.slot)) →
      Seated r {L with node := (Goldilocks.Node.acCall L.key nd t c).1} := by
    intro L nd t c hc hac hq hm
    obtain ⟨h1, h2⟩ := step_seated (fun s => r.2.sel (.c1 s)) nd.ac
      (Goldilocks.Node.frame nd) t L.key c hc (fun s hs => hq.1 s (hac ▸ hs))
      (fun e he => hq.2 e (hac ▸ he)) hm
    exact ⟨fun s hs => hq.1 s (hac ▸ h1 ▸ hs), h2⟩
  refine ⟨fun L U _ _ hq hk hn => ?_, fun L U _ _ hq hk _ ⟨tal, dec, rcp, inp, blk, ha⟩ => ?_,
    fun L m _ hs hq _ hc => acStep L L.node L.time (.message m) nofun rfl hq ?_,
    fun L B _ _ hq _ _ => ?_, fun L a _ _ hq _ => hq,
    fun L t _ _ hq _ => acStep L L.node t .tick nofun rfl hq nofun⟩
  · rw [seated_iff, hk, hn]; exact hq
  · rw [seated_iff, hk, ha]; exact hq
  · intro a hma
    obtain rfl : m = .head a := Goldilocks.ACInterface.Call.message.inj hma
    rcases hc with ⟨o, ho, hm, ha⟩ | ⟨x, hx⟩
    · obtain ⟨w, τ, O, hO, hoO⟩ := hs o ho
      exact disclosed_head_assigned hv ⟨w, τ, O, hO, o, hoO, hm, ha⟩
    · cases hx
  · unfold Goldilocks.Node.onBlock
    split
    · exact hq
    split
    · exact hq
    · rename_i fg' _
      exact acStep L {L.node with fg := fg'} L.time (.block B) nofun rfl hq nofun

/-- **Every HEAD pool ballot of every node at every cut has an assigned signer.** -/
theorem seated_atCut {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r) (v : V) :
    ∀ i, Seated r (Reads.atCut r v i) := by
  intro i
  induction i with
  | zero =>
    refine ⟨fun s hs => ?_, fun e he => ?_⟩
    · change decide (r.2.ownKey v ∈ r.2.sel (.c1 s)) = true at hs
      exact of_decide_eq_true hs
    · change e ∈ ([] : List _) at he
      cases he
  | succ j ih =>
    by_cases hr : ∃ t, r.2.events[j]? = some (.restart v t)
    · obtain ⟨t, he⟩ := hr
      obtain ⟨hk, hn⟩ := Compat.atCut_succ_restart he
      refine ⟨fun s hs => ?_, fun e he' => ?_⟩
      · rw [hk]
        rw [hn] at hs
        exact ih.1 s hs
      · rw [hn] at he'
        change e ∈ ([] : List _) at he'
        cases he'
    · exact nodeStepOn_succ r (seated_step hv fun _ => True) v j
        (fun _ _ _ _ => ⟨trivial, trivial⟩) (fun t h => hr ⟨t, h⟩) ih

/-- Every HEAD pool ballot at every duty prefix of an awake tick has an assigned signer. -/
theorem seated_tickPre {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r) (v : V)
    {j : Nat} {t : Time} (he : r.2.events[j]? = some (.tick v t)) (hw : r.1.awake v t = true)
    {pre post : List Duty} (hds : (Model.protoOf (epbsFamily ep) r.1).duties t = pre ++ post) :
    Seated r (tickPre r v j t pre).1.st :=
  (nodeStepOn_tickPre r (seated_step hv fun _ => True) v he hw trivial hds
    (seated_atCut hv v j)).1

end Run

end Consensus.EpbsGoldilocks.Compat

end
