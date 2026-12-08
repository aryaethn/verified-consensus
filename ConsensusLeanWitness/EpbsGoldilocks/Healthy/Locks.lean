module
public import ConsensusLeanWitness.EpbsGoldilocks.Healthy.Domain

@[expose] public section

/-! # Healthy kit: locks, receipt and optimistic confirmation on chain frames

Kernel-evaluable copies of `AC.live`, `anchor`, `veto`, `unlock`, `record`, `fastExpiry`,
`receive`, `optimisticSelect` and `optimistic` on a chain frame, each with its equation. -/

namespace Consensus.EpbsGoldilocks.Healthy

open Goldilocks Goldilocks.AC

variable {sp : ACParams} {c : List (Beacon sp.n)} {F : Beacon sp.n} {hr : List Nat}

theorem deepestC_mem {cands : List Node} {p : Node → Bool} {rk : Node → Nat} {x : Node}
    (h : deepestC cands p rk = some x) : x ∈ cands ∧ p x = true :=
  List.mem_filter.1 (List.mem_of_find?_eq_some h)

theorem deepestN_root {n : Nat} {c : List (Beacon n)} {q : Node → Prop} [DecidablePred q]
    {x : Node} (h : deepestN c q = some x) : (∃ B ∈ c, B.root = x.root) ∧ q x := by
  obtain ⟨hm, hq⟩ := deepestC_mem h
  refine ⟨?_, of_decide_eq_true hq⟩
  obtain ⟨B, hB, hx⟩ := List.mem_flatMap.1 hm
  refine ⟨B, hB, ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl <;> rfl

/-! ## Live locks and the anchor -/


/-- `AC.live`, computable. -/
def liveC (sp : ACParams) (A : State sp.n) (c : List (Beacon sp.n)) (hr : List Nat) (t : Time) :
    List Lock :=
  A.locks.filterMap fun l => if sp.slot t ≤ l.expiry ∧ (∃ B ∈ c, B.root = l.target.root)
    then (deepestN c fun x => domainC A c hr (fun _ => True) x ∧ Ext c x l.target).map
      (fun x => {l with target := x}) else none

theorem Rooted.live_eq (hc : Rooted c F) (A : State sp.n) (t : Time) :
    AC.live sp A (chainFrame c F hr) t = liveC sp A c hr t := by
  unfold AC.live liveC
  congr 1
  funext l
  have hd : Confirmation.deepest (chainFrame c F hr)
      (fun x => AC.domain sp A (chainFrame c F hr) (chainFrame c F hr).tree x ∧
        Extends (chainFrame c F hr) x l.target) =
      deepestN c fun x => domainC A c hr (fun _ => True) x ∧ Ext c x l.target :=
    hc.chain.deepest_eq _ (fun x => by rw [hc.domain_tree_iff, hc.chain.extends_iff])
      (fun x hx => domainC_root hx.1)
  rw [hd]
  simp only [mem_tree]

theorem liveC_root {A : State sp.n} {t : Time} {l : Lock} (h : l ∈ liveC sp A c hr t) :
    ∃ B ∈ c, B.root = l.target.root := by
  unfold liveC at h
  obtain ⟨l', -, h⟩ := List.mem_filterMap.1 h
  split at h
  · obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
    exact (deepestN_root hx).1
  · cases h

/-- `AC.anchor`, computable. -/
def anchorC (sp : ACParams) (A : State sp.n) (c : List (Beacon sp.n)) (F : Beacon sp.n)
    (hr : List Nat) (t : Time) : Node :=
  (deepestN c fun x => ∃ l ∈ liveC sp A c hr t, l.target = x).getD ⟨F.root, .pending⟩

theorem Rooted.anchor_eq (hc : Rooted c F) (A : State sp.n) (t : Time) :
    AC.anchor sp A (chainFrame c F hr) t = anchorC sp A c F hr t := by
  unfold AC.anchor anchorC
  rw [hc.live_eq]
  rw [hc.chain.deepest_eq _ (fun _ => Iff.rfl)
    (fun x ⟨l, hl, hx⟩ => hx ▸ liveC_root hl)]
  rfl

/-- `AC.veto`, computable. -/
def vetoC (sp : ACParams) (A : State sp.n) (c : List (Beacon sp.n)) (F : Beacon sp.n)
    (hr : List Nat) (t : Time) (x : Node) : Prop :=
  ¬Ext c x (anchorC sp A c F hr t) ∧ ¬Ext c (anchorC sp A c F hr t) x

instance (A : State sp.n) (t : Time) (x : Node) : Decidable (vetoC sp A c F hr t x) := by
  unfold vetoC; infer_instance

theorem Rooted.veto_iff (hc : Rooted c F) (A : State sp.n) (t : Time) (x : Node) :
    AC.veto sp A (chainFrame c F hr) t x ↔ vetoC sp A c F hr t x := by
  unfold AC.veto vetoC
  rw [hc.anchor_eq, hc.chain.extends_iff, hc.chain.extends_iff]

/-- `AC.unlock`, computable. -/
def unlockC (sp : ACParams) (A : State sp.n) (c : List (Beacon sp.n)) (F : Beacon sp.n)
    (hr : List Nat) (t : Time) (V : Declaration sp.n Node) (batch : Nat := sp.slot t - 1) :
    State sp.n :=
  let locks := (liveC sp A c hr t).map fun l => if l.slot < batch then
    let dest := deepestN c fun x => Ext c ⟨F.root, .pending⟩ x ∧
      Ext c x l.target ∧ 2 * ((participantsC V).filter fun i =>
        1 < (V.held.filter fun v => v.signer = i).card ∨ ∃ v ∈ V.support, v.signer = i ∧
          ¬Ext c x v.target ∧ ¬Ext c v.target x).card < sp.committeeSize
    {l with target := dest.getD ⟨F.root, .pending⟩} else l
  {A with locks}

theorem ext_root {n : Nat} {c : List (Beacon n)} {F : Beacon n} (hF : F ∈ c) {x : Node}
    (h : Ext c ⟨F.root, .pending⟩ x) : ∃ B ∈ c, B.root = x.root := by
  rcases h with rfl | ⟨-, -, j, hj, -, hy, -⟩
  · exact ⟨F, hF, rfl⟩
  · obtain ⟨hj', h⟩ := rootAt_some hy
    exact ⟨c[j], List.getElem_mem hj', h⟩

theorem Rooted.unlock_eq (hc : Rooted c F) (A : State sp.n) (t : Time) (V : Declaration sp.n Node)
    (batch : Nat) :
    AC.unlock sp A (chainFrame c F hr) t V batch = unlockC sp A c F hr t V batch := by
  unfold AC.unlock unlockC
  rw [hc.live_eq]
  simp only [participants_eq]
  congr 2
  funext l
  split
  · congr 2
    exact hc.chain.deepest_eq _ (fun x => by simp only [hc.chain.extends_iff]; rfl)
      (fun x hx => ext_root hc.mem hx.1)
  · rfl

/-- `AC.record`, computable. -/
def recordC (sp : ACParams) (A : State sp.n) (c : List (Beacon sp.n)) (x : Node) : State sp.n :=
  if Ext c x A.latestConfirmed then A else {A with latestConfirmed := x}

theorem Chain.record_eq (hc : Chain c) (A : State sp.n) (x : Node) :
    AC.record sp A (chainFrame c F hr) x = recordC sp A c x := by
  unfold AC.record recordC
  rw [hc.extends_iff]
  inst_congr

/-- `AC.fastExpiry`, computable. -/
def fastExpiryC (sp : ACParams) (A : State sp.n) (c : List (Beacon sp.n)) (hr : List Nat) (t : Time)
    (s : Nat) : Nat :=
  let older := ((liveC sp A c hr t).filter fun l => l.fast && l.slot < s).map Lock.expiry
  min (s + sp.k) ((older.max?).elim (s + sp.c) (· + sp.c))

theorem Rooted.fastExpiry_eq (hc : Rooted c F) (A : State sp.n) (t : Time) (s : Nat) :
    AC.fastExpiry sp A (chainFrame c F hr) t s = fastExpiryC sp A c hr t s := by
  unfold AC.fastExpiry fastExpiryC
  rw [hc.live_eq]

/-! ## Receipt and optimistic confirmation -/

/-- `Pool.receive` with every ballot verified, computable. -/
def poolC {α : Type} [DecidableEq α] (sp : ACParams) (t : Time) (pool : Pool sp.n α)
    (v : Ballot sp.n α) : Pool sp.n α :=
  let prior := (pool.map Prod.fst).filter fun w => w.slot = v.slot ∧ w.signer = v.signer
  if v.slot ≤ sp.slot t ∧ sp.slot t ≤ v.slot + 1 ∧ v ∉ prior ∧ prior.length < 2 then
    (v, t) :: pool else pool

theorem pool_receive_eq {α : Type} [DecidableEq α] (t : Time) (pool : Pool sp.n α)
    (v : Ballot sp.n α) : pool.receive sp t (fun _ => True) v = poolC sp t pool v := by
  unfold Pool.receive poolC
  simp only [true_and]

/-- `AC.receive`, computable. -/
def receiveC (sp : ACParams) (A : State sp.n) (t : Time) (m : Message sp.n) : State sp.n :=
  match m with
  | .head v => {A with heads := poolC sp t A.heads v}
  | .ptc v => {A with ptc := poolC sp t A.ptc v}
  | .bid b => if b ∈ A.offers then A else {A with offers := A.offers ++ [b]}
  | .envelope p => if (∃ e ∈ A.envelopes, e.1 = p) ∨ p.root = sp.genesisRoot then A else
      let o : SampleObs := ⟨p.slot, p.root, p.payload⟩
      {A with envelopes := (p,t) :: A.envelopes, observations :=
        if ∃ e ∈ A.observations, e.1 = o then A.observations else (o,t) :: A.observations}
  | .observation _ => A

theorem receive_eq (A : State sp.n) (t : Time) (m : Message sp.n) :
    AC.receive sp A t m = receiveC sp A t m := by
  cases m with
  | head v => simp only [AC.receive, receiveC, pool_receive_eq]
  | ptc v => simp only [AC.receive, receiveC, pool_receive_eq]
  | bid b => simp only [AC.receive, receiveC]
  | envelope p =>
    simp only [AC.receive, receiveC, State.holds]
    have : (∃ u, (p, u) ∈ A.envelopes) ↔ ∃ e ∈ A.envelopes, e.1 = p :=
      ⟨fun ⟨u, h⟩ => ⟨(p, u), h, rfl⟩, fun ⟨⟨q, u⟩, h, he⟩ => ⟨u, by subst he; exact h⟩⟩
    have ho : ∀ o : SampleObs, (∃ u, (o, u) ∈ A.observations) ↔ ∃ e ∈ A.observations, e.1 = o :=
      fun o => ⟨fun ⟨u, h⟩ => ⟨(o, u), h, rfl⟩, fun ⟨⟨q, u⟩, h, he⟩ => ⟨u, by subst he; exact h⟩⟩
    simp only [this, ho]
  | observation o => rfl

end Consensus.EpbsGoldilocks.Healthy

end
