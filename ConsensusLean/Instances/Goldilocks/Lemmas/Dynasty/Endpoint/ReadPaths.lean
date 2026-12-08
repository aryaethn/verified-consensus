module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Endpoint.SourcePaths
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.FG.Execution

public section
namespace Consensus.Goldilocks.Dynasty

/-- An actual passed opening event supplies the exact predecessor-log and
installed-pair witnesses required by accountable safety. -/
theorem opening_event_witness {V : Type} [Fintype V]
    {sys : WSystem V} {M : Valset.Policy (Valset.Slot V)} {I : Valset.Interface sys}
    (r : sys.Run) (v : V) (i c : Nat)
    (hc : c ≤ i) (e : Valset.TestEvent V) (he : e ∈ I.events r v c)
    (predecessor : e.preState = I.commitLog r e.candidate.dropLast)
    (previous : e.previous.log = (M.installedPair e.preState).previous)
    (current : e.current.log = (M.installedPair e.preState).current)
    (hp : e.passed = true) (a : Valset.Source V)
    (role : (e.previous.snapshot = a.snapshot ∧ e.previous.log = a.log) ∨
      (e.current.snapshot = a.snapshot ∧ e.current.log = a.log))
    (L other pre : List Nat) (root : Nat) (suf : List Nat)
    (hL : L = pre ++ root :: suf) (hcan : e.candidate = pre ++ [root])
    (missing : ¬ (pre ++ [root]).IsPrefix other) :
    ∃ k, k < L.length ∧ ¬ L.take (k + 1) <+: other ∧
      a.log ∈ M.installed (I.commitLog r (L.take k)) ∧
      ∃ c e, c ≤ i ∧ e ∈ I.events r v c ∧ e.passed = true ∧
        e.candidate = L.take (k + 1) ∧ e.preState = I.commitLog r (L.take k) ∧
        ((e.previous.snapshot = a.snapshot ∧ e.previous.log = a.log) ∨
         (e.current.snapshot = a.snapshot ∧ e.current.log = a.log)) := by
  have takePre : L.take pre.length = pre := by simp [hL]
  have takeRoot : L.take (pre.length + 1) = pre ++ [root] := by
    rw [hL, List.take_append]; simp
  have state : e.preState = I.commitLog r (L.take pre.length) := by
    rw [predecessor, hcan, List.dropLast_concat, takePre]
  refine ⟨pre.length, by simp [hL], takeRoot ▸ missing, ?_,
    c, e, hc, he, hp, hcan.trans takeRoot.symm, state, role⟩
  rw [← state]
  rcases role with ⟨_, log⟩ | ⟨_, log⟩
  · rw [← log, previous]
    simp [Valset.Policy.installed, Dynasty.InstalledPair.logs]
  · rw [← log, current]
    simp [Valset.Policy.installed, Dynasty.InstalledPair.logs]

/-- Restricting a successful history beyond an opening preserves the opening
test, its frozen source pair, and its divergence from the opposite history. -/
theorem read_opening_counted (gp : FGParams)
    {c d read : List (FGBlock gp.n)} {r : ChainState gp.n gp.registry.App}
    {j root : Nat} {f : ChainState gp.n gp.registry.App} {p : Snapshot (Fin gp.n)}
    (hr : replay gp read = some r) (hread : read.IsPrefix c)
    (hj : 2 ≤ j) (hh : j ≤ r.h)
    (hf : entryState gp c (j - 1) = some f) (hp : Uses f.cfg p)
    (ho : Origin gp c j root) (hn : ∀ B ∈ d, B.root ≠ root) :
    ∃ pre B suf s votes,
      read = pre ++ B :: suf ∧ replay gp pre = some s ∧
      CountedAt gp read (j - 1) s.cfg votes (pre ++ [B]) ∧
      Uses s.cfg p ∧ Captured gp read p ∧ ¬ (pre ++ [B]).IsPrefix d := by
  obtain ⟨tail, hread⟩ := hread
  obtain ⟨e, he⟩ := entryState_exists gp hr j (by omega) hh
  obtain ⟨u, hu, hur⟩ := (origin_iff gp c j root).mp ho
  have hec : entryState gp c j = some e := by
    rw [← hread]; exact entryState_append gp he tail
  have heu : e = u := Option.some.inj (hec.symm.trans hu)
  obtain ⟨pre, B, suf, s, votes, heq, hs, hstep, hheight, hroot,
    hcount, g, hg, hprev, hcur⟩ := opening_counted gp hr hj he
  have hgc : entryState gp c (j - 1) = some g := by
    rw [← hread]; exact entryState_append gp hg tail
  have hgf : g = f := Option.some.inj (hgc.symm.trans hf)
  have use : Uses s.cfg p := by
    rcases hp with hp | hp
    · exact Or.inl (hp.trans (hgf ▸ hprev))
    · exact Or.inr (hp.trans (hgf ▸ hcur))
  have caps := countedAt_snapshots gp hcount
  have cap : Captured gp read p := by
    rcases use with rfl | rfl
    · exact caps.2.2.1
    · exact caps.2.2.2.1
  have broot : B.root = root := by
    have latest := (stateTransition_entry gp hstep)
    rcases latest with ⟨heh, _⟩ | ⟨_, heT⟩
    · have heheight := (entryState_mem gp he).2; omega
    · exact heT.symm.trans (heu ▸ hur)
  refine ⟨pre, B, suf, s, votes, heq, hs, hcount, use, cap, ?_⟩
  intro hprefix
  exact hn B (hprefix.subset (by simp)) broot

/-- Native accountability with both opening witnesses restricted to the actual
read prefixes. Evidence stays on the full held certificate histories. -/
theorem read_path_accountability (gp : FGParams)
    {c d left right : List (FGBlock gp.n)}
    {s t l r : ChainState gp.n gp.registry.App}
    (hc : replay gp c = some s) (hd : replay gp d = some t)
    (ha : OuterAuthenticated gp c d) (conflict : Conflict c d s.F t.F)
    (hl : replay gp left = some l) (hr : replay gp right = some r)
    (pl : left.IsPrefix c) (pr : right.IsPrefix d)
    (heightL : s.hF ≤ l.h) (heightR : t.hF ≤ r.h) :
    ∃ j p E, 2 ≤ j ∧ Captured gp left p ∧ Captured gp right p ∧
      0 < total p.weights ∧ (∀ v ∈ E, EvidenceAt c d j v) ∧
      2 * ((2 * total p.weights + 2) / 3) - total p.weights ≤ mass p.weights E ∧
      (∃ pre B suf u votes, left = pre ++ B :: suf ∧ replay gp pre = some u ∧
        CountedAt gp left (j - 1) u.cfg votes (pre ++ [B]) ∧
        Uses u.cfg p ∧ ¬ (pre ++ [B]).IsPrefix right) ∧
      (∃ pre B suf u votes, right = pre ++ B :: suf ∧ replay gp pre = some u ∧
        CountedAt gp right (j - 1) u.cfg votes (pre ++ [B]) ∧
        Uses u.cfg p ∧ ¬ (pre ++ [B]).IsPrefix left) := by
  obtain ⟨j, hj, hjf, bad⟩ := chainPathAccountability gp hc hd ha conflict
  obtain ⟨a, b, qa, qb, E, cc, cd, p, f, g, x, y, _, _, hf, hg,
    _, _, uf, ug, _, _, pos, ox, oy, nx, ny, _, ev, bound⟩ :=
    (pathBadAt_iff gp c d j).mp bad
  obtain ⟨lp, B, ls, u, ql, le, lu, lc, useL, capL, missL⟩ :=
    read_opening_counted gp hl pl hj (by omega) hf uf ox nx
  obtain ⟨rp, C, rs, w, qr, re, rw', rc, useR, capR, missR⟩ :=
    read_opening_counted gp hr pr hj (by omega) hg ug oy ny
  exact ⟨j, p, E, hj, capL, capR, pos, ev, bound,
    ⟨lp, B, ls, u, ql, le, lu, lc, useL, fun h => missL (h.trans pr)⟩,
    ⟨rp, C, rs, w, qr, re, rw', rc, useR, fun h => missR (h.trans pl)⟩⟩

namespace Simulation
open Shape Goldilocks.AsChainShape
open Model (pubOf)

/-- The opening test on a held read prefix was consumed at a real earlier
reader event. Its exact candidate is the prefix through that opening block. -/
theorem read_opening_receipt {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
    (S : Setup) (epochOf : Nat → Nat)
    (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
    (hn : 1 ≤ Fintype.card V) (v : V) (i : Nat)
    {c d read : List (FGBlock (Fintype.card V))}
    {r : ChainState (Fintype.card V) (canonicalRegistry (Fintype.card V) epochOf).App}
    {j root : Nat} {f : ChainState (Fintype.card V) (canonicalRegistry _ epochOf).App}
    {p : Snapshot (Fin (Fintype.card V))}
    (hr : replay { (S.params (pubOf E) hn).toParams.fg with
      registry := canonicalRegistry _ epochOf } read = some r)
    (hread : read.IsPrefix c) (hj : 2 ≤ j) (hh : j ≤ r.h)
    (hf : entryState { (S.params (pubOf E) hn).toParams.fg with
      registry := canonicalRegistry _ epochOf } c (j - 1) = some f) (hp : Uses f.cfg p)
    (ho : Origin { (S.params (pubOf E) hn).toParams.fg with
      registry := canonicalRegistry _ epochOf } c j root)
    (hn' : ∀ B ∈ d, B.root ≠ root)
    (hl : ParentLinked (S.params (pubOf E) hn).genesisRoot read)
    (hm : ∀ b ∈ read, ∃ B ∈ (stateAt S epochOf rho hn v i).fg.toStore.tree,
      Store.blockView AsChainShape.encodeAC B = b) :
    ∃ pre B suf k receipt,
      read = pre ++ B :: suf ∧ k < i ∧
      receipt ∈ (stateAt S epochOf rho hn v (k + 1)).consumed.drop
        (stateAt S epochOf rho hn v k).consumed.length ∧
      receipt.candidate = pre ++ [B] ∧ receipt.test.passed = true ∧
      (p = receipt.test.previous ∨ p = receipt.test.current) ∧
      Captured { (S.params (pubOf E) hn).toParams.fg with
        registry := canonicalRegistry _ epochOf } read p ∧
      ¬ (pre ++ [B]).IsPrefix d := by
  obtain ⟨pre, B, suf, s, votes, heq, _, hc, use, cap, missing⟩ :=
    read_opening_counted _ hr hread hj hh hf hp ho hn'
  obtain ⟨k, hk, receipt, hreceipt, hcan, _, hprev, hcur, _, hpass⟩ :=
    countedAt_consumed S epochOf rho hn v i hc hl hm
  refine ⟨pre, B, suf, k, receipt, heq, hk, hreceipt, hcan, hpass, ?_, cap, missing⟩
  rcases use with use | use
  · exact Or.inl (use.trans hprev.symm)
  · exact Or.inr (use.trans hcur.symm)

end Simulation
end Consensus.Goldilocks.Dynasty
end
