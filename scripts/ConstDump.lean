import Lean
open Lean

/-! Dump the constants of the given modules for `scripts/const-diff.py`, which compares two dumps
(report-only: did a change alter anything but proofs? `docs/notes/build-speed.md`).

The first line is `# const-dump-format 2`. Following lines are one per constant declared in a module
under one of the given module names, tab-separated:
- name and module;
- kind (`def`, `theorem`, `inductive`, …);
- the universe parameters, by name and in order;
- a hash of the type (`exprHash`: structural, 64 bits; binder names, binder kinds and metadata do not
  count);
- the value: a hash of a definition's or opaque's body, the shape of an inductive (parameters,
  indices, constructors, …), constructor and recursor data (the kernel derives these from the inductive
  and its constructors' types, so they only change with them); `-` for theorems, whose proofs may change;
- safety;
- the axioms it depends on: `collectAxioms`'s walk in the declaring module's import context,
  with Lean's stored answer for the constants of other modules, and over an inductive block
  with its constructors (or a mutual block) at once, so that every member gets the block's union. Lean's
  own walk answers for an inductive according to whether its constructor was walked first (its stored
  answer, what `#print axioms` gives downstream, can lack the constructors' axioms), which a proof-only
  edit elsewhere could flip;
- its scope: `root` for a public name (not an internal detail and not private), `reached` for an
  internal or private constant that a compared constant's type or non-theorem value refers to,
  transitively, with an inductive's constructors and recursors, a compared constant's `implemented_by`
  target and `partial` body (`n._unsafe_rec`), and the field defaults (`S.f._default`, also a child's
  override of an inherited field) of a compared structure `S` except those of `Prop` fields (proofs;
  the declaring structure's projection is a theorem), whose default tactics (`S.f._autoParam`) also get
  value `-`;
  `-` otherwise: an auxiliary or private constant that no compared constant refers to (proofs may use
  it), so a proof change may add, drop or change it.

A theorem (or axiom) that two imported modules both declare with the same type is merged by
`importModules` (`subsumesInfo`), a theorem with an axiom too, and the environment keeps one copy (and
one module's stored axioms) for it. Such a name gets one line, with the first dumped module, but its
axioms column is `Module:axiom,...;Module:axiom,...`, sorted by module, including empty and agreeing
sets. Single-copy names keep the plain comma-separated set. The format marker distinguishes legacy
union-only dumps from copy-aware dumps. Dependencies resolve to the copy visible in the
declaring module (its own copy first, otherwise the first imported copy), never the union of unrelated
copies. A merged name whose copies' axioms differ is compared (`reached`) even when nothing else refers
to it, which covers users that see it only through a module not dumped.

Usage (imports built; compiled as `lake exe const-dump`, see the lakefile):
`lake exe const-dump [--map FILE] <out.tsv> <Module>...`

`--map FILE` (lines `old ⇥ new`) dumps the constants as if every listed name (constant or module) were
renamed: the name and module columns, every constant an expression refers to (`.const`, `.proj`), the
inductive, constructor and recursor data and the axioms. Dumping the base of a pure rename with the rename's
map makes it comparable with the renamed tree: `scripts/const-diff.py` then reports only semantic changes
(`scripts/rename_sa.py`, the Goldilocks AC rename). -/

instance : MonadEnv (StateM Environment) where
  getEnv := get
  modifyEnv := modify

def kind : ConstantInfo → String
  | .axiomInfo _ => "axiom" | .defnInfo _ => "def" | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque" | .quotInfo _ => "quot" | .inductInfo _ => "inductive"
  | .ctorInfo _ => "ctor" | .recInfo _ => "rec"

def safety : ConstantInfo → String
  | .defnInfo v => toString (repr v.safety)
  | ci => if ci.isUnsafe then "unsafe" else "safe"

/-- The name map of `--map` (identity without it). -/
abbrev Renaming := Name → Name

def names (m : Renaming) (ns : List Name) : String := ",".intercalate (ns.map (toString ∘ m))

def levelHash : Level → UInt64
  | .zero => 3
  | .succ l => mixHash 5 (levelHash l)
  | .max a b => mixHash 7 (mixHash (levelHash a) (levelHash b))
  | .imax a b => mixHash 11 (mixHash (levelHash a) (levelHash b))
  | .param n => mixHash 13 (hash n)
  | .mvar m => mixHash 17 (hash m.name)

/-- A 64-bit structural hash (`Expr.hash` keeps 32 bits), memoised on shared subterms. Binder names,
binder kinds (explicit, implicit, instance) and metadata do not count, as for the kernel; the memo's
key equality (`Expr.eqv`) ignores them too. A reference to an internal theorem of the dumped modules
(`irr`: `foo._proof_1`, `_auxLemma`, private) hashes as one tag, by proof irrelevance: such a proof inside
a definition or statement may change with a proof edit, its type only up to the type its place fixes. -/
partial def exprHash (m : Renaming) (irr : NameSet) (e : Expr) : StateM (Std.HashMap Expr UInt64) UInt64 := do
  if let some v := (← get)[e]? then return v
  let mix (tag : UInt64) (xs : List UInt64) := xs.foldl mixHash tag
  let v ← match e with
    | .bvar i => pure (mix 19 [hash i])
    | .fvar f => pure (mix 23 [hash f.name])
    | .mvar m => pure (mix 29 [hash m.name])
    | .sort l => pure (mix 31 [levelHash l])
    | .const n ls => pure (if irr.contains n then 71 else mix 37 (hash (m n) :: ls.map levelHash))
    | .app f a => do pure (mix 41 [← exprHash m irr f, ← exprHash m irr a])
    | .lam _ t b _ => do pure (mix 43 [← exprHash m irr t, ← exprHash m irr b])
    | .forallE _ t b _ => do pure (mix 47 [← exprHash m irr t, ← exprHash m irr b])
    | .letE _ t x b nonDep => do pure (mix 53 [← exprHash m irr t, ← exprHash m irr x, ← exprHash m irr b, hash nonDep])
    | .lit (.natVal n) => pure (mix 59 [hash (toString n)])  -- `hash n` is `n` mod 2^64
    | .lit (.strVal s) => pure (mix 61 [hash s])
    | .mdata _ x => exprHash m irr x
    | .proj s i x => do pure (mix 67 [hash (m s), hash i, ← exprHash m irr x])
  modify (·.insert e v)
  return v

def h (m : Renaming) (irr : NameSet) (e : Expr) : String := toString ((exprHash m irr e).run' {}).run

/-- What decides the constant beyond its type. Theorems: nothing (proof irrelevance). -/
def value (m : Renaming) (irr : NameSet) : ConstantInfo → String
  | .defnInfo v => h m irr v.value
  | .opaqueInfo v => h m irr v.value
  | .inductInfo v => s!"params {v.numParams} indices {v.numIndices} all {names m v.all} \
      ctors {names m v.ctors} nested {v.numNested} rec {v.isRec} reflexive {v.isReflexive}"
  | .ctorInfo v => s!"{m v.induct} {v.cidx} {v.numParams} {v.numFields}"
  | .recInfo v => s!"all {names m v.all} {v.numParams} {v.numIndices} {v.numMotives} {v.numMinors} k {v.k} \
      rules {",".intercalate (v.rules.map fun r => s!"{m r.ctor}:{r.nfields}:{h m irr r.rhs}")}"
  | _ => "-"

/-- Whether `S.f` names a `Prop` field of structure `S`: the projection of the structure that declares `f`
(`S` itself, or a parent for an inherited field that `S` overrides a default of) is a theorem. -/
def isPropField (env : Environment) : Name → Bool
  | .str s f =>
    let decl := (findField? env s (.mkSimple f)).getD s
    (env.find? (decl ++ .mkSimple f) matches some (.thmInfo _))
  | _ => false

/-- The constants whose meaning this one's type and value depend on, and the code that runs for it. -/
def deps (env : Environment) (ci : ConstantInfo) : Array Name :=
  (Compiler.getImplementedBy? env ci.name).toArray ++ match ci with
  | .thmInfo v => v.type.getUsedConstants
  | .defnInfo v => v.type.getUsedConstants ++ v.value.getUsedConstants
  | .opaqueInfo v => v.type.getUsedConstants ++ v.value.getUsedConstants
  | .inductInfo v => v.type.getUsedConstants ++ v.all.toArray ++ v.ctors.toArray ++ v.all.toArray.map mkRecName
  | .ctorInfo v => v.type.getUsedConstants.push v.induct
  | .recInfo v => v.type.getUsedConstants ++ v.all.toArray ++ v.rules.toArray.flatMap (·.rhs.getUsedConstants)
  | ci => ci.type.getUsedConstants

/-- The constants that refer to each other: an inductive block with its constructors, a mutual block. The
kernel admits no other cycles, so walking each group at once makes every answer independent of the order. -/
def group (env : Environment) (n : Name) : Array Name :=
  let block (all : List Name) := all.toArray ++ all.toArray.flatMap fun i =>
    match env.find? i with | some (.inductInfo v) => v.ctors.toArray | _ => #[]
  match env.find? n with
  | some (.inductInfo v) => block v.all
  | some (.ctorInfo v) => match env.find? v.induct with
    | some (.inductInfo w) => block w.all
    | _ => #[n]
  | some (.defnInfo v) => v.all.toArray
  | some (.thmInfo v) => v.all.toArray
  | some (.opaqueInfo v) => v.all.toArray
  | _ => #[n]

/-- `collectAxioms`'s walk (Lean/Util/CollectAxioms.lean) in each copy's import context, recursing
through dumped names and taking Lean's stored answer for the others. Unlike Lean's walk, whose answer for
an inductive depends on whether its constructor was walked first, a group (`group`) is walked at once and
every member gets the union. -/
partial def ownAxioms (env : Environment) (copies : NameMap (Array (Nat × ConstantInfo)))
    (visible : Array (Array Nat))
    (cache : IO.Ref (Std.HashMap (Nat × Name) NameSet)) (context : Nat) (n : Name) : IO NameSet := do
  let some cs := copies.find? n | do
    let s := (((collectAxioms n : StateM Environment (Array Name)).run env).1).foldl NameSet.insert {}
    return s
  let some (mod, _) := (if cs.size == 1 then cs[0]? else none) <|>
      cs.find? (fun (i, _) => i == context) <|>
      ((visible[context]!).findSome? fun j => cs.find? (fun (i, _) => i == j)) | return {}
  if let some s := (← cache.get)[(mod, n)]? then return s
  let members := (group env n).push n
  for m in members do cache.modify (·.insert (mod, m) {})  -- cycle sentinel
  let mut s : NameSet := {}
  for m in members do
    if let some (_, ci) := ((copies.find? m).getD #[]).find? (fun (i, _) => i == mod) then
      for a in ← copyAxioms env copies visible cache mod ci do s := s.insert a
  for m in members do cache.modify (·.insert (mod, m) s)
  return s
where
  /-- One copy's axioms, by the kinds of `CollectAxioms.collect`. -/
  copyAxioms (env copies visible cache mod) (ci : ConstantInfo) : IO NameSet := do
    let used := match ci with
      | .axiomInfo v => v.type.getUsedConstants
      | .defnInfo v | .thmInfo v | .opaqueInfo v => v.type.getUsedConstants ++ v.value.getUsedConstants
      | .quotInfo _ => #[]
      | .ctorInfo v => v.type.getUsedConstants
      | .recInfo v => v.type.getUsedConstants
      | .inductInfo v => v.type.getUsedConstants ++ v.ctors.toArray
    let mut s : NameSet := if ci matches .axiomInfo _ then ({} : NameSet).insert ci.name else {}
    for d in used do
      for a in ← ownAxioms env copies visible cache mod d do s := s.insert a
    return s

unsafe def main (args : List String) : IO UInt32 := do
  let usage := "usage: const-dump [--map FILE] <out.tsv> <Module>..."
  let (mapFile, args) := match args with
    | "--map" :: f :: rest => (some f, rest)
    | _ => (none, args)
  let out :: mods@(_ :: _) := args | IO.eprintln usage; return 2
  let mut tbl : Std.HashMap Name Name := {}
  if let some f := mapFile then
    for l in ← IO.FS.lines f do
      let [a, b] := l.splitOn "\t" | IO.eprintln s!"{f}: malformed line: {l}"; return 2
      tbl := tbl.insert a.toName b.toName
  let tbl' := tbl
  let m : Renaming := fun n => tbl'.getD n n
  initSearchPath (← findSysroot)
  let roots := mods.map String.toName
  -- `loadExts` (with initializers, as in CheckDecls.lean) loads the axiom sets Lean stored for every exported
  -- constant when it wrote each `.olean`; `collectAxioms` reads them instead of walking Mathlib for each constant.
  enableInitializersExecution
  let env ← importModules (roots.toArray.map fun m => { module := m }) {} (loadExts := true) (level := .private)
  -- The constants of the given modules, from each module's data (first module in import order); a name
  -- that several modules declare (merged theorems and axioms, realized `foo.eq_1`) keeps every copy.
  let mut own : Array (Name × Name × ConstantInfo) := #[]
  let mut ownNames : NameSet := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if roots.any (·.isPrefixOf mod) then
      for ci in data.constants do
        unless ownNames.contains ci.name do
          own := own.push (ci.name, mod, ci)
          ownNames := ownNames.insert ci.name
  -- Keep undumped copies too: a dumped user's imports may select one of them.
  let mut copies : NameMap (Array (Nat × ConstantInfo)) := {}
  for data in env.header.moduleData, i in [:env.header.moduleNames.size] do
    for ci in data.constants do
      if ownNames.contains ci.name then
        copies := copies.insert ci.name (((copies.find? ci.name).getD #[]).push (i, ci))
  -- Only duplicate-owning modules need visibility tracking, not the whole transitive import DAG.
  let relevant : Std.HashSet Nat := copies.foldl (init := {}) fun s _ cs =>
    if cs.size > 1 then cs.foldl (fun s (i, _) => s.insert i) s else s
  let mut visible : Array (Array Nat) := #[]
  let mut indices : NameMap Nat := {}
  for mod in env.header.moduleNames, data in env.header.moduleData, i in [:env.header.moduleNames.size] do
    let mut imports : Array Nat := #[]
    let mut seen : Std.HashSet Nat := {}
    for imp in data.imports do
      if let some j := indices.find? imp.module then
        for k in (visible[j]!).push j do
          if relevant.contains k && !seen.contains k then
            imports := imports.push k
            seen := seen.insert k
    visible := visible.push imports
    indices := indices.insert mod i
  let cache ← IO.mkRef ({} : Std.HashMap (Nat × Name) NameSet)
  -- internal theorems: proofs, compared neither as constants nor inside a compared expression (their
  -- axioms still count, through `ownAxioms`); a merged one whose copies' axioms differ is still seeded
  let irr : NameSet := own.foldl (init := {}) fun acc (n, _, ci) =>
    if n.isInternalDetail && ci matches .thmInfo _ then acc.insert n else acc
  -- scope: the public names and the merged names whose copies' axioms differ, then everything a compared
  -- type or value refers to, then (until nothing changes) the field defaults and `partial` bodies whose
  -- owner is compared: a child's override `B.x._default` of an inherited field `A.x` has no constant `B.x`
  -- to refer to it, so it goes by its structure `B`; a `Prop` field's default (`S.h` a theorem) is a proof.
  let mut scope : NameMap String := {}
  let mut todo : Array Name := #[]
  for (n, _, _) in own do
    let cs := (copies.find? n).getD #[]
    let differ ← if cs.size ≤ 1 then pure false else do
      let sets ← cs.mapM fun (i, _) => ownAxioms env copies visible cache i n
      pure (sets.any fun t => t.toList.map toString != sets[0]!.toList.map toString)
    if !n.isInternalDetail || differ then
      scope := scope.insert n (if n.isInternalDetail then "reached" else "root")
      todo := todo.push n
  let owner (n : Name) : Option Name := match n with
    | .str field "_default" => if isPropField env field then none else some field.getPrefix
    | .str p "_unsafe_rec" => some p
    | _ => none
  repeat
    while todo.size > 0 do
      let n := todo.back!
      todo := todo.pop
      let some ci := env.find? n | continue
      for d in deps env ci do
        if ownNames.contains d && !irr.contains d && !scope.contains d then
          scope := scope.insert d "reached"
          todo := todo.push d
    for (n, _, _) in own do
      if let some o := owner n then
        if scope.contains o && !scope.contains n then
          scope := scope.insert n "reached"
          todo := todo.push n
    if todo.isEmpty then break
  let mut lines : Array String := #[]
  for (n, mod, ci) in own do
    let cs := ((copies.find? n).getD #[]).filter fun (i, _) =>
      roots.any (·.isPrefixOf env.header.moduleNames[i]!)
    let axs ← cs.mapM fun (i, _) => do
      let s := ",".intercalate (((← ownAxioms env copies visible cache i n).toArray.map (toString ∘ m)).qsort (· < ·)).toList
      return s
    let axText := if cs.size > 1 then
        ";".intercalate ((cs.zip axs |>.map fun ((i, _), s) =>
          s!"{m env.header.moduleNames[i]!}:{s}").qsort (· < ·)).toList
      else axs[0]!
    -- the default tactic of a `Prop` field (`S.f._autoParam`, syntax) is a proof script
    let v := match n with
      | .str field "_autoParam" => if isPropField env field then "-" else value m irr ci
      | _ => value m irr ci
    lines := lines.push <| "\t".intercalate [toString (m n), toString (m mod), kind ci, names id ci.levelParams,
      h m irr ci.type, v, safety ci, axText,
      (scope.find? n).getD "-"]
  IO.FS.writeFile out ("# const-dump-format 2\n" ++ "\n".intercalate (lines.qsort (· < ·)).toList ++ "\n")
  let merged := own.filter fun (n, _, _) => ((copies.find? n).getD #[]).size > 1
  IO.println s!"{lines.size} constants, {scope.size} compared, {merged.size} declared in several modules"
  return 0
