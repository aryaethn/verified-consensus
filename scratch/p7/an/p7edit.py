"""Scratch transformation for the P7 compile measurement (never pushed).

step0: replace the 7 false LocalRun fields (Node and Growing) by `cutLawFG`; T entries get `sorry`
proofs, F entries are deleted.
iterate: parse a lake log, delete every declaration that has an error, record it.
"""
import os, re, sys, json
ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), '..', '..', '..'))
sys.path.insert(0, os.path.dirname(__file__))

F = {'callOK_from', 'ac_projection', 'event_order', 'sync_projection', 'row_provenance', 'conditional_viability',
     'attest_some', 'attest_none', 'tick_of_attest', 'tick_proposal_call', 'projAC_state', 'own_accept', 'cutChain_run',
     'eventOK', 'gInv_nodeStep', 'gInv_step', 'gInv_exists', 'call_in_group', 'blockCall_cases', 'before_tick',
     'accept_facts'}

def path_of(mod): return os.path.join(ROOT, mod.replace('.', '/') + '.lean')

CMD = re.compile(r'^(?:@\[|/--|private |protected |noncomputable |theorem |lemma |def |abbrev |instance |structure |'
                 r'inductive |class |namespace\b|section\b|end\b|variable\b|open |set_option |attribute |example |'
                 r'#|/-!|-- |universe |omit |include |public |@\[expose|local |scoped |irreducible_def |mutual|alias )')
DECL = re.compile(r'^(?:@\[[^\]]*\]\s*)*(?:private |protected |noncomputable |partial |unsafe )*'
                  r'(theorem|lemma|def|abbrev|instance|structure|inductive|class|example|irreducible_def|alias)\b')

def blocks(lines):
    """(start, end, name) of each top-level declaration (0-based, end exclusive), docstring and attributes
    included."""
    out = []
    n = len(lines)
    i = 0
    while i < n:
        l = lines[i]
        if l.startswith('/--') or l.startswith('@[') or DECL.match(l):
            s = i
            # docstring / attributes before the keyword
            j = i
            if l.startswith('/--'):
                while j < n and '-/' not in lines[j]: j += 1
                j += 1
            while j < n and lines[j].startswith('@[') and not DECL.match(lines[j]): j += 1
            if j >= n or not DECL.match(lines[j]):
                i = j if j > i else i + 1
                continue
            m = re.search(r'(theorem|lemma|def|abbrev|instance|structure|inductive|class|example|alias)\s+([^\s:({\[]+)',
                          lines[j])
            name = m.group(2) if m else '?'
            k = j + 1
            while k < n and not (lines[k] and not lines[k][0].isspace() and CMD.match(lines[k])) :
                k += 1
            out.append((s, k, name))
            i = k
        else:
            i += 1
    return out

def edit_file(path, fn):
    src = open(path).read().split('\n')
    new = fn(src)
    open(path, 'w').write('\n'.join(new))

VARIANT = os.environ.get('P7_VARIANT', 'A')
if VARIANT in ('B', 'C'):
    # attest_some / attest_none stay, restated without the AC conjunct
    F = F - {'attest_some', 'attest_none'}

def restate():
    lf = path_of('ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.LocalFacts')
    t = open(lf).read()
    a = '      (tr.post k).fg = (tr.state y k).fg ∧ (tr.post k).ac = (tr.state y k).ac := by sorry'
    b = ('    (tr.state y k).fg.attest (tr.state y k).record y C = none ∧ tr.post k = tr.state y k'
         ' := by sorry')
    assert a in t and b in t
    t = t.replace(a, '      (tr.post k).fg = (tr.state y k).fg := by sorry')
    t = t.replace(b, '''    (tr.state y k).fg.attest (tr.state y k).record y C = none ∧
      (tr.post k).fg = (tr.state y k).fg ∧ (tr.post k).record = (tr.state y k).record := by sorry''')
    open(lf, 'w').write(t)
    if VARIANT == 'C':
        # signed_before_attest becomes a RunCore obligation: statement kept, proof supplied by the adapter
        p = path_of('ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Cut.Run')
        t = open(p).read()
        i = t.index('theorem signed_before_attest'); j = t.index(':= by', i)
        end = j + re.search(r'\n(?=\S)', t[j:]).start()
        open(p, 'w').write(t[:j] + ':= by sorry' + t[end:])

def step0():
    import decls as X, p7
    DS = X.DS
    # 1. the structures
    nm = path_of('ConsensusLean.Instances.Goldilocks.Milestones.Spec.Run.Model')
    s = open(nm).read()
    cutfg = '''/-- **P7 scratch.** The cut law without the AC post-state: an AC cut runs with the frame
`fg_to_ac(Σ)`, emits what the AC step emits and changes neither `Σ` nor `Λ`; an FG cut executes its
FG call on `(Σ, Λ)`; the AC state after any cut is unconstrained (side writes). -/
def CutStepFG {A : NodeAC P} (self : Fin P.n) (t : Time) (st : NodeState A) : Cut A → NodeState A → Prop
  | .ac ℓ, st' =>
      ℓ.frame = frame st ∧ (A.step self st.ac ℓ.frame t ℓ.call).2 = ℓ.emits ∧
        st'.fg = st.fg ∧ st'.record = st.record
  | .fg (.block B true), st' =>
      B.slot ≤ P.slotOf t ∧ st.fg.onBlock B = some st'.fg ∧ st'.record = st.record
  | .fg (.block B false), st' => st.fg.onBlock B = none ∧ st'.fg = st.fg ∧ st'.record = st.record
  | .fg (.attestation a), st' => st'.fg = st.fg.onAttestation a ∧ st'.record = st.record
  | .fg (.attest C none), st' =>
      st.fg.attest st.record self C = none ∧ st'.fg = st.fg ∧ st'.record = st.record
  | .fg (.attest C (some a)), st' =>
      st.fg.attest st.record self C = some (a, st'.record) ∧ st'.fg = st.fg

'''
    s = s.replace('/-- **A run of the node** (claims', cutfg + '/-- **A run of the node** (claims', 1)
    s = drop_fields(s, 'structure LocalRun', node=True)
    open(nm, 'w').write(s)
    gm = path_of('ConsensusLean.Instances.Goldilocks.Milestones.Spec.Run.Growing.Model')
    s = open(gm).read()
    s = drop_fields(s, 'structure LocalRun', node=False)
    open(gm, 'w').write(s)
    # 2. entries
    log = {'sorry': [], 'deleted': []}
    byfile = {}
    for n in p7.entry:
        d = DS[n]
        byfile.setdefault(d.mod, []).append((d.s, d.e, n))
    for mod, items in byfile.items():
        p = path_of(mod)
        lines = open(p).read().split('\n')
        bl = blocks(lines)
        for s0, e0, n in sorted(items, reverse=True):
            short = n.split('.')[-1]
            b = next((b for b in bl if b[0] <= s0 - 1 < b[1]), None)
            assert b, (n, s0)
            if short in F:
                del lines[b[0]:b[1]]
                log['deleted'].append(n)
            else:
                body = lines[s0 - 1:b[1]]
                txt = '\n'.join(body)
                for pat in (':= by', ' where\n', ' :=\n', ' := '):
                    k = txt.find(pat)
                    if k >= 0: break
                assert k >= 0, n
                rest = '\n'.join(lines[b[1]:])
                head = txt[:k] + ' := by sorry'
                lines[s0 - 1:b[1]] = head.split('\n') + ['']
                log['sorry'].append(n)
        open(p, 'w').write('\n'.join(lines))
    if VARIANT in ('B', 'C'): restate()
    json.dump(log, open(os.path.join(ROOT, '.amp/in/p7-step0.json'), 'w'), indent=1)
    print(len(log['sorry']), 'sorry', len(log['deleted']), 'deleted')

FALSE = ['grouped', 'cutLaw', 'wire', 'phase_order', 'tick_public', 'msg_unforgeable']

def drop_fields(s, anchor, node):
    a = s.index(anchor)
    head, body = s[:a], s[a:]
    lines = body.split('\n')
    out = []
    i = 0
    field = re.compile(r'^  (\w+) :')
    while i < len(lines):
        l = lines[i]
        # a field: its docstring lines, then `  name :` and continuation lines (4+ spaces)
        if l.startswith('  /--'):
            j = i
            while '-/' not in lines[j]: j += 1
            k = j + 1
            m = field.match(lines[k]) if k < len(lines) else None
            if m:
                e = k + 1
                while e < len(lines) and lines[e].startswith('    '): e += 1
                if m.group(1) in FALSE:
                    if m.group(1) == 'cutLaw':
                        if node:
                            out += ['  /-- P7 scratch: the cut law without the AC post-state (`CutStepFG`). -/',
                                    '  cutLawFG : ∀ y ∈ H, ∀ i c, tr.CallAt y i c → '
                                    'CutStepFG y (tr.time i) (tr.state y i) c (tr.post i)']
                        else:
                            out += ['  /-- P7 scratch: the cut law without the AC post-state (`CutStepFG`). -/',
                                    '  cutLawFG : ∀ y i c, tr.CallAt y i c → y ∈ H (tr.time i) →',
                                    '    Node.CutStepFG y (tr.time i) (tr.state y i) c (tr.post i)']
                    i = e
                    continue
                out += lines[i:e]
                i = e
                continue
        out.append(l)
        i += 1
    return head + '\n'.join(out)

ERR = re.compile(r'error: (?:\./)*([^:\s]+\.lean):(\d+):(\d+):')

def iterate(logpath):
    txt = open(logpath).read()
    hits = {}
    for m in ERR.finditer(txt):
        p = os.path.join(ROOT, m.group(1))
        hits.setdefault(p, set()).add(int(m.group(2)))
    rec = os.path.join(ROOT, '.amp/in/p7-deleted.tsv')
    h = open(rec, 'a')
    nd = 0
    for p, ls in hits.items():
        if p.endswith(('Spec/Run/Model.lean', 'Spec/Run/Growing/Model.lean')):
            print('ERROR in the run model, stop:', p, sorted(ls)); sys.exit(2)
        lines = open(p).read().split('\n')
        bl = blocks(lines)
        kill = set()
        for ln in ls:
            b = next((b for b in bl if b[0] <= ln - 1 < b[1]), None)
            if b: kill.add(b)
            else: print('no block for', p, ln, lines[ln - 1][:80])
        for b in sorted(kill, reverse=True):
            h.write(f"{os.path.relpath(p, ROOT)}\t{b[2]}\t{b[1]-b[0]}\n")
            del lines[b[0]:b[1]]
            nd += 1
        open(p, 'w').write('\n'.join(lines))
    print('deleted', nd, 'in', len(hits), 'files')

if __name__ == '__main__':
    if sys.argv[1] == 'step0': step0()
    else: iterate(sys.argv[2])
