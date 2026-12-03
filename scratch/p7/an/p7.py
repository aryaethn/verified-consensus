"""P7: entry lemmas (use a false LocalRun field directly) and lemmas blocked only through them."""
import collections, sys
import decls as X, classify as C
DS = X.DS
FF = C.FALSE_FIELDS
LR = C.LR

def direct_false(n):
    out = set()
    for k in C.direct(n):
        for p in LR:
            if k.startswith(p) and k[len(p):] in FF: out.add(k[len(p):])
            if k.startswith(p) and k[len(p):] in ('casesOn', 'rec', 'recOn'): out.add('<cases>')
    return out

lib = [n for n, d in DS.items() if d.s and C.is_lemma_layer(n) and not C.layer(n).startswith('Instances.Epbs')]
blocked = [n for n in lib if C.sub(n) in ('ii/blocked', 'iii/blocked')]
entry = [n for n in blocked if direct_false(n)]
through = [n for n in blocked if not direct_false(n)]
if __name__ == '__main__':
    print('blocked', len(blocked), X.lines(blocked))
    print('entry', len(entry), X.lines(entry))
    print('through', len(through), X.lines(through))
    import rows as R
    union = set.union(*[R.ROWS[r] for r in R.ROW_ROOT])
    e = [n for n in entry if n in union]; t = [n for n in through if n in union]
    print('in rows: entry', len(e), X.lines(e), 'through', len(t), X.lines(t))
    fc = collections.Counter()
    for n in entry:
        for f in direct_false(n): fc[f] += 1
    print(fc)
    with open('../p7-entry.tsv', 'w') as h:
        for n in sorted(entry, key=lambda n: (DS[n].mod, DS[n].s)):
            d = DS[n]
            h.write(f"entry\t{n}\t{d.mod}\t{d.e-d.s+1}\t{','.join(sorted(direct_false(n)))}\t{int(n in union)}\n")
        for n in sorted(through, key=lambda n: (DS[n].mod, DS[n].s)):
            d = DS[n]
            h.write(f"through\t{n}\t{d.mod}\t{d.e-d.s+1}\t{','.join(sorted(C.lr_fields(n) & FF))}\t{int(n in union)}\n")
