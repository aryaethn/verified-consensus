import collections
import decls as X, classify as C, p7, rows as R
DS=X.DS
E=set(p7.entry); T=set(p7.through)
union=set.union(*[R.ROWS[r] for r in R.ROW_ROOT])
def entry_deps(n):
    out=set(); seen=set(); st=[k for k in C.direct(n)]
    while st:
        m=st.pop()
        if m in seen or m not in DS: continue
        seen.add(m)
        if m in E: out.add(m); continue
        if m==n: continue
        st.extend(C.direct(m))
    return out
deps={n:entry_deps(n) for n in T}
short=lambda n:n.split('.')[-1]
gate=collections.Counter(); sole=collections.Counter()
for n in T:
    for e in deps[n]: gate[e]+=X.lines([n])
    if len(deps[n])==1: sole[next(iter(deps[n]))]+=X.lines([n])
for e,v in gate.most_common(): print(v, sole[e], short(e), DS[e].mod.split('.')[-2:])
import json
json.dump({n:sorted(deps[n]) for n in T}, open('../through-deps.json','w'), indent=0)
