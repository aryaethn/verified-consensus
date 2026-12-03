import json, collections, os
import decls as X, rows as R, p7
DS=X.DS
deps=json.load(open('../through-deps.json'))
short=lambda n:n.split('.')[-1]
dele=collections.defaultdict(set)
for l in open('../p7-deleted.tsv'):
    p,n,_=l.rstrip('\n').split('\t')
    dele[p[:-5].replace('/','.')].add(n.split('.')[-1])
step0=json.load(open('../p7-step0.json'))
F0={n for n in step0['deleted']}
union=set.union(*[R.ROWS[r] for r in R.ROW_ROOT])
def gone(n): return short(n) in dele[DS[n].mod]
res={}
for scope,S in [('rows',union),('library',set(DS))]:
    T=[n for n in p7.through if n in S]
    ok=[n for n in T if not gone(n)]
    print(scope,'through compile unchanged:',f'{X.lines(ok)}/{X.lines(T)} lines = {100*X.lines(ok)/X.lines(T):.1f}%',f'({len(ok)}/{len(T)} decls)')
    res[scope]=(ok,T)
# blocked total (entries + through) view
Eall=[n for n in p7.entry if n in union]
print('entries in rows', len(Eall), X.lines(Eall), 'of which deleted (F):', X.lines([n for n in Eall if n in F0]))
# compare with graph prediction
import p7share  # prints
