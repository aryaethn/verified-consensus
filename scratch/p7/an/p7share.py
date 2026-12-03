import json, collections
import decls as X, rows as R, p7
DS=X.DS
deps=json.load(open('../through-deps.json'))
short=lambda n:n.split('.')[-1]
F={'callOK_from','ac_projection','event_order','sync_projection','row_provenance','conditional_viability',
   'attest_some','attest_none','tick_of_attest','tick_proposal_call','projAC_state','own_accept','cutChain_run',
   'eventOK','gInv_nodeStep','gInv_step','gInv_exists','call_in_group','blockCall_cases','before_tick','accept_facts'}
Q={'acRelayAt','acCatchAt'}
union=set.union(*[R.ROWS[r] for r in R.ROW_ROOT])
def share(bad, scope):
    T=[n for n in deps if n in scope]
    ok=[n for n in T if not any(short(e) in bad for e in deps[n])]
    return X.lines(ok), X.lines(T), len(ok), len(T)
lib=set(DS)
for name,bad in [('F',F),('F+Q',F|Q)]:
    for sc,s in [('rows',union),('library',lib)]:
        a,b,c,d=share(bad,s); print(name,sc,f'{a}/{b} lines = {100*a/b:.0f}%  ({c}/{d} decls)')
# what blocks most
cnt=collections.Counter()
for n in deps:
    bad=[short(e) for e in deps[n] if short(e) in F]
    if bad and n in union:
        for b in bad: cnt[b]+=X.lines([n])
print(cnt.most_common())
# without attest_some/attest_none (restated) 
a,b,c,d=share(F-{'attest_some','attest_none'},union); print('if attest_* restate ok', a,b, f'{100*a/b:.0f}%')

G='Consensus.Goldilocks.RunTrace.'
GROUPV={G+x for x in ('GroupAt','InGroup','TickAt','SignTickAt','AllTicksSign','OwnPublicationAt','SignCalendarAt')}
ok=[n for n in deps if n in union and not any(short(e) in F for e in deps[n])]
grp=[n for n in ok if X.stmt_closure(n) & GROUPV]
print('ok decls whose statement reaches group vocabulary', len(grp), X.lines(grp))
for n in sorted(grp): print('  ', X.lines([n]), short(n), sorted(short(k) for k in X.stmt_closure(n)&GROUPV), DS[n].mod.split('.')[-1])
print('ok list:')
for n in sorted(ok, key=lambda n:-X.lines([n])): print('  ',X.lines([n]), short(n), DS[n].mod.replace('ConsensusLean.Instances.Goldilocks.','G.').replace('ConsensusLean.ProtocolBlocks.','PB.'))
