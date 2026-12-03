import csv,sys,collections
BAD={'LocalRun.grouped','LocalRun.cutLaw','LocalRun.wire','LocalRun.phase_order','LocalRun.tick_public','LocalRun.msg_unforgeable','LocalRun.block_unforgeable','Service.message','Service.block'}
RUNTY={'LocalRun','ACRun','ACHealing','Premises','Service'}
groups={'Network':'Growing.Obligations.Network','HealingRounds/Leaves':'Generic.Healing','Kernel':'Growing.Healing.Kernel','Frontier':'Growing.Healing.Frontier','Window':'Growing.Healing.Window','Healing/Cut':'Healing.Cut','Outage':'Growing.Outage','CommitteeFaults':'Growing.Healing.CommitteeFaults'}
rows=[l.rstrip('\n').split('\t') for l in open(__import__('os').path.join(__import__('os').path.dirname(__file__),'deps.tsv')) if l.strip()]
def grp(m):
    m=m.replace('ConsensusLean.Instances.Goldilocks.Lemmas.','')
    for g,p in groups.items():
        if m.startswith(p): return g
    return '?'
stats=collections.defaultdict(lambda: collections.Counter())
badc=collections.Counter(); badl=collections.Counter()
def goldspec(acs):
    out=[]
    for c in acs.split(','):
        if not c: continue
        if c.startswith('Consensus.Goldilocks.AC.ACParams') or c in ('Consensus.Goldilocks.AC.gbar','Consensus.Goldilocks.AC.CommitteeDict','Consensus.Goldilocks.AC.CommitteeDict.committee'): continue
        out.append(c)
    return out
for acs,m,n,vis,lines,fs,gl,prem in rows:
    gl = gl or ','.join(goldspec(acs))
    lines=int(lines); fs=set(f for f in fs.split(',') if f); prem=set(p for p in prem.split(',') if p)
    g=grp(m)
    bad=fs&BAD
    if gl: cat='R-gold'
    elif bad: cat='R-proof'
    elif fs or (prem&RUNTY): cat='S-sig'
    else: cat='U'
    for k in (g,'ALL'):
        stats[k][cat+'#']+=1; stats[k][cat+'L']+=lines
        if vis=='public' and n.split('.')[-1] not in ('casesOn','recOn','rec','mk','noConfusion'):
            stats[k][cat+'#pub']+=1
    if cat=='R-proof':
        for b in bad: badc[b]+=1; badl[b]+=lines
cats=['U','S-sig','R-proof','R-gold']
print('group'.ljust(22),'  '.join(f'{c}:#/lines' for c in cats),'  share U | U+S (lines)')
for k in list(groups)+['ALL']:
    s=stats[k]; tot=sum(s[c+'L'] for c in cats) or 1
    print(k.ljust(22),'  '.join(f"{s[c+'#']}/{s[c+'L']}" for c in cats), f"  {100*s['UL']/tot:.0f}% | {100*(s['UL']+s['S-sigL'])/tot:.0f}%")
print('\nbad field among R-proof decls: count / lines')
for b,c in badc.most_common(): print(f'  {b}: {c} / {badl[b]}')
