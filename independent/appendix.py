"""Verify the typeset source directly, without the release checker or TSV."""
from pathlib import Path
from itertools import combinations
import re
if not __debug__: raise RuntimeError("Enable assertions")
t=next(Path(__file__).resolve().parents[1].glob('paper/*.tex')).read_text().split(r'\appendix')[1]
A='abcde'
P={}; domains={}; edges=[]; H={}; D=N=0
for line in t.splitlines():
    if not re.match(r'\d+ &',line):continue
    fields=[s.strip() for s in re.sub(r'\\texttt\{(\w+)\}',r'\1',line.strip('\\ ')).split('&')]
    if len(fields)==16:
        for k in range(0,16,4):
            i,j,v,B=fields[k:k+4]
            edges.append((int(i),int(j),int(v)-1,B))
        continue
    assert len(fields)==11
    i=int(fields[0]); P[i]=fields[1:-1]
    votes=[r for r in P[i] if r!='--']
    assert votes and all(sorted(r)==list(A) for r in votes)
    wins=[a for a in A if all(sum(1 if r.index(a)<r.index(b) else -1 for r in votes)>0 for b in A if b!=a)]
    assert (wins or ['--'])==fields[-1:]
    H[i]=dict.fromkeys(A,0)
    if wins:
        D+=1+(i==20); H[i][wins[0]]-=1+(i==20)
    domains[i]=[tuple(wins)] if wins else [s for n in range(1,6) for s in combinations(A,n)]
data=Path(__file__).resolve().parents[1]/'data'
assert [list(map(lambda x: x.replace('--','-'),P[i])) for i in range(1,29)]==[l.split() for l in (data/'sunil_labelled_9.tsv').read_text().splitlines()]
assert sorted((i,j,v+1,len(B),B) for i,j,v,B in edges)==[(*map(int,r[:4]),r[4]) for r in (l.split() for l in (data/'sunil_additions.tsv').read_text().splitlines())]
assert set(P)==set(range(1,29)) and len(set(edges))==len(edges)==28
for i,j,v,B in edges:
    assert 0<=v<9 and P[i][v]=='--' and P[j][v].startswith(B) and 0<len(B)<5
    assert [k for k in range(9) if P[i][k]!=P[j][k]]==[v]
    m=1+((i,j)==(20,22));N+=m
    for a in B:H[i][a]+=m;H[j][a]-=m
mins=[min(h.values()) for h in H.values()]
print('minima',mins,'sum',sum(mins))
assert (D,N,D+sum(mins))==(8,29,1)
print('8 delta + 29 epsilon >= 1. Deterministic special case impossible.')
# Test actual sets, retaining only sets with a compatible neighbor.
for single in [True,False]:
    d={i:[s for s in domains[i] if not single or len(s)==1] for i in P}
    changed=True
    while changed and all(d.values()):
        changed=False
        for i,j,v,_ in edges:
            r=P[j][v]
            def endpoints(s):
                ranks=list(map(r.index,s))
                return min(ranks),max(ranks)
            ok=[(x,y) for x in d[i] for y in d[j] if all(a>=b for a,b in zip(endpoints(x),endpoints(y)))]
            if not ok:print('singleton' if single else 'all sets','incompatible edge',i,j)
            for k,side in [(i,0),(j,1)]:
                keep={p[side] for p in ok}
                if len(keep)<len(d[k]):changed=True;d[k]=sorted(keep)
            if not ok:break
    assert not all(d.values())
print('PASS')
