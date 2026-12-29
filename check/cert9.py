# Independent check of Sunil's 28-profile nine-voter certificate (named voters): propagate from Condorcet + participation only.
# The two deletions are also exactly what optimistic (source side) and pessimistic (target side) participation allow for
# set-valued rules, so the same run excludes set-valued rules with both. Exit status 1 if there is no contradiction.
import sys
R=[l.rstrip('\n').split('\t') for l in open(sys.argv[1]) if l.strip()]
if not (len(R)==28 and all(len(r)==9 and any(x!='-' for x in r) for r in R)): sys.exit('INVALID CERTIFICATE: expected 28 nonempty profiles of 9 voters')
def cw(p):
    b=[x for x in p if x!='-']
    for x in 'abcde':
        if all(sum(q.index(x)<q.index(y) for q in b)*2>len(b) for y in 'abcde' if y!=x): return x
for r in R:
    for x in r:
        if x!='-' and sorted(x)!=list('abcde'): sys.exit('INVALID CERTIFICATE: not a ranking of abcde')
D=[set(cw(p) or 'abcde') for p in R]; print(len(R),'profiles; Condorcet winners',{i+1:cw(p) for i,p in enumerate(R) if cw(p)})
E=[(i,j,[k for k in range(9) if R[i][k]!=R[j][k]][0]) for i in range(len(R)) for j in range(len(R)) if sum(x!=y for x,y in zip(R[i],R[j]))==1 and any(x=='-' and y!='-' for x,y in zip(R[i],R[j]))]
print(len(E),'single-voter additions')
def close(D):
    D=[set(d) for d in D]; ch=True
    while ch:
        ch=False
        for i,j,k in E:
            v=R[j][k]
            a={x for x in D[i] if any(v.index(y)<=v.index(x) for y in D[j])}; b={y for y in D[j] if any(v.index(y)<=v.index(x) for x in D[i])}
            if a!=D[i] or b!=D[j]: D[i],D[j]=a,b; ch=True
        if any(not d for d in D): return None
    return D
def close1(D, side):              # the same with only one of the two deletions; reported for information
    D=[set(d) for d in D]
    while True:
        old=[set(d) for d in D]
        for i,j,k in E:
            v=R[j][k]
            if side=='optimistic': D[i]={x for x in D[i] if any(v.index(y)<=v.index(x) for y in D[j])}
            else: D[j]={y for y in D[j] if any(v.index(y)<=v.index(x) for x in D[i])}
        if any(not d for d in D): return None
        if D==old: return D
if close(D) is not None: print('nine-voter certificate: not settled by propagation'); sys.exit(1)
print('nine-voter certificate: CONTRADICTION confirmed')
for s in ('optimistic','pessimistic'): print(s,'deletions alone:','contradiction' if close1(D,s) is None else 'no contradiction from these profiles')
