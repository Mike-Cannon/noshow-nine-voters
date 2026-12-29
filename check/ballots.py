# Sampled check on ballots (not exhaustive). Random 8-ballot profiles and their 1- to 7-ballot prefixes; every single abstention tested.
# The number of profiles is fixed, so a given seed always gives the same counts.
# usage: python ballots.py rule_n8.txt SEED
import random,sys
from itertools import permutations,combinations
A=range(5); pairs=list(combinations(A,2)); perms=list(permutations(A)); r=random.Random(int(sys.argv[2])); T={}
for l in open(sys.argv[1]):
    q=tuple(map(int,l.split())); T[q[:10]]=q[10]
def margins(b): return {(x,y):sum(1 if v.index(x)<v.index(y) else -1 for v in b) for x in A for y in A if x!=y}
def rule(b):
    m=margins(b)
    for s in perms:            # least permutation whose relabelling is a listed class
        inv=[s.index(i) for i in A]; key=tuple(m[inv[x],inv[y]] for x,y in pairs)
        if key in T: return inv[T[key]]
    raise SystemExit('profile not covered')
def cw(b):
    m=margins(b)
    for x in A:
        if all(m[x,y]>0 for y in A if y!=x): return x
n=c=j=0
def need(ok,*why):
    if not ok: raise SystemExit('BALLOT CHECK FAILED: '+repr(why))
for _ in range(15000):
    pool=[list(p) for p in r.sample(perms,r.choice([3,4,5,8]))]; P=[r.choice(pool) for v in range(8)]
    for size in range(8,0,-1):
        b=P[:size]; w=rule(b); n+=1; C=cw(b)
        if C is not None: c+=1; need(C==w,'condorcet',b)
        for i in range(size if size>1 else 0):
            u=rule(b[:i]+b[i+1:]); j+=1; need(b[i].index(w)<=b[i].index(u),'no-show',b,i)
print('electorates of 1-8 voters',n,'with Condorcet winner',c,'abstentions tested',j,'violations 0')
