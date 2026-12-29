"""Check the 30-profile tree of Section 4 and the four-voter example for Black's rule in Section 5.

Reads only the two five-alternative TSV files. Constraint propagation decides
satisfiability here because the additions form a tree.
"""
from pathlib import Path
if not __debug__: raise RuntimeError("Enable assertions")
A = 'abcde'
data = Path(__file__).resolve().parents[1] / 'data'
load = lambda name: [l.split() for l in (data / name).read_text().splitlines()]

def condorcet(profile):
    b = [r for r in profile if r != '-']
    for x in A:
        if all(2 * sum(r.index(x) < r.index(y) for r in b) > len(b) for y in A if y != x): return x

P = dict(enumerate(load('sunil_labelled_9.tsv'), 1))
E = [(int(s), int(b), int(v), B) for s, b, v, _, B in load('sunil_additions.tsv')]
assert len(P) == len(E) == 28

def cycles(edges):
    """Number of components and of independent cycles."""
    root = {i: i for i in P}; extra = 0
    def find(x):
        while root[x] != x: x = root[x]
        return x
    for s, b, *_ in edges:
        x, y = find(s), find(b); extra += x == y; root[x] = y
    return len({find(i) for i in P}), extra

assert cycles(E) == (1, 1)
for new, old in ((29, 20), (30, 22)):
    q = list(P[old]); q[2], q[8] = q[8], q[2]; P[new] = q
E = [e for e in E if e[:2] != (21, 22)] + [(21, 30, 3, 'd'), (29, 30, 4, 'ceab')]
assert len({tuple(p) for p in P.values()}) == 30 and len(E) == 29 and cycles(E) == (1, 0)
for s, b, v, B in E:
    assert [k for k in range(9) if P[s][k] != P[b][k]] == [v - 1]
    assert P[s][v - 1] == '-' and P[b][v - 1].startswith(B) and 0 < len(B) < 5
assert P[21][2] == P[29][3] == '-' and P[30][2] == 'dcbea' and P[30][3] == 'ceabd'
W = {i: c for i, p in P.items() if (c := condorcet(p))}
assert len(W) == 8 and W[29] == 'b'

def satisfiable(edges, winners):
    D = {i: set(winners.get(i, A)) for i in P}; changed = True
    while changed:
        changed = False
        for s, b, v, _ in edges:
            rank = P[b][v - 1].index
            old = {x for x in D[s] if any(rank(y) <= rank(x) for y in D[b])}
            new = {y for y in D[b] if any(rank(y) <= rank(x) for x in D[s])}
            if old != D[s] or new != D[b]: D[s], D[b] = old, new; changed = True
    return all(D.values())

assert not satisfiable(E, W)
assert all(satisfiable([f for f in E if f != e], W) for e in E)
assert all(satisfiable(E, {i: c for i, c in W.items() if i != j}) for j in W)
# The same tree by coefficients, each condition once.
h = {i: dict.fromkeys(A, 0) for i in P}
for s, b, _, B in E:
    for x in B: h[s][x] += 1; h[b][x] -= 1
for i, c in W.items(): h[i][c] -= 1
assert len(W) + sum(min(r.values()) for r in h.values()) == 1
print('tree: 30 profiles, 29 additions, 8 Condorcet winners; infeasible, and feasible after any one of 37 deletions')

before = ['bcade', 'bcade', 'cadeb']; after = before + ['abcde']
score = {x: sum(4 - r.index(x) for r in after) for x in A}
assert condorcet(before) == 'b' and condorcet(after) is None
assert score == dict(a=11, b=11, c=12, d=5, e=1)
print("Black's rule, four voters: the winner changes from b to c when abcde joins")
print('PASS')
