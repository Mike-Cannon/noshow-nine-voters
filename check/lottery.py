"""Exact check of a weighted lottery certificate D*delta + N*eps >= constant.

usage: python lottery.py sunil PROFILES.tsv      8*delta + 29*eps >= 1, five candidates, nine voters
       python lottery.py eckersley PROFILES.tsv  6*delta + 21*eps >= 1, six candidates, eight voters (Eckersley, Theorem 1)

For an addition s -> b with ballot r and prefix B of r:  p_s(B) - p_b(B) <= eps.
At a profile with strict Condorcet winner c:             1 - p(c) <= delta.
Adding these, the left side is D + sum of h[i][a]*p_i(a) >= D + sum over i of min_a h[i][a].
"""
import os, sys
data = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'data')
load = lambda f: [l.rstrip('\n').split('\t') for l in open(f) if l.strip()]

def condorcet(p, A):
    b = [x for x in p if x != '-']
    for x in A:
        if all(2 * sum(q.index(x) < q.index(y) for q in b) > len(b) for y in A if y != x): return x

def need(ok, why):
    if not ok: sys.exit('CERTIFICATE FAILED: ' + why)

which = sys.argv[1]
if which == 'sunil':
    A = 'abcde'; R = load(sys.argv[2]); terms = []; target = (8, 29, 1); need(len(R) == 28 and all(len(p) == 9 for p in R), 'expected 28 profiles of 9 voters')
    for i, p in enumerate(R):
        for j, q in enumerate(R):
            diff = [k for k in range(9) if p[k] != q[k]]
            if len(diff) == 1 and p[diff[0]] == '-': terms.append((i, j, diff[0]))
    lengths = '4123322332313323244234142314'
    need(len(terms) == len(lengths) == 28, 'expected 28 additions')
    edges = [(i, j, v, int(k), 2 if (i, j) == (19, 21) else 1) for (i, j, v), k in zip(sorted(terms), lengths)]
    double = {19}
else:
    A = 'abcdef'; R = load(sys.argv[2]); edges = []; double = set(); target = (6, 21, 1); need(len(R) == 22 and all(len(p) == 8 for p in R), 'expected 22 profiles of 8 voters')
    for s, b, v, k, pre in load(os.path.join(data, 'eckersley_additions.tsv')):
        s, b, v, k = int(s) - 1, int(b) - 1, int(v) - 1, int(k)
        need(R[b][v][:k] == pre, 'a listed prefix does not match its ballot')
        edges.append((s, b, v, k, 1))
    need(len(edges) == 21, 'expected 21 additions')
for p in R: need(all(x == '-' or sorted(x) == sorted(A) for x in p) and any(x != '-' for x in p), 'a profile is empty or has an invalid ballot')
h = [dict.fromkeys(A, 0) for _ in R]; D = N = 0
for s, b, v, k, mult in edges:
    need(R[s][v] == '-' and R[b][v] != '-' and all(R[s][u] == R[b][u] for u in range(len(R[s])) if u != v), 'an addition changes more than one voter')
    N += mult
    for x in R[b][v][:k]: h[s][x] += mult; h[b][x] -= mult
for i, p in enumerate(R):
    c = condorcet(p, A)
    if c: mult = 2 if i in double else 1; D += mult; h[i][c] -= mult
for i, row in enumerate(h, 1):
    if '-v' in sys.argv: print(i, ' '.join(f'{x}:{row[x]:+d}' for x in A), 'min', min(row.values()))
total = D + sum(min(r.values()) for r in h)
print(f'{D}*delta + {N}*eps >= {total}')
need((D, N, total) == target, 'not the stated inequality')
