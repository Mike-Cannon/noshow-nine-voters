"""Complete check of Eckersley's Lemma 6 (six alternatives). usage: python lemma6.py eckersley_lotteries.tsv

The auxiliary rule h depends only on the signs of the margins. Odd number of voters: the Condorcet winner, or else the
listed lottery for the tournament. Even: uniform on the weak Condorcet set, or on all six if that set is empty.
By relabelling, the joining ballot is abcdef. An even margin e and the odd margin e+1 or e-1 have the same sign unless
e = 0, so an even sign pattern (3^15 of them) fixes the odd tournament on the other side. All 2 * 3^15 transitions are
visited. Required: no prefix loss if either side has a strict Condorcet winner, and a loss of at most 2/5 otherwise.
"""
import sys, itertools, numpy as np
def fail(s): print('LEMMA 6 CHECK FAILED:', s); sys.exit(1)
rows = [list(map(int, l.split())) for l in open(sys.argv[1])]; prs = list(itertools.combinations(range(6), 2))
Z = np.full((1 << 15, 6), -1, np.int8); CW = np.zeros(1 << 15, bool)
for r in rows:
    w = r[1:]; B = [[0] * 6 for _ in range(6)]
    if len(w) != 6 or sum(w) != 60 or min(w) < 0: fail('not a lottery')
    for i, (a, b) in enumerate(prs):
        if r[0] >> i & 1: B[a][b] = 1
        else: B[b][a] = 1
    top = [a for a in range(6) if sum(B[a]) == 5]
    if top and w[top[0]] != 60: fail('Condorcet winner not elected')
    for p in itertools.permutations(range(6)):
        k = sum(1 << i for i, (a, b) in enumerate(prs) if B[p[a]][p[b]]); v = [w[x] for x in p]
        if Z[k, 0] >= 0 and list(Z[k]) != v: fail('two lotteries for one tournament')
        Z[k] = v; CW[k] = bool(top)
if (Z[:, 0] < 0).any(): fail('tournament missing')
print(len(rows), 'lotteries cover all', len(Z), 'labelled tournaments')
seen = 0; nearcw = 0; worst = 0; worstcw = 0; step = 3 ** 12
for lo in range(0, 3 ** 15, step):
    q = np.arange(lo, lo + step); weak = np.ones((step, 6), bool); strict = np.ones((step, 6), bool)
    up = np.zeros(step, np.int64); down = np.zeros(step, np.int64)
    for i, (a, b) in enumerate(prs):
        s = q % 3; q = q // 3                          # 0: b ahead, 1: tie, 2: a ahead
        weak[:, a] &= s >= 1; weak[:, b] &= s <= 1; strict[:, a] &= s == 2; strict[:, b] &= s == 0
        up |= (s >= 1).astype(np.int64) << i           # voter joins the even side: a tie goes to a
        down |= (s == 2).astype(np.int64) << i         # voter joined the odd side to reach a tie: a was behind
    c = weak.sum(1); even = np.where((c > 0)[:, None], weak * (60 // np.maximum(c, 1))[:, None], 10); cs = strict.any(1)
    for odd, src, dst in ((up, even, Z[up]), (down, Z[down], even)):
        loss = (np.cumsum(src, 1, dtype=np.int64) - np.cumsum(dst, 1, dtype=np.int64)).max(1); e = cs | CW[odd]
        worst = max(worst, loss.max()); worstcw = max(worstcw, loss[e].max()); seen += step; nearcw += int(e.sum())
print('transitions', seen, 'of which', nearcw, 'have a strict Condorcet winner on either side')
print('largest prefix loss', int(worst), '/ 60 | on those with a strict Condorcet winner', int(worstcw), '/ 60')
if worst > 24 or worstcw > 0: fail('loss too large')
print('Lemma 6 confirmed: loss at most 2/5, and none next to a strict Condorcet winner')
