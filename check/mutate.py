# Writes five damaged copies of the rule; verify must reject each one.
import sys, numpy as np
a = np.loadtxt(sys.argv[1], dtype=np.int64); M = a[:, :10]; out = sys.argv[2] + '/bad_%s.txt'
P = [(i, j) for i in range(5) for j in range(i + 1, 5)]; cw = np.zeros(len(a), bool)
for x in range(5): cw |= np.all([M[:, t] > 0 if i == x else M[:, t] < 0 for t, (i, j) in enumerate(P) if x in (i, j)], 0)
def save(name, b): np.savetxt(out % name, b, fmt='%d')
def change(i, col, val): b = a.copy(); b[i, col] = val; return b
i = np.flatnonzero(~cw)[1000]; save('open', change(i, 10, (a[i, 10] + 1) % 5))
i = np.flatnonzero(cw)[5000]; save('condorcet', change(i, 10, (a[i, 10] + 1) % 5))
save('delete', np.delete(a, 900000, 0)); save('parity', change(5000, 3, a[5000, 3] + 1)); save('winner', change(5000, 10, 7))
