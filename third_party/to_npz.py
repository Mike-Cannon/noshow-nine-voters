# Rule table (text) -> the .npz layout read by verify_rule.py
import sys, numpy as np
a = np.loadtxt(sys.argv[1], dtype=np.int64); k = ((a[:, :10] + 10) * 21 ** np.arange(10)).sum(1); o = np.argsort(k)
np.savez(sys.argv[2], states=k[o], g=a[o, 10].astype(np.int8))
