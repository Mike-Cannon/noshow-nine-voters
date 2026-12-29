# Rule table (text) -> the .npz layout read by verify_rule.py
import sys, numpy as np
a = np.loadtxt(sys.argv[1], dtype=np.int64) 
if a.ndim != 2 or a.shape[1]!=11 or np.any(a[:,:10]<-8) or np.any(a[:,:10]>8) or np.any(a[:,10]<0) or np.any(a[:,10]>4):
    raise ValueError("invalid text table")
k = ((a[:, :10] + 10) * 21 ** np.arange(10)).sum(1); o = np.argsort(k)
np.savez(sys.argv[2], states=k[o], g=a[o, 10].astype(np.int8))
with np.load(sys.argv[2],allow_pickle=False) as archive:
    expected=np.zeros(len(a),dtype=np.int64)
    for col in range(9,-1,-1): expected=21*expected+a[:,col]+10
    if not np.array_equal(expected,archive["states"]) or not np.array_equal(a[:,10],archive["g"]):
        raise ValueError("text and archive disagree")
print("Every key and winner agrees with the text rule")
