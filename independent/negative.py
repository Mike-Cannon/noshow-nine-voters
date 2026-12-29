"""Validate the exact rule's ranges, then change its unanimous first choice."""
import lzma, tempfile, shutil, subprocess, sys
import numpy as np
from pathlib import Path
base=Path(__file__).resolve().parents[1]
if not __debug__: raise RuntimeError("Enable assertions")
with lzma.open(base/"data/rule_n8.txt.xz","rt") as f:
    a=np.loadtxt(f,dtype=np.int64)
assert a.shape==(1924233,11)
assert np.all((a[:,:10]>=-8)&(a[:,:10]<=8)) and np.all((a[:,10]>=0)&(a[:,10]<=4))
for line in (base/"data/eckersley_additions.tsv").read_text().splitlines():
    s,b,v,k,p=line.split()
    assert 1<=int(s)<=22 and 1<=int(b)<=22 and 1<=int(v)<=8 and 1<=int(k)==len(p)<=5
print("Actual table and six-candidate edge ranges valid.")
with tempfile.TemporaryDirectory() as tmp:
    f=Path(tmp)/"verify_rule.py"
    shutil.copyfile(base/"third_party"/f.name,f)
    keys=(a[:,:10]+10)@(21**np.arange(10))
    g=a[:,10].astype(np.int8)
    ix=np.flatnonzero((a[:,:10]==-1).all(axis=1))
    assert len(ix)==1 and g[ix[0]]==4
    g[ix[0]]=0
    np.savez(f.parent/"rule_n8.npz",states=keys,g=g)
    r=subprocess.run([sys.executable,str(f),"8"],capture_output=True,text=True)
    print(r.stderr.splitlines()[-1])
    assert r.returncode and "CW" in r.stderr
    print("PASS: adapted Python checker rejects the altered single-ballot winner.")
