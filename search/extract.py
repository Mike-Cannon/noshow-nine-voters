# solver output -> plain rule table: one line per class "margins(10) winner"
import sys,numpy as np
cnf,log,out=sys.argv[1:]
st=np.fromfile(cnf+'.states',dtype=np.int64); val=np.zeros(len(st)*5+1,bool)
for l in open(log):
    if l[0]=='v':
        a=np.array(l[2:].split(),dtype=np.int64); a=a[a>0]; val[a]=True
g=val[1:].reshape(-1,5); assert g.any(1).all(); w=g.argmax(1)
M=np.stack([(st>>(5*t))%32-16 for t in range(10)],1)
np.savetxt(out,np.c_[M,w],fmt='%d'); print(out,len(st),'classes; winners',np.bincount(w))
