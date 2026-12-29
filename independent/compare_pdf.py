"""Compare all certificate cells in the release PDF and audited source."""
import fitz
from appendix import P,edges,domains,Path
base=Path(__file__).resolve().parents[1]/'paper'
with fitz.open(next(base.glob('*.pdf'))) as doc:
    page=doc[-1].get_text().replace('–','--').splitlines()
start=page.index('v9')+1
for i,ballots in P.items():
    cw=domains[i][0][0] if len(domains[i])==1 else '--'
    assert page[start:start+11]==[str(i),*ballots,cw]
    start+=11
start=page.index('s',start)+16
for i,j,v,B in edges:
    assert page[start:start+4]==[str(i),str(j),str(v+1),B]
    start+=4
assert page[start].startswith('To form')
print('PDF agrees with TeX on all 28 profiles, winners, and 28 voter additions.')
