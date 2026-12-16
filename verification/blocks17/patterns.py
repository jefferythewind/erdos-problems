from math import prod
from collections import Counter
if not __debug__: raise RuntimeError('Enable assertions')
M=30030
out=set()
for k in range(13,18):
 C=Counter()
 for n in range(M):
  A=[{p for p in (5,7,11,13) if (n+i)%p==0 and (i>=p or i+p<k)} for i in range(k)]
  # d=2 is used only in the ordinary case
  if any(not(A[i]|A[i+d]|A[i+2*d]) for d in (1,2,3) for i in range(-n%d,k-2*d,d)):
   C[0]+=1
   continue
  options=[]
  for d in (1,3):
   for i in range(-n%d,k-2*d,d):
    j=i+d
    if (n+j)%2 and not A[j] and len(A[i])+len(A[i+2*d])==1:
     p=min(A[i]|A[i+2*d])
     if p in (5,7):options.append((p,d,j))
  if not options:print('FAIL',k,n,A);raise SystemExit(1)
  p,d,j=min(options)
  C[p]+=1
  out.add(((n+j)%M,j,k,p,d))
 print(k,sorted(C.items()))
for k in range(13,18):
 for n in range(1,145):
  z=prod(range(n,n+k))
  assert any(z%p==0 and z%(p*p)!=0 for p in range(2,n+k) if all(p%q for q in range(2,p)))
with open('patterns.txt','w') as f:
 for row in sorted(out):print(*row,file=f)
print('patterns',len(out),'distinct centre residues',len({r[0] for r in out}))
