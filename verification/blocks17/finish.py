from pathlib import Path
from math import isqrt
if not __debug__: raise RuntimeError('Enable assertions')
rows=set(tuple(map(int,l.split())) for l in Path('patterns.txt').read_text().splitlines())
lines=Path('sieve.log').read_text().splitlines()
assert lines[-1]=='Patterns 720 b limit 21137967 block tests 358720559 survivors 22'
assert len(set(lines[:-1]))==len(lines)-1==22
for line in sorted(lines[:-1]):
 h,b,a,j,k=map(int,line.split()[1:])
 x=h*b**3*a**2
 n=x-j
 assert any((x%30030,j,k,p,d) in rows and x<=d*2**(69 if p==5 else 73) for d in (1,3) for p in (5,7))
 for p in range(10001,10**6,2):
  i=(-n)%p
  if i<k and (n+i)%(p*p) and all(p%q for q in range(2,isqrt(p)+1)):
   print(n,k,i,p)
   break
 else:raise AssertionError(n)
print('All 22 survivors excluded.')
