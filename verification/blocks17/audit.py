"""Compare the C++ algorithm with a direct sieve on a smaller interval."""
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
from math import isqrt

N=10**7
limit=N+1
prime=bytearray([1])*(limit+1)
good=prime.copy()
for p in range(2,limit+1):
    if not prime[p]:continue
    if p*p<=limit:
        prime[p*p::p]=bytes(limit//p-p+1)
    if p<5:continue
    # Remove p*j for j not divisible by p, skipping multiples of p^2.
    for start in range(p,limit+1,p*p):
        end=min(limit+1,start+p*p-p)
        good[start:end:p]=bytes((end-start+p-1)//p)
hits=[i for i in range(2,N+1) if good[i] and good[i-1] and good[i+1]]
count=sum(good[2:N+1])
src=Path('search.cpp').read_text()
assert src.count('U(1)<<55')==1
with TemporaryDirectory() as d:
    file=Path(d)/'test.cpp'
    file.write_text(src.replace('U(1)<<55',str(N)))
    exe=Path(d)/'test'
    subprocess.run(['g++','-std=c++17','-O2','-fsanitize=undefined','-fno-sanitize-recover=all',str(file),'-o',str(exe)],check=True)
    lines=subprocess.check_output([str(exe)],text=True).splitlines()
    assert int(lines[1].split()[2])==count and list(map(int,lines[2:]))==hits
print('PASS: direct sieve through',N,'centres tested',count,'hits',hits)
