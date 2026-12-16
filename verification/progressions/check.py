"""Exact rational enclosures. All analytic input assumptions are in the note."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1] / "blocks17"))
from bounds import *
from math import isqrt
assert __debug__
print('Progression bounds')
check(d3[0],Q('6.364'))
check(d3[3],Q('6.364'))
check(max(d2[2:]),Q('2.442'))
# For D=2 and c=0 even the first three ordinary pair gains (no extra on 22)
# give one unit on every pair. Use integer content exponent at least two.
check(48*lam-B-2,Q('9.516'))
check(44*lam-J,Q('13.265'))
check(12*lam-J,Q('2.224'))
def test(title,e,u,v,error):
 rhs=log(64)+error+24*(log(3)/4-Q('.3155'))+Q(u)*log(2)+Q(v)*log(3)
 up=rhs.bounds()[1]/(2*(s-1)*logbounds(2)[0])
 print(title,float(up))
 check(up,Q(e))
 check(up,Q({"2 ^ 1..20":"49.204","2 ^ 21+":"51.782","3 ^ 1":"56.570","3 ^ 2..14":"52.535","3 ^ 15+":"55.573"}[title]))
def tiny(p,a,e,den):
 r=Q(2000*p**(2*a),64*2**(2*e))
 assert r*den**9<1
 return r+Q(12,den)
big=log(Q(2064,64))+12*log(2)
test('2 ^ 1..20',52,'9.516','6.364',tiny(2,20,52,80))
test('2 ^ 21+',52,'-6','6.364',big)
test('3 ^ 1',57,'2.442','13.265',tiny(3,1,57,2800))
check(40*lam-J,Q('11.885'))
test('3 ^ 2..14',57,'2.442','11.885',tiny(3,14,57,90))
test('3 ^ 15+',57,'2.442','2.224',big)
for c in [Q(-5,27),Q(23,27)]:
 assert 2916*c*c-1944*c-460==0
 assert -271*c+28+972*(2*c*c-1)-729*(4*c**3-3*c)==1456*c-944
 print('Unit circle value', (1456*c-944)/64)
