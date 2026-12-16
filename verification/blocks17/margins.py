from bounds import *
for q,e,margin in [(1,55,'.2879'),(5,69,'.1681'),(7,73,'.1502')]:
    cost=rhs
    if q>1: cost+=(Q('1.683')-b2)*log(2)+12*lam*log(q)
    room=2*(s-1)*e*log(2)-cost
    check(Q(margin),room.bounds()[0])
    print('extra prime',q,'(1 = none), log slack lower',float(room.bounds()[0]))
    # Remove only the 3-pair improvement on the 18 non-simple points when r=2.
    raw=2*s+30*lam
    lost=(raw-b3)*log(3)
    check((room-lost).bounds()[1],0)
    print('slack upper with that saving omitted',float((room-lost).bounds()[1]))
