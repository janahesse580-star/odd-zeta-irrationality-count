"""Exact top-rank integrals with both Vandermonde sides longer than every support."""

from collections import defaultdict
from fractions import Fraction as F
from math import sqrt
from pathlib import Path
from runpy import run_path


ROOT = Path(__file__).parent
G3 = run_path(str(ROOT / 'zeta7-euler-three-square-joint-check.py'))
PAIR, BASE, JOINT = (G3[k] for k in ('PAIR', 'BASE', 'JOINT'))
ZERO = (F(0),)*3
INCLUDE = PAIR['include']
ADD = PAIR['add']
VALUE = PAIR['value']


def top_events(lag, rho, auto, *, exact_auto=True, exact_four=True):
    events = defaultdict(lambda:ZERO)

    # Upper two-block rows are disjoint modulo the rare two-deletion classes.
    INCLUDE(events,rho,F('.375'),[(F(3*k,2),-F(k,2)) for k in (0,1,2)])
    if exact_auto:
        a,b = auto
        INCLUDE(events,a,b,[(F(3*k-j,2),-F(k,2)+j*(F('.375')-lag)/2)
                            for j in (0,1,2) for k in (0,1,2)])
    else:
        events[0]=(F(0),auto[1]-auto[0],F(0))

    corner = (1-lag)/4
    for a,b,m,c in ((F('.225'),corner,F(3),F('-.625')),
                    (corner,F('.249'),F(-1),F('.375')-lag)):
        if exact_four:
            INCLUDE(events,a,b,[(n*m/4,n*c/4) for n in (0,2,3,4,5,6,7,8,10)])
        else:
            bandwidth=defaultdict(lambda:ZERO)
            PAIR['area_event'](bandwidth,a,b,(m/2,c/2),(F(0),F(1)))
            for point,(c0,c1,c2) in bandwidth.items():
                assert c2==0
                events[point]=ADD(events[point],(F(0),c0,c1))

    weights = (0,2,3,4,5,6,7,8,9,10,11,12,14)
    assert JOINT['one_delete_weights'](5,3)[1] == JOINT['one_delete_weights'](6,3)[1] == set(weights)-{0}
    INCLUDE(events,F('.1745'),F('.187'),[(F(3*n,2),-F(n,4)) for n in weights])
    corner=(1-lag)/5
    for a,b,m,c in ((F('.188'),corner,F(4),F('-.625')),
                    (corner,F('.199'),F(-1),F('.375')-lag)):
        lines=[((n*m+2*j)/4,(n*c-F('.375')*j)/4)
               for n in weights if n for j in (0,1,2)]
        INCLUDE(events,a,b,lines)
    corner=(1-lag)/6
    for a,b,m,c in ((F('.157'),corner,F(4),F('-.625')),
                    (corner,F('.166'),F(-2),F('.375')-lag)):
        INCLUDE(events,a,b,[(n*m/4,n*c/4) for n in weights])

    shoulder,_ = BASE['shoulder'](lag,rho)
    for cut,polynomial in shoulder.items():
        events[cut] = ADD(events[cut],polynomial)
    lines=[((-l+4*h+3*e)/F(4),(l*(F('.375')-lag)-h-F('.75')*e)/4)
           for l,h,e in G3['modes_and_weights']()]
    INCLUDE(events,G3['LEFT'],G3['RIGHT'],lines)
    return events


def check_exact_bound(events,bound):
    poly=ZERO
    points=sorted({F(0)}|set(events))
    for left,right in zip(points,points[1:]):
        poly=ADD(poly,events.get(left,ZERO))
        a,b,c=ADD(poly,(F(0),-bound,F(0)))
        candidates=[left,right]
        if c<0 and left<-b/(2*c)<right:
            candidates.append(-b/(2*c))
        assert max(VALUE((a,b,c),z) for z in candidates)<=0,(left,right)
    poly=ADD(poly,events[points[-1]])
    assert poly[2]==0 and poly[0]>=0
    assert VALUE(poly,points[-1])<=bound*points[-1] and poly[1]<=bound
    return len(points)-1


def sample_max(events):
    poly=ZERO
    points=sorted({F(0)}|set(events))
    best=(0,0)
    for left,right in zip(points,points[1:]):
        poly=ADD(poly,events.get(left,ZERO))
        aa,bb,cc=map(float,poly)
        candidates=[float(left),float(right)]
        if aa<0 and cc<0:
            root=sqrt(aa/cc)
            if candidates[0]<root<candidates[1]:
                candidates.append(root)
        best=max(best,*[(aa/z+bb+cc*z,z) for z in candidates if z>0])
    return best


if __name__=='__main__':
    for lag,auto,bounds in ((F('.039'),(F('.334'),F('.3358')),(F('.13193'),F('.12739'))),
                            (F('.0414'),(F('.3334'),F('.33355')),(F('.12957'),F('.12655')))):
        rho=F('.375')-lag
        assert F(1,3)<auto[0]<auto[1]<rho
        assert F('.375')-auto[1]>lag and F('.375')+auto[1]<F('.75')
        assert F('.375')-auto[0]<1-2*auto[1]
        for sharp,bound in zip((False,True),bounds):
            events=top_events(lag,rho,auto,exact_auto=sharp,exact_four=sharp)
            maximum,where=sample_max(events)
            cells=check_exact_bound(events,bound)
            print(lag, 'sharp',sharp,'sample top', maximum,'at',where,
                  'verified rational bound',bound,'cells',cells,flush=True)
