"""Exact piecewise-quadratic certificates for the medium-rank integrals."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
from runpy import run_path


ZERO=(F(0),F(0),F(0))
UPPER_CANDIDATES={
    8:{0:(5,7),1:(4,6,7),2:(3,5,6),3:(4,7),4:(3,6,7)},
    9:{0:(5,7,8),1:(4,6,7),2:(5,8),3:(4,7,8),5:(6,8)},
}


def add(left,right):
    return tuple(a+b for a,b in zip(left,right))


def scale(poly,factor):
    return tuple(factor*c for c in poly)


def value(poly,z):
    return sum(c*z**i for i,c in enumerate(poly))


def area_event(events,lo,hi,threshold,increment):
    """Add the integral of increment(x)*[threshold(x)<=z] to the event table."""
    a,b=threshold
    c,d=increment
    base=lambda x:c*x*x/2+d*x
    total=(base(hi)-base(lo),F(0),F(0))
    if not a:
        events[b]=add(events[b],total)
        return
    primitive=(c*b*b/(2*a*a)-d*b/a,d/a-c*b/(a*a),c/(2*a*a))
    first,last=sorted((a*lo+b,a*hi+b))
    partial=add(primitive,(-base(lo),F(0),F(0))) if a>0 else add(
        scale(primitive,-1),(base(hi),F(0),F(0)))
    events[first]=add(events[first],partial)
    events[last]=add(events[last],add(total,scale(partial,-1)))


def include(events,lo,hi,lines):
    """Sort support lines on rational x-cells and sum the activated increments."""
    lines=sorted(set(lines)|{(F(0),F(0))})
    cuts={lo,hi}
    for (a,b),(c,d) in combinations(lines,2):
        if a!=c and lo<(d-b)/(a-c)<hi:
            cuts.add((d-b)/(a-c))
    cuts=sorted(cuts)
    for left,right in zip(cuts,cuts[1:]):
        middle=(left+right)/2
        ordered=sorted(lines,key=lambda line:line[0]*middle+line[1])
        assert ordered[0]==(0,0)
        assert all(a*left+b>=0 and a*right+b>=0 for a,b in ordered)
        for (a,b),(c,d) in zip(ordered,ordered[1:]):
            area_event(events,left,right,(c,d),(c-a,d-b))


def create_events(L,include_upper=False):
    events=defaultdict(lambda:ZERO)
    include(events,F(".2515"),F(".3115"),
            [(F(3),F("-.75")),(F(-1),F(".375")-L),(F(2),F("-.375")-L)])
    include(events,F(".1745"),F(".187"),[(F(6*k),F(-k)) for k in range(1,4)])
    switch=(1-L)/7
    assert F(".126")<switch<F(".142") and L<F(".04")
    coefficients=([(n,0) for n in range(7)]+[(n,1) for n in range(8)]
                  +[(n,2) for n in range(2,8)])
    for lo,hi,a,b in [(F(".126"),switch,F(5),F("-.625")),
                       (switch,F(".142"),F(-2),F(".375")-L)]:
        include(events,lo,hi,[(n*a+3*m,n*b-F(".375")*m) for n,m in coefficients])
    if include_upper:
        for d,lo,hi,A,B in [(8,F(".1147"),F(".124"),F(1),F(0)),
                            (9,F(".1043"),F(".1110"),F(-3),F(".375"))]:
            switch=(1-L)/d
            assert lo<switch<hi
            for x,y,a,b in [(lo,switch,A+d,B-1),(switch,hi,A,B-L)]:
                include(events,x,y,[(n*a,n*b) for n in range(7,16)])
    return events


def verify_bound(L,bound,include_upper=False):
    """Certify that G(z)<=bound*z for every z>0."""
    events=create_events(L,include_upper)
    points=sorted(events)
    assert points[0]>=0
    poly=ZERO
    for j,left in enumerate(points):
        poly=add(poly,events[left])
        if j==len(points)-1:
            assert poly[1:]==(0,0)
            assert poly[0]<bound*left
            break
        right=points[j+1]
        a,b,c=add(poly,(F(0),-bound,F(0)))
        candidates=[left,right]
        if c<0 and left<-b/(2*c)<right:
            candidates.append(-b/(2*c))
        assert max(value((a,b,c),z) for z in candidates)<=0,(L,left,right)
    return len(points)


def exp_upper(x):
    term=F(1)
    terms=[term]
    for k in range(1,28):
        term*=x/k
        terms.append(term)
    return sum(terms)+term*x/28/(1-x/29)


def row_basis(rows):
    """Unique reduced row basis over Q."""
    matrix=[list(map(F,row)) for row in rows]
    rank=0
    for j in range(4):
        pivot=next((i for i in range(rank,len(matrix)) if matrix[i][j]),None)
        if pivot is None:
            continue
        matrix[rank],matrix[pivot]=matrix[pivot],matrix[rank]
        divisor=matrix[rank][j]
        matrix[rank]=[x/divisor for x in matrix[rank]]
        for i in range(len(matrix)):
            if i!=rank:
                multiple=matrix[i][j]
                matrix[i]=[a-multiple*b for a,b in zip(matrix[i],matrix[rank])]
        rank+=1
    return tuple(tuple(row) for row in matrix[:rank])


def check_pair_weights():
    local=run_path(str(Path(__file__).with_name('zeta7-euler-pure-six-seven-nine-next-check.py')))
    for nu,e in ((8,2),(9,3)):
        modes=[]
        for rho,possible in UPPER_CANDIDATES[nu].items():
            for absent in combinations(possible,2):
                keep=tuple(i for i in range(nu) if i not in absent)
                P=local['integer_shape']((keep,rho,e,0))
                vector=P[1]+local['exact_abel'](P[1:])
                weight=2 if all((rho+i)%2 for i in absent) else 1
                modes.append((vector,weight))
        assert len(modes)==11 and sum(weight for _,weight in modes)==15
        spans={row_basis([modes[i][0] for i in selected])
               for k in range(4) for selected in combinations(range(11),k)}
        assert len(spans)==126
        active={sum(w for v,w in modes if len(row_basis(span+(v,)))>len(span))
                for span in spans}
        assert active==set(range(7,16))
        print(nu,'projected pair-mode spans',len(spans),'active weights',sorted(active))


def beta_lower(L,log_lower):
    assert exp_upper(log_lower)<(F(".625")+L)/L
    x=L/F(".625")
    return L*log_lower+F(".625")*(x-x*x/2)


if __name__=='__main__':
    for L,bound in [(F(".0312"),F(".07090")),(F(".036"),F(".07025")),
                    (F(".037"),F(".07010")),(F(".038"),F(".06995"))]:
        checked=verify_bound(L,bound)
        middle=F(".0521")+bound
        upper=middle+F(".016")
        print(L,'rank intervals',checked,'medium with seven',float(middle),
              'including upper eight and nine',float(upper))
    L=F(".036")
    assert F(".0521")+F(".07025")+F(".016")==F(".13835")
    assert beta_lower(L,F("2.91"))>F(".1397")>F(".13835")
    check_pair_weights()
    for L,bound in [(F(".0312"),F(".07637")),(F(".032"),F(".07625")),
                    (F(".0323"),F(".07622")),(F(".0325"),F(".07616")),
                    (F(".033"),F(".07606")),(F(".034"),F(".07584")),
                    (F(".035"),F(".07560")),(F(".0354"),F(".07549")),
                    (F(".036"),F(".07531"))]:
        checked=verify_bound(L,bound,True)
        print(L,'full-band rank intervals',checked,'medium',float(F(".0521")+bound))
    assert beta_lower(F(".0323"),F("3.012"))>F(".12875")>F(".1284")
