"""Exact ten-block geometry, projected rank, and full rational-head valuations."""

from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
from runpy import run_path


prev = run_path(str(Path(__file__).with_name('zeta7-euler-pure-six-seven-nine-next-check.py')))
parent = prev['PARENT']
field, add, multiply, scale = (prev[key] for key in ('FIELD','ADD','MUL','SCALE'))
coefficients = prev['COEFFS']
determinant = prev['determinant']
LAMBDA = F(414,10000)
SIGMA = F(3,8)

FOUR_MODES = (
    ((0,1,2,3,4,5,7),5,3,0),
    ((0,1,2,3,4,6,7),2,3,0),
    ((0,1,2,3,4,6,9),0,3,0),
    ((0,1,2,3,5,7,8),1,3,0),
)
LOW_MODES = FOUR_MODES+(((0,1,2,3,5,6,9),3,3,0),((0,1,2,3,5,8,9),1,3,0))
HIGH_MODE = ((0,1,2,4,6,7),2,2,0)
ONE_MODE = {
    11:((0,1,2,3,5,7,8),1,3),
    12:((0,1,2,3,4,6,8,9),0,4),
}


def geometry():
    lo,hi = F(1,11),F(1,10)
    lines = [(b,-i) for b in (SIGMA,F(3,4),F(1)) for i in range(11)]
    lines += [(F(0),0),(F(0),1),(SIGMA,-4),(LAMBDA,0)]
    cuts = sorted({lo,hi}|{(a-b)/(j-i) for (a,i),(b,j) in combinations(lines,2)
                           if i!=j and lo<(a-b)/(j-i)<hi})
    seen_low,seen_high = set(),set()
    samples = cuts[1:-1]+[(a+b)/2 for a,b in zip(cuts,cuts[1:])]
    for x in samples:
        u = SIGMA-3*x
        coords = sorted({F(0),x}|{a+i*x for a,i in lines if 0<a+i*x<x})
        for y in coords[1:-1]+[(a+b)/2 for a,b in zip(coords,coords[1:])]:
            for phase in range(12):
                kept = tuple(i for i in range(11) if y+i*x<=1 and (
                    y+i*x<=SIGMA or (phase+i)%3==0 or (phase+i)%4==0
                    or ((phase+i)%2==0 and y+i*x<=F(3,4))))
                h = 10-len(kept)
                assert h<=4 and (h<=3 or y>u)
                if h==3 and y<=u:
                    assert y+x>u
                    seen_low.add((kept,phase%6,3,0))
                if h==4:
                    seen_high.add((kept,phase%6,2,0))
    assert seen_low==set(LOW_MODES) and seen_high=={HIGH_MODE}
    # Every deletion of these same four phase classes is admissible in the common window.
    # Endpoint/line tests partition it, including the switch between x and u.
    actual_cuts = sorted(set(cuts)|{F(3,32), (1-LAMBDA)/10})
    for left,right in zip(actual_cuts,actual_cuts[1:]):
        x = (left+right)/2
        if not lo<x<hi:
            continue
        u = SIGMA-3*x
        low,high = max(LAMBDA,1-10*x),min(x,u)
        assert low<high and u-LAMBDA<x
        ys = sorted({low,high}|{a+i*x for a,i in lines if low<a+i*x<high})
        for y in ys[1:-1]+[(a+b)/2 for a,b in zip(ys,ys[1:])]:
            for kept,phase,*_ in FOUR_MODES:
                absent = set(range(10))-set(kept)
                assert all(y+i*x>SIGMA for i in absent)
                assert all((phase+i)%2 or y+i*x>F(3,4) for i in absent)
    return len(samples)


def projection(poly):
    return poly[1]+prev['exact_abel'](poly[1:])


def exact_projection():
    columns = [projection(prev['integer_shape'](mode)) for mode in FOUR_MODES]
    assert determinant(list(zip(*columns)))==775526400
    return len(columns)


def single_mode_geometry():
    sections = 0
    for nu in (11,12):
        lo,hi = F(1,nu+1),F(1,nu)
        lines = [(b,-i) for b in (SIGMA,F(3,4),F(1)) for i in range(nu+1)]
        lines += [(F(0),0),(F(0),1),(LAMBDA,0)]
        cuts = sorted({lo,hi}|{(a-b)/(j-i) for (a,i),(b,j) in combinations(lines,2)
                               if i!=j and lo<(a-b)/(j-i)<hi})
        samples = cuts[1:-1]+[(a+b)/2 for a,b in zip(cuts,cuts[1:])]
        modes = set()
        for x in samples:
            u = SIGMA-4*x
            coords = sorted({F(0),x}|{a+i*x for a,i in lines if 0<a+i*x<x})
            for y in coords[1:-1]+[(a+b)/2 for a,b in zip(coords,coords[1:])]:
                for phase in range(12):
                    kept = tuple(i for i in range(nu+1) if y+i*x<=1 and (
                        y+i*x<=SIGMA or (phase+i)%3==0 or (phase+i)%4==0
                        or ((phase+i)%2==0 and y+i*x<=F(3,4))))
                    assert len(kept)>=nu-4
                    if len(kept)!=nu-4:
                        continue
                    if nu==11:
                        assert y>u
                        modes.add((kept,phase%6,3))
                    if nu==12 and y<=u:
                        assert x>F(5,64) and y>1-nu*x
                        modes.add((kept,phase%6,4))
        assert modes=={ONE_MODE[nu]}
        sections += len(samples)
    return sections


def modular_model(d=1813,p=907,q=179,R=678,L=75,H=12):
    r = R-L-H+1
    u = R-3*q
    assert u-L<q and r>=3*q
    triple = prev['TRIPLE']
    deleted = prev['FOUR']['separated_roots'](d,p)
    kept = tuple(sorted(set(range(1,d+1))-deleted))
    unit = pow(triple['unit_denominator'](kept,q),-1,q)
    nodes = []
    for t in range(1,q):
        I = tuple((a-t)//q for a in kept if a%q==t)
        h = 10-len(I)
        if h-(t>u)!=3:
            continue
        rho = t*pow(q,-1,6)%6
        sigma = (-1)**len(I)*unit*triple['product_mod']((a-t for a in kept if a%q!=t),q)%q
        mode = (I,rho,3 if t<=u else 2,0)
        assert mode in LOW_MODES or mode==HIGH_MODE
        poly = parent['PREV']['shape_poly'](mode[:3],q)
        nodes.append((t,mode,poly,sigma))

    def predicted(P):
        a = coefficients(r-3*q,P)
        result = [field.zero]*8
        for t,mode,poly,sigma in nodes:
            coefficient = a[t] if mode!=HIGH_MODE else -3*sum(a[v]*pow(t-v,-1,q) for v in range(u+1))
            for j,x in enumerate(poly):
                result[j] = add(result[j],scale(x,coefficient*sigma,q),q)
        return result

    def projected(P):
        f = predicted(P)
        return f[1]+prev['ABEL'](f[1:],q,1,q)

    blank = [1]+[0]*(L+H-1)
    axes = [[0]*j+[p*p]+[0]*(L+H-1-j) for j in range(L,L+H)]
    columns = [projected(P) for P in axes]
    base = projected(blank)
    def lift(target):
        rows = [[col[i] for col in columns]+[(target[i]-base[i])%q] for i in range(4)]
        values = triple['solve'](rows,q,H)
        return blank[:L]+[p*p*v for v in values]

    depth = prev['full_head_valuator'](kept,q,10,r,R)
    observed = []
    for target in ((1,0,1,0),(0,0,0,0)):
        P = lift(target)
        assert projected(P)==target
        compact = parent['direct_compact'](kept,coefficients(r,P),q,10,3)
        assert compact==predicted(P)
        observed.append(depth(P))
    assert observed[0]==28 and (observed[1]=='<=13' or observed[1]<=21)
    return d,p,q,observed


def single_mode_models():
    triple = prev['TRIPLE']
    observed = []
    for d,p,q,R,L,H in ((261,131,23,96,10,6),(1345,673,107,503,55,6)):
        nu = d//q
        I0,rho0,e = ONE_MODE[nu]
        r = R-L-H+1
        u = R-e*q
        assert u-L<q and r>=e*q
        deleted = prev['FOUR']['separated_roots'](d,p)
        kept = tuple(sorted(set(range(1,d+1))-deleted))
        unit = pow(triple['unit_denominator'](kept,q),-1,q)
        nodes = []
        for t in range(1,q):
            I = tuple((a-t)//q for a in kept if a%q==t)
            assert len(I)>=nu-4
            if len(I)!=nu-4 or t>u:
                continue
            rho = t*pow(q,-1,6)%6
            assert (I,rho)==(I0,rho0) and t+q>u
            sigma = (-1)**len(I)*unit*triple['product_mod']((a-t for a in kept if a%q!=t),q)%q
            nodes.append((t,sigma))
        assert nodes

        def coordinate(P):
            a = coefficients(r-e*q,P)
            return sum(a[t]*sigma for t,sigma in nodes)%q

        blank = [1]+[0]*(L+H-1)
        base = coordinate(blank)
        pos,inc = next((j,coordinate([0]*j+[p*p]+[0]*(L+H-1-j)))
                       for j in range(L,L+H) if coordinate([0]*j+[p*p]+[0]*(L+H-1-j)))
        poly = parent['PREV']['shape_poly'](ONE_MODE[nu],q)
        depth = prev['full_head_valuator'](kept,q,nu,r,R)
        out = []
        for target in (1,0):
            P = blank[:]
            P[pos] = p*p*((target-base)*pow(inc,-1,q)%q)
            assert coordinate(P)==target
            compact = parent['direct_compact'](kept,coefficients(r,P),q,nu,4)
            assert compact==[scale(x,target,q) for x in poly]
            out.append(depth(P))
        assert out[0]==35 and (out[1]=='<=13' or out[1]<=28)
        observed.append((d,q,out))
    return observed


if __name__=='__main__':
    print('Ten-block exact x sections and projected directions:',geometry(),exact_projection(),flush=True)
    print('Eleven- and twelve-block exact x sections:',single_mode_geometry(),flush=True)
    print('Eleven- and twelve-block exact full-head valuations:',single_mode_models(),flush=True)
    print('Ten-block exact full rational-head valuations:',modular_model())
