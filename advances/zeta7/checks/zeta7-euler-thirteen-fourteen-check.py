"""Exact geometry and one-digit compressed repairs in the thirteen and fourteen blocks."""

from fractions import Fraction as F
from argparse import ArgumentParser
from itertools import combinations
from pathlib import Path
from runpy import run_path


ten = run_path(str(Path(__file__).with_name('zeta7-euler-ten-block-check.py')))
prev, parent = ten['prev'], ten['parent']
field, add, scale = ten['field'], ten['add'], ten['scale']
coefficients, determinant, projection = ten['coefficients'], ten['determinant'], ten['projection']
SIGMA, LAMBDA = F(3,8), F(414,10000)

THIRTEEN_LOW = (
    ((0,1,2,3,4,6,7,8,10),2,4,0),
    ((0,1,2,3,4,6,8,9,12),0,4,0),
    ((0,1,2,3,4,5,7,9,10),5,4,0),
    ((0,1,2,3,4,5,7,8,11),1,4,0),
    ((0,1,2,3,4,5,7,10,11),5,4,0),
)
THIRTEEN_HIGH = ((0,1,2,3,5,7,8,11),1,3,0)
FOURTEEN_UPPER = ((0,1,2,3,4,6,8,9,12),0,4,0)
FOURTEEN_LOW = (
    ((0,1,2,3,4,5,6,8,10,11),4,4,0),
    ((0,1,2,3,4,5,7,8,9,11),1,4,0),
    ((0,1,2,3,4,5,7,9,10,13),5,4,0),
    ((0,1,2,3,4,6,7,8,10,13),2,4,0),
    ((0,1,2,3,4,6,8,9,10,12),0,4,0),
)
FOURTEEN_TAIL = ((0,1,2,3,4,5,7,9,10,13),5,5,0)
FIFTEEN = ((0,1,2,3,4,5,7,9,10,13),5,5,0)
SIXTEEN = ((0,1,2,3,4,5,6,8,10,11,14),4,5,0)
SEVENTEEN = (
    ((0,1,2,3,4,5,6,7,9,11,12,15),3,5,0),
    ((0,1,2,3,4,5,7,8,9,11,13,14),1,5,0),
    ((0,1,2,3,4,5,7,8,9,11,14,15),1,5,0),
)


def required_roots(nu,x,y,phase,include_five=False):
    return tuple(i for i in range(nu+1) if y+i*x<=1 and (
        y+i*x<=SIGMA or (phase+i)%3==0 or (phase+i)%4==0
        or (include_five and (phase+i)%5==0)
        or ((phase+i)%2==0 and y+i*x<=F(3,4))))


def samples(nu,e,lo,hi,extra=()):
    lines = [(b,-i) for b in (SIGMA,F(3,4),F(1)) for i in range(nu+1)]
    lines += [(F(0),0),(F(0),1),(SIGMA,-e),(SIGMA,-e-1),(LAMBDA,0)]
    cuts = sorted({lo,hi,*extra}|{(a-b)/(j-i) for (a,i),(b,j) in combinations(lines,2)
                                 if i!=j and lo<(a-b)/(j-i)<hi})
    for x in cuts[1:-1]+[(a+b)/2 for a,b in zip(cuts,cuts[1:])]:
        coords = sorted({F(0),x}|{a+i*x for a,i in lines if 0<a+i*x<x})
        for y in coords[1:-1]+[(a+b)/2 for a,b in zip(coords,coords[1:])]:
            yield x,y


def geometry():
    seen_low,seen_high = set(),set()
    checked = 0
    for x,y in samples(13,4,F(1,14),F(1,13),(F(3,40),)):
        u = SIGMA-4*x
        for phase in range(12):
            kept = required_roots(13,x,y,phase)
            h = 13-len(kept)
            assert h<=5 and (h<=4 or y>u)
            if h==4 and y<=u:
                assert y+x>u
                mode = (kept,phase%6,4,0)
                assert x>F(3,40) or mode in THIRTEEN_LOW[:3]
                seen_low.add(mode)
            if h==5:
                assert x>F(3,40)
                seen_high.add((kept,phase%6,3,0))
        checked += 1
    assert seen_low==set(THIRTEEN_LOW) and seen_high=={THIRTEEN_HIGH}

    seen = {0:set(),1:set(),2:set()}
    for e,lo,hi,band in ((5,F(1,15),F(6673,100000),0),
                         (4,F(1,15),F(3,44),1),(4,F(3,44),F(1,14),2)):
        for x,y in samples(14,e,lo,hi):
            u = SIGMA-e*x
            for phase in range(12):
                kept = required_roots(14,x,y,phase)
                h = 14-len(kept)
                assert h<= (5 if band==2 else 4)
                if h==(5 if band==2 else 4) and y<=u:
                    mode = (kept,phase%6,e,0)
                    seen[band].add(mode)
                    if band!=1:
                        assert y+x>u
            checked += 1
    assert seen=={0:{FOURTEEN_TAIL},1:set(FOURTEEN_LOW),2:{FOURTEEN_UPPER}}
    for nu,mode in ((15,FIFTEEN),(16,SIXTEEN)):
        seen_top = set()
        for x,y in samples(nu,5,F(1,nu+1),F(1,nu)):
            u = SIGMA-5*x
            for phase in range(60):
                kept = required_roots(nu,x,y,phase,True)
                h = nu-len(kept)
                assert h<=5
                if h==5 and y<=u:
                    assert y+x>u
                    seen_top.add((kept,phase%6,5,0))
            checked += 1
        assert seen_top=={mode}
    seen_top = set()
    for e,lo,hi in ((6,F(1,18),F(5561,100000)),(5,F(1,18),F(1,17))):
        extra = (F(5,88),) if e==5 else ()
        for x,y in samples(17,e,lo,hi,extra):
            u = SIGMA-e*x
            for phase in range(60):
                kept = required_roots(17,x,y,phase,True)
                h = 17-len(kept)
                assert h<=5 and (e==5 or h<=4 or y>u)
                if e==5 and x<=F(5,88) and h==5 and y<=u:
                    assert y+x>u
                    seen_top.add((kept,phase%6,5,0))
            checked += 1
    assert seen_top==set(SEVENTEEN)
    return checked


def exact_ranks():
    column = lambda mode: projection(prev['integer_shape'](mode))
    vectors = [column(mode) for mode in THIRTEEN_LOW[:4]]
    assert determinant([list(row[:3]) for row in zip(*vectors)][1:])==-67383705600
    assert determinant(list(zip(*vectors)))==-23906122334208000
    vectors = [column(mode) for mode in FOURTEEN_LOW[:4]]
    assert determinant(list(zip(*vectors)))==-10972673317483315200
    raw = [prev['integer_shape'](mode) for mode in SEVENTEEN]
    assert determinant([[poly[1][0] for poly in raw],[poly[1][1] for poly in raw],
                        [poly[2][0] for poly in raw]])==-39827781709075316736000
    return (3,4,4,3)


def exact_single_mode_heads():
    data = (
        (FOURTEEN_UPPER,55160078767783579121067440593698816),
        (FOURTEEN_TAIL,-62287674638648954992881044155269120000000),
        (FIFTEEN,-62287674638648954992881044155269120000000),
        (SIXTEEN,-74728963599138228327871567076961099448320000000),
    )
    for mode,expected in data:
        poly = prev['integer_shape'](mode)
        value = prev['exact_abel'](poly[1:])
        for _ in range(6):
            value = field.multiply(value,poly[1])
        assert -field.trace(value)==expected!=0
    return len(data)


def verify_windows():
    sigma,lam = SIGMA,LAMBDA
    rows = (
        (13,4,F(1,14),F(1,13),((lam,0),(F(1),-13)),((F(0),1),(sigma,-4)),
         THIRTEEN_LOW[:3],(2,0,11),13),
        (13,4,F(3,40),F(1,13),((lam,0),(F(1),-13),(F(3,4),-9)),((F(0),1),(sigma,-4)),
         THIRTEEN_LOW[3:4],(1,),13),
        (14,4,F(1,15),F(3,44),((lam,0),(F(1),-14)),((F(0),1),(sigma,-4)),
         FOURTEEN_LOW[:4],(10,1,11,2),14),
        (14,4,F(3,44),F(1,14),((lam,0),(F(1),-14),(F(3,4),-10)),((F(0),1),(sigma,-4)),
         (FOURTEEN_UPPER,),(0,),14),
        (14,5,F(1,15),F(417,6250),((lam,0),),((F(0),1),(sigma,-5)),
         (FOURTEEN_TAIL,),(11,),15),
        (15,5,F(1,16),F(1,15),((lam,0),(F(1),-15),(F(3,4),-11)),((F(0),1),(sigma,-5)),
         (FIFTEEN,),(11,),15),
        (16,5,F(1,17),F(1,16),((lam,0),(F(1),-16),(F(3,4),-12)),((F(0),1),(sigma,-5)),
         (SIXTEEN,),(10,),16),
        (17,5,F(139,2500),F(5,88),((lam,0),(F(1),-17)),((F(0),1),(sigma,-5)),
         SEVENTEEN,(9,7,1),17),
    )
    for nu,e,lo,hi,lower,upper,modes,phases,length in rows:
        lines = [(b,-i) for b in (sigma,F(3,4),F(1)) for i in range(nu+1)]+list(lower)+list(upper)
        cuts = sorted({lo,hi}|{(a-b)/(j-i) for (a,i),(b,j) in combinations(lines,2)
                               if i!=j and lo<(a-b)/(j-i)<hi})
        for x in cuts[1:-1]+[(a+b)/2 for a,b in zip(cuts,cuts[1:])]:
            left,right = max(a+i*x for a,i in lower),min(a+i*x for a,i in upper)
            assert left<right
            points = sorted({left,right}|{a+i*x for a,i in lines if left<a+i*x<right})
            for y in points[1:-1]+[(a+b)/2 for a,b in zip(points,points[1:])]:
                assert sum(y+i*x<=1 for i in range(nu+1))==length
                for mode,phase in zip(modes,phases):
                    kept = required_roots(nu,x,y,phase)
                    assert kept==mode[0]
                    omitted = set(range(length))-set(kept)
                    for ell in (3,5):
                        assert len({i%ell for i in omitted})<ell
    return len(rows)


def actual_sparse_model(d,p,q,kappa,e):
    R,L,H = 3*d//8-1,414*d//10000,4
    r = R-L-H+1
    u = R-e*q
    nu = d//q
    assert r>=e*q and u-L<q
    triple = prev['TRIPLE']
    deleted = prev['FOUR']['separated_roots'](d,p)
    kept = tuple(sorted(set(range(1,d+1))-deleted))
    unit = pow(triple['unit_denominator'](kept,q),-1,q)
    nodes = []
    for t in range(1,q):
        I = tuple((a-t)//q for a in kept if a%q==t)
        depth = nu-len(I)-(t>u)
        assert depth<=kappa
        if depth!=kappa:
            continue
        assert L<=t<=u<t+q
        rho = t*pow(q,-1,6)%6
        sigma = (-1)**len(I)*unit*triple['product_mod']((a-t for a in kept if a%q!=t),q)%q
        nodes.append((t,sigma,(I,rho,e)))
    assert len(nodes)==1
    t,sigma,mode = nodes[0]

    def coordinate(P):
        return coefficients(r-e*q,P)[t]*sigma%q

    blank = [1]+[0]*(L+H-1)
    axes = [[0]*j+[p*p]+[0]*(L+H-1-j) for j in range(L,L+H)]
    j,inc = next((i,v) for i,axis in zip(range(L,L+H),axes) if (v:=coordinate(axis)))
    initial = coordinate(blank)
    expected = parent['PREV']['shape_poly'](mode,q)
    value = prev['full_head_valuator'](kept,q,nu,r,R)
    observed = []
    for target in (1,0):
        P = blank[:]
        P[j] = p*p*((target-initial)*pow(inc,-1,q)%q)
        assert coordinate(P)==target
        leading = parent['direct_compact'](kept,coefficients(r,P),q,nu,kappa)
        assert leading==[scale(x,target,q) for x in expected]
        observed.append(value(P))
    assert observed[0]==7*(kappa+1) and (observed[1]=='<=13' or observed[1]<=7*kappa)
    print('Actual full-head depths:',d,q,observed,flush=True)


if __name__=='__main__':
    parser = ArgumentParser()
    parser.add_argument('--long',action='store_true',help='also test the larger five-deletion examples')
    args = parser.parse_args()
    print('Exact geometry sections and projected ranks:',geometry(),exact_ranks())
    print('Exact full active-window families:',verify_windows(),flush=True)
    print('Nonzero exact single-mode leading heads:',exact_single_mode_heads(),flush=True)
    for case in ((537,269,41,4,4),(561,281,41,4,4),(1485,743,101,4,4),(3213,1607,229,5,4)):
        actual_sparse_model(*case)
    if args.long:
        for case in ((4693,2347,293,5,5),(7165,3583,457,5,5)):
            actual_sparse_model(*case)
