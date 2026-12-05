"""Exact geometry, zero-class identities and finite heads for seven to nine blocks."""

from fractions import Fraction as F
from math import comb, factorial, prod
from pathlib import Path
from runpy import run_path


PREV=run_path(str(Path(__file__).with_name('zeta7-euler-pure-six-five-six-check.py')))
SECOND,FOUR,TRIPLE,BASE,FIELD,W=(PREV[name] for name in ('SECOND','FOUR','TRIPLE','BASE','FIELD','W'))
ADD,SCALE,MUL,MULPOLY,ABEL,COEFFS=(PREV[name] for name in ('ADD','SCALE','MUL','MULPOLY','ABEL','COEFFS'))
TOP={
    7:{((0,1,2,4),2)},
    8:{((0,1,2,3,5),1),((0,1,2,4,5),4),((0,1,2,4,7),2)},
    9:{((0,1,2,3,4,6),0),((0,1,2,3,5,6),3),((0,1,2,3,5,8),1)},
}


def cell_certificate(nu):
    e=2 if nu<9 else 3
    lo,hi=F(1,nu+1),F(1,nu)
    lines=[(a,-i) for a in (F(3,8),F(3,4),F(1)) for i in range(nu+1)]+[(0,0),(0,1)]
    critical=sorted({lo,hi}|{F(a-b,j-i) for a,i in lines for b,j in lines
                            if i!=j and lo<F(a-b,j-i)<hi})
    xs=critical[1:-1]+[(a+b)/2 for a,b in zip(critical,critical[1:])]
    seen=set()
    cells=0
    for x in xs:
        yc=sorted({F(0),x}|{a+i*x for a,i in lines if 0<a+i*x<x})
        for y in yc[1:-1]+[(a+b)/2 for a,b in zip(yc,yc[1:])]:
            cells+=1
            u=F(3,8)-e*x
            for rho in range(12):
                I=tuple(i for i in range(nu+1) if y+i*x<=1 and (
                    y+i*x<=F(3,8) or (rho+i)%3==0 or (rho+i)%4==0
                    or ((rho+i)%2==0 and y+i*x<=F(3,4))))
                assert len(I)>=nu-3
                if len(I)==nu-3 and y<=u:
                    assert y>1-nu*x and y+x>u
                    seen.add((I,rho%6))
    assert seen==TOP[nu]
    assert cells=={7:7,8:7,9:31}[nu]
    return cells


def check_windows():
    L=F(415,10000)
    for x in (F(126,1000),F(142,1000)):
        lo=max(L,1-7*x,F(1,2)-3*x,F(3,4)-6*x)
        hi=F(3,8)-2*x
        assert lo<hi<x and x+6*x<1
    for x in (F(112,1000),F(124,1000)):
        lo=max(L,1-8*x,F(3,4)-6*x,F(3,8)-3*x)
        assert lo<x<F(3,8)-2*x and x+7*x<1
        assert F(1,2)<5*x
    # max(L,1-8*x)+4*x >= (1+L)/2, so the fourth index is above p_*.
    assert (1+L)/2>F(1,2)
    for x in (F(106,1000),F(110,1000)):
        lo=max(L,1-9*x,F(3,4)-7*x)
        hi=F(3,8)-3*x
        assert lo<hi<x and x+8*x<1
        assert F(3,8)<lo+4*x<hi+4*x<F(1,2)<5*x


def direct_compact(kept,C,q,nu,depth):
    powers=nu-depth
    modulus=q**(powers+1)
    inverse=pow(TRIPLE['unit_denominator'](kept,q),-1,q)
    out=[FIELD.zero]*(powers+1)
    for k,c in enumerate(C):
        if not c:
            continue
        local=SECOND['numerator'](kept,k,q,modulus,len(out))
        out=[ADD(x,SCALE(W[k%6],c*y,modulus),modulus) for x,y in zip(out,local)]
    scale=q**powers
    assert all(x%scale==0 for value in out for x in value)
    return [tuple(x//scale*inverse%q for x in value) for value in out]


def exact_low_abel_polynomial(poly,q):
    """Truncated inverse identity over Z/qZ at normalization Q(0)=1."""
    inverse=SECOND['inverse_jet'](poly,q)
    product=MULPOLY(poly,inverse,q)
    assert product[:7]==[FIELD.one]+[FIELD.zero]*6
    direct=ABEL(product[7:],q,1,q)
    via=FIELD.zero
    for i,j in enumerate(inverse):
        via=ADD(via,MUL(j,ABEL(poly[7-i:],q,1,q),q),q)
    assert direct==via


def check_abel_boundary(shape,q):
    I,rho,e=shape
    assert set(range(e+1))<=set(I)
    quotient=[FIELD.one]
    for j in I[e+1:]:
        quotient=MULPOLY(quotient,[(-j,0),FIELD.one],q)
    reduced=SCALE(ABEL(quotient,q,1,q),(-1)**e*factorial(e),q)
    for j in range(1,e+1):
        derivative=prod(j-v for v in I if v!=j)
        correction=SCALE(W[(q*j)%6],-(-1)**j*comb(e,j)*derivative,q)
        reduced=ADD(reduced,correction,q)
    phase=W[(rho*q)%6]
    assert ABEL(PREV['shape_poly'](shape,q)[1:],q,1,q)==MUL(phase,reduced,q)


def example(d,p,q,r,L,H,exact):
    nu=d//q
    e=2 if nu<9 else 3
    R=r+L+H-1
    u=R-e*q
    assert 0<=u and u-L<q and r>=e*q
    D=FOUR['separated_roots'](d,p)
    K=sorted(set(range(1,d+1))-D)
    unit=pow(TRIPLE['unit_denominator'](K,q),-1,q)
    nodes=[]
    for t in range(1,q):
        I=tuple((a-t)//q for a in K if a%q==t)
        assert len(I)>=nu-3
        if len(I)==nu-3 and t<=u:
            rho=t*pow(q,-1,6)%6
            assert t>d-nu*q and t+q>u and (I,rho) in TOP[nu]
            unit_t=(-1)**len(I)*unit*TRIPLE['product_mod']((a-t for a in K if a%q!=t),q)
            nodes.append((t,(I,rho,e),unit_t))
    shapes=sorted({shape for _,shape,_ in nodes})

    def coordinates(P):
        a=COEFFS(r-e*q,P)
        return [sum(weight*a[t] for t,shape2,weight in nodes if shape2==shape)%q
                for shape in shapes]

    def compact(coordinates):
        out=[FIELD.zero]*(nu-2)
        for shape,c in zip(shapes,coordinates):
            out=[ADD(x,SCALE(y,c,q),q) for x,y in zip(out,PREV['shape_poly'](shape,q))]
        return out

    blank=[1]+[0]*(L+H-1)
    initial=coordinates(blank)
    columns=[coordinates([0]*j+[p*p]+[0]*(L+H-1-j)) for j in range(L,L+H)]
    if shapes:
        # Choose one nonzero pure coordinate even when the constant seed has none.
        def variant(target):
            rows=[[column[i] for column in columns]+[target[i]-initial[i]] for i in range(len(shapes))]
            lift=TRIPLE['solve'](rows,q,H)
            return blank[:L]+[p*p*c for c in lift]

        for axis in range(len(shapes)):
            vec=[int(i==axis) for i in range(len(shapes))]
            P=variant(vec)
            actual=direct_compact(K,COEFFS(r,P),q,nu,3)
            assert coordinates(P)==vec and actual==compact(vec)
            test_poly=[FIELD.one]+actual[1:]+[(2,1),(3,1),(4,1),(5,1),(6,1),(7,1)]
            exact_low_abel_polynomial(test_poly,q)
        candidate=next(i for i in range(len(shapes))
                       if PREV['leading_head'](compact([int(a==i) for a in range(len(shapes))]),q))
        first=variant([int(i==candidate) for i in range(len(shapes))])
        last=variant([0]*len(shapes))
    else:
        first=last=blank

    depths=[]
    for P in (first,last) if shapes else (first,):
        shifts=COEFFS(r,P)
        actual=direct_compact(K,shifts,q,nu,3)
        assert actual==compact(coordinates(P))
        if exact:
            A=BASE['exact_head'](d,r,FIELD,D,shifts)
            assert BASE['residue'](q**28*A,q)==PREV['leading_head'](actual,q)
            depths.append(-TRIPLE['valuation'](A,q))
    if exact and shapes:
        assert depths[0]==28 and depths[1]<=21
    elif exact:
        assert depths[0]<=21
    print(nu,'blocks, q=',q,'nodes=',len(nodes),'shapes=',len(shapes),'exact depths=',depths,flush=True)


def targeted_example():
    """Cancel the first jet while keeping the leading compact polynomial nonzero."""
    d,p,q,r,L,H=793,397,97,262,32,3
    D=FOUR['separated_roots'](d,p)
    K=sorted(set(range(1,d+1))-D)
    unit=pow(TRIPLE['unit_denominator'](K,q),-1,q)
    nodes=(79,40,92)
    shapes=sorted(TOP[8])
    assert [tuple((a-t)//q for a in K if a%q==t) for t in nodes]==[I for I,_ in shapes]
    scales=[-unit*TRIPLE['product_mod']((a-t for a in K if a%q!=t),q) for t in nodes]
    target=(574,430,31)
    seed=[1]+[0]*(L+H-1)
    seed_values=COEFFS(r-2*q,seed)
    columns=[COEFFS(r-2*q,[0]*j+[p*p]+[0]*(L+H-1-j)) for j in range(L,L+H)]
    equations=[[s*column[t] for column in columns]+[wanted-s*seed_values[t]]
               for t,s,wanted in zip(nodes,scales,target)]
    perturbation=TRIPLE['solve'](equations,q,H)
    shifts=COEFFS(r,seed[:L]+[p*p*c for c in perturbation])
    poly=direct_compact(K,shifts,q,8,3)
    assert poly[1]==FIELD.zero and any(v!=FIELD.zero for v in poly)
    assert ABEL(poly[1:],q,1,q)==(-1800%q,1920%q)
    head=BASE['exact_head'](d,r,FIELD,D,shifts)
    depth=-TRIPLE['valuation'](head,q)
    assert depth<=22
    print('q=',q,'first jet canceled, full compact remains, exact depth=',depth,flush=True)


if __name__=='__main__':
    assert sum(cell_certificate(nu) for nu in TOP)==45
    check_windows()
    seven=PREV['shape_poly'](((0,1,2,4),2,2),1000000009)
    assert PREV['leading_head'](seven,1000000009)==(-15686784)%1000000009
    cases=((297,149,41,98,12,1,True),
           (141,71,17,46,5,1,True),
           (157,79,19,51,6,1,True),
           (193,97,23,63,8,1,True),
           (793,397,97,262,32,3,False),
           (481,241,53,178,1,1,True),
           (613,307,67,227,1,1,False),
           (1281,641,137,426,53,1,False),
           (225,113,23,74,3,7,True))
    for nu,shapes in TOP.items():
        for I,rho in shapes:
            for q in (37,41,97):
                check_abel_boundary((I,rho,2 if nu<9 else 3),q)
    for case in cases:
        example(*case)
    targeted_example()
