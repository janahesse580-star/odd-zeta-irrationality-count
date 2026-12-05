"""Exact compact polynomials and full rational-head checks on the five/six blocks."""

from fractions import Fraction
from math import comb
from pathlib import Path
from runpy import run_path


SECOND=run_path(str(Path(__file__).with_name('zeta7-euler-pure-six-second-digit-check.py')))
FOUR=run_path(str(Path(__file__).with_name('zeta7-euler-pure-six-four-block-check.py')))
TRIPLE,BASE,FIELD,W=(SECOND[key] for key in ('triple','base','field','w6'))
ADD,SCALE,MUL,MULPOLY,ABEL=(SECOND[key] for key in ('add','scale','multiply','mulpoly','abel'))
COEFFS=TRIPLE['coeffs']


def geometry(d,p,q,R,e):
    nu=e+4
    assert nu*q<d<(nu+1)*q and q*q>d
    u=R-e*q
    assert u>=0
    deleted=FOUR['separated_roots'](d,p)
    kept=sorted(set(range(1,d+1))-deleted)
    assert [j for j in kept if j%q==0]==[q*j for j in range(1,nu+1)]
    unit_inverse=pow(TRIPLE['unit_denominator'](kept,q),-1,q)
    nodes=[]
    for t in range(1,q):
        I=tuple((j-t)//q for j in kept if j%q==t)
        num_roots=len(I)
        assert num_roots>=e+1
        rho=t*pow(q,-1,6)%6
        scalar=(-1)**num_roots*unit_inverse*TRIPLE['product_mod'](
            (j-t for j in kept if j%q!=t),q)%q
        if num_roots==e+1:
            assert u<q and t>u and t>d-nu*q
            assert (I,rho)==(((0,2),4) if e==1 else ((0,1,3),3))
            nodes.append(('high',t,(I,rho,e-1),scalar))
        elif num_roots==e+2 and t<=u:
            assert t+q>u
            shape=I,rho,e
            if e==1:
                assert shape in (((0,1,2),4,1),((0,1,2),1,1),
                                 ((0,1,3),3,1),((0,1,4),5,1))
                if shape==((0,1,2),1,1):
                    shape=((0,1,2),4,1)
                    scalar=-scalar
            else:
                assert shape in (((0,1,2,3),3,2),((0,1,2,4),2,2))
            nodes.append(('low',t,shape,scalar))
    return deleted,kept,nodes


def coordinates(nodes,a,q,e):
    by_shape={}
    for kind,t,shape,scalar in nodes:
        if kind=='low':
            coefficient=a[t]
        else:
            coefficient=-e*sum(c*pow(t-v,-1,q) for v,c in enumerate(a))
        by_shape[shape]=(by_shape.get(shape,0)+coefficient*scalar)%q
    return by_shape


def shape_poly(shape,q):
    I,rho,copies=shape
    out=[FIELD.zero]*(len(I)+1)
    for k in range(copies+1):
        P=[FIELD.one]
        for j in I:
            P=MULPOLY(P,[(k-j,0),FIELD.one],q)
        lead=SCALE(W[((rho+k)*q)%6],(-1)**k*comb(copies,k),q)
        out=[ADD(a,MUL(lead,b,q),q) for a,b in zip(out,P)]
    return out


def shape_sum(coords,q,nu):
    terms=[FIELD.zero]*(nu-1)
    for shape,c in coords.items():
        for i,x in enumerate(shape_poly(shape,q)):
            terms[i]=ADD(terms[i],SCALE(x,c,q),q)
    return terms


def direct_compact(kept,shifts,q,nu):
    modulus=q**(nu-1)
    power=q**(nu-2)
    inverse=pow(TRIPLE['unit_denominator'](kept,q),-1,q)
    out=[FIELD.zero]*(nu-1)
    for k,c in enumerate(shifts):
        local=SECOND['numerator'](kept,k,q,modulus,len(out))
        out=[ADD(x,SCALE(W[k%6],c*y,modulus),modulus) for x,y in zip(out,local)]
    assert all(x%power==0 for value in out for x in value)
    return [tuple((x//power)*inverse%q for x in value) for value in out]


def leading_head(compact,q):
    assert compact[0]==FIELD.zero
    a=TRIPLE['middle']['cyclopower'](compact[1],6,q)
    return -FIELD.trace(MUL(a,ABEL(compact[1:],q,1,q),q))%q


def run_example(d,p,q,r,L,H,e,exact):
    R=r+L+H-1
    nu=e+4
    deleted,kept,nodes=geometry(d,p,q,R,e)
    seed=[1]+[0]*(L+H-1)
    low_order=r-e*q

    def coordinate(P):
        return coordinates(nodes,COEFFS(low_order,P),q,e)

    initial=coordinate(seed)
    assert all(k=='high' or any(s==shape and t2>=L for k2,t2,s,_ in nodes if k2=='low')
               for k,_,shape,_ in nodes)
    cols=[coordinate([0]*j+[p*p]+[0]*(L+H-1-j)) for j in range(L,L+H)]
    rows=[[col[shape] for col in cols]+[-value] for shape,value in initial.items()]
    solution=TRIPLE['solve'](rows,q,H)
    for j,c in enumerate(solution,L):
        seed[j]=p*p*c

    unshifted=[1]+[0]*(L+H-1)
    bases=(COEFFS(r,unshifted),COEFFS(r,seed))
    compacts=(shape_sum(initial,q,nu),shape_sum(coordinate(seed),q,nu))
    for c,shift in zip(compacts,bases):
        assert direct_compact(kept,shift,q,nu)==c
    assert all(x==0 for x in coordinate(seed).values())
    depths=[]
    if exact:
        for c,shift in zip(compacts,bases):
            head=BASE['exact_head'](d,r,FIELD,deleted,shift)
            assert BASE['residue'](q**21*head,q)==leading_head(c,q)
            depths.append(-TRIPLE['valuation'](head,q))
        assert depths[0]<=21 and depths[1]<=14
    print('q',q,'shapes',len(initial),'nodes',len(nodes),'residues',
          tuple(leading_head(c,q) for c in compacts),'exact depths',depths,flush=True)
    return depths


def windows():
    F=Fraction
    for x in (F(1745,10000),F(187,1000)):
        t=F(157,1000)
        assert max(F(27,1000),1-5*x,F(1,2)-2*x,F(3,4)-4*x)<t<min(x,F(3,8)-x)
        assert F(3,8)<t+3*x<F(3,4)<t+4*x<1
    for x in (F(188,1000),F(199,1000)):
        t=F(9,16)-2*x
        assert max(F(27,1000),1-5*x)<t<min(x,F(3,8)-x)
        assert F(1,2)<t+2*x<F(3,4)<t+3*x<t+4*x<1
    for x in (F(157,1000),F(166,1000)):
        t=(max(F(27,1000),1-6*x,F(1,2)-3*x)+F(3,8)-2*x)/2
        assert max(F(27,1000),1-6*x,F(1,2)-3*x)<t<F(3,8)-2*x
        assert F(1,2)<t+3*x<F(3,4)<t+5*x<1
    for x in (F(145,1000),F(156,1000)):
        t=(F(1,2)-3*x+F(3,8)-2*x)/2
        assert max(F(27,1000),F(1,2)-3*x)<t<F(3,8)-2*x<1-6*x
        assert F(3,4)<t+6*x<1


def check_automatic():
    # Near the five-block lower edge r>=2q; the q^2 compact is identically zero.
    d,p,q,r,R=253,127,43,88,93
    assert 5*q<d<6*q and 2*q<=r and 16*q<3*d
    deleted=FOUR['separated_roots'](d,p)
    kept=sorted(set(range(1,d+1))-deleted)
    C=COEFFS(r,[1,3,7,8,91,221])
    assert len(C)-1==R
    assert not any(y!=FIELD.zero for y in direct_compact(kept,C,q,5))
    head=BASE['exact_head'](d,r,FIELD,deleted,C)
    depth=-TRIPLE['valuation'](head,q)
    assert depth<=14
    print('automatic q',q,'exact depth',depth,flush=True)


if __name__=='__main__':
    windows()
    check_automatic()
    cases=((117,59,23,38,3,2,1,True),
           (165,83,29,55,4,2,1,True),
           (301,151,59,101,8,3,1,True),
           (513,257,101,173,13,6,1,True),
           (1953,977,383,671,52,9,1,False),
           (177,89,29,61,4,1,2,True),
           (225,113,37,76,6,2,2,True),
           (793,397,127,272,21,4,2,True))
    all_depths=[run_example(*case) for case in cases]
    assert any(depths==[21,14] for depths in all_depths[:5])
    assert any(depths==[21,14] for depths in all_depths[5:])
