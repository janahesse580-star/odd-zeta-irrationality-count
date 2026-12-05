"""Exact shifted-block rank, simultaneous CRT, and preservation of the witness."""

from fractions import Fraction as F
from math import comb, factorial, prod
from pathlib import Path
from runpy import run_path


triple = run_path(str(Path(__file__).with_name('zeta7-euler-pure-six-triple-band-check.py')))
base = triple['base']
field = triple['field']


def data(d,p,a):
    deleted0={k for z in base['primes_through'](d) if z>p for k in range(z,d+1,z)}
    deleted=deleted0|{a,a+p}
    kept=[j for j in range(1,d+1) if j not in deleted]
    return deleted0,deleted,kept


def evaluate(j,l,L,u,t,q):
    return triple['product_mod']((t-h for h in range(L,u+1) if not j<=h<=j+l),q)


def column_form(d,r,q,R,L,kept,deleted):
    b=d-3*q
    l=r-q
    u=R-q
    inverse=pow(triple['unit_denominator'](kept,q),-1,q)
    T=[t for t in range(b+1,q) if t+q in deleted and t+2*q in deleted]
    V=[v for v in range(1,u+1) if v+2*q in deleted and v+3*q in deleted]
    weights_x={t:-triple['product_mod']((j-t for j in kept if j!=t),q)*inverse%q for t in T}
    weights_y={v:triple['product_mod']((j-v for j in kept if j not in (v,v+q)),q)*inverse%q
               for v in V if v>=L}
    gamma=(-1)**l*factorial(l)%q
    matrix=[]
    for j in range(L,R-r+1):
        x=0
        for t,weight in weights_x.items():
            denominator=triple['product_mod']((t-h for h in range(L,u+1)),q)
            x-=gamma*weight*evaluate(j,l,L,u,t,q)*pow(denominator,-1,q)
        y=0
        for v,weight in weights_y.items():
            derivative=triple['product_mod']((v-h for h in range(L,u+1) if h!=v),q)
            y+=gamma*weight*evaluate(j,l,L,u,v,q)*pow(derivative,-1,q)
        matrix.append((x%q,y%q))
    return matrix,T,V


def rank_two_columns(columns,q):
    if not any(x or y for x,y in columns):
        return 0
    if any((x*v-y*u)%q for x,y in columns for u,v in columns):
        return 2
    return 1


def check_shifted_columns(d,r,p,a,L,H,targets,small):
    deleted0,deleted,kept=data(d,p,a)
    R=r+L+H-1
    assert len(small)<=L and R<d-2*p<a
    initial=small+[0]*(L+H-len(small))
    out=list(initial)
    modulus=p**2*prod(targets)
    status=[]
    for q in targets:
        cols,T,V=column_form(d,r,q,R,L,kept,deleted)
        _,_,start=triple['triple_formula'](d,r,a,q,initial,kept,deleted)
        high=[v for v in V if v>=L]
        assert rank_two_columns(cols,q)==int(bool(T))+int(bool(high))
        for j,col in enumerate(cols,L):
            test=list(initial)
            test[j]+=1
            _,_,step=triple['triple_formula'](d,r,a,q,test,kept,deleted)
            assert tuple((x-y)%q for x,y in zip(step,start))==col
        equations=[[column[i] for column in cols]+[-start[i]] for i in range(2)]
        values=triple['solve'](equations,q,H)
        guard=modulus//q
        for j,value in enumerate(values,L):
            out[j]=(out[j]+value*guard*pow(guard,-1,q))%modulus
        status.append((q,int(bool(T))+int(bool(high)),tuple(v for v in V if v<L)))

    assert out[:L]==initial[:L] and all(x%(p*p)==0 for x in out[L:])
    shifts=triple['coeffs'](r,out)
    original=triple['coeffs'](r,initial)
    assert all((x-y)%(p*p)==0 for x,y in zip(shifts,original))
    value=base['exact_head'](d,r,field,deleted,shifts)
    for q in targets:
        _,_,xy=triple['triple_formula'](d,r,a,q,out,kept,deleted)
        assert xy==(0,0) and triple['valuation'](value,q)>=-7
    return status,[(q,triple['valuation'](value,q)) for q in targets]


def check_frozen_obstruction():
    d,p,a,r,L,H,q=370,127,126,108,6,2,103
    _,deleted,kept=data(d,p,a)
    rank,T,V=column_form(d,r,q,r+L+H-1,L,kept,deleted)
    assert T and V and max(V)<L
    assert rank_two_columns(rank,q)==1 and all(y==0 for x,y in rank)
    _,_,xy=triple['triple_formula'](d,r,a,q,[1]+[0]*(L+H-1),kept,deleted)
    assert xy[1]==3
    return q,xy


def check_witness():
    d,p,a,r=302,103,102,15
    deleted0,deleted,kept=data(d,p,a)
    original=base['coefficients'](r,p,deleted0,power=2)
    M=len(deleted0)
    small=[sum(original[k]*comb(r+j-k-1,j-k) for k in range(j+1)) for j in range(M+1)]
    assert all(0<=x<p*p for x in small)
    assert triple['coeffs'](r,small)==original
    L=M+2
    poly=small+[0]+[3*p*p,2*p*p]
    fixed=triple['coeffs'](r,poly)
    R=len(fixed)-1
    assert R<d-2*p<a and len(poly)==L+2
    assert all(fixed[k]%(p*p)==0 for k in {j%p for j in deleted0} if 1<=k<=R)
    assert sum(c*pow(a-j,-1,p) for j,c in enumerate(fixed))%p
    head=base['exact_head'](d,r,field,deleted,fixed)
    assert triple['valuation'](head,p)==-8
    return d,p,L,triple['valuation'](head,p)


def check_arch():
    lo,hi=F(65022,100000),F(65023,100000)
    assert 7*lo**2-43*lo+25>0>7*hi**2-43*hi+25
    r2=hi**2/(1-hi+hi**2)
    s2=(1-lo)**2/(1-lo+lo**2)
    assert 2**2037*r2**1000*s2**440 < 1
    lower=F(693,1000)
    partial=sum(lower**j/factorial(j) for j in range(11))
    assert partial+lower**11/factorial(11)/(1-lower/12)<2
    assert F(2037,3000)*lower-F(1,25)>F(43,100)


if __name__=='__main__':
    check_arch()
    status,depths=check_shifted_columns(375,110,127,126,6,5,(101,103,107,109),[1,7,3,4])
    print('shifted ranks and frozen residues:',status,flush=True)
    print('same-kernel actual depths:',depths,flush=True)
    print('empty-active-row obstruction:',check_frozen_obstruction(),flush=True)
    print('full compensated p witness after high modification:',check_witness(),flush=True)
