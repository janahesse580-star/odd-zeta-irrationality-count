"""Verify finite-precision degree bounds on compact rational root observations."""

from fractions import Fraction as F
from functools import lru_cache
from math import comb, factorial, isqrt, prod
from pathlib import Path
from runpy import run_path


WORK = Path(__file__).resolve().parent
PROJECTIVE = run_path(str(WORK / "odd-zeta-count-round35-projective-check.py"))
smith = PROJECTIVE["smith"]
mod_fraction = PROJECTIVE["mod_fraction"]
primitive = PROJECTIVE["primitive"]


@lru_cache(maxsize=100_000)
def binomial(x, j):
    if x.denominator==1:
        n=x.numerator
        return F(comb(n,j) if n>=0 else (-1)**j*comb(j-n-1,j))
    return prod((x-i for i in range(j)), start=F(1))/factorial(j)


def even_binomial(x, j):
    return (binomial(x,j)+binomial(-x,j))/2


def residue(x, q):
    return x.numerator * pow(x.denominator,-1,q) % q


def degree_scales(degree, q, p, precision):
    extra=(q-q//p)*(precision-1)
    return max(-1,(degree+1-extra)//q-1), (degree+extra)//q


def differences(values):
    while values:
        yield values[0]
        values=[b-a for a,b in zip(values,values[1:])]


def check_polynomials(p, k, local_degree, precision):
    q=p**k
    D=q*(local_degree+1)-1+(q-q//p)*(precision-1)

    def local_target(x):
        r=residue(x,q)
        t=(x-r)/q
        return sum((1+r*r+2*j)*binomial(t,j) for j in range(local_degree+1))

    def global_target(x):
        return sum((1+2*j+j*j)*binomial(x,j) for j in range(D+1))

    coeffs=list(differences([local_target(F(i)) for i in range(D+14)]))
    assert all(not mod_fraction(a,p,precision) for a in coeffs[D+1:])
    for d in range(1,8):
        if d%p==0:
            continue
        for i in range(-11,12):
            x=F(i,d)
            approximation=sum(a*binomial(x,j) for j,a in enumerate(coeffs[:D+1]))
            assert not mod_fraction(local_target(x)-approximation,p,precision)

    _,upper=degree_scales(D,q,p,precision)
    for r in range(q):
        coeffs=differences([global_target(F(r+q*i)) for i in range(D+1)])
        assert all(not mod_fraction(a,p,precision) for j,a in enumerate(coeffs) if j>upper)
    return D


def check_sharp_endpoints():
    cases=0
    for p in (2,3,5,7):
        for k in (1,2):
            q=p**k
            v=q-q//p
            for d in range(9):
                for precision in range(1,6):
                    extra=precision-1
                    if comb(d+extra,extra)%p==0:
                        continue
                    N=q*(d+1)-1+v*extra
                    coefficient=sum((-1)**(N-i)*comb(N,i)*comb((i+1)//q-1,d)
                                    for i in range(q-1,N+1,q))
                    assert PROJECTIVE["valuation"](coefficient,p,precision)==extra

                    j=d+extra
                    D=q*j-v*extra
                    coefficient=sum((-1)**(j-t)*comb(j,t)*comb(q*t,D)
                                    for t in range(j+1))
                    assert PROJECTIVE["valuation"](coefficient,p,precision)==extra
                    cases+=1
    print("Sharp endpoint pairs checked:",cases)


def check_root_matrices(n, p, k, degree, precision):
    roots=PROJECTIVE["BASE"]["roots"](n,(2,3,4,5),(3,5))
    points=[(F(isqrt(y.numerator),isqrt(y.denominator)),primitive(line)) for y,line in roots]
    zero_rows=[(x,line) for x,line in points if x.denominator%p==0]
    compact=[(x,line) for x,line in points if x.denominator%p]
    denominators={x.denominator for x,_ in zero_rows}
    directions={line for _,line in zero_rows}
    assert len(denominators)==len(directions)==1
    (d,),(own,)=denominators,directions
    pivot=next(j for j,val in enumerate(own) if val%p)
    change=[]
    for x,line in compact:
        leading=F(line[pivot],own[pivot])
        remaining=tuple(line[j]-leading*own[j] for j in range(len(own)) if j!=pivot)
        change.append((x,leading,remaining))
    q=p**k
    factors=tuple(x.numerator for x,_ in zero_rows)
    reduced=degree-2*len(factors)
    assert reduced>=0
    a=PROJECTIVE["valuation"](d,p,precision+8)
    b=(precision-1)//(k+a)

    def compute_length(mode,D,two_sided=False):
        matrix=[]
        for x,leading,remaining in change:
            common=[a*even_binomial(x,j) for j in range(degree+1) for a in remaining]
            if mode=="global":
                value=prod(d*d*x*x-num*num for num in factors) if two_sided else F(1)
                varied=[leading*value*even_binomial(x,j) for j in range(D+1)]
            else:
                r=residue(x,q)
                t=(x-r)/q
                if r>q//2:
                    r,t=q-r,-1-t
                varied=[(leading*(even_binomial(t,j) if v==0 else binomial(t,j))
                         if r==v else F(0))
                        for v in range(q//2+1) for j in range(D+1)]
            matrix.append([mod_fraction(z,p,precision) for z in common+varied])
        return sum(smith(matrix,p,precision))

    data=[]
    for D,twisted in ((degree,False),(reduced,True)):
        low,high=degree_scales(D,q,p,precision)
        if twisted:
            low,high=max(-1,low-b),high+b
        loc_more=compute_length("local",high)
        glob=compute_length("global",D,twisted)
        loc_less=compute_length("local",low)
        loc_mid=compute_length("local",D//q)
        assert loc_more<=glob<=loc_less
        assert loc_more<=loc_mid<=loc_less
        assert loc_less-loc_more<=q*precision*(high-low)
        data.append((glob,loc_mid,high-low))
    real=data[1][0]-data[0][0]
    model=data[1][1]-data[0][1]
    assert real>=0 and model>=0
    assert abs(real-model)<=q*precision*(4*precision-2+2*b)
    print(f"n={n}, p={p}, q={q}, P={precision}: capped cross={real}; local model={model}.")
    return real


if __name__=="__main__":
    profiles=((3,1,2,1),(3,2,3,3),(5,1,4,4),(5,2,1,3),(7,1,2,2))
    print("Checked degree bounds:",[check_polynomials(*case) for case in profiles])
    check_sharp_endpoints()
    extra=[]
    for n,D in ((4,16),(8,36),(12,54)):
        for k,P in ((1,1),(1,3),(2,4)):
            extra.append(check_root_matrices(n,5,k,D,P))
    assert max(extra)>0
