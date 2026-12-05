"""Exact prime-auxiliary and bounded CRT mixing checks."""

from fractions import Fraction as F
from math import comb, factorial, prod
from pathlib import Path
from runpy import run_path


guard = run_path(str(Path(__file__).with_name('zeta7-euler-differential-guard-check.py')))
layer, base = guard['layer'],guard['base']
transfer = run_path(str(Path(__file__).with_name('zeta7-euler-guard-moment-transfer-check.py')))
field, abel_value = transfer['field'],transfer['abel_value']


def valuation(x,q):
    assert x
    def integer_order(n):
        order = 0
        while n%q==0:
            n //= q
            order += 1
        return order
    return integer_order(x.numerator)-integer_order(x.denominator)


def mixing(A0,A1,requests):
    delta = A1-A0
    M = 1
    for q,cut in requests:
        k = -valuation(A0,q)
        eta = k+valuation(delta,q)
        assert 1<=cut<=min(k,eta)
        M *= q**eta
    a,D = 0,1
    for q,cut in requests:
        local = q**cut
        k = -valuation(A0,q)
        top = base['modulo'](q**k*A0,local)
        unit = base['modulo'](q**k*delta/M,local)
        desired = -top*pow(unit,-1,local)%local
        a += D*((desired-a)*pow(D,-1,local)%local)
        D *= local
    assert 0<=a<D<=M
    c = F(a,M)
    return A0+c*delta,c


def prime_auxiliary_example():
    d,p,N,q0,q1 = 311,157,21,29,41
    assert all(layer['prime'](q) for q in (d,p,q0,q1))
    D = {d}|set(range(q0,d+1,q0))|set(range(q1,d+1,q1))
    K = tuple(j for j in range(1,d+1) if j not in D)
    assert p in K and d<2*p and set(j%p for j in K)==set(range(p))
    assert all(k+p<=d for k in range(1,N+1)) and N%6==3
    heads = []
    for twist in (0,1):
        _,_,U,common = guard['sparse_polynomials'](K,D,d,N,twist)
        heads.append(F(-guard['abel_trace'](U,1),common**7))
    assert [base['modulo'](d**7*A,d) for A in heads]==[64,0]
    assert all(base['modulo'](p**7*A,p)==p-1 for A in heads)
    qlist = (q0,q1)
    for q in qlist:
        assert d//q==(d-N)//q
        residues = [base['modulo'](q**7*A,q) for A in heads]
        assert residues[0]==residues[1]!=0
    mixed,c = mixing(*heads,tuple((q,1) for q in qlist))
    assert base['modulo'](p**7*mixed,p)==p-1
    depths = [-valuation(mixed,q) for q in qlist]
    assert all(depth<=6 for depth in depths)
    print('Auxiliary prime distinction, target depths, and bounded weight:',d,depths,c)


def deeper_example():
    A0 = F(1,2**3*3**3)
    delta = F(2*3,2**2*3**2)
    A1 = A0+delta
    mixed,c = mixing(A0,A1,((2,2),(3,2)))
    assert -valuation(mixed,2)<=1 and -valuation(mixed,3)<=1
    print('Exact two-layer CRT check:',c, mixed)


def seed_parameters():
    rho = F(2,25)
    W = sum((1-rho)/g-F(1,g+1) for g in range(7,12))
    assert W<F(1,50) and 4*W<F(3,50)
    cases = ((F(1,50),F(898900,10**6),F(898901,10**6),272,F(188,1000)),
             (F(3,50),F(960608,10**6),F(960609,10**6),120,F(83,1000)))
    real = []
    for delta,lo,hi,power,claimed in cases:
        a,b = 1-rho,rho-delta
        def derivative(x):
            D = 1-x+x*x
            return (a*(1-x)-b*x)*D-(a+b)*(2*x-1)*x*(1-x)/2
        assert derivative(lo)>0>derivative(hi)
        R2 = hi*hi/(1-hi+hi*hi)
        S2 = (1-lo)**2/(1-lo+lo*lo)
        assert 2**power*R2**int(500*a)*S2**int(500*b)<1
        assert F(power,1000)*F(693,1000)>claimed
        real.append(claimed)
    print('Exact digit-matching width and real-rate certificates:',W,real)


def two_digit_guard_sample():
    d,p,m,q = 311,157,20,29
    D = {d}|set(range(29,d+1,29))|set(range(41,d+1,41))
    K = tuple(j for j in range(1,d+1) if j not in D)
    common = factorial(d)
    coefficients = [[field.zero]*(len(K)+1) for _ in range(2)]
    for k in range(m+2):
        factor = prod(a-k for a in D)
        monomials = base['shifted_numerator'](d,k,D)
        for a,row in enumerate(coefficients):
            index = k-a
            if not 0<=index<=m:
                continue
            c = (-1)**index*comb(m,index)*factor
            power = layer['OMEGA'][k%6]
            for j,v in enumerate(monomials):
                row[j] = field.add(row[j],field.scale(power,c*v))
    assert coefficients[0][0]==field.scale(field.one,common) and coefficients[1][0]==field.zero
    moments = [[abel_value(row[l:],common) for l in range(1,8)] for row in coefficients]

    def head(x):
        jets = [tuple(F(v,common) for v in field.add(coefficients[0][i],field.scale(coefficients[1][i],x)))
                for i in range(7)]
        inverse=[field.one]
        for i in range(1,7):
            total = field.zero
            for j in range(1,i+1):
                total = field.add(total,field.multiply(jets[j],inverse[i-j]))
            inverse.append(field.scale(total,-1))
        total = field.zero
        for j in range(7):
            moment = field.add(moments[0][6-j],field.scale(moments[1][6-j],x))
            total = field.add(total,field.multiply(inverse[j],moment))
        return -field.trace(total)

    A0 = head(0)
    A1 = next(value for t in range(1,8) if (value:=head(t*q))!=A0
              and base['modulo'](d**7*(value-A0),d))
    assert valuation(A0,q)==-7 and valuation(A1-A0,q)>=-5
    mixed,c = mixing(A0,A1,((q,2),))
    assert valuation(mixed,q)>=-5 and base['modulo'](p**7*mixed,p)==p-1
    print('Guard family matching first two digits, final depth and weight:',d,q,-valuation(mixed,q),c)


if __name__=='__main__':
    prime_auxiliary_example()
    deeper_example()
    seed_parameters()
    two_digit_guard_sample()
