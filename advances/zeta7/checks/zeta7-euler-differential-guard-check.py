"""Exact discrepancy, denominator and protection checks for the differential guard."""

from fractions import Fraction as F
from math import comb, factorial, gcd, isqrt, prod
from pathlib import Path
from runpy import run_path


folder = Path(__file__).resolve().parent
repair = run_path(str(folder/'zeta7-euler-small-prime-zero-repair-check.py'))
layer, base, field = (repair[name] for name in ('layer','base','field'))
abel_trace = repair['abel_trace']
value_at = repair['evaluate']


def discrepancy():
    classes = ((4,lambda n: gcd(n,30)==1),(2,lambda n: n%4==2 and gcd(n,15)==1))
    maxima = []
    for numerator,allowed in classes:
        maximum = 0
        for step in range(1,60):
            if gcd(step,60)!=1:
                continue
            for start in range(60):
                count = 0
                for length in range(1,61):
                    count += allowed((start+(length-1)*step)%60)
                    maximum = max(maximum,15*count-numerator*length)
        maxima.append(maximum)
    assert maxima==[24,26]
    return maxima


def sparse_polynomials(kept,deleted,d,R,twist=0):
    common = factorial(d)
    seed = [field.zero]*(R+1)
    for k in range(R-twist+1):
        for j in range(twist+1):
            term = field.scale(layer['OMEGA'][(-j)%6],(-1)**(k+j)*comb(R-twist,k)*comb(twist,j))
            seed[k+j] = field.add(seed[k+j],term)
    c_num = [field.scale(value,prod(a-k for a in deleted)) for k,value in enumerate(seed)]
    r = R-len(deleted)-twist
    for j in range(r):
        assert all(sum(c_num[k][i]*comb(k,j) for k in range(j,R+1))==0 for i in range(2))
    q_num = [field.zero]*(len(kept)+1)
    power = field.one
    for k,coefficient in enumerate(c_num):
        factor = field.multiply(power,coefficient)
        for j,entry in enumerate(base['shifted_numerator'](d,k,deleted)):
            q_num[j] = field.add(q_num[j],field.scale(factor,entry))
        power = field.multiply(power,field.omega)
    assert q_num[0]==field.scale(field.one,common)
    inverse = [field.one]
    for j in range(1,7):
        entry = field.zero
        for k in range(1,j+1):
            term = field.multiply(q_num[k],inverse[j-k])
            entry = field.add(entry,field.scale(term,-common**(k-1)))
        inverse.append(entry)
    U = [field.zero]*(len(kept)+7)
    for i,a in enumerate(q_num):
        for j,b in enumerate(inverse):
            U[i+j] = field.add(U[i+j],field.scale(field.multiply(a,b),common**(6-j)))
    assert U[:7]==[field.scale(field.one,common**7)]+[field.zero]*6
    return c_num,q_num,U[7:],common


def depth(value,q):
    d,answer = value.denominator,0
    while d%q==0:
        d //= q
        answer += 1
    return answer


def exact_cases():
    protected = outer = slopes = inner = two_multiple = 0
    tight = []
    for p in (43,61,179):
        d,kept,deleted = layer['roots'](p)
        R = 3*d//8-1
        c_num, Q, U, common = sparse_polynomials(kept,deleted,d,R)
        assert all(not a%p for k in range(1,R+1) if k+p in deleted for a in c_num[k])
        A = F(-abel_trace(U,1),common**7)
        assert base['modulo'](p**7*A,p)==p-1
        protected += 1
        for q in range(isqrt(d)+1,d//18+1):
            if not layer['prime'](q):
                continue
            assert all(F(q**j*x,common).denominator%q for j,v in enumerate(Q) for x in v)
            assert depth(A,q)<=7
            inner += 1
        for q in range(3*d//8+1,d+1):
            if q==p or not layer['prime'](q) or any(j%q==0 for j in kept):
                continue
            g = d//q
            cap = 4 if g==1 and q<=d-R else 7
            assert depth(A,q)<=cap
            if g==2:
                two_multiple += 1
            if depth(A,q)==cap:
                tight.append((d,q,cap))
            if q>d-R:
                b = d-q
                total = field.zero
                for j in range(b+1):
                    total = field.add(total,field.scale(layer['OMEGA'][(2*j-R)%6],comb(R,j)))
                expected = field.add(field.one,field.scale(total,-1))
                assert all(base['modulo'](F(q*x,common)-y,q)==0 for x,y in zip(Q[1],expected))
                power = layer['OMEGA'][(2*q)%6]
                for _ in range(6):
                    power = layer['multiply'](power,expected,q)
                power = layer['multiply'](power,field.add(expected,(-1,0)),q)
                assert base['modulo'](q**7*A,q)==-field.trace(power)%q
                slopes += 1
            outer += 1
    assert inner and tight and two_multiple
    return protected,inner,outer,two_multiple,slopes,tight


def twisted_example():
    p = 179
    d,kept,deleted = layer['roots'](p)
    R,twist = 3*d//8-1,d//25
    c_num, Q, U, common = sparse_polynomials(kept,deleted,d,R,twist)
    assert all(not a%p for k in range(1,R+1) if k+p in deleted for a in c_num[k])
    A = F(-abel_trace(U,1),common**7)
    assert base['modulo'](p**7*A,p)==p-1
    actual = []
    for q in range(d-twist+1,d+1):
        if layer['prime'](q):
            assert all(base['modulo'](F(q*x,common)-y,q)==0 for x,y in zip(Q[1],field.one))
            assert depth(A,q)<=6
            actual.append((q,depth(A,q)))
    assert actual
    return actual


if __name__=='__main__':
    print('Exact mod-sixty upper discrepancies scaled by fifteen:',discrepancy(),flush=True)
    print('Exact protected heads, inner bounds, outer bounds, two-multiple lifts and outer residues:',exact_cases())
    print('Exact depths in the twisted outer window:',twisted_example())
