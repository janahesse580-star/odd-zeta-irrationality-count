"""Exact invariance and moment denominator checks for differential guards."""

from fractions import Fraction as F
from math import comb, factorial, lcm
from pathlib import Path
from runpy import run_path


folder = Path(__file__).resolve().parent
guard = run_path(str(folder/'zeta7-euler-differential-guard-check.py'))
field, layer, base = (guard[name] for name in ('field','layer','base'))
polynomials = guard['sparse_polynomials']
evaluate = guard['value_at']


def abel_value(poly,denominator,phase=1):
    samples = [evaluate(poly,z) for z in range(1,len(poly)+1)]
    result = field.zero
    for j in range(len(samples)):
        value = field.multiply(samples[0],layer['OMEGA'][(phase*(2*j+2))%6])
        result = field.add(result,value)
        samples = [field.add(right,field.scale(left,-1)) for left,right in zip(samples,samples[1:])]
    return tuple(F(x,denominator) for x in result)


def verify():
    cases = (
        (32,13,2,{14,16,21,24,27}),
        (53,14,0,{17,22,27,32,37,42,47,52}),
        (85,27,0,set(layer['roots'](43)[2])),
        (121,43,5,set(layer['roots'](61)[2])),
    )
    magnitudes = []
    count = 0
    for d,N,twist,deleted in cases:
        kept = tuple(sorted(set(range(1,d+1))-deleted))
        _,Q,U,common = polynomials(kept,deleted,d,N,twist)
        _,full_Q,_,full_common = polynomials(tuple(range(1,d+1)),set(),d,N,twist)
        L = lcm(*range(1,d+1))
        for ell in range(1,8):
            M = abel_value(Q[ell:],common)
            assert all(L**ell%value.denominator==0 for value in M)
            if ell==1:
                assert M==abel_value(full_Q[ell:],full_common)
            count += 1
        A = -field.trace(abel_value(U,common**7))
        assert L**7%A.denominator==0
        if d==53:
            original = base['exact_component'](d,N,field,deleted)
            guarded = guard['depth'](A,5)
            unguarded = guard['depth'](original,5)
            assert unguarded>14>=guarded
            magnitudes.append((d,5,unguarded,guarded))
    return count,len(cases),magnitudes


def outer_and_real_rates():
    caps = [4,5,6,6,6,6]
    observed = []
    for g,(d,N,q) in enumerate(((101,14,59),(101,14,37),(101,14,29),(137,14,29),
                                 (137,14,23),(157,13,23)),1):
        assert d//q==g and (d-N)//q==g
        deleted = set(range(q,d+1,q))
        kept = tuple(j for j in range(1,d+1) if j not in deleted)
        _,_,U,common = polynomials(kept,deleted,d,N)
        A = -field.trace(abel_value(U,common**7))
        depth = guard['depth'](A,q)
        assert depth<=caps[g-1]
        observed.append(depth)

    rho = F(1,280)
    a,b = F(992956,1000000),F(992957,1000000)
    derivative = lambda x: (1-2*rho)*x*x+(-3+2*rho)*x+2*(1-rho)
    assert derivative(a)>0>derivative(b)
    R2 = b*b/(1-b+b*b)
    S2 = (1-a)**2/(1-a+a*a)
    assert 2**17*R2**279*S2<1
    log_2_lower = 2*sum(F(1,3)**(2*j+1)/(2*j+1) for j in range(5))
    assert F(17,560)*log_2_lower>F(21,1000)
    assert F(209,42)+F(99,20)*rho==F(83897,16800)<F(4994,1000)
    return observed


def universal_outer_moments():
    tests = 0
    for d,N,q,twist,extra in ((149,10,19,0,{131}),(175,12,23,3,{155}),(137,14,29,2,{101})):
        g = d//q
        assert (d-N)//q==g
        deleted = set(range(q,d+1,q))|extra
        kept = tuple(j for j in range(1,d+1) if j not in deleted)
        _,Q,U,common = polynomials(kept,deleted,d,N,twist)
        compact = [F(1)]
        for j in range(1,g+1):
            compact = [x-F(y,j) for x,y in zip(compact+[0],[0]+compact)]
        for ell in range(1,8):
            W = [(a*(-1)**(ell-1)*comb(j-1,ell-1),0) for j,a in enumerate(compact) if j>=ell]
            predicted = abel_value(W,1,q)
            actual = abel_value(Q[ell:],common)
            assert all(base['modulo'](q**ell*a-b,q)==0 for a,b in zip(actual,predicted))
            tests += 1
        if g==7:
            A = -field.trace(abel_value(U,common**7))
            assert base['modulo'](q**7*A+F(1,factorial(7)),q)==0
            assert guard['depth'](A,q)==7
    return tests


def finite_actual_outer_budget():
    poly = [F(1)]
    checked = 0
    for g in range(1,31):
        poly = [a-F(b,g) for a,b in zip(poly+[0],[0]+poly)]
        if g>=7:
            W = [(poly[j]*comb(j-1,6),0) for j in range(7,g+1)]
            assert field.trace(abel_value(W,1))!=0
            checked += 1
    def lower(rho):
        return 7*sum(max(F(0),(1-rho)/g-F(1,g+1)) for g in range(7,31))
    assert lower(F(1,280))==F(2124375164848103,2888071057872000)
    assert lower(F(3,50))==F(679,3432)>F(1978,10000)
    bounds = guard['repair']['log_bounds']
    upper = (47*bounds(F(91,81))[1]+3*(bounds(F(91,64))[1]+6*bounds(F(2))[1]))/100
    assert upper<F(191,1000)
    return checked


if __name__=='__main__':
    print('Exact linear moment bounds, full first-moment transfers, and sample q-depth changes:',verify())
    print('Exact outer sample depths with extra class position and real-rate certificate:',outer_and_real_rates())
    print('Exact universal outer moment residues:',universal_outer_moments())
    print('Nonzero exact full-head constants in fixed outer blocks:',finite_actual_outer_budget())
