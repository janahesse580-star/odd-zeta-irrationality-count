"""Exact Beta bounds and joint two-/three-block repair for the separated witness."""

from fractions import Fraction as F
from math import comb, factorial, prod
from pathlib import Path
from runpy import run_path


PRIOR = run_path(str(Path(__file__).with_name('zeta7-euler-pure-six-high-shift-check.py')))
BLOCK = run_path(str(Path(__file__).with_name('zeta7-euler-pure-six-high-block-check.py')))
BASE, TRIPLE = BLOCK['base'], BLOCK['triple']


def beta_and_rate_certificates():
    beta_counts = 0
    for d in range(2,24):
        for r in range(d):
            for j in range(d-r+1):
                total = sum(F(comb(r,k),comb(d,j+k)) for k in range(r+1))
                assert total == F(d+1,(d-r+1)*comb(d-r,j))
                beta_counts += 1

    def exp_upper(x):
        return sum(x**n/factorial(n) for n in range(24)) + x**24/factorial(24)/(1-x/25)

    for lam, digits, log_lower in ((F(17,1000),F(77,1000),F(18,5)),
                                    (F(27,1000),F(111,1000),F(79,25))):
        s = F(5,8)+lam
        assert exp_upper(log_lower) < s/lam
        assert lam*log_lower+lam*(s-lam)/s > digits

    PRIOR['envelope_bounds'](F(5,8),F(179,500),F(603305,10**6),F(603306,10**6),4000,2956)
    PRIOR['envelope_bounds'](F(5,8),F(87,250),F(608431,10**6),F(608432,10**6),4000,2910)
    assert exp_upper(F(693,1000)) < 2
    assert F(739,1000)*F(693,1000)-F(77,1000) > F(435,1000)
    assert F(291,400)*F(693,1000)-F(111,1000) > F(393,1000)
    # An optional fully lifted four-block subband uses fourteen additional digits.
    lam, s = F(27,1000), F(652,1000)
    z = lam/(s-lam)
    assert exp_upper(F(159,50)) < s/lam
    full_digits = F(111,1000)+14*F(1,20000)
    assert lam*F(159,50)+(s-lam)*(z-z*z/2) > full_digits
    assert F(291,400)*F(693,1000)-full_digits > F(392,1000)
    return beta_counts


def upper_equations(d,q,start,r,end,kept,deleted):
    assert d < 3*q and end-start < q <= end
    group_phases = (0,-2*q%6)
    inv = pow(TRIPLE['unit_denominator'](kept,q),-1,q)
    weights = ({},{})
    for t in range(1,q):
        roots = [t+j*q for j in range((d-t)//q+1) if t+j*q not in deleted]
        if len(roots) == 1:
            assert roots == [t] and t>end-q
            group = group_phases.index(t%6)
            weights[group][t] = -inv*TRIPLE['product_mod']((j-t for j in kept if j!=t),q)%q
    assert all(any(t>=start for t in group) for group in weights)

    def values(shifts):
        return tuple(sum(weights_i[t]*shifts[t] for t in weights_i)%q for weights_i in weights)

    columns = []
    for j in range(start,end-r+1):
        shifts = TRIPLE['coeffs'](r,[0]*j+[1]+[0]*(end-r-j))
        columns.append(values(shifts))
    assert BLOCK['rank_two_columns'](columns,q) == 2
    return columns,values,tuple(len(group) for group in weights)


def four_equation(d,q,start,r,end,kept,deleted):
    upper = end-q
    pairs = [t for t in range(d-4*q+1,upper+1) if t+2*q in deleted and t+3*q in deleted]
    assert any(t>=start for t in pairs)
    assert all((t+q)%6 == 0 for t in pairs)
    inv = pow(TRIPLE['unit_denominator'](kept,q),-1,q)
    weights = [inv*TRIPLE['product_mod']((j-t for j in kept if j not in (t,t+q)),q)%q for t in pairs]

    def value(polynomial):
        coefficients = TRIPLE['coeffs'](r-q,polynomial)
        return (sum(coefficients[t]*weight for t,weight in zip(pairs,weights))%q,)

    columns = [value([0]*j+[1]+[0]*(end-r-j)) for j in range(start,end-r+1)]
    assert any(x[0] for x in columns)
    return columns,value


def joint_repair(p,r,L,R,triple_targets,upper_targets,four_targets):
    d = 2*p-1
    all_targets = triple_targets+upper_targets+four_targets
    pool = {j for q in BASE['primes_through'](d) if q>F(3*d,8) and q!=p for j in range(q,d+1,q)}
    restored = {u for u in range(1,p) if u in pool and u+p in pool}
    deleted = pool-restored
    kept = [j for j in range(1,d+1) if j not in deleted]
    masked = {j for j in deleted if p<j<=p+R}
    shifts = BASE['coefficients'](r,p,masked)
    polynomial = [sum(shifts[k]*comb(r+j-k-1,j-k) for k in range(j+1))
                  for j in range(len(masked)+1)]
    assert len(polynomial) <= L and TRIPLE['coeffs'](r,polynomial) == shifts
    polynomial.extend([0]*(R-r+1-len(polynomial)))
    baseline = list(polynomial)
    modulus = p*p*prod(all_targets)
    upper_values, four_values = {}, {}
    upper_supports = {}
    for q in all_targets:
        if q in triple_targets:
            columns,_,_ = BLOCK['column_form'](d,r,q,R,L,kept,deleted)
            _,_,initial = TRIPLE['triple_formula'](d,r,None,q,polynomial,kept,deleted)
        elif q in upper_targets:
            columns,values,sizes = upper_equations(d,q,L,r,R,kept,deleted)
            initial = values(TRIPLE['coeffs'](r,polynomial))
            upper_values[q],upper_supports[q] = values,sizes
        else:
            columns,values = four_equation(d,q,L,r,R,kept,deleted)
            four_values[q] = values
            initial = values(polynomial)
        rows = [[column[k] for column in columns]+[-initial[k]] for k in range(len(initial))]
        guard = modulus//q
        for j,digit in enumerate(TRIPLE['solve'](rows,q,len(columns)),L):
            polynomial[j] = (polynomial[j]+digit*guard*pow(guard,-1,q))%modulus

    after = TRIPLE['coeffs'](r,polynomial)
    for values in upper_values.values():
        assert not any(values(after))
    for values in four_values.values():
        assert not any(values(polynomial))
    for q in triple_targets:
        assert TRIPLE['triple_formula'](d,r,None,q,polynomial,kept,deleted)[2] == (0,0)
    field = BLOCK['field']
    reference = BASE['exact_head'](d,r,field,deleted,TRIPLE['coeffs'](r,baseline))
    head = BASE['exact_head'](d,r,field,deleted,after)
    assert BASE['residue'](p**7*head,p) == p-1
    result = [(q,TRIPLE['valuation'](reference,q),TRIPLE['valuation'](head,q)) for q in all_targets]
    assert all(new>=(-14 if q in four_targets else -7) for q,_,new in result)
    return upper_supports,result


if __name__ == '__main__':
    print(f'{beta_and_rate_certificates()} exact Beta identities and two rate certificates.',flush=True)
    print('Two-block sector sizes and complete head depths:',joint_repair(179,102,28,132,(97,101),(127,131),()))
    print('Joint second, third and fourth-block repair:',joint_repair(197,114,30,146,(107,),(137,),(97,)))
