"""Exact certificates for the pure order-six sparse-root construction."""

from fractions import Fraction as F
from math import ceil, factorial, isqrt, log, prod, sqrt
from pathlib import Path
from runpy import run_path


BASE = run_path(str(Path(__file__).with_name('zeta7-euler-phases-six-ten-check.py')))
Cyclotomic, exact_head, coefficients, residue = (BASE[key] for key in (
    'Cyclotomic', 'exact_component', 'covered_prime_coefficients', 'modulo'))


def arch_certificate():
    # R increases and S decreases, so these corner values bound each interval.
    intervals = 1024
    for i in range(intervals):
        lo, hi = F(i, intervals), F(i+1, intervals)
        r_squared = hi**2 / (1-hi+hi**2)
        s_squared = (1-lo)**2 / (1-lo+lo**2)
        assert 2**142 * r_squared**69 * s_squared**31 < 1, i
    # log(2)>691/1000, using a finite exponential sum and a geometric tail.
    x = F(691,1000)
    partial = sum(x**j/factorial(j) for j in range(10))
    assert partial + x**10/factorial(10)/(1-x/11) < 2
    assert F(71,100)*x > F(49,100)
    return intervals


def primes_through(limit):
    return [p for p in range(2,limit+1) if all(p%j for j in range(2, isqrt(p)+1))]


def root_defect_bound(degree, deleted, prime):
    power = prime
    depth = 0
    while power <= degree:
        counts = {}
        for root in deleted:
            residue_class = root % power
            counts[residue_class] = counts.get(residue_class, 0) + 1
        depth += 7*(1+max(counts.values()))
        power *= prime
    return depth


def sparse_heads():
    six = Cyclotomic(6,(1,-1,1))
    tested = removed = bounded = 0
    # Shorter shifts in the finite tests leave room for the full outer deletion.
    fixed_window = ((91,7,31),(126,10,43),(179,14,61),(243,20,83),(284,23,97))
    for d, _, p in fixed_window:
        assert 17*d < 50*p and 500*p < 171*d
    approaching_third = tuple((3*p-ceil(p/sqrt(log(p))),r,p)
                              for p,r in ((37,2),(43,4),(61,8),(83,15)))
    for d,r,p in fixed_window + approaching_third:
        outside = [q for q in primes_through(d) if q>p]
        deleted = {k for q in outside for k in range(q,d+1,q)}
        shifts = coefficients(r,p,deleted,power=2)
        b = d-2*p
        assert len(shifts)-1 < b < p
        for a in range(6*(b//6+1),p,6):
            phase = BASE['phase_prefix_trace'](six,p,a)
            assert phase == 1
            shift_sum = sum(F(c,a-k) for k,c in enumerate(shifts))
            if residue(shift_sum,p)==0:
                continue
            all_deleted = deleted | {a,a+p}
            retained = [j for j in range(1,d+1) if j not in all_deleted]
            normalization = F(prod(j-a for j in retained),prod(j//p if j%p==0 else j for j in retained))
            expected = residue(-F(127,64)*normalization*shift_sum*phase,p)
            head = exact_head(d,r,six,all_deleted,shifts)
            assert residue(p**8*head,p) == expected != 0
            for q in outside:
                assert head.denominator%q != 0
                removed += 1
            for q in primes_through(p):
                bound = root_defect_bound(d, all_deleted, q)
                assert head.denominator % q**(bound+1) != 0
                bounded += 1
            tested += 1
            break
        else:
            raise AssertionError((d,r,p))
    return tested, removed, bounded


if __name__ == '__main__':
    cells = arch_certificate()
    heads, primes, bounded = sparse_heads()
    print(f'{cells} real-axis bounds, {heads} witnesses, {primes} cleared outer-prime valuations, {bounded} checked inner-prime caps.')
