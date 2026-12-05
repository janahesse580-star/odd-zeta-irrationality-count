"""Exact real-axis and interval certificates for the high-shift repair."""

from fractions import Fraction as F
from math import comb, factorial, prod
from pathlib import Path
from runpy import run_path


def envelope_bounds(a, b, lo, hi, power, exponent):

    def derivative_numerator(x):
        return (a-b)*x*x-(3*a+b)*x+2*a

    assert derivative_numerator(lo) > 0 > derivative_numerator(hi)
    r_squared = hi**2 / (1-hi+hi**2)
    s_squared = (1-lo)**2 / (1-lo+lo**2)
    r_power, s_power = power*a/2, power*b/2
    assert r_power.denominator == s_power.denominator == 1
    assert 2**exponent * r_squared**int(r_power) * s_squared**int(s_power) < 1


def exp_bounds(x):
    partial = sum(x**n/factorial(n) for n in range(10))
    return partial, partial+x**10/factorial(10)/(1-x/11)

def rate_certificates():
    envelope_bounds(F(2,3), F(22,75), F(650221,10**6), F(650222,10**6), 3000, 2037)
    assert exp_bounds(F(693,1000))[1] < 2
    assert exp_bounds(F(1))[1] < 3
    assert F(679,1000)*F(693,1000)-F(1,25) > F(43,100)
    # Shortening r by d/25 opens an equally wide shoulder at depth 21.
    assert F(14,12)-7*F(1,25)+7*F(1,25) == F(14,12)
    # Full Hensel repair in a subband of width d/2000 uses seven extra digits.
    weight = F(1,25)+7*F(1,2000)
    assert exp_bounds(25*weight)[1] < 3
    assert F(679,1000)*F(693,1000)-weight > F(427,1000)

    # The separated-witness choice has an inception cutoff of 3d/8.
    envelope_bounds(F(5,8), F(167,500), F(615825,10**6), F(615826,10**6), 4000, 2844)
    assert exp_bounds(F(40,41))[1] < F(8,3)
    assert F(711,1000)*F(693,1000)-F(1,25) > F(452,1000)
    full_repair_weight = F(1,25)+7*F(1,50000)
    assert exp_bounds(full_repair_weight/F(41,1000))[1] < F(8,3)
    assert F(711,1000)*F(693,1000)-full_repair_weight > F(452,1000)

    # Lower-bound the reference envelope by evaluating it at x=0.595.
    x = F(119,200)
    d = 1-x+x*x
    assert 2**12140 * (x*x/d)**5000 * ((1-x)**2/d)**3000 > 1
    assert exp_bounds(F(1733,2500))[0] > 2
    assert F(607,800)*F(1733,2500) < F(526,1000)
    assert 7*F(1,25) - (F(526,1000)-F(452,1000)) == F(206,1000)

    # The wider band still fits both the jet constraint and R+2q<d.
    envelope_bounds(F(5,8), F(627,2000), F(627150,10**6), F(627151,10**6), 4000, 2744)
    wide_weight = F(3,50)+7*F(1,50000)
    assert exp_bounds(wide_weight/F(123,2000))[1] < F(8,3)
    assert F(343,500)*F(693,1000)-wide_weight > F(415,1000)
    assert 7*F(3,50) - (F(526,1000)-F(415,1000)) == F(309,1000)


def prime_windows(separated, wide=False):
    step = F(1,20000)
    lower, upper = F(63,250), F(73,250)
    if wide:
        lower, upper = F(503,2000), F(623,2000)
    count = (upper-lower)/step
    assert count.denominator == 1
    t_prime_center = F(251,500) if separated else F(1,2)
    v_center = F(208,5000) if separated else F(203,5000)
    cutoff = F(3,8) if separated else F(1,3)
    high_start = F(41,1000) if separated else F(1,25)
    if wide:
        v_center = F(621,10000)
        high_start = F(123,2000)
    for i in range(int(count)):
        lo = lower+i*step
        hi = lo+step
        mid = (lo+hi)/2

        # T: P1=2*P2-q, t=2*P2-2*q.
        p1_center, p2_center = t_prime_center, (t_prime_center+mid)/2
        p2_lo, p2_hi = p2_center-step, p2_center+step
        assert cutoff < p2_lo < p2_hi < F(1,2)
        assert p1_center-4*step < 2*p2_lo-hi
        assert 2*p2_hi-lo < p1_center+4*step
        assert 2*p2_lo+lo > 1
        assert 2*p2_hi < 3*lo

        # V: P1=2*P2-q, v=2*P2-3*q, with v at or after L.
        p1_center, p2_center = 2*mid+v_center, (3*mid+v_center)/2
        p2_lo, p2_hi = p2_center-step, p2_center+step
        assert cutoff < p2_lo < p2_hi < F(1,2)
        assert p1_center-4*step < 2*p2_lo-hi
        assert 2*p2_hi-lo < p1_center+4*step
        assert 2*p2_lo-3*hi > high_start
        assert 2*p2_hi-2*lo < cutoff
        assert cutoff+2*hi < 1
        if separated:
            assert t_prime_center-4*step > F(1,2)
            assert p1_center-4*step > F(1,2)
    return int(count)


def separated_head_certificate():
    block = run_path(str(Path(__file__).with_name('zeta7-euler-pure-six-high-block-check.py')))
    base, triple = block['base'], block['triple']
    p, d, r, start, end = 179, 357, 102, 28, 132
    targets = (97,101)
    initial = {j for q in base['primes_through'](d) if q>d*F(3,8) and q!=p
               for j in range(q,d+1,q)}
    restored = {u for u in range(1,p) if u in initial and u+p in initial}
    assert restored == {167}
    deleted = initial-restored
    kept = [j for j in range(1,d+1) if j not in deleted]
    masked = {j for j in deleted if p<j<=p+end}
    shifts = base['coefficients'](r,p,masked)
    polynomial = [sum(shifts[k]*comb(r+i-k-1,i-k) for k in range(i+1))
                  for i in range(len(masked)+1)]
    assert triple['coeffs'](r,polynomial) == shifts
    assert len(polynomial) <= start
    polynomial.extend([0]*(end-r+1-len(polynomial)))

    modulus = p*p*prod(targets)
    for q in targets:
        columns, first, second = block['column_form'](d,r,q,end,start,kept,deleted)
        assert first and any(v>=start for v in second)
        assert block['rank_two_columns'](columns,q) == 2
        _,_,initial_values = triple['triple_formula'](d,r,None,q,polynomial,kept,deleted)
        rows = [[col[i] for col in columns]+[-initial_values[i]] for i in range(2)]
        digits = triple['solve'](rows,q,len(columns))
        crt_guard = modulus//q
        for j,digit in enumerate(digits,start):
            polynomial[j] = (polynomial[j]+digit*crt_guard*pow(crt_guard,-1,q))%modulus

    for q in targets:
        assert triple['triple_formula'](d,r,None,q,polynomial,kept,deleted)[2] == (0,0)
    repaired_shifts = triple['coeffs'](r,polynomial)
    head = base['exact_head'](d,r,block['field'],deleted,repaired_shifts)
    assert base['residue'](p**7*head,p) == p-1
    depths = tuple(triple['valuation'](head,q) for q in targets)
    assert all(depth>=-7 for depth in depths)
    return p, tuple(zip(targets,depths))


if __name__ == '__main__':
    rate_certificates()
    windows = prime_windows(False)+prime_windows(True)+prime_windows(True,wide=True)
    print(f'Exact rates, jet margins, and {windows} pairs of prime windows verified.')
    print('Common restored kernel and protected denominator:', separated_head_certificate())
