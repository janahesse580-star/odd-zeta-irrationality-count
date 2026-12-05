"""Certificates for the isolated witness in a restored six-phase kernel."""

from fractions import Fraction as F
from math import factorial
from pathlib import Path
from runpy import run_path


BASE = run_path(str(Path(__file__).with_name('zeta7-euler-pure-six-sparse-check.py')))
Cyclotomic = BASE['Cyclotomic']
exact_head = BASE['exact_head']
coefficients = BASE['coefficients']
residue = BASE['residue']
primes_through = BASE['primes_through']
root_defect_bound = BASE['root_defect_bound']


def arch_certificates():
    # Tuple: rho, bracket endpoints of the maximum, power of 2, total power, rate.
    cases = (
        (F(1,4), F(697224,1000000), F(697225,1000000), 130, 200, F(45,100)),
        (F(1,32), F(943948,1000000), F(943949,1000000), 1368, 8000, F(118,1000)),
    )
    log_two_lower = F(693,1000)
    partial = sum(log_two_lower**j / factorial(j) for j in range(10))
    assert partial + log_two_lower**10 / factorial(10) / (1-log_two_lower/11) < 2

    for rho, lo, hi, exponent, power, rate in cases:
        def derivative_numerator(x):
            return (1-2*rho)*x*x + (-3+2*rho)*x + 2*(1-rho)

        assert derivative_numerator(lo) > 0 > derivative_numerator(hi)
        r_squared = hi**2 / (1-hi+hi**2)
        s_squared = (1-lo)**2 / (1-lo+lo**2)
        r_power = power*(1-rho)/2
        s_power = power*rho/2
        assert r_power.denominator == s_power.denominator == 1
        assert 2**exponent * r_squared**int(r_power) * s_squared**int(s_power) < 1
        assert F(exponent, power) * log_two_lower > rate
    return len(cases)


def exact_witnesses():
    six = Cyclotomic(6, (1,-1,1))
    cases = ((43,3),(53,3),(83,4),(127,4),(151,4),(127,8),(127,32),(191,32))
    restorations = cleared = checked_exceptions = 0
    for p, multiplier in cases:
        d = 2*p-1
        cutoff = d//multiplier
        outer = [q for q in primes_through(d) if q>cutoff and q!=p]
        initial = {j for q in outer for j in range(q,d+1,q)}
        restored = {u for u in range(1,p) if u in initial and u+p in initial}
        assert restored
        deleted = initial-restored
        assert all(u not in deleted or u+p not in deleted for u in range(1,p))
        shift_end = cutoff-1
        constraints = {j for j in deleted if p<j<=p+shift_end}
        r = shift_end-len(constraints)
        assert r > 0
        shifts = coefficients(r,p,constraints)
        assert len(shifts)-1 == shift_end < p
        for k,c in enumerate(shifts[1:],1):
            if k+p in deleted:
                assert c%p == 0

        head = exact_head(d,r,six,deleted,shifts)
        assert residue(p**7*head,p) == p-1, (d,p,restored)
        for q in outer:
            if any(u%q == 0 for u in restored):
                assert head.denominator % q**(root_defect_bound(d,deleted,q)+1) != 0
                checked_exceptions += 1
            else:
                assert head.denominator%q != 0
                cleared += 1
        restorations += len(restored)
    return len(cases), restorations, cleared, checked_exceptions


if __name__ == '__main__':
    print(f'{arch_certificates()} exact real-rate certificates.')
    heads, restored, outer, exceptions = exact_witnesses()
    print(f'{heads} exact seventh-layer witnesses, {restored} restored roots, '
          f'{outer} integral outer primes, {exceptions} checked exception caps.')
