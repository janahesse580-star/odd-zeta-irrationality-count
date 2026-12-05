"""Certify an upper bound on the union size of the half-step orbit grids."""

from fractions import Fraction as F
from pathlib import Path
from runpy import run_path


FILTER = run_path(str(Path(__file__).with_name('odd-zeta-count-prime-band-filter-check.py')))
SMOOTH = FILTER['SMOOTH']


def duplicate_bound(bands):
    cutoff = F(9411, 10000)
    density = 0
    scale = FILTER['SCALE']
    for probability, phi, mask in FILTER['modes']():
        if (mask & 7) or phi <= cutoff:
            continue
        survival = probability*max(F(0), 1-F(1, 250)/(1-cutoff/phi))
        density += FILTER['floor_scaled'](survival, scale)
    w_lo = 2*SMOOTH['supply_bounds']()[0]
    lower = F(33, 1000)
    mass = omitted = F(0)
    for prime in (3, 5, 7, 11, 13, 17, 19):
        upper = min(F(9, 100), F(1, prime))
        assert upper > lower
        if prime != 3:
            mass += F(47, 50)*w_lo*F(density, scale)*(upper**2-lower**2)/2
        omitted += sum(min(upper, right/prime)*slack for left, right, slack in bands
                       if right > prime*lower and left < prime*upper)
    return mass, omitted


def certify():
    count, size, private, square, bands = FILTER['band_moments']()
    mass, omitted = duplicate_bound(bands)
    correction = F(11, 5000)
    assert mass-omitted > correction
    size -= correction
    alpha, tau, eta, beta, probe = F(671, 1000), F(283, 125), F(98, 125), F(253, 400), F(1013, 2000)
    assert private/count > max(FILTER['LOSS_LIMIT'], 1-alpha+FILTER['LOSS_LIMIT']*alpha)
    assert tau > 1+probe and (250*tau).denominator == 1
    shape = 1+2*tau
    degree = shape*eta*size
    height = shape/2*(size/((1-alpha)*count)-square/size)*F(2, 3)*beta**3/eta
    log_bounds = SMOOTH['log_bounds']
    decay = (1+tau)*log_bounds(1+tau, terms=24)[0]-tau*log_bounds(tau, terms=24)[1]
    margin = decay-1-probe-height
    coefficient = alpha*count*beta
    assert 0 < degree < 2*probe and height > 0 and margin > F(1, 1000)
    assert coefficient == F(85240888271, 400000000000)
    print(f'Duplicate excess >= {float(mass-omitted):.12f} B^2 asymptotically; corrected Z*={size}.')
    print(f'Probe budget = {float(degree):.12f}; height budget = {float(height):.12f}; margin = {float(margin):.12f}.')
    print(f'Coefficient = {coefficient} = {float(coefficient):.14f}.')


if __name__ == '__main__':
    certify()
