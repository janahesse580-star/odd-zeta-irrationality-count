"""Exact half-grid certificate with cutoffs for divisibility by 3, 5 and 7."""

from fractions import Fraction as F
from pathlib import Path
from runpy import run_path


SMOOTH = run_path(str(Path(__file__).with_name('odd-zeta-count-smooth-cores-check.py')))
BASE = SMOOTH['BASE']
SCALE = BASE['SCALE']
floor_scaled, ceil_scaled = BASE['floor_scaled'], BASE['ceil_scaled']
PRIMES = (3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47)
CUT = F(47, 500)
LOSS_LIMIT = F(4, 25)


def modes():
    states = [(F(1), F(1), 0)]
    for index, prime in enumerate(PRIMES):
        expanded = []
        for probability, phi, mask in states:
            expanded.append((probability*(1-F(1, prime)), phi, mask))
            expanded.append((probability/prime, phi*(1-F(1, prime)), mask | (1 << index)))
        states = expanded
    assert sum(probability for probability, _, _ in states) == 1
    return states


def band_moments():
    w_lo, w_hi = (2*w for w in SMOOTH['supply_bounds']())
    tail = F(sum(ceil_scaled(F(1, prime*prime), SCALE) for prime in range(48, 10001)
                 if BASE['is_prime'](prime)), SCALE)+F(1, 10000)
    assert tail < F(1, 250)
    states = modes()
    cuts = (CUT, 3*CUT, 5*CUT, 7*CUT, F(1))
    number_of_bands = (8, 8, 8, 14)
    count = size = private = square = F(0)
    availability = []
    for group, (left, right, bins) in enumerate(zip(cuts, cuts[1:], number_of_bands)):
        forbidden = (1 << group)-1
        allowed = [(p, phi) for p, phi, mask in states if not mask & forbidden]
        width = (right-left)/bins
        for band in range(bins):
            end = left+(band+1)*width
            center = end-width/2
            threshold = max(F(0), 1-LOSS_LIMIT/end+F(1, 10000))
            density = defect = eligible_upper = 0
            for probability, phi in allowed:
                if phi < threshold:
                    continue
                eligible_upper += ceil_scaled(probability, SCALE)
                if phi > threshold:
                    survival = probability*max(F(0), 1-F(1, 250)/(1-threshold/phi))
                    density += floor_scaled(survival, SCALE)
                loss = probability*min(1-threshold, 1-phi+phi/250)
                defect += ceil_scaled(loss, SCALE)
            lower = width*w_lo*F(density, SCALE)
            k = F(floor_scaled(lower, 10**6)-1, 10**6)
            assert 0 < k < lower
            available_upper = width*w_hi*F(eligible_upper, SCALE)
            assert k < available_upper
            availability.append((end-width, end, available_upper-k))
            z = k*center
            g = max(F(0), z-width*center*w_hi*F(defect, SCALE))
            count += k
            size += z
            private += g
            square += g*g/k
    return count, size, private, square, availability


def certify():
    count, size, private, square, bands = band_moments()
    alpha, tau, eta, beta, probe = F(671, 1000), F(283, 125), F(97, 125), F(313, 500), F(1013, 2000)
    assert private/count > max(LOSS_LIMIT, 1-alpha+LOSS_LIMIT*alpha)
    assert tau > 1+probe and (250*tau).denominator == 1
    shape = 1+2*tau
    degree = shape*eta*size
    height = shape/2*(size/((1-alpha)*count)-square/size)*F(2, 3)*beta**3/eta
    log_bounds = SMOOTH['log_bounds']
    decay = (1+tau)*log_bounds(1+tau, terms=24)[0]-tau*log_bounds(tau, terms=24)[1]
    margin = decay-1-probe-height
    coefficient = alpha*count*beta
    assert 0 < degree < 2*probe and height > 0 and margin > F(1, 1000)
    assert coefficient == F(105456118691, 500000000000)
    print(f'{len(bands)} bands; K*={count}; Z*={size}; liminf private/K > {float(private/count):.12f}.')
    print(f'Probe budget = {float(degree):.12f}; height budget = {float(height):.12f}; margin = {float(margin):.12f}.')
    print(f'Coefficient = {coefficient} = {float(coefficient):.12f}.')


if __name__ == '__main__':
    certify()
