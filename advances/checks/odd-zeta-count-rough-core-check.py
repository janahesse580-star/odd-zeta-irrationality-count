"""Exact certificate for the count with one or two specified large primes."""

from fractions import Fraction as F
from pathlib import Path
from runpy import run_path


MIXED = run_path(str(Path(__file__).with_name('odd-zeta-count-mixed-band-check.py')))
log_bounds, is_prime = MIXED['log_bounds'], MIXED['is_prime']
floor_scaled, ceil_scaled = MIXED['floor_scaled'], MIXED['ceil_scaled']
SCALE = 10**12


def odd_harmonic_mass():
    single_lo, single_hi = log_bounds(F(1000, 501), terms=24)
    prime_mass = {}
    for index in range(251, 499):
        lower, upper = log_bounds(F(index + 1, index), terms=12)
        prime_mass[index] = floor_scaled(lower, SCALE), ceil_scaled(upper, SCALE)
    pair_lo = pair_hi = 0
    for i, (i_lo, i_hi) in prime_mass.items():
        for j in range(max(i+1, 751-i), 499):
            j_lo, j_hi = prime_mass[j]
            pair_lo += i_lo*j_lo
            pair_hi += i_hi*j_hi
    return (single_lo + F(pair_lo, SCALE**2))/2, (single_hi + F(pair_hi, SCALE**2))/2


def band_moments(mass):
    w_lo, w_hi = mass
    tail = F(sum(ceil_scaled(F(1, p*p), SCALE)
                 for p in range(48, 10001) if is_prime(p)), SCALE) + F(1, 10000)
    assert tail < F(1, 250)
    states = MIXED['patterns']()
    groups = [(F(201, 1000), F(1, 3), 6, False),
              (F(1, 3), F(603, 1000), 9, False),
              (F(603, 1000), F(1), 13, True)]
    theta = F(57, 200)
    count = size = private = square = F(0)
    weights = []
    for lo, hi, number, three_free in groups:
        width = (hi-lo)/number
        for index in range(number):
            right = lo+(index+1)*width
            midpoint = right-width/2
            threshold = max(F(0), 1-theta/right+F(1, 10000))
            density = loss = 0
            for weight, phi, has_three in states:
                if (three_free and has_three) or phi < threshold:
                    continue
                if phi > threshold:
                    survival = weight*max(F(0), 1-F(1, 250)/(1-threshold/phi))
                    density += floor_scaled(survival, SCALE)
                defect = weight*min(1-threshold, 1-phi+phi/250)
                loss += ceil_scaled(defect, SCALE)
            lower = width*w_lo*F(density, SCALE)
            weight = floor_scaled(lower, 100000)-1
            k = F(weight, 100000)
            assert 0 < k < lower
            weights.append(weight)
            z = k*midpoint
            g = max(F(0), z-width*midpoint*w_hi*F(loss, SCALE))
            count += k
            size += z
            private += g
            square += g*g/k
    return count, size, private, square, theta, weights


def certify():
    w_lo, w_hi = odd_harmonic_mass()
    assert F(39053908, 10**8) < w_lo <= w_hi < F(39053910, 10**8)
    count, size, private, square, theta, weights = band_moments((w_lo, w_hi))
    alpha, tau, eta, beta = F(361, 500), F(69, 40), F(7, 20), F(79, 200)
    assert private/count > max(theta, 1-alpha+theta*alpha)
    shape = 1+2*tau
    decay = ((1+tau)*log_bounds(1+tau, terms=24)[0]
             - tau*log_bounds(tau, terms=24)[1])
    degree = shape*eta*size
    height = shape/2*(size/((1-alpha)*count)-square/size)*F(2, 3)*beta**3/eta
    margin = (1-degree)*decay-1-height
    coefficient = alpha*count*beta
    assert 0 < degree < 1 and height > 0 and margin > F(4, 1000)
    assert coefficient == F(362562047, 5000000000)
    print(f'Band weights = {weights}; K*={count}; Z*={size}.')
    print(f'd/(sn) <= {float(degree):.12f}; log-height/(sn) <= {float(height):.12f}.')
    print(f'Exponent margin = {float(margin):.12f}; coefficient = {coefficient} = {float(coefficient):.12f}.')


if __name__ == '__main__':
    certify()
