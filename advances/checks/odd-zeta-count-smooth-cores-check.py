"""Exact bounds for the supply and height parameters with up to three large factors."""

from fractions import Fraction as F
from pathlib import Path
from runpy import run_path


BASE = run_path(str(Path(__file__).with_name('odd-zeta-count-rough-core-check.py')))
log_bounds = BASE['log_bounds']
floor_scaled, ceil_scaled = BASE['floor_scaled'], BASE['ceil_scaled']
SCALE = BASE['SCALE']


def scaled_logs():
    lower, upper = {}, {}
    for index in range(251, 499):
        low, high = log_bounds(F(index+1, index), terms=12)
        lower[index] = floor_scaled(low, SCALE)
        upper[index] = ceil_scaled(high, SCALE)
    return lower, upper


def smooth_weight(exponent_numerator):
    if exponent_numerator <= 251:
        return SCALE, SCALE
    low, high = log_bounds(F(exponent_numerator, 251), terms=24)
    return floor_scaled(1-high, SCALE), ceil_scaled(1-low, SCALE)


def supply_bounds():
    single_lo, single_hi = log_bounds(F(1000, 501), terms=24)
    lower, upper = scaled_logs()
    smooth = {exponent: smooth_weight(exponent) for exponent in range(502)}
    pair_lo = pair_hi = triple_lo = triple_hi = 0
    for i in lower:
        for j in range(i+1, 499):
            pair_lo += lower[i]*lower[j]*smooth[1000-i-j][0]
            pair_hi += upper[i]*upper[j]*smooth[998-i-j][1]
            for k in range(j+1, min(499, 995-i-j)):
                triple_lo += lower[i]*lower[j]*lower[k]
                triple_hi += upper[i]*upper[j]*upper[k]
    return ((single_lo+F(pair_lo+triple_lo, SCALE**3))/2,
            (single_hi+F(pair_hi+triple_hi, SCALE**3))/2)


def certify():
    w_lo, w_hi = supply_bounds()
    assert F(44832, 100000) < w_lo <= w_hi < F(44885, 100000)
    count, size, private, square, theta, weights = BASE['band_moments']((w_lo, w_hi))
    alpha, tau, eta, beta = F(361, 500), F(69, 40), F(61, 200), F(151, 400)
    assert private/count > max(theta, 1-alpha+theta*alpha)
    shape = 1+2*tau
    decay = ((1+tau)*log_bounds(1+tau, terms=24)[0]
             - tau*log_bounds(tau, terms=24)[1])
    degree = shape*eta*size
    height = shape/2*(size/((1-alpha)*count)-square/size)*F(2, 3)*beta**3/eta
    margin = (1-degree)*decay-1-height
    coefficient = alpha*count*beta
    assert 0 < degree < 1 and height > 0 and margin > F(4, 1000)
    assert coefficient == F(318289729, 4000000000)
    print(f'Odd density multiplier in [{float(w_lo):.12f}, {float(w_hi):.12f}].')
    print(f'{len(weights)} bands; K*={count}; Z*={size}.')
    print(f'd/(sn) <= {float(degree):.12f}; log-height/(sn) <= {float(height):.12f}.')
    print(f'Exponent margin = {float(margin):.12f}; coefficient = {coefficient} = {float(coefficient):.12f}.')


if __name__ == '__main__':
    certify()
