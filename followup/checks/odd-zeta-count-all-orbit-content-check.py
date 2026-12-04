"""Exact first-prime content budget including all half-grid denominators."""

from fractions import Fraction as F
from pathlib import Path
from runpy import run_path


MULTIPLIERS = run_path(str(Path(__file__).with_name('odd-zeta-count-multiplier-antichain-check.py')))
BASE = MULTIPLIERS['BASE']


def extra_square_shape():
    cut = MULTIPLIERS['CUT']
    shape = cut**3/3
    for left, right, old, new in MULTIPLIERS['BANDS']:
        high = MULTIPLIERS['check_band'](left, right, old, new)
        moment = (right**3-left**3)/3
        for prime in MULTIPLIERS['PRIMES']:
            moment *= F(prime**2, prime**2+prime-1)
        shape += moment*sum(MULTIPLIERS['phi'](d)**2 for d in high if d not in new)
    return shape


def certify():
    (omega_low, omega_high), (psi_low, _) = BASE['euler_intervals']()
    count, private, shared, square = MULTIPLIERS['moment_shapes']()
    z_lo, z_hi = omega_low*(private+shared), omega_high*(private+shared)
    u_hi = omega_high*shared
    square += extra_square_shape()
    w_lo = psi_low*square
    alpha, tau, probe = F(29, 50), F(921, 100), F(473, 125)
    eta, beta = F(3489, 2500), F(991, 1000)
    nullity = (1-alpha)*count
    fraction = u_hi/z_lo
    assert 0 < fraction < 1
    assert u_hi < z_lo-nullity
    assert (1-MULTIPLIERS['CUT'])**2/8*fraction/(1-fraction)**2 < z_lo-nullity
    a = 1+2*tau
    degree = a*eta*z_hi
    height = a/3*(z_hi/nullity-w_lo/z_hi)*beta**3/eta
    log_bounds = BASE['log_bounds']
    l_tau = log_bounds(tau, terms=80)
    decay = (1+tau)*log_bounds(1+tau, terms=80)[0]-tau*l_tau[1]
    cost = probe+(1+probe)*log_bounds(1+probe, terms=80)[1]
    cost += (tau-probe)*log_bounds(tau-probe, terms=80)[1]-tau*l_tau[0]
    margin = decay-1-max(F(0), cost)-height
    assert 0 < probe < tau and (500*tau).denominator == 1 and (500*probe).denominator == 1
    assert 0 < degree < 2*probe and height > 0 and cost < 0 and margin > F(2, 1000)
    result = alpha*count*beta
    assert result == F(75000829297, 214375000000)
    print(f'All-orbit square moment >{float(w_lo):.12f}; added moment >{float(psi_low*extra_square_shape()):.12f}.')
    print(f'Degree <{float(degree):.12f}; probe cost <{float(cost):.12f}.')
    print(f'Height <{float(height):.12f}; real exponent margin >{float(margin):.12f}.')
    print(f'Coefficient = {result} = {float(result):.14f}.')


if __name__ == '__main__':
    certify()
