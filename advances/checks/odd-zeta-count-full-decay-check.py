"""Exact full-decay probe budgets for the full half-grid antichain."""

from fractions import Fraction as F
from pathlib import Path
from runpy import run_path


def certify():
    antichain = run_path(str(Path(__file__).with_name('odd-zeta-count-full-antichain-check.py')))
    cut, alpha = antichain['CUT'], antichain['ALPHA']
    count, first_shape, second_shape = antichain['antichain_moments'](cut)
    (omega_low, omega_high), (psi_low, _) = antichain['euler_intervals']()
    shared_shape = cut**2 / 2
    union_low = omega_low * (first_shape + shared_shape)
    union_high = omega_high * (first_shape + shared_shape)
    shared_high = omega_high * shared_shape
    square_low = psi_low * second_shape
    nullity = (1 - alpha) * count

    small_case = shared_high / union_low
    half_width = (1 - cut) / 2
    assert 0 < small_case < 1
    assert union_low - nullity - shared_high > F(15, 10_000)
    assert union_low - nullity - half_width**2 * small_case / (2*(1-small_case)**2) > F(4, 1000)

    tau, probe = F(917, 100), F(751, 200)
    eta, scale = F(1481, 1000), F(133, 125)
    assert tau > probe and (200 * tau).denominator == 1
    shape = 1 + 2 * tau
    degree = shape * eta * union_high
    assert degree < 2 * probe

    height = shape / 3 * (union_high / nullity - square_low / union_high) * scale**3 / eta
    assert height < F(283, 125)

    log_bounds = antichain['log_bounds']
    log_tau = log_bounds(tau, terms=80)
    decay_lower = (1 + tau) * log_bounds(1 + tau, terms=80)[0] - tau * log_tau[1]
    endpoint_upper = probe + (1 + probe) * log_bounds(1 + probe, terms=80)[1]
    endpoint_upper += (tau - probe) * log_bounds(tau - probe, terms=80)[1] - tau * log_tau[0]
    assert endpoint_upper < 0
    margin = decay_lower - 1 - max(0, endpoint_upper) - height
    assert margin > F(4, 1000)

    coefficient = alpha * count * scale
    assert count == F(2546, 4375) and coefficient == F(346744832, 10**9)
    print(f'Probe-degree bound: {float(degree):.12f} < {float(2 * probe):.12f}.')
    print(f'Reflected endpoint: {float(endpoint_upper):.12f}; height: {float(height):.12f}.')
    print(f'Real margin: {float(margin):.12f}; coefficient: {coefficient} = {float(coefficient):.12f}.')


if __name__ == '__main__':
    certify()
