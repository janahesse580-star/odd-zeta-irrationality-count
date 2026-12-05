"""Check the rational-test budgets against the exact smooth-core input."""

from fractions import Fraction as F
from pathlib import Path
from runpy import run_path


def certify():
    smooth = run_path(str(Path(__file__).with_name('odd-zeta-count-smooth-cores-check.py')))
    count, size, private, square, theta, bands = smooth['BASE']['band_moments'](smooth['supply_bounds']())
    log_bounds = smooth['log_bounds']
    alpha, tau = F(451, 625), F(283, 125)
    eta, scale, probe = F(281, 250), F(591, 1000), F(1011, 2000)

    assert len(bands) == 28
    assert private / count > max(theta, 1 - alpha + theta * alpha)
    assert tau > 1 + probe
    assert (250 * tau).denominator == 1

    shape = 1 + 2 * tau
    degree = shape * eta * size
    assert degree < 2 * probe

    height = shape / 2 * (size / ((1 - alpha) * count) - square / size)
    height *= F(2, 3) * scale**3 / eta
    assert height < F(1263, 2500)

    decay = (1 + tau) * log_bounds(1 + tau, terms=24)[0]
    decay -= tau * log_bounds(tau, terms=24)[1]
    assert decay > F(2011, 1000)
    margin = decay - 1 - probe - height
    assert margin > F(3, 10000)

    coefficient = count * alpha * scale
    assert coefficient == F(1556332899, 12500000000)
    print(f'Probe-degree bound: {float(degree):.12f} < {float(2 * probe):.12f}.')
    print(f'Height bound: {float(height):.12f}; real-exponent margin: {float(margin):.12f}.')
    print(f'Limiting coefficient: {coefficient} = {float(coefficient):.12f}.')


if __name__ == '__main__':
    certify()
