"""Check the half-step grids and rational-test budgets with exact arithmetic."""

from fractions import Fraction as F
from math import gcd
from pathlib import Path
from runpy import run_path


def grid(scale):
    return {F(2*index+1, 2*scale) for index in range(scale)}


def grid_checks():
    for scale in range(1, 65):
        phases = grid(scale)
        assert len(phases) == scale
        assert all(0 < phase < 1 and 1-phase in phases for phase in phases)
        denominators = {phase.denominator for phase in phases}
        assert denominators == {d for d in range(1, 2*scale+1)
                                if 2*scale % d == 0 and (2*scale//d) % 2 == 1}
        for denominator in denominators:
            assert {phase for phase in phases if phase.denominator == denominator} == {
                F(numerator, denominator) for numerator in range(1, denominator)
                if gcd(numerator, denominator) == 1}
        private = {phase for phase in phases if phase.denominator == 2*scale}
        for other in range(1, 65):
            assert (private <= grid(other)) == (other % scale == 0 and (other//scale) % 2 == 1)


def certify():
    smooth = run_path(str(Path(__file__).with_name('odd-zeta-count-smooth-cores-check.py')))
    old_count, old_size, old_private, old_square, theta, bands = smooth['BASE']['band_moments'](
        smooth['supply_bounds']())
    count, size, private, square = 2*old_count, 2*old_size, 2*old_private, 2*old_square
    alpha, tau, eta, beta, probe = F(451, 625), F(283, 125), F(281, 500), F(4691, 10000), F(1011, 2000)
    assert len(bands) == 28
    assert private/count > max(theta, 1-alpha+theta*alpha)
    assert tau > 1+probe and (250*tau).denominator == 1

    a = 1+2*tau
    degree = a*eta*size
    height = a/2*(size/((1-alpha)*count)-square/size)*F(2, 3)*beta**3/eta
    log_bounds = smooth['log_bounds']
    decay = (1+tau)*log_bounds(1+tau, terms=24)[0]-tau*log_bounds(tau, terms=24)[1]
    margin = decay-1-probe-height
    assert 0 < degree < 2*probe and 0 < height < F(1263, 2500) and margin > F(4, 10000)
    coefficient = alpha*count*beta
    assert coefficient == F(12353227799, 62500000000)
    print(f'K*={count}; d/(sn) <= {float(degree):.12f}; height/(sn) <= {float(height):.12f}.')
    print(f'Exponent margin = {float(margin):.12f}; coefficient = {coefficient} = {float(coefficient):.12f}.')


if __name__ == '__main__':
    grid_checks()
    certify()
