"""Directed rational bounds for the prescribed-pole probe estimate."""

from fractions import Fraction as F
from functools import cache
from math import isqrt
from pathlib import Path
from runpy import run_path


def double_integral_lower(endpoint, center, log_bounds, subdivisions=64):
    """Lower-bound the square integral of log(u(x)+u(y)) by chords."""
    scale = 10**10
    values = []
    for index in range(subdivisions + 1):
        point = F(1, 2) + endpoint * index / subdivisions
        square = 1 - (point / center)**2
        assert square > 0
        values.append(isqrt(square.numerator * scale**2 // square.denominator))

    @cache
    def directed_log(numerator):
        low, _ = log_bounds(F(numerator, scale))
        return low.numerator * scale // low.denominator

    weights = [1] + [2] * (subdivisions - 1) + [1]
    weighted_sum = 0
    for i, left in enumerate(values):
        for j in range(i + 1):
            multiplicity = 1 if i == j else 2
            weighted_sum += (
                multiplicity * weights[i] * weights[j] * directed_log(left + values[j])
            )
    assert weighted_sum > 0
    return F(weighted_sum, scale * (2 * subdivisions)**2)


def certify():
    basis = run_path(str(Path(__file__).with_name("odd-zeta-count-chebyshev-probe-check.py")))
    orbit, multipliers = basis["ALL_ORBITS"], basis["MULTIPLIERS"]
    (omega_low, omega_high), (psi_low, _) = basis["BASE"]["euler_intervals"]()
    count, private, shared, square = multipliers["moment_shapes"]()
    union_low = omega_low * (private + shared)
    union_high = omega_high * (private + shared)
    square_low = psi_low * (square + orbit["extra_square_shape"]())
    shared_high = omega_high * shared

    alpha, tau, surplus, beta, prime_floor = F(29, 50), F(5000), F(353, 100), F(4383, 2000), F(1, 100)
    nullity = (1 - alpha) * count
    fraction = shared_high / union_low
    rank_gap = union_low - nullity
    assert 0 < fraction < 1 and rank_gap > shared_high
    assert rank_gap > (1 - multipliers["CUT"])**2 * fraction / (8 * (1 - fraction)**2)

    center = tau + F(1, 2)
    probe_low, probe_high = (center * surplus * z for z in (union_low, union_high))
    assert 1 < probe_low <= probe_high < tau
    log_bounds = basis["log_bounds"]
    upper_endpoint = 1 + 2 * probe_high
    primitive = upper_endpoint**2 * (log_bounds(upper_endpoint)[1] / 2 - F(3, 4))
    assert primitive + F(3, 4) > 0
    diagonal_cost = (
        2 + probe_high / 2 + (primitive + F(3, 4)) / (2 * probe_low)
        - probe_low * log_bounds(center)[0]
    )
    diagonal_gain = probe_low * double_integral_lower(probe_high, center, log_bounds)
    image_index = probe_low / 4 + (1 - prime_floor) / 2
    image_index -= (1 - prime_floor**2) / (16 * probe_low)
    decay = (1 + tau) * log_bounds(1 + tau)[0] - tau * log_bounds(tau)[1]
    height = (1 + 2 * tau) / (3 * surplus) * (union_high / nullity - square_low / union_high) * beta**3
    margin = decay + diagonal_gain + image_index - diagonal_cost - height
    coefficient = alpha * count * beta
    assert 0 < height and margin > 1
    assert coefficient == F(331714061361, 428750000000)
    print(f"Probe interval [{float(probe_low):.12f}, {float(probe_high):.12f}].")
    print(f"Unnormalized average cost < {float(diagonal_cost):.12f}; rational diagonal gain > {float(diagonal_gain):.12f}.")
    print(f"Image index > {float(image_index):.12f}; height < {float(height):.12f}.")
    print(f"Exponent margin > {float(margin):.12f}.")
    print(f"Coefficient = {coefficient} = {float(coefficient):.15f}.")


if __name__ == "__main__":
    certify()
