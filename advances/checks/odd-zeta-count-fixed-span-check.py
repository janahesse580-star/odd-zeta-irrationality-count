"""Directed rational certificate for the fixed-span, sliding-window probes."""

from fractions import Fraction as F
from pathlib import Path
from runpy import run_path


def certify():
    directory = Path(__file__).parent
    rational = run_path(str(directory / "odd-zeta-count-rational-chebyshev-check.py"))
    basis = run_path(str(directory / "odd-zeta-count-chebyshev-probe-check.py"))
    orbit, multipliers = basis["ALL_ORBITS"], basis["MULTIPLIERS"]
    (omega_low, omega_high), (psi_low, _) = basis["BASE"]["euler_intervals"]()
    count, private, shared, square = multipliers["moment_shapes"]()
    union_low, union_high = (omega * (private + shared) for omega in (omega_low, omega_high))
    square_low = psi_low * (square + orbit["extra_square_shape"]())
    shared_high = omega_high * shared

    alpha, tau = F(29, 50), F(5000)
    surplus, beta = F(3573, 1000), F(2361, 1000)
    nullity = (1 - alpha) * count
    fraction = shared_high / union_low
    rank_gap = union_low - nullity
    assert 0 < fraction < 1 and rank_gap > shared_high
    assert rank_gap > (1 - multipliers["CUT"])**2 * fraction / (8 * (1 - fraction)**2)

    center = tau + F(1, 2)
    probe_low, probe_high = (center * surplus * z for z in (union_low, union_high))
    assert 0 < probe_low <= probe_high < tau
    log_bounds = basis["log_bounds"]
    endpoint = 1 + 2 * probe_high
    primitive = endpoint**2 * (log_bounds(endpoint)[1] / 2 - F(3, 4))
    assert primitive + F(3, 4) > 0
    cost = 2 + (primitive + F(3, 4)) / (2 * probe_low) - probe_low * log_bounds(center)[0]
    gain = probe_low * rational["double_integral_lower"](probe_high, center, log_bounds)
    decay = (1 + tau) * log_bounds(1 + tau)[0] - tau * log_bounds(tau)[1]
    height = (1 + 2 * tau) / (3 * surplus) * (union_high / nullity - square_low / union_high) * beta**3
    margin = decay + gain - cost - height
    coefficient = alpha * count * beta
    assert height > 0 and margin > F(18227, 10000)
    assert coefficient == F(178685124087, 214375000000)
    print(f"Probe interval [{float(probe_low):.12f}, {float(probe_high):.12f}].")
    print(f"Fixed-span cost < {float(cost):.12f}; rational diagonal gain > {float(gain):.12f}.")
    print(f"Height < {float(height):.12f}; exponent margin > {float(margin):.12f}.")
    print(f"Coefficient = {coefficient} = {float(coefficient):.15f}.")


if __name__ == "__main__":
    certify()
