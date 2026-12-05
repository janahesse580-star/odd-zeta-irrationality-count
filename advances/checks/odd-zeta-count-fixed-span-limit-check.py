"""Directed check of the limiting fixed-span coefficient."""

from fractions import Fraction as F
from pathlib import Path
from runpy import run_path


def arctan_bounds(argument, terms=14):
    total = sum((-1)**k * argument**(2 * k + 1) / (2 * k + 1) for k in range(terms))
    endpoint = total + (-1)**terms * argument**(2 * terms + 1) / (2 * terms + 1)
    return min(total, endpoint), max(total, endpoint)


def certify():
    orbit = run_path(str(Path(__file__).with_name("odd-zeta-count-all-orbit-content-check.py")))
    multipliers, base = orbit["MULTIPLIERS"], orbit["BASE"]
    (omega_low, omega_high), (psi_low, psi_high) = base["euler_intervals"](10_000_000)
    count, private, shared, square = multipliers["moment_shapes"]()
    z_lo, z_hi = (omega * (private + shared) for omega in (omega_low, omega_high))
    w_lo, w_hi = (psi * (square + orbit["extra_square_shape"]()) for psi in (psi_low, psi_high))
    alpha = F(29, 50)
    nullity = (1 - alpha) * count
    shared_hi = omega_high * shared
    ratio = shared_hi / z_lo
    rank_gap = z_lo - nullity
    assert 0 < ratio < 1 and rank_gap > shared_hi
    assert rank_gap > (1 - multipliers["CUT"])**2 * ratio / (8 * (1 - ratio)**2)

    v_lo, v_hi = z_lo**2 / nullity - w_hi, z_hi**2 / nullity - w_lo
    assert 0 < v_lo <= v_hi
    atan5, atan239 = arctan_bounds(F(1, 5)), arctan_bounds(F(1, 239))
    pi_lo, pi_hi = 16 * atan5[0] - 4 * atan239[1], 16 * atan5[1] - 4 * atan239[0]
    cube_lo = (alpha * count)**3 * 3 * pi_lo**2 / (16 * v_hi)
    cube_hi = (alpha * count)**3 * 3 * pi_hi**2 / (16 * v_lo)

    coefficient_floor, expression_ceiling = F(8339132, 10**7), F(8339135, 10**7)
    assert coefficient_floor**3 < cube_lo <= cube_hi < expression_ceiling**3
    print(f"Residual root-lattice coefficient in [{float(v_lo):.15f}, {float(v_hi):.15f}].")
    print(f"Closed-form coefficient in ({float(coefficient_floor):.7f}, {float(expression_ceiling):.7f}).")


if __name__ == "__main__":
    certify()
