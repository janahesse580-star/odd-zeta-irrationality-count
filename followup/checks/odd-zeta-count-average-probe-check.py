"""Exact Euler and integrated probe bounds for the half-grid image determinant."""

from fractions import Fraction as F
from pathlib import Path
from runpy import run_path


ALL_ORBITS = run_path(str(Path(__file__).with_name("odd-zeta-count-all-orbit-content-check.py")))
MULTIPLIERS = ALL_ORBITS["MULTIPLIERS"]
BASE = ALL_ORBITS["BASE"]
ALPHA, TAU, SURPLUS, SCALE = F(29, 50), F(21), F(11, 5), F(144, 125)
COST_CAP = F(8)


def log_bounds(value):
    return BASE["log_bounds"](value, terms=120)


def primitive_bounds(value):
    """Enclose a primitive of u log u."""
    low, high = log_bounds(value)
    return value**2 * (low / 2 - F(1, 4)), value**2 * (high / 2 - F(1, 4))


def average_probe_upper(probe_low, probe_high):
    assert 0 < probe_low <= probe_high < TAU - 1
    tau_log = log_bounds(TAU)
    endpoint_high = (probe_high + (1 + probe_high) * log_bounds(1 + probe_high)[1]
                     + (TAU - probe_high) * log_bounds(TAU - probe_high)[1]
                     - TAU * tau_log[0])

    # Convexity and G(0)=0 control the upper side. For the lower side use
    # G(h) >= TAU * (x + x*log(x) + (1-x)*log(1-x)), x=h/TAU.
    # The minimum is -log(1+exp(-1)), greater than -3/8 since exp(1)>8/3.
    assert endpoint_high < COST_CAP and F(3, 8) * TAU < COST_CAP

    integral_high = (probe_high**2 / 2 + primitive_bounds(1 + probe_high)[1] + F(1, 4)
                     + primitive_bounds(TAU)[1] - primitive_bounds(TAU - probe_high)[0]
                     - probe_high * TAU * tau_log[0])
    integral_high += COST_CAP * (probe_high - probe_low)
    assert integral_high < 0
    return integral_high / probe_high, endpoint_high


def certify():
    (omega_low, omega_high), (psi_low, _) = BASE["euler_intervals"]()
    count, private, shared, square = MULTIPLIERS["moment_shapes"]()
    union_low = omega_low * (private + shared)
    union_high = omega_high * (private + shared)
    square_low = psi_low * (square + ALL_ORBITS["extra_square_shape"]())
    shared_high = omega_high * shared
    nullity = (1 - ALPHA) * count

    fraction = shared_high / union_low
    first_rank_margin = union_low - nullity - shared_high
    second_rank_margin = (union_low - nullity
                          - (1 - MULTIPLIERS["CUT"])**2 * fraction / (8 * (1 - fraction)**2))
    assert 0 < fraction < 1 and first_rank_margin > 0 and second_rank_margin > 0

    shape = 1 + 2 * TAU
    probe_low, probe_high = (shape * SURPLUS * u / 2 for u in (union_low, union_high))
    avg_high, endpoint_high = average_probe_upper(probe_low, probe_high)
    decay = (1 + TAU) * log_bounds(1 + TAU)[0] - TAU * log_bounds(TAU)[1]
    height = shape / 3 * (union_high / nullity - square_low / union_high) * SCALE**3 / SURPLUS
    margin = decay - 1 - avg_high - height
    assert 0 < height and avg_high < -F(19439, 10000) and margin > F(2756, 10**6)

    coefficient = ALPHA * count * SCALE
    assert coefficient == F(1362275406, 3349609375)
    print(f"Probe endpoint in [{float(probe_low):.12f}, {float(probe_high):.12f}].")
    print(f"Rank margins >{float(first_rank_margin):.12f}, {float(second_rank_margin):.12f}.")
    print(f"Average probe cost <{float(avg_high):.12f}; endpoint cost <{float(endpoint_high):.12f}.")
    print(f"Height <{float(height):.12f}; exponent margin >{float(margin):.12f}.")
    print(f"Coefficient = {coefficient} = {float(coefficient):.15f}.")


if __name__ == "__main__":
    certify()
