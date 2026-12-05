"""Rational certificate for even probes and Chebyshev row-volume decay."""

from fractions import Fraction as F
from pathlib import Path
from runpy import run_path


ALL_ORBITS = run_path(str(Path(__file__).with_name("odd-zeta-count-all-orbit-content-check.py")))
MULTIPLIERS = ALL_ORBITS["MULTIPLIERS"]
BASE = ALL_ORBITS["BASE"]
ALPHA, TAU = F(29, 50), F(200)
ELLIPSE, SURPLUS, SCALE = F(2), F(71, 25), F(1817, 1000)


def log_bounds(value):
    """Reduce to [1,2] before using the directed atanh series."""
    assert value > 0
    exponent = 0
    while value >= 2:
        value /= 2
        exponent += 1
    while value < 1:
        value *= 2
        exponent -= 1
    log_two = BASE["log_bounds"](F(2), terms=24)
    low, high = BASE["log_bounds"](value, terms=24) if value > 1 else (F(0), F(0))
    if exponent < 0:
        return low + exponent * log_two[1], high + exponent * log_two[0]
    return low + exponent * log_two[0], high + exponent * log_two[1]


def primitive(value, side, subtraction):
    return value**2 * (log_bounds(value)[side] / 2 - subtraction)


def integrated_cost_upper(virtual, probe, balance=True):
    """Upper bound for the integral of G_virtual plus the even-row cost K_virtual."""
    cost = (
        probe**2 / 2 + primitive(1 + probe, 1, F(1, 4)) + F(1, 4)
        + primitive(virtual, 1, F(1, 4)) - primitive(virtual - probe, 0, F(1, 4))
        - probe * virtual * log_bounds(virtual)[0]
    )
    if balance:
        # H(u) = u^2 log(u)/2 - 3u^2/4 is a primitive of u log(u)-u.
        cost += (primitive(1 + 2 * probe, 1, F(3, 4)) + F(3, 4)) / 2
        cost -= primitive(1 + probe, 0, F(3, 4)) + F(3, 4)
        cost -= primitive(virtual + 1 + probe, 0, F(3, 4))
        cost += primitive(virtual + 1, 1, F(3, 4))
        cost += probe * (virtual + 1) * (log_bounds(virtual + 1)[1] - 1)
    return cost


def certify():
    (omega_low, omega_high), (psi_low, _) = BASE["euler_intervals"]()
    count, private, shared, square = MULTIPLIERS["moment_shapes"]()
    union_low = omega_low * (private + shared)
    union_high = omega_high * (private + shared)
    square_low = psi_low * (square + ALL_ORBITS["extra_square_shape"]())
    shared_high = omega_high * shared
    nullity = (1 - ALPHA) * count

    fraction = shared_high / union_low
    rank_first = union_low - nullity - shared_high
    rank_second = union_low - nullity - (1 - MULTIPLIERS["CUT"])**2 * fraction / (8 * (1-fraction)**2)
    assert 0 < fraction < 1 and rank_first > 0 and rank_second > 0

    shape = 1 + 2 * TAU
    probe_low, probe_high = (shape * SURPLUS * u / 2 for u in (union_low, union_high))
    radius = (ELLIPSE + 1 / ELLIPSE) / 2
    virtual = (TAU + F(1, 2)) / radius - F(1, 2)
    assert ELLIPSE > 1 and 3 < virtual < TAU and 0 < probe_low <= probe_high < virtual

    # On [0,virtual], convexity bounds G above by virtual+I(virtual) <= 2*virtual.
    # The entropy bound gives G >= -virtual*log(2), and -virtual <= K <= 0.
    integral = integrated_cost_upper(virtual, probe_high) + 2 * TAU * (probe_high - probe_low)
    assert integral < 0
    average = integral / probe_high - probe_low * log_bounds(ELLIPSE)[0]
    decay = (1 + TAU) * log_bounds(1 + TAU)[0] - TAU * log_bounds(TAU)[1]
    height = shape / 3 * (union_high / nullity - square_low / union_high) * SCALE**3 / SURPLUS
    margin = decay - 1 - average - height
    assert 0 < height and average < -F(136769, 1000) and margin > F(813, 10000)

    coefficient = ALPHA * count * SCALE
    assert coefficient == F(137514134039, 214375000000)
    print(f"Probe endpoint in [{float(probe_low):.12f}, {float(probe_high):.12f}], below virtual cutoff {virtual}.")
    print(f"Rank margins >{float(rank_first):.12f}, {float(rank_second):.12f}.")
    print(f"Average probe cost <{float(average):.12f}; height <{float(height):.12f}.")
    print(f"Exponent margin >{float(margin):.12f}.")
    print(f"Coefficient = {coefficient} = {float(coefficient):.15f}.")


if __name__ == "__main__":
    certify()
