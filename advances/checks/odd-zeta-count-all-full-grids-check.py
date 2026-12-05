"""Exact rank-envelope and limiting coefficient checks for all full grids."""

from fractions import Fraction as F
from math import comb
from pathlib import Path
from runpy import run_path


def add(left, right):
    length = max(len(left), len(right))
    return [
        (left[i] if i < len(left) else 0) + (right[i] if i < len(right) else 0)
        for i in range(length)
    ]


def scale(polynomial, factor):
    return [factor * value for value in polynomial]


def multiply(left, right):
    result = [F(0)] * (len(left) + len(right) - 1)
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            result[i + j] += a * b
    return result


def evaluate(polynomial, point):
    result = F(0)
    for coefficient in reversed(polynomial):
        result = result * point + coefficient
    return result


def bernstein_coefficients(polynomial, left, right):
    degree = len(polynomial) - 1
    power = [
        (right - left)**j * sum(
            polynomial[i] * comb(i, j) * left**(i - j) for i in range(j, degree + 1)
        )
        for j in range(degree + 1)
    ]
    return [
        sum(power[j] * F(comb(i, j), comb(degree, j)) for j in range(i + 1))
        for i in range(degree + 1)
    ]


def rank_certificate():
    z_lo, z_hi = F(30396354, 10**8), F(30396356, 10**8)
    shared_hi = z_hi / 4
    stop = F(23, 25)
    switch = 1 / (4 * z_hi)
    assert 0 < switch < stop < 1
    envelopes = (
        (F(0), switch, [F(0), z_hi, -z_hi**2]),
        (switch, stop, [F(1, 24), 2 * z_hi / 3, -z_hi**2 / 3]),
    )
    gap = [F(1), F(-1)]
    minimum, interval_count = F(1), 0
    for left, right, envelope in envelopes:
        a = add([F(0), z_lo], scale(envelope, -1))
        y = scale(add([shared_hi], scale(a, -1)), 1 / z_lo)
        gain = add(a, scale(y, z_lo - z_hi / 2))
        polynomial = add(multiply(gain, multiply(gap, gap)), scale(multiply(y, y), -z_hi))
        width = (right - left) / 32
        for i in range(32):
            lo, hi = left + i * width, left + (i + 1) * width
            minimum = min(minimum, *bernstein_coefficients(polynomial, lo, hi))
            interval_count += 1
    assert evaluate(a, stop) > shared_hi and minimum > 0
    return z_lo, z_hi, minimum, interval_count


def certify():
    directory = Path(__file__).parent
    auxiliary = run_path(str(directory / "odd-zeta-count-fixed-span-limit-check.py"))
    base = run_path(str(directory / "odd-zeta-count-full-antichain-check.py"))
    certified_z_lo, certified_z_hi, minimum, interval_count = rank_certificate()
    arctan = auxiliary["arctan_bounds"]
    atan5, atan239 = arctan(F(1, 5)), arctan(F(1, 239))
    pi_lo, pi_hi = 16 * atan5[0] - 4 * atan239[1], 16 * atan5[1] - 4 * atan239[0]
    z_lo, z_hi = 3 / pi_hi**2, 3 / pi_lo**2
    assert certified_z_lo < z_lo <= z_hi < certified_z_hi

    _, (omega2_lo, omega2_hi) = base["euler_intervals"](10_000_000)
    w_lo, w_hi = 5 * omega2_lo / 24, 5 * omega2_hi / 24
    v_lo, v_hi = z_lo - w_hi, z_hi - w_lo
    assert 0 < v_lo <= v_hi
    coefficient_cube_lo = (1 - z_hi)**3 * 3 * pi_lo**2 / (16 * v_hi)
    coefficient_cube_hi = (1 - z_lo)**3 * 3 * pi_hi**2 / (16 * v_lo)
    assert F(157011, 100000)**3 < coefficient_cube_lo <= coefficient_cube_hi < F(157012, 100000)**3
    print(f"Positive rational Bernstein bound on all {interval_count} intervals: {float(minimum):.12g}.")
    print(f"Root-lattice coefficient in [{float(v_lo):.15f}, {float(v_hi):.15f}].")
    print("Proved limiting coefficient in (1.57011, 1.57012).")


if __name__ == "__main__":
    certify()
