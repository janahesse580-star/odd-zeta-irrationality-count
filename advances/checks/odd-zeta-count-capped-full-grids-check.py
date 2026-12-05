"""Exact coefficient certificate for the capped full-grid construction."""

from fractions import Fraction as F
from itertools import pairwise, product
from math import prod
from pathlib import Path
from runpy import run_path


DIRECTORY = Path(__file__).parent
POLYS = run_path(str(DIRECTORY / "odd-zeta-count-all-full-grids-check.py"))
BASE = run_path(str(DIRECTORY / "odd-zeta-count-full-antichain-check.py"))
LIMIT = run_path(str(DIRECTORY / "odd-zeta-count-fixed-span-limit-check.py"))
ADD, SCALE, MUL = POLYS["add"], POLYS["scale"], POLYS["multiply"]
BERNSTEIN = POLYS["bernstein_coefficients"]
EVALUATE = POLYS["evaluate"]


def trim_costs(cap, thresholds, cutoff_primes):
    primes = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31)
    masks = []
    for mask in product((False, True), repeat=len(primes)):
        density = prod(F(1, p) if seen else 1-F(1, p) for p, seen in zip(primes, mask))
        weight = prod(1-F(1, p) for p, seen in zip(primes, mask) if seen)
        top = F(1) if any(seen and p in cutoff_primes for p, seen in zip(primes, mask)) else cap
        masks.append((weight * top, density / weight))
    return [
        sum(density * (top - threshold)**2 / 2 for top, density in masks if top > threshold)
        for threshold in thresholds
    ]


def envelope_intervals(lines):
    endpoints = {F(0), F(1)}
    for i, (offset, slope) in enumerate(lines):
        for old_offset, old_slope in lines[:i]:
            point = (old_offset - offset) / (slope - old_slope)
            if 0 < point < 1:
                endpoints.add(point)

    intervals = []
    for left, right in pairwise(sorted(endpoints)):
        center = (left + right) / 2
        winner = max(lines, key=lambda line: line[0] + center * line[1])
        if intervals and intervals[-1][2] == winner:
            intervals[-1] = intervals[-1][0], right, winner
        else:
            intervals.append((left, right, winner))
    return intervals


def certify_rank(z_lo, z_all_hi, cap, gamma, cutoff_primes):
    thresholds = [cap * F(i, 80) for i in range(81)]
    costs = trim_costs(cap, thresholds, cutoff_primes)
    lines = [(-cost / z_lo, 1 - threshold * gamma / z_lo)
             for threshold, cost in zip(thresholds, costs)]
    assert costs[-1] == 0 and all(slope > 0 for _, slope in lines)
    quadratic_cost = z_all_hi / z_lo
    shared = quadratic_cost / 4
    high_gain = 1 - gamma / (2 * z_lo)
    spacing = [1 + gamma / 2, -1 - gamma, gamma / 2]
    smallest, denominator, total = F(1), F(1), 0

    for left, right, offset in envelope_intervals(lines):
        constant, slope = offset
        if constant + slope * left >= shared:
            break
        right = min(right, (shared - constant) / slope)
        denominator = min(denominator, EVALUATE(spacing, right))
        y = ADD([shared], SCALE(offset, -1))
        polynomial = ADD(
            MUL(ADD(offset, SCALE(y, high_gain)), MUL(spacing, spacing)),
            SCALE(MUL(y, y), -quadratic_cost),
        )
        width = (right - left) / 8
        for index in range(8):
            a, b = left + index * width, left + (index + 1) * width
            coefficients = BERNSTEIN(polynomial, a, b)
            smallest = min(smallest, *coefficients)
            total += len(coefficients)

    assert max(constant + slope for constant, slope in lines) > shared
    assert denominator > F(1317, 10000) and smallest > F(1498, 10**7)
    return total, smallest, denominator


def certify():
    cap, gamma, cutoff_primes = F(3, 4), F(3129, 10000), (2, 3)
    assert cap >= F(1, 2) and all(1 - F(1, p) <= cap for p in cutoff_primes)
    rho = prod(1 - F(1, p) for p in cutoff_primes)
    rho1 = prod(F(p, p + 1) for p in cutoff_primes)
    rho2 = prod(F(p*p, p*p + p - 1) for p in cutoff_primes)
    count = 1 - (1 - cap) * rho
    assert count == F(11, 12)

    arctan = LIMIT["arctan_bounds"]
    atan5, atan239 = arctan(F(1, 5)), arctan(F(1, 239))
    pi_lo, pi_hi = 16 * atan5[0] - 4 * atan239[1], 16 * atan5[1] - 4 * atan239[0]
    z_all_lo, z_all_hi = 3 / pi_hi**2, 3 / pi_lo**2
    z_factor = 1 - (1 - cap**2) * rho1
    z_lo, z_hi = z_all_lo * z_factor, z_all_hi * z_factor
    _, (psi_lo, psi_hi) = BASE["euler_intervals"](10_000_000)
    w_factor = F(5, 24) * (1 - (1 - cap**3) * rho2)
    w_lo, w_hi = psi_lo * w_factor, psi_hi * w_factor

    total, smallest, denominator = certify_rank(z_lo, z_all_hi, cap, gamma, cutoff_primes)
    v_lo, v_hi = z_lo**2 / gamma - w_hi, z_hi**2 / gamma - w_lo
    assert 0 < v_lo <= v_hi
    coefficient_cube_lo = (count - gamma)**3 * 3 * pi_lo**2 / (16 * v_hi)
    coefficient_cube_hi = (count - gamma)**3 * 3 * pi_hi**2 / (16 * v_lo)
    assert F(16450225, 10**7)**3 < coefficient_cube_lo <= coefficient_cube_hi < F(16450229, 10**7)**3
    print(f"Checked {total} positive Bernstein coefficients; smallest {float(smallest):.12g}.")
    print(f"Rank denominator lower bound {float(denominator):.12f}.")
    print("Proved limiting coefficient in (1.6450225, 1.6450229).")


if __name__ == "__main__":
    certify()
