"""Exact coefficient certificate for full grids with weighted caps."""

from fractions import Fraction as F
from itertools import product
from math import ceil, factorial, floor, prod
from pathlib import Path
from runpy import run_path


BASE = run_path(str(Path(__file__).with_name("odd-zeta-count-capped-full-grids-check.py")))
ADD, SCALE, MUL = BASE["ADD"], BASE["SCALE"], BASE["MUL"]
TRIM_PRIMES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31)
HIGH_PRIMES = (2, 3, 5, 7, 11)
HIGH_SWITCH = F(1, 30)


def masks(primes):
    for flags in product((False, True), repeat=len(primes)):
        active = tuple(p for p, flag in zip(primes, flags) if flag)
        density = prod(F(1, p) if flag else 1 - F(1, p) for p, flag in zip(primes, flags))
        weight = prod((1 - F(1, p) for p in active), start=F(1))
        yield active, density, weight


def cap_length(active, cap, cap_primes):
    weight = prod((1 - F(1, p) for p in active if p in cap_primes), start=F(1))
    return min(F(1), cap / weight)


def moment_factors(cap, cap_primes):
    count = z = w = F(0)
    for active, density, weight in masks(cap_primes):
        end = cap_length(active, cap, cap_primes)
        count += density * end
        z += density * weight * end**2
        w += density * weight**2 * end**3
    z /= prod(1 - F(1, p**2) for p in cap_primes)
    w /= prod(1 - F(2, p**2) + F(1, p**3) for p in cap_primes)
    return count, z, w


def zero_envelope(cap, cap_primes, gamma, z_lo):
    rows = [(weight * cap_length(active, cap, cap_primes), density / weight)
            for active, density, weight in masks(TRIM_PRIMES)]
    thresholds = [cap * F(i, 90) for i in range(91)]
    costs = [sum(density * (top - l)**2 / 2 for top, density in rows if top > l)
             for l in thresholds]
    lines = [(-cost / z_lo, 1 - gamma * l / z_lo) for l, cost in zip(thresholds, costs)]
    assert costs[-1] == 0 and all(slope > 0 for _, slope in lines)
    return lines


def high_pieces(gamma, shared):
    """Return (y endpoints, loss polynomial, cumulative density) in each piece."""
    yield F(0), min(shared, HIGH_SWITCH / gamma), [F(0), gamma / 2, -3 * gamma**2 / 2], F(1, 3)
    rows = sorted(((weight / 2, density / weight) for _, density, weight in masks(HIGH_PRIMES)),
                  reverse=True)
    s = u = v = F(0)
    for (top, density), (next_top, _) in zip(rows, rows[1:] + [(F(0), F(0))]):
        s += density
        u += density * top
        v += density * top**2
        left, right = max(HIGH_SWITCH, u - s * top), min(gamma * shared, u - s * next_top)
        if left < right:
            yield left / gamma, right / gamma, [(v - u**2 / s) / 2, u * gamma / s,
                                                  -gamma**2 / (2 * s)], s


def spacing(gamma):
    gap = [F(1), F(-1)]
    t = SCALE(gap, gamma)
    approximation = power = [F(1)]
    for degree in range(1, 4):
        power = MUL(power, t)
        approximation = ADD(approximation, SCALE(power, F(1, factorial(degree + 1))))
    return MUL(gap, approximation)


def gain_polynomial(offset, y, loss, spacing_squared, ratio, z_lo):
    y_squared = MUL(y, y)
    high = ADD(ADD([loss[0]], SCALE(y, loss[1])), SCALE(y_squared, loss[2]))
    gain = ADD(ADD(offset, y), SCALE(high, -1 / z_lo))
    return ADD(MUL(gain, spacing_squared), SCALE(y_squared, -ratio))


def check_rank(cap, cap_primes, gamma, z_lo, z_all_hi):
    lines = zero_envelope(cap, cap_primes, gamma, z_lo)
    ratio = z_all_hi / z_lo
    shared = ratio / 4
    denominator = spacing(gamma)
    denominator_squared = MUL(denominator, denominator)
    pieces = list(high_pieces(gamma, shared))
    assert pieces[0][0] == 0 and pieces[-1][1] == shared
    assert all(left[1] == right[0] for left, right in zip(pieces, pieces[1:]))
    assert all(ratio * 2 * z_lo * density > gamma**2 * denominator[0]**2
               for _, _, _, density in pieces)
    assert max(constant + slope for constant, slope in lines) > shared

    smallest = min_denominator = F(1)
    total = 0
    for left, right, offset in BASE["envelope_intervals"](lines):
        constant, slope = offset
        y_intercept = shared - constant
        if y_intercept <= slope * left:
            break
        right = min(right, y_intercept / slope)
        min_denominator = min(min_denominator, BASE["EVALUATE"](denominator, right))
        for y_left, y_right, loss, _ in pieces:
            end = min(right, (y_intercept - y_left) / slope)
            if left >= end:
                continue
            cut = max(left, min(end, (y_intercept - y_right) / slope))
            checks = [(left, end, [y_left]), (left, cut, [y_right]),
                      (cut, end, [y_intercept, -slope])]
            for start, stop, y in checks:
                if start >= stop or y == [0]:
                    continue
                polynomial = gain_polynomial(offset, y, loss, denominator_squared, ratio, z_lo)
                width = (stop - start) / 8
                for i in range(8):
                    coefficients = BASE["BERNSTEIN"](polynomial, start + i * width, start + (i + 1) * width)
                    smallest = min(smallest, *coefficients)
                    assert min(coefficients) > 0, (float(start), float(stop), float(min(coefficients)))
                    total += len(coefficients)
    assert min_denominator > 0 and total > 0
    return total, smallest, min_denominator, len(pieces)


def certify(cap, cap_primes, gamma, lower, upper):
    assert F(1, 2) <= cap <= 1 and 0 < gamma < 1
    assert set(cap_primes) <= set(TRIM_PRIMES)
    count, z_factor, w_factor = moment_factors(cap, cap_primes)
    assert count > gamma
    arctan = BASE["LIMIT"]["arctan_bounds"]
    atan5, atan239 = arctan(F(1, 5)), arctan(F(1, 239))
    pi_lo, pi_hi = 16 * atan5[0] - 4 * atan239[1], 16 * atan5[1] - 4 * atan239[0]
    z_all_lo, z_all_hi = 3 / pi_hi**2, 3 / pi_lo**2
    z_lo, z_hi = z_all_lo * z_factor, z_all_hi * z_factor
    _, (psi_lo, psi_hi) = BASE["BASE"]["euler_intervals"](10_000_000)
    w_lo, w_hi = F(5, 24) * w_factor * psi_lo, F(5, 24) * w_factor * psi_hi

    precision = 10**12
    rank_z_lo = F(floor(z_lo * precision), precision)
    rank_z_all_hi = F(ceil(z_all_hi * precision), precision)
    total, smallest, denominator, pieces = check_rank(cap, cap_primes, gamma, rank_z_lo, rank_z_all_hi)
    v_lo, v_hi = z_lo**2 / gamma - w_hi, z_hi**2 / gamma - w_lo
    assert 0 < v_lo <= v_hi
    cube_lo = (count - gamma)**3 * 3 * pi_lo**2 / (16 * v_hi)
    cube_hi = (count - gamma)**3 * 3 * pi_hi**2 / (16 * v_lo)
    assert lower**3 < cube_lo <= cube_hi < upper**3
    print(f"Cap {cap}, primes {cap_primes}, gamma {gamma}; K={count}.")
    print(f"Checked {total} Bernstein coefficients and {pieces} high-row pieces; minimum {float(smallest):.12g}.")
    print(f"Rank denominator lower bound {float(denominator):.12f}.")
    print(f"Approximate directed endpoints: {float(cube_lo)**(1/3):.10f}, {float(cube_hi)**(1/3):.10f}.")
    print(f"Proved limiting coefficient in ({float(lower)}, {float(upper)}).")


if __name__ == "__main__":
    certify(F(2, 3), (2, 3, 5, 7, 11), F(3457, 10000), F(16722059, 10**7), F(16722061, 10**7))
