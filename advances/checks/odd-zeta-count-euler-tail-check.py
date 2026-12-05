"""Directed Euler-product distributions for the private hinge integrals."""

from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import ceil, prod
from pathlib import Path
from runpy import run_path


HERE = Path(__file__).resolve().parent
PREVIOUS = run_path(str(HERE / "odd-zeta-count-mean-private-check.py"))
SOURCE = PREVIOUS["SOURCE"]
TRIM = SOURCE["TRIM"]
LOW = SOURCE["LOW"]
HINGE = SOURCE["HINGE"]
GRID = 50_000
ROUND = 10 ** 22
CUTOFF = 997


def product_states(primes, grid, upward):
    """Integer probability numerators for the directed product."""
    states = {grid: 1}
    denominator = 1
    for p in primes:
        result = {key: mass * (p - 1) for key, mass in states.items()}
        for key, mass in states.items():
            index = (key * (p - 1) + (p - 1 if upward else 0)) // p
            result[index] = result.get(index, 0) + mass
        states = result
        denominator *= p
    assert sum(states.values()) == denominator
    assert min(states) > 0 and max(states) == grid
    return states, denominator


def suffix_bounds(states, denominator, grid):
    """Outward fixed-point bounds for the three needed suffix moments."""
    value = [None] * (grid + 2)
    value[-1] = (0, 0, 0, 0, 0, 0)
    mass = first = inverse_lower = inverse_upper = 0
    for i in range(grid, 0, -1):
        if i not in states:
            value[i] = value[i + 1]
            continue
        count = states[i]
        mass += count
        first += i * count
        lo, remainder = divmod(ROUND * grid * count, denominator * i)
        inverse_lower += lo
        inverse_upper += lo + bool(remainder)
        a, r0 = divmod(ROUND * first, denominator * grid)
        b, r1 = divmod(ROUND * mass, denominator)
        value[i] = (a, a + bool(r0), b, b + bool(r1), inverse_lower, inverse_upper)
    return value


@lru_cache(None)
def curves():
    primes = LOW["BASE"]["BASE"]["odd_primes"](CUTOFF)
    primes = tuple(p for p in primes if p not in TRIM)
    curves = []
    for upper in (False, True):
        states, denominator = product_states(primes, GRID, upper)
        print("Upper" if upper else "Lower", "Euler tail states", len(states), flush=True)
        curves.append(suffix_bounds(states, denominator, GRID))
    return tuple(curves)


def half_antiderivative(weight, price, endpoint, suffix, upper):
    if not endpoint or weight * endpoint <= price:
        return F(0)
    scale = weight * endpoint
    x = price / scale
    n, d = x.numerator, x.denominator
    start = GRID * n // d + 1
    first_lo, first_hi, mass_lo, mass_hi, inv_lo, inv_hi = suffix[start]
    if upper:
        numerator = d * d * first_hi - 2 * n * d * mass_lo + n * n * inv_hi
    else:
        numerator = d * d * first_lo - 2 * n * d * mass_hi + n * n * inv_lo
    return endpoint * scale * F(max(0, numerator), 2 * d * d * ROUND)


@lru_cache(None)
def remaining_mean_bounds():
    full_lower = LOW["JOINT"]["tail_mean_lower"](TRIM)
    atan = LOW["BASE"]["LIMIT"]["arctan_bounds"]
    pi_lower = 16 * atan(F(1, 5))[0] - 4 * atan(F(1, 239))[1]
    full_upper = 6 / (pi_lower ** 2 * prod(1 - F(1, p * p) for p in TRIM))
    full_upper = F(ceil(10 ** 12 * full_upper), 10 ** 12)
    finite_lower, finite_upper, _ = PREVIOUS["upper_and_lower_moments"]()
    lower = full_lower / finite_upper
    upper = full_upper / finite_lower
    assert 0 < lower <= upper < 1
    return lower, upper


def upper_hinge(weight, price, left, right):
    if weight * right <= price:
        return F(0)
    _, suffix = curves()
    _, residual = remaining_mean_bounds()
    return residual * (half_antiderivative(weight, price, right, suffix, True)
                       - half_antiderivative(weight, price, left, suffix, False))


def lower_hinge(weight, price, left, right):
    residual, _ = remaining_mean_bounds()
    weight *= residual
    if weight * right <= price:
        return F(0)
    suffix, _ = curves()
    return max(F(0), half_antiderivative(weight, price, right, suffix, False)
               - half_antiderivative(weight, price, left, suffix, True))


def check_small_distribution():
    """Compare the suffix formula with a direct sum over 16 prime masks."""
    primes = (37, 41, 43, 47)
    samples = []
    for hits in product((False, True), repeat=len(primes)):
        weight = prod(F(p - 1, p) for p, hit in zip(primes, hits) if hit)
        probability = prod(F(1 if hit else p - 1, p) for p, hit in zip(primes, hits))
        samples.append((weight, probability))
    corners = (F(1, 5), F(1, 4), F(2, 5), F(3, 5))
    for upper in (False, True):
        states, denominator = product_states(primes, GRID, upper)
        suffix = suffix_bounds(states, denominator, GRID)
        for price in (F(0), F(1, 6), F(1, 4), F(1, 3), F(3, 5)):
            for left, right in zip(corners, corners[1:]):
                exact = sum(mass * HINGE(y, price, left, right) for y, mass in samples)
                rounded = sum(
                    F(mass, denominator) * HINGE(F(y, GRID), price, left, right)
                    for y, mass in states.items()
                )
                low = (half_antiderivative(F(1), price, right, suffix, False)
                       - half_antiderivative(F(1), price, left, suffix, True))
                high = (half_antiderivative(F(1), price, right, suffix, True)
                        - half_antiderivative(F(1), price, left, suffix, False))
                assert low <= rounded <= high
                assert exact <= rounded if upper else rounded <= exact


@lru_cache(None)
def costs_at_prices(cap, primes, prices):
    exterior = tuple(SOURCE["nonlinear_rows"](cap, primes))
    interior = SOURCE["internal_intervals"](cap, primes)
    costs = []
    for price in prices:
        plain = outside = inside = F(0)
        for density, weight, end, shared, bands in exterior:
            if weight * end > price:
                plain += density * upper_hinge(weight, price, shared, end)
            for left, right, ratio, weight, price_factor in bands:
                start = price_factor * price
                if weight * right > start:
                    positive = lower_hinge(weight, start, left, right)
                    negative = upper_hinge(weight, start + price, left, right)
                    outside += density * ratio * max(F(0), positive - negative)
        for density, weight, left, right, hinges in interior:
            if weight * right <= price * hinges[0][0]:
                continue
            credit = F(0)
            for threshold, slope in hinges:
                start = threshold * price
                if weight * right > start:
                    bound = lower_hinge if slope > 0 else upper_hinge
                    credit += slope * bound(weight, start, left, right)
            inside += density * max(F(0), credit)
        cost = plain - outside - inside
        assert cost >= 0
        costs.append(cost)
    return tuple(costs)


def private_envelope(cap, primes, gamma, z_lo):
    original = SOURCE["original_costs"](cap, primes)
    thresholds = SOURCE["THRESHOLDS"]
    prices = tuple(cap * F(i, 90) for i in thresholds)
    revised = dict(zip(thresholds, costs_at_prices(cap, primes, prices)))
    lines = [(-min(cost, revised.get(i, cost)) / z_lo, 1 - gamma * cap * F(i, 90) / z_lo)
             for i, cost in enumerate(original)]
    balanced = z_lo / (2 * gamma)
    assert 0 < balanced <= cap
    [balanced_cost] = costs_at_prices(cap, primes, (balanced,))
    lines.append((-balanced_cost / z_lo, F(1, 2)))
    print("Balanced private plus half", float(F(1, 2) - balanced_cost / z_lo), flush=True)
    return lines


def certify(cap, gamma, lower, upper):
    LOW["private_envelope"] = private_envelope
    SOURCE["CHECKER"]["certify"](
        cap, gamma, lower, upper, primes=SOURCE["PRIMES"], refinement_floor=F(1, 10)
    )


if __name__ == "__main__":
    check_small_distribution()
    certify(F("0.43"), F("0.333994"), F("1.72540225"), F("1.72540243"))
