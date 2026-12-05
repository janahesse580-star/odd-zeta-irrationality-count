"""Exact counting certificate with variance control and a balanced private price."""

from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path
from runpy import run_path


HERE = Path(__file__).resolve().parent
PREVIOUS = run_path(str(HERE / "odd-zeta-count-mean-private-check.py"))
SOURCE = PREVIOUS["SOURCE"]
LOW = SOURCE["LOW"]
HINGE = SOURCE["HINGE"]
MEAN_LO, MEAN_HI, SECOND_HI = PREVIOUS["upper_and_lower_moments"]()
VARIANCE = 1 - 2 * MEAN_LO + SECOND_HI
OPTIONS = (F(1, 100), F(1, 40), F(1, 20), F(1, 10), F(1, 4), F(1, 2))
PENALTIES = tuple((rho, (1 + rho) * VARIANCE / (4 * rho)) for rho in OPTIONS)


def upper_hinge(weight, price, left, right):
    """Integrate an upper bound on E[(weight*t*Y-price)_+] over the interval."""
    mean_bound = MEAN_HI * HINGE(weight, price, left, right)
    if not mean_bound or not price:
        return mean_bound
    gains = [F(0)]
    saving = price * (1 - MEAN_HI)
    for rho, penalty in PENALTIES:
        low = max(left, (1 + rho) * price / weight)
        high = min(right, saving / (penalty * weight))
        if low < high:
            gains.append((high - low) * (saving - penalty * weight * (low + high) / 2))
    result = mean_bound - max(gains)
    assert 0 <= result <= mean_bound
    return result


@lru_cache(None)
def costs_at_prices(cap, primes, prices):
    mean_lower = LOW["JOINT"]["tail_mean_lower"](SOURCE["TRIM"])
    exterior = tuple(SOURCE["nonlinear_rows"](cap, primes))
    interior = SOURCE["internal_intervals"](cap, primes)
    costs = []
    for price in prices:
        plain = outside = inside = F(0)
        for density, weight, end, shared, bands in exterior:
            top, bottom = weight * end, weight * shared
            if top > price:
                value = (top - price) ** 2 / (2 * weight)
                derivative = (top ** 2 - price ** 2) / (2 * weight)
                remainder = (top + price) ** 2 / (8 * weight)
                coefficient = derivative - 2 * remainder
                bound = MEAN_HI if coefficient >= 0 else MEAN_LO
                quadratic = value - derivative + remainder + coefficient * bound + remainder * SECOND_HI
                shared_lower = max(F(0), bottom * MEAN_LO - price) ** 2 / (2 * weight * MEAN_LO)
                plain += density * min(
                    min(value * MEAN_HI, quadratic) - shared_lower,
                    upper_hinge(weight, price, shared, end),
                )
            for left, right, ratio, scale, price_factor in bands:
                start = price_factor * price
                if scale * right > start:
                    positive = HINGE(scale * mean_lower, start, left, right)
                    negative = upper_hinge(scale, start + price, left, right)
                    outside += density * ratio * max(F(0), positive - negative)
        for density, weight, left, right, hinges in interior:
            if weight * right <= price * hinges[0][0]:
                continue
            credit = F(0)
            for threshold, slope in hinges:
                start = threshold * price
                if weight * right <= start:
                    continue
                if slope > 0:
                    credit += slope * HINGE(weight * mean_lower, start, left, right)
                else:
                    credit += slope * upper_hinge(weight, start, left, right)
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
    balanced_price = z_lo / (2 * gamma)
    assert 0 < balanced_price <= cap
    [balanced_cost] = costs_at_prices(cap, primes, (balanced_price,))
    lines.append((-balanced_cost / z_lo, F(1, 2)))
    print("Balanced private plus half", float(F(1, 2) - balanced_cost / z_lo), flush=True)
    return lines


def certify(gamma, lower, upper):
    assert VARIANCE > 0 and MEAN_HI < 1
    LOW["private_envelope"] = private_envelope
    SOURCE["CHECKER"]["certify"](
        F(43, 100), gamma, lower, upper, primes=SOURCE["PRIMES"], refinement_floor=F(1, 10)
    )


if __name__ == "__main__":
    certify(F("0.333803"), F("1.72536404"), F("1.72536423"))
