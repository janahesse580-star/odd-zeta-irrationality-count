"""Use the conditional upper mean in negative hinge terms of the private budget."""

from fractions import Fraction as F
from functools import lru_cache
from math import ceil, floor, prod
from pathlib import Path
from runpy import run_path


HERE = Path(__file__).resolve().parent
SOURCE = run_path(str(HERE / "odd-zeta-count-smooth-private-check.py"))
LOW = SOURCE["LOW"]
HINGE, TRIM = SOURCE["HINGE"], SOURCE["TRIM"]


@lru_cache(None)
def upper_and_lower_moments():
    primes = LOW["BASE"]["BASE"]["odd_primes"](997)
    tail = [p for p in primes if p not in TRIM]
    scale = 10 ** 12
    mean = prod(1 - F(1, p * p) for p in tail)
    second = prod(1 - F(2, p * p) + F(1, p ** 3) for p in tail)
    return F(floor(mean * scale), scale), F(ceil(mean * scale), scale), F(ceil(second * scale), scale)


@lru_cache(None)
def mean_costs(cap, primes):
    lo, hi, m2 = upper_and_lower_moments()
    full = LOW["JOINT"]["tail_mean_lower"](TRIM)
    exterior = tuple(SOURCE["nonlinear_rows"](cap, primes))
    interior = SOURCE["internal_intervals"](cap, primes)
    thresholds = SOURCE["THRESHOLDS"]
    costs = [None] * 91
    for i in thresholds:
        lam = cap * F(i, 90)
        plain = outside = inside = F(0)
        for density, weight, end, shared, bands in exterior:
            top, bottom = weight * end, weight * shared
            if top > lam:
                value = (top - lam) ** 2 / (2 * weight)
                derivative = (top ** 2 - lam ** 2) / (2 * weight)
                remainder = (top + lam) ** 2 / (8 * weight)
                coefficient = derivative - 2 * remainder
                bound = hi if coefficient >= 0 else lo
                quadratic = value - derivative + remainder + coefficient * bound + remainder * m2
                shared_lower = max(F(0), bottom * lo - lam) ** 2 / (2 * weight * lo)
                plain += density * (min(value * hi, quadratic) - shared_lower)
            for left, right, ratio, scale, price_factor in bands:
                start = price_factor * lam
                if scale * right > start:
                    positive = HINGE(scale * full, start, left, right)
                    negative = hi * HINGE(scale, start + lam, left, right)
                    outside += density * ratio * max(F(0), positive - negative)
        for density, weight, left, right, hinges in interior:
            if weight * right <= lam * hinges[0][0]:
                continue
            credit = F(0)
            for threshold, slope in hinges:
                if weight * right <= threshold * lam:
                    continue
                if slope > 0:
                    credit += slope * HINGE(weight * full, threshold * lam, left, right)
                else:
                    credit += slope * hi * HINGE(weight, threshold * lam, left, right)
            inside += density * max(F(0), credit)
        costs[i] = plain - outside - inside
        assert costs[i] >= 0
    return costs


def private_envelope(cap, primes, gamma, z_lo):
    baseline = SOURCE["original_costs"](cap, primes)
    costs = mean_costs(cap, primes)
    best = [min(old, cost) if cost is not None else old for old, cost in zip(baseline, costs)]
    print("Mean-tail improvement", max(float(old - cost) for old, cost in zip(baseline, best)), flush=True)
    return [(-cost / z_lo, 1 - gamma * cap * F(i, 90) / z_lo)
            for i, cost in enumerate(best)]


if __name__ == "__main__":
    LOW["private_envelope"] = private_envelope
    SOURCE["CHECKER"]["certify"](
        F(43, 100), F(8343, 25000), F("1.72534740"), F("1.72534759"),
        primes=SOURCE["PRIMES"], refinement_floor=F(1, 10),
    )
