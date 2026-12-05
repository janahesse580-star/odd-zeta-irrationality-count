"""Exact certificate for four bands of smooth-multiplier half-grid antichains."""

from fractions import Fraction as F
from math import gcd
from pathlib import Path
from runpy import run_path


BASE = run_path(str(Path(__file__).with_name("odd-zeta-count-full-antichain-check.py")))
PRIMES = (3, 5, 7)
CUT = F(91, 1000)
BANDS = (
    (F(13, 1000), F(91, 5000), (7, 9, 15, 25), (9, 15, 21, 25, 35, 49)),
    (F(91, 5000), F(1, 49), (5, 7, 9), (9, 15, 21, 25, 35, 49)),
    (F(1, 49), F(3, 125), (5, 7, 9), (7, 9, 15, 25)),
    (CUT, F(127, 1000), (1,), (3, 5, 7)),
)
ALPHA, TAU = F(233, 400), F(917, 100)
SURPLUS, PROBE, SCALE = F(13907, 10000), F(751, 200), F(616, 625)


def core(value):
    for prime in PRIMES:
        while value % prime == 0:
            value //= prime
    return value


def phi(value):
    return sum(gcd(value, a) == 1 for a in range(1, value + 1))


def check_band(left, right, old, new):
    """Verify the baseline type, cover relations, and union type at all endpoints."""
    candidates = [d for d in range(1, int(1 / left) + 1, 2) if core(d) == 1]
    breaks = {left, right}
    for d in candidates:
        for x in (CUT / d, F(1, d)):
            if left < x < right:
                breaks.add(x)
    breaks = sorted(breaks)
    samples = breaks[1:] + [(a + b) / 2 for a, b in zip(breaks, breaks[1:])]

    assert all(any(d % e == 0 for d in new) for e in old)
    assert all(d % e for d in new for e in new if e != d)
    assert all(d in candidates for d in new)
    high_divisors = None
    for x in samples:
        eligible = [d for d in candidates if CUT < x * d <= 1]
        minimal = tuple(d for d in eligible if all(d % e for e in eligible if e != d))
        assert minimal == old and all(d in eligible for d in new)
        high = tuple(e for e in eligible if any(d % e == 0 for d in new))
        if high_divisors is None:
            high_divisors = high
        assert high == high_divisors
    return high_divisors


def moment_shapes():
    count, first, square = BASE["antichain_moments"](CUT)
    union = first + CUT**2 / 2
    assert PRIMES == tuple(BASE["odd_primes"](int(1 / CUT)))
    assert all(a[1] <= b[0] for a, b in zip(BANDS, BANDS[1:]))
    for left, right, old, new in BANDS:
        high = check_band(left, right, old, new)
        count_moment = right - left
        first_moment = (right**2 - left**2) / 2
        second_moment = (right**3 - left**3) / 3
        for prime in PRIMES:
            count_moment *= 1 - F(1, prime)
            first_moment *= F(prime, prime + 1)
            second_moment *= F(prime**2, prime**2 + prime - 1)

        count += count_moment * (len(new) - len(old))
        first += first_moment * (sum(map(phi, new)) - sum(map(phi, old)))
        union += first_moment * (sum(map(phi, high)) - sum(map(phi, old)))
        square += second_moment * (sum(phi(d)**2 for d in new) - sum(phi(d)**2 for d in old))
    return count, first, union - first, square


def check_finite_pools(limit=280):
    def orbits(selected, bound):
        return {a for m in selected for a in range(1, bound + 1)
                if m % a == 0 and (m // a) % 2 == 1}

    band_types = [(*band, check_band(*band)) for band in BANDS]
    for bound in range(1, limit + 1):
        original = {m for m in range(1, bound + 1) if m > CUT * bound and all(
            m % p or m <= p * CUT * bound for p in PRIMES
        )}
        selected = original.copy()
        expected_orbits = original | set(range(1, int(CUT * bound) + 1))
        for a in range(1, bound + 1):
            if core(a) != a:
                continue
            for left, right, old, new, high in band_types:
                if left * bound < a <= right * bound:
                    remove = {a * d for d in old}
                    assert remove <= selected
                    selected.difference_update(remove)
                    selected.update(a * d for d in new)
                    expected_orbits.update(a * e for e in high)

        assert all(m <= bound for m in selected)
        assert all(m * q not in selected for m in selected for q in range(3, bound // m + 1, 2))
        assert orbits(selected, bound) == expected_orbits


def certify():
    (omega_low, omega_high), (psi_low, _) = BASE["euler_intervals"]()
    count, private_shape, shared_shape, square_shape = moment_shapes()
    union_low = omega_low * (private_shape + shared_shape)
    union_high = omega_high * (private_shape + shared_shape)
    shared_high = omega_high * shared_shape
    square_low = psi_low * square_shape
    nullity = (1 - ALPHA) * count

    half_width = (1 - CUT) / 2
    low_fraction = shared_high / union_low
    rank_a = union_low - nullity - shared_high
    rank_b = union_low - nullity - half_width**2 * low_fraction / (2 * (1-low_fraction)**2)
    assert 0 < low_fraction < 1
    assert rank_a > F(1943, 100000) and rank_b > F(2289, 100000)

    shape = 1 + 2 * TAU
    degree = shape * SURPLUS * union_high
    height = shape / 3 * (union_high / nullity - square_low / union_high) * SCALE**3 / SURPLUS
    log_bounds = BASE["log_bounds"]
    log_tau = log_bounds(TAU, terms=80)
    decay = (1 + TAU) * log_bounds(1 + TAU, terms=80)[0] - TAU * log_tau[1]
    probe_cost = (PROBE + (1 + PROBE) * log_bounds(1 + PROBE, terms=80)[1]
                  + (TAU - PROBE) * log_bounds(TAU - PROBE, terms=80)[1] - TAU * log_tau[0])
    margin = decay - 1 - max(0, probe_cost) - height
    assert (200 * TAU).denominator == 1 and 0 < PROBE < TAU
    assert 0 < degree < 2 * PROBE and height > 0
    assert probe_cost < -F(42934, 10**7) and margin > F(1088, 10**6)

    coefficient = ALPHA * count * SCALE
    assert count == F(2609723, 4287500) and coefficient == F(6688720049, 19140625000)
    print(f"K*={count}; private/shared/square moment shapes {private_shape}, {shared_shape}, {square_shape}.")
    print(f"Rank margins >{float(rank_a):.12f}, {float(rank_b):.12f}.")
    print(f"Degree <{float(degree):.12f}; probe cost <{float(probe_cost):.12f}.")
    print(f"Height <{float(height):.12f}; exponent margin >{float(margin):.12f}.")
    print(f"Coefficient = {coefficient} = {float(coefficient):.14f}.")


if __name__ == "__main__":
    check_finite_pools()
    print("Checked 280 finite multiplier antichains and exact orbit unions.")
    certify()
