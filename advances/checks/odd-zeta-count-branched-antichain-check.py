"""Exact certificate for replacing selected half-grid scales by 3, 5, 7 multiples."""

from fractions import Fraction as F
from math import gcd
from pathlib import Path
from runpy import run_path


BASE = run_path(str(Path(__file__).with_name("odd-zeta-count-full-antichain-check.py")))
CUT, BRANCH_END = F(91, 1000), F(61, 500)
MULTIPLIERS = (3, 5, 7)
ALPHA, TAU = F(71, 125), F(917, 100)
SURPLUS, PROBE, SCALE = F(1437, 1000), F(751, 200), F(2063, 2000)


def branch_moments():
    count, first_shape, second_shape = BASE["antichain_moments"](CUT)
    branch_count = BRANCH_END - CUT
    branch_first = (BRANCH_END**2 - CUT**2) / 2
    branch_second = (BRANCH_END**3 - CUT**3) / 3
    for prime in MULTIPLIERS:
        branch_count *= 1 - F(1, prime)
        branch_first *= F(prime, prime + 1)
        branch_second *= F(prime**2, prime**2 + prime - 1)

    totients = [prime - 1 for prime in MULTIPLIERS]
    count += (len(MULTIPLIERS) - 1) * branch_count
    private_shape = first_shape + (sum(totients) - 1) * branch_first
    shared_shape = CUT**2 / 2 + branch_first
    square_shape = second_shape + (sum(t**2 for t in totients) - 1) * branch_second
    return count, private_shape, shared_shape, square_shape


def check_finite_pools(limit=250):
    assert 11 * CUT > 1 and 7 * BRANCH_END < 1 and BRANCH_END < 3 * CUT
    assert tuple(BASE["odd_primes"](int(1 / CUT))) == MULTIPLIERS
    for bound in range(1, limit + 1):
        old = {
            m for m in range(1, bound + 1) if m > CUT * bound
            and all(m % p or m <= p * CUT * bound for p in MULTIPLIERS)
        }
        sources = {a for a in old if a <= BRANCH_END * bound and gcd(a, 105) == 1}
        multiples = {p * a for p in MULTIPLIERS for a in sources}
        assert not old.intersection(multiples) and len(multiples) == 3 * len(sources)
        selected = (old - sources) | multiples
        assert all(m * q not in selected for m in selected for q in range(3, bound // m + 1, 2))
        union = {a for a in range(1, bound + 1) if any(
            m % a == 0 and (m // a) % 2 == 1 for m in selected
        )}
        assert union == old | set(range(1, int(CUT * bound) + 1)) | multiples
        assert union - selected == set(range(1, int(CUT * bound) + 1)) | sources


def certify():
    (omega_low, omega_high), (psi_low, _) = BASE["euler_intervals"]()
    count, private_shape, shared_shape, square_shape = branch_moments()
    union_low = omega_low * (private_shape + shared_shape)
    union_high = omega_high * (private_shape + shared_shape)
    shared_high = omega_high * shared_shape
    square_low = psi_low * square_shape
    nullity = (1 - ALPHA) * count

    half_width = (1 - CUT) / 2
    small_case = shared_high / union_low
    first_rank_margin = union_low - nullity - shared_high
    second_rank_margin = (
        union_low - nullity - half_width**2 * small_case / (2 * (1 - small_case)**2)
    )
    assert 0 < small_case < 1
    assert first_rank_margin > F(8364, 10**6) and second_rank_margin > F(11272, 10**6)

    shape = 1 + 2 * TAU
    degree = shape * SURPLUS * union_high
    height = shape / 3 * (union_high / nullity - square_low / union_high) * SCALE**3 / SURPLUS
    log_bounds = BASE["log_bounds"]
    log_tail = log_bounds(TAU, terms=80)
    decay = (1 + TAU) * log_bounds(1 + TAU, terms=80)[0] - TAU * log_tail[1]
    probe_cost = (
        PROBE + (1 + PROBE) * log_bounds(1 + PROBE, terms=80)[1]
        + (TAU - PROBE) * log_bounds(TAU - PROBE, terms=80)[1]
        - TAU * log_tail[0]
    )
    margin = decay - 1 - max(0, probe_cost) - height
    assert (200 * TAU).denominator == 1 and 0 < PROBE < TAU
    assert 0 < degree < 2 * PROBE and height > 0
    assert probe_cost < -F(42934, 10**7) and margin > F(792, 10**6)

    coefficient = ALPHA * count * SCALE
    assert count == F(10407, 17500) and coefficient == F(1524344511, 4375000000)
    print(f"K*={count}; Euler moment shapes {private_shape}, {shared_shape}, {square_shape}.")
    print(f"Rank margins >{float(first_rank_margin):.12f}, {float(second_rank_margin):.12f}.")
    print(f"Degree <{float(degree):.12f}; probe cost <{float(probe_cost):.12f}.")
    print(f"Height <{float(height):.12f}; exponent margin >{float(margin):.12f}.")
    print(f"Coefficient = {coefficient} = {float(coefficient):.14f}.")


if __name__ == "__main__":
    check_finite_pools()
    print("Checked 250 finite branched antichains and exact orbit unions.")
    certify()
