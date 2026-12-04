"""Rational certificate for the full odd-ratio half-grid antichain."""

from fractions import Fraction as F
from math import isqrt


CUT = F(13, 125)
ALPHA = F(14, 25)
TAU = F(283, 125)
SURPLUS = F(349, 500)
PROBE = F(1011, 2000)
SCALE = F(953, 1250)


def odd_primes(limit):
    composite = bytearray(limit + 1)
    for p in range(2, isqrt(limit) + 1):
        if not composite[p]:
            start = p * p
            composite[start:limit + 1:p] = b"\x01" * ((limit - start) // p + 1)
    return [p for p in range(3, limit + 1, 2) if not composite[p]]


def euler_intervals(limit=200_000):
    """Enclose the products for the first and second normalized totient moments."""
    precision = 10**18
    first_low = first_high = second_low = second_high = precision
    for p in odd_primes(limit):
        p2, p3 = p * p, p * p * p
        first = p2 - 1
        second = p3 - 2 * p + 1
        first_low = first_low * first // p2
        first_high = (first_high * first + p2 - 1) // p2
        second_low = second_low * second // p3
        second_high = (second_high * second + p3 - 1) // p3

    # For primes above limit, bound the total omissions by the entire integer tail.
    # Sum_{k>limit} 1/k^2 <= 1/limit and prod(1-a_k) >= 1-sum(a_k).
    return (
        (F(first_low, precision) * (1 - F(1, limit)), F(first_high, precision)),
        (F(second_low, precision) * (1 - F(2, limit)), F(second_high, precision)),
    )


def antichain_moments(cut):
    count = first_shape = second_shape = F(0)
    density = first_correction = second_correction = F(1)
    start = cut
    cutoffs = [(p * cut, p) for p in odd_primes(int(1 / cut)) if p * cut < 1]
    for end, prime in cutoffs + [(F(1), None)]:
        count += density * (end - start)
        first_shape += first_correction * (end**2 - start**2) / 2
        second_shape += second_correction * (end**3 - start**3) / 3
        if prime is not None:
            density *= 1 - F(1, prime)
            first_correction *= F(prime, prime + 1)
            second_correction *= F(prime**2, prime**2 + prime - 1)
        start = end
    return count, first_shape, second_shape


def log_bounds(value, terms=30):
    assert value > 1
    ratio = (value - 1) / (value + 1)
    low = 2 * sum(ratio**(2 * k + 1) / (2 * k + 1) for k in range(terms))
    high = low + 2 * ratio**(2 * terms + 1) / ((2 * terms + 1) * (1 - ratio**2))
    return low, high


def check_finite_unions(limit=250):
    """Check the exact private/shared denominator decomposition on finite pools."""
    cutoff_primes = odd_primes(int(1 / CUT))
    for bound in range(1, limit + 1):
        selected = {m for m in range(1, bound + 1) if m > CUT * bound and all(
            m % p or m <= p * CUT * bound for p in cutoff_primes
        )}
        private = {a for a in range(1, bound + 1) if sum(
            m % a == 0 and (m // a) % 2 == 1 for m in selected
        ) == 1}
        exists = {a for a in range(1, bound + 1) if any(
            m % a == 0 and (m // a) % 2 == 1 for m in selected
        )}
        assert exists == selected | set(range(1, int(CUT * bound) + 1))
        assert selected <= private


def certify():
    (omega_low, omega_high), (psi_low, _) = euler_intervals()
    count, first_shape, second_shape = antichain_moments(CUT)
    small_shape = CUT**2 / 2
    union_low = omega_low * (first_shape + small_shape)
    union_high = omega_high * (first_shape + small_shape)
    private_low = omega_low * first_shape
    shared_high = omega_high * small_shape
    square_low = psi_low * second_shape
    nullity = (1 - ALPHA) * count

    # Adaptive quotient-rank lemma, with per-pivot weight bounded by B.
    half_width = (1 - CUT) / 2
    small_case = shared_high / union_low
    assert 0 < small_case < 1
    assert union_low - nullity - shared_high > F(15, 10_000)
    second_margin = union_low - nullity - half_width**2 * small_case / (2*(1-small_case)**2)
    assert second_margin > F(4, 1000)

    shape = 1 + 2 * TAU
    degree = shape * SURPLUS * union_high
    assert (250 * TAU).denominator == 1 and TAU > 1 + PROBE
    assert degree < 2 * PROBE
    height = shape / 3 * (union_high / nullity - square_low / union_high) * SCALE**3 / SURPLUS
    decay = (1 + TAU) * log_bounds(1 + TAU)[0] - TAU * log_bounds(TAU)[1]
    exponent_margin = decay - 1 - PROBE - height
    assert height > 0 and exponent_margin > F(5, 10_000)
    coefficient = ALPHA * count * SCALE
    assert count == F(2546, 4375) and coefficient == F(155285632, 625000000)
    print(f"K*={count}; private moment>{float(private_low):.12f}; union<{float(union_high):.12f}.")
    print(f"Rank margins >{float(union_low-nullity-shared_high):.12f}, {float(second_margin):.12f}.")
    print(f"Probe budget <{float(degree):.12f}; height <{float(height):.12f}; margin >{float(exponent_margin):.12f}.")
    print(f"Coefficient = {coefficient} = {float(coefficient):.12f}.")


if __name__ == "__main__":
    check_finite_unions()
    print("Checked 250 exact finite antichain unions.")
    certify()
