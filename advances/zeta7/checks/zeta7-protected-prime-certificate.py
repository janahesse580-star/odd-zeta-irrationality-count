"""Verify fixed alternating Padé certificates using only Python integers."""

from json import loads
from math import comb, gcd, isqrt, lcm
from pathlib import Path


def convolution(left, right):
    product = [0] * (len(left) + len(right) - 1)
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            product[i + j] += a * b
    return product


def signed_harmonic_scaled(length, weight, denominator):
    values = [0]
    for j in range(1, length + 1):
        values.append(values[-1] + (-1)**(j - 1) * (denominator // j)**weight)
    return values


def heads_scaled(n, first, last):
    support = 4 * n + last
    denominator = lcm(*range(1, support + 1))
    small = lcm(*range(1, n + 1))
    harmonic = [0]
    for j in range(1, n + 1):
        harmonic.append(harmonic[-1] + small // j)
    a = [(-1)**j * comb(n, j)**2 for j in range(n + 1)]
    b = [2 * a[j] * (harmonic[n - j] - harmonic[j]) for j in range(n + 1)]
    aa = convolution(a, a)
    bb = convolution(b, b)
    numerators = [0] * (last - first + 1)
    for left, right, weight, multiplier in ((aa, aa, 7, 720), (aa, bb, 5, -48), (bb, bb, 3, 2)):
        coeffs = convolution(left, right)
        harmonics = signed_harmonic_scaled(support, weight, denominator)
        factor = multiplier * (denominator // small)**(7 - weight)
        for m in range(first, last + 1):
            numerators[m - first] += (-1)**m * factor * sum(
                c * harmonics[m + j] for j, c in enumerate(coeffs)
            )
    return numerators, denominator**7


def eta_interval(terms):
    """Consecutive rational bounds with a common denominator for eta(7)."""
    harmonic_denominator = lcm(*range(1, terms + 1))
    binary_denominator = 2**terms
    coefficient = binary_denominator
    numerator = 0
    binomial = 1
    for k in range(terms):
        coefficient -= binomial
        numerator += (-1)**k * coefficient * (harmonic_denominator // (k + 1))**7
        binomial = binomial * (terms - k) // (k + 1)
    unit = harmonic_denominator**7
    return numerator, numerator + unit, binary_denominator * unit


def verify(n, first, prime, coefficients):
    assert n % 2 == 0 and prime > 4 * n + first
    assert all(prime % j for j in range(2, isqrt(prime) + 1))
    assert coefficients[-1] == 1
    assert 2**n * max(map(abs, coefficients)) <= 9**n
    prime_power = prime**7
    last = prime - 4 * n
    assert len(coefficients) == last - first + 1
    heads, denominator = heads_scaled(n, first, last)
    off_prime = denominator // prime_power
    assert all(numerator % prime_power == 0 for numerator in heads[:-1])
    assert heads[-1] * pow(off_prime, -1, prime) % prime == -720 % prime
    total = sum(c * numerator for c, numerator in zip(coefficients, heads))
    assert total % off_prime == 0
    rational_term = total // off_prime
    assert gcd(rational_term, prime) == 1

    eta_low, eta_high, eta_denominator = eta_interval(12 * n + 128)
    target = 720 * comb(n, n // 2)**4
    residual_denominator = denominator * eta_denominator
    absolute_upper = 0
    signed_targets = [(-1)**m * target for m in range(first, last + 1)]
    for c, signed_target, numerator in zip(coefficients, signed_targets, heads):
        ends = [signed_target * a * denominator - numerator * eta_denominator for a in (eta_low, eta_high)]
        assert min(ends) > 0
        absolute_upper += abs(c) * max(ends)
    absolute_upper *= prime_power
    assert absolute_upper < residual_denominator

    zeta_coefficient = 63 * prime_power * sum(c * a for c, a in zip(coefficients, signed_targets))
    assert zeta_coefficient % 64 == 0
    zeta_coefficient //= 64
    assert zeta_coefficient != 0
    common = gcd(zeta_coefficient, rational_term)
    zeta_coefficient //= common
    rational_term //= common
    power = 0
    while absolute_upper * 10**(power + 1) < common * residual_denominator:
        power += 1
    print(f"n={n}, p={prime}, shifts={first}..{last}, |A*zeta(7)-B| < 10^(-{power})")
    return zeta_coefficient, rational_term, power


if __name__ == "__main__":
    data = Path(__file__).with_name("zeta7-protected-prime-certificate.json")
    verified = [verify(*row) for row in loads(data.read_text(encoding="utf-8"))]
    left, right = sorted(verified, key=lambda row: row[2])[-2:]
    assert left[0] * right[1] != right[0] * left[1]
    print(f"Two independent rows exclude all rational denominators at most 10^{left[2]}.")
