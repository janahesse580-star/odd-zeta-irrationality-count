"""Exact checks for the normalized Euler beta families."""

from fractions import Fraction
from math import comb, isqrt


def primes(lo, hi):
    return (p for p in range(max(3, lo), hi + 1)
            if all(p % d for d in range(2, isqrt(p) + 1)))


def product(left, right):
    result = [0] * (len(left) + len(right) - 1)
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            result[i + j] += a * b
    return result


def beta_transform(coefficients):
    result = [Fraction(0)] * len(coefficients)
    basis = [Fraction(1)]
    for j, coefficient in enumerate(coefficients):
        if j:
            basis = product(basis, [1, Fraction(-1, j)])
        for i, value in enumerate(basis):
            result[i] += coefficient * value
    return result


def euler(coefficients):
    def at(x):
        value = 0
        for coefficient in reversed(coefficients):
            value = value * x + coefficient
        return value

    values = [at(x) for x in range(1, len(coefficients) + 1)]
    result = 0
    for j in range(len(values)):
        result += Fraction((-1)**j, 2**(j + 1)) * values[0]
        values = [b - a for a, b in zip(values, values[1:])]
    return result


def head(coefficients):
    q = beta_transform(coefficients)
    assert q[0] == 1
    inverse = [Fraction(1)]
    for j in range(1, 7):
        inverse.append(-sum(q[i] * inverse[j - i] for i in range(1, min(j + 1, len(q)))))
    target = product(q, inverse)
    assert target[:7] == [1] + [0] * 6
    return -euler(target[7:])


def residue(x, p):
    x = Fraction(x)
    return x.numerator * pow(x.denominator, -1, p) % p


def valuation(x, p):
    if not x:
        return float('inf')
    numerator, denominator = x.numerator, x.denominator
    exponent = 0
    while numerator % p == 0:
        numerator //= p
        exponent += 1
    while denominator % p == 0:
        denominator //= p
        exponent -= 1
    return exponent


def smooth_polynomial(a, n, sigma, shift=0):
    length = a + n
    poly = [0] * ((len(sigma) - 1) * length + shift)
    power = [1]
    for s in range(1, length + 1):
        power = product(power, sigma)
        if s < a:
            continue
        j = s - a
        weight = (-1)**j * comb(length, n - j) * comb(a + j - 1, j)
        assert weight == Fraction((-1)**j * a * comb(length, n) * comb(n, j), a + j)
        for index, coefficient in enumerate(power[1:], shift):
            poly[index] += weight * coefficient
    assert sum(poly) == 1
    return poly


def blocks(poly, p):
    return [sum(poly[j:j + p]) for j in range(0, len(poly), p)]


def main():
    sigma = [0, 2, -7, 12, -6]
    assert beta_transform(sigma[1:]) == [1, 0, 0, 1]
    assert head(sigma[1:]) == 0
    compact_checks = seed_checks = middle_checks = upper_checks = monomial_units = 0
    for a, n in ((3, 2), (5, 3), (7, 4), (9, 5), (11, 7), (13, 8), (14, 9)):
        for family, shift in (([0, 1], 0), (sigma, 0), ([0, 0, 1], 1), ([0, 0, 0, 1], 2)):
            poly = smooth_polynomial(a, n, family, shift)
            actual = head(poly)
            upper = len(poly) - 1
            for p in primes(3, upper):
                if p * p <= upper:
                    continue
                compact = blocks(poly, p)
                obtained = residue(p**7 * actual, p)
                assert obtained == residue(head(compact), p)
                compact_checks += 1
                if shift == 0 and max(a, n) < p <= a + n:
                    expected = [0] * len(poly)
                    for j, value in enumerate(family[1:], 1):
                        expected[j * p - 1] = value
                    assert all((x - y) % p == 0 for x, y in zip(poly, expected))
                    if family == sigma:
                        assert valuation(actual, p) >= -6
                        seed_checks += 1
                    else:
                        assert valuation(actual, p) >= 0
                        upper_checks += 1
                if family == [0, 1] and (a + n) / 2 < p < a:
                    assert obtained == pow(2, -1, p) and valuation(actual, p) == -7
                    middle_checks += 1
                if shift and len(compact) == 2:
                    assert obtained == pow(compact[1], 7, p) * pow(2, -1, p) % p
                    monomial_units += valuation(actual, p) == -7
    print(f"{compact_checks} compact heads, {seed_checks} zero-seed primes, {middle_checks} exact seventh layers,")
    print(f"{upper_checks} complete upper-band cancellations, {monomial_units} exact monomial-map seventh layers")


if __name__ == '__main__':
    main()
