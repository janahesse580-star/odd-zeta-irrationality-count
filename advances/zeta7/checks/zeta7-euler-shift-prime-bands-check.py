"""Compute the shifted Euler form exactly and check its two prime bands."""

from fractions import Fraction as F
from math import comb, isqrt


PRECISION = 7


def multiply(left, right):
    return [sum(left[i] * right[j-i] for i in range(j+1)) for j in range(PRECISION)]


def one():
    return [F(1)] + [F(0)] * (PRECISION-1)


def linear_step(poly, constant, divisor):
    return [(constant * poly[j] + (poly[j-1] if j else 0)) / divisor
            for j in range(PRECISION)]


def q_jet(m, n):
    a = one()
    for j in range(1, m+1):
        a = multiply(a, [F(1), F(-1, j)] + [F(0)] * (PRECISION-2))
    left, right = [one()], [one()]
    for j in range(1, n+1):
        left.append(linear_step(left[-1], -m-j, j))
        right.append(linear_step(right[-1], j, j))
    p = [sum(row) for row in zip(*(multiply(left[i], right[n-i]) for i in range(n+1)))]
    return multiply(a, p)


def generalized_binomial(z, j):
    if z < 0:
        return (-1)**j * comb(j-z-1, j)
    return comb(z, j) if j <= z else 0


def q_value(m, n, s):
    if 1 <= s <= m:
        return 0
    a = generalized_binomial(s-1, m) * (-1)**m
    return a * sum(generalized_binomial(s-m-1, i) * generalized_binomial(s+n-i, n-i)
                   for i in range(n+1))


def exact_normalized_head(m, n):
    jet = q_jet(m, n)
    b = jet[0]
    assert b == sum((-1)**i * comb(m+i, i) for i in range(n+1)) == q_value(m, n, 0)
    unit = [coefficient / b for coefficient in jet]
    inverse = [F(1)]
    for i in range(1, PRECISION):
        inverse.append(-sum(unit[j] * inverse[i-j] for j in range(1, i+1)))
    assert multiply(unit, inverse) == one()
    values = []
    for s in range(1, m+n+1):
        j_value = sum(coefficient * s**i for i, coefficient in enumerate(inverse))
        values.append((j_value * q_value(m, n, s) / b - 1) / s**7)
    euler = F(0)
    scale = F(1, 2)
    while values:
        euler += scale * values[0]
        scale /= -2
        values = [right-left for left, right in zip(values, values[1:])]
    return int(b), euler, inverse


def odd_primes(bound):
    return [p for p in range(3, bound+1, 2)
            if all(p % d for d in range(2, isqrt(p)+1))]


def residue(value, p):
    return value.numerator * pow(value.denominator, -1, p) % p


def alternating_binomial(a, n):
    return sum((-1)**i * comb(a+i, i) for i in range(n+1))


if __name__ == '__main__':
    high = low = skipped = 0
    shapes = [(2*n, n) for n in range(4, 27, 2)] + [(27, 8), (31, 18), (50, 20), (17, 6), (35, 16)]
    for m, n in shapes:
        b, value, inverse = exact_normalized_head(m, n)
        assert all(coefficient > 0 for coefficient in inverse)
        assert 2 * alternating_binomial(m+1, n) - b == comb(m+n+1, n)
        for p in odd_primes(m+n):
            if p > m:
                assert b % p == pow(2, p-m-1, p) and value.denominator % p
                high += 1
            elif 2*p > m+n and p > n:
                if b % p:
                    assert residue(value * p**7, p) == -pow(2, -1, p) % p
                    low += 1
                else:
                    skipped += 1
    print(f'Exact Euler forms: {len(shapes)}, high band checks: {high}, seventh-layer checks: {low}.')
    print(f'Lower-band primes dividing B and outside the unit criterion: {skipped}.')
