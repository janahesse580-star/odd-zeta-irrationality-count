"""Exact finite checks of the moving-window derivative construction.

Run with Python 3. The calculations use only standard-library rationals.
The asymptotic theorem is proved separately in odd-zeta-count-moving-window.md.
"""

from fractions import Fraction
from math import comb, factorial, gcd, lcm, prod


DENOMINATORS = (1, 2, 3, 4, 6)
FRACTIONS = tuple(sorted({
    Fraction(a, b)
    for b in DENOMINATORS
    for a in range(1, b)
    if gcd(a, b) == 1
}))
A1 = prod(point.denominator for point in FRACTIONS)
A2 = prod(
    p ** (sum(point.denominator == b for point in FRACTIONS) // (p - 1))
    for b in DENOMINATORS
    for p in (2, 3)
    if b % p == 0
)


def multiply(left, right, length):
    """Multiply coefficient lists, keeping the first length coefficients."""
    return [
        sum((left[j] * right[i - j] for j in range(i + 1)
             if j < len(left) and i - j < len(right)), Fraction(0))
        for i in range(length)
    ]


def factor_jet(offsets, point, length):
    coefficients = [Fraction(1)] + [Fraction(0)] * (length - 1)
    for offset in offsets:
        coefficients = multiply(coefficients, [point + offset, Fraction(1)], length)
    return coefficients


def inverse(coefficients, length):
    assert coefficients[0]
    result = [1 / coefficients[0]]
    for i in range(1, length):
        convolution = sum(coefficients[j] * result[i - j] for j in range(1, i + 1))
        result.append(-convolution / coefficients[0])
    return result


def check(n, ell):
    r = ell + 1
    pole_order = 41
    H = r * len(FRACTIONS)
    half = Fraction(n, 2)
    scalar = (A1 * A2) ** (n * r) * Fraction(factorial(n)) ** (pole_order - H)
    numerator = [point + k for point in FRACTIONS for k in range(n) for _ in range(r)]
    denominator = [Fraction(k) for k in range(n + 1) for _ in range(pole_order)]
    shift_left = ([1 + half] * (pole_order + r) + [-half] * r
                  + [point - half for point in FRACTIONS for _ in range(r)])
    shift_right = ([-half] * (pole_order + r) + [1 + half] * r
                   + [point + half for point in FRACTIONS for _ in range(r)])

    def kernel_jet(point, length, denominator_factors=denominator):
        top = factor_jet(numerator, point, length)
        bottom = factor_jet(denominator_factors, point, length)
        return [scalar * a for a in multiply(top, inverse(bottom, length), length)]

    shifted = principal = boundary = cleared = 0
    exterior_points = (half + Fraction(1, 3), -half - Fraction(4, 3), half + 2, -half - 3)
    for point in exterior_points:
        current = kernel_jet(point - half, r)
        following = kernel_jet(point + 1 - half, r)
        assert multiply(factor_jet(shift_left, point, r), following, r) == multiply(
            factor_jet(shift_right, point, r), current, r
        )
        shifted += 1
        unshifted = point - half
        gap = Fraction(7, 5)
        numerator_jet = factor_jet(numerator, unshifted, r)
        denominator_jet = factor_jet(denominator, unshifted, r)
        cauchy_denominator = multiply(denominator_jet, [gap, Fraction(-1)], r)
        direct = scalar * multiply(numerator_jet, inverse(cauchy_denominator, r), r)[ell]
        assert direct == sum(value / gap ** (r - j) for j, value in enumerate(current))
        assert multiply(current, denominator_jet, r) == [scalar * a for a in numerator_jet]
        principal += 1

    for fraction in (Fraction(0),) + FRACTIONS:
        point = half - fraction
        assert multiply(factor_jet(shift_left, point, r),
                        kernel_jet(point + 1 - half, r), r) == [0] * r
        boundary += 1
    for fraction in FRACTIONS + (Fraction(1),):
        point = -half - fraction
        assert multiply(factor_jet(shift_right, point, r),
                        kernel_jet(point - half, r), r) == [0] * r
        boundary += 1

    dn = lcm(*range(1, n + 1))
    residues = []
    for k in range(n + 1):
        other_factors = [offset for offset in denominator if offset != k]
        local = kernel_jet(Fraction(-k), pole_order, other_factors)
        coefficients = {i: local[pole_order - i] for i in range(1, pole_order + 1)}
        assert all((dn ** (pole_order - i) * value).denominator == 1
                   for i, value in coefficients.items())
        residues.append(coefficients[1])
        for u in range(k):
            for b in DENOMINATORS:
                for a in range(1, b + 1):
                    t = u + Fraction(a, b)
                    value = dn ** (pole_order + ell) * sum(
                        coefficient * comb(i + ell - 1, ell) / t ** (i + ell)
                        for i, coefficient in coefficients.items()
                    )
                    assert value.denominator == 1
                    cleared += 1
    assert sum(residues) == 0
    return shifted, principal, boundary, cleared


if __name__ == '__main__':
    rows = [check(n, ell) for n in (2, 4) for ell in (2, 4)]
    totals = tuple(map(sum, zip(*rows)))
    assert totals == (16, 16, 64, 416)
    for label, total in zip(('Exterior shift jets', 'Principal terms', 'Boundary jets',
                             'Grouped denominator clearings'), totals):
        print(f'{label}: {total} passed')
