"""Verify own-root congruences and the all-axis quotient on small true grids."""

from math import gcd


def roots(d, window):
    return (j for j in range(1, d * window) if gcd(j, d) == 1)


def multiply(left, right, modulus, cutoff=None):
    length = len(left) + len(right) - 1
    if cutoff is not None:
        length = min(length, cutoff)
    result = [0] * length
    for i, a in enumerate(left[:length]):
        for j, b in enumerate(right[:length - i]):
            result[i + j] = (result[i + j] + a * b) % modulus
    return result


def root_polynomial(d, window, p, modulus, cutoff=None):
    polynomial = [1]
    for j in roots(d, window):
        if d % p:
            square = (j * pow(d, -1, modulus)) ** 2 % modulus
            factor = [-square, 1]
        else:
            square_inverse = (d * pow(j, -1, modulus)) ** 2 % modulus
            factor = [1, -square_inverse]
        polynomial = multiply(polynomial, factor, modulus, cutoff)
    return polynomial


def test_congruences():
    cases = 0
    sharpness = 0
    for p in (3, 5, 7, 11, 13):
        for a, k in ((1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (3, 0)):
            floor_exponent = k + 3 * a - (p == 3)
            modulus = p ** (floor_exponent + 2)
            cutoff = 1 + (floor_exponent + 1) // (2 * a)
            for b in (1, 2, 3, 4, 5, 6, 10, 12, 35):
                if b % p == 0:
                    continue
                d = p ** a * b
                polynomial = root_polynomial(d, p ** k, p, modulus, cutoff)
                assert polynomial[0] == 1
                assert all(x % p ** floor_exponent == 0 for x in polynomial[1:])
                if any(x % p ** (floor_exponent + 1) for x in polynomial[1:]):
                    sharpness += 1
                cases += 1
    assert sharpness > 0
    print(f"Own-root congruence: {cases} cases, {sharpness} sharp at the tested lower depth.")


def jordan_factor(d, exponent):
    result = d ** exponent
    remaining = d
    for a in range(2, d + 1):
        if remaining % a == 0:
            result = result // a ** exponent * (a ** exponent - 1)
            while remaining % a == 0:
                remaining //= a
    return result


def smith_index(columns, rows, p, precision):
    matrix = [list(v) for v in zip(*columns)]
    assert len(matrix) == rows
    modulus = p ** precision
    indices = []
    level = 0
    while matrix:
        pivot = next(((i, j) for i, row in enumerate(matrix)
                      for j, x in enumerate(row) if x % p), None)
        if pivot is None:
            assert level + 1 < precision, "Need higher precision or full row rank"
            matrix = [[x // p for x in row] for row in matrix]
            modulus //= p
            level += 1
            continue
        i, j = pivot
        matrix[0], matrix[i] = matrix[i], matrix[0]
        for row in matrix:
            row[0], row[j] = row[j], row[0]
        unit = pow(matrix[0][0], -1, modulus)
        first = [x * unit % modulus for x in matrix[0][1:]]
        matrix = [[(a - row[0] * b) % modulus for a, b in zip(row[1:], first)]
                  for row in matrix[1:]]
        indices.append(level)
    assert len(indices) == rows
    return sum(indices)


def remainder(polynomial, divisor, modulus):
    result = polynomial[:]
    assert divisor[-1] == 1
    degree = len(divisor) - 1
    for i in range(len(result) - 1, degree - 1, -1):
        value = result[i]
        for j, coefficient in enumerate(divisor[:-1]):
            result[i - degree + j] = (result[i - degree + j] - value * coefficient) % modulus
    return result[:degree]


def evaluate(polynomial, x, modulus):
    result = 0
    for coefficient in reversed(polynomial):
        result = (result * x + coefficient) % modulus
    return result


def test_quotient(window, degree):
    p, precision = 5, 52
    modulus = p ** precision
    scales, pivots = (2, 3, 5, 6, 10), (2, 3)
    compact = (2, 3, 6)
    positions = [(d, (j * pow(d, -1, modulus)) ** 2 % modulus)
                 for d in compact for j in roots(d, window)]
    polynomials = {d: root_polynomial(d, window, p, modulus) for d in scales}
    first, second = (tuple(jordan_factor(d, i) for i in (3, 5)) for d in pivots)
    inverse_det = pow(first[0] * second[1] - first[1] * second[0], -1, modulus)
    coeffs = {}
    for d in scales:
        j3, j5 = (jordan_factor(d, i) for i in (3, 5))
        coeffs[d] = ((second[1] * j3 - second[0] * j5) * inverse_det % modulus,
                     (first[0] * j5 - first[1] * j3) * inverse_det % modulus)
    assert coeffs[2] == (1, 0) and coeffs[3] == (0, 1)

    def examples(d, restrict):
        factors = polynomials[d] if restrict else [1]
        for offset in range(degree + 2 - len(factors)):
            yield [0] * offset + factors + [0] * (degree + 1 - offset - len(factors))

    def compact_columns(own):
        for d in scales:
            if d in pivots:
                continue
            a, b = coeffs[d]
            for polynomial in examples(d, own and d % p == 0):
                yield [evaluate(polynomial, x, modulus) *
                       (-a if q == 2 else -b if q == 3 else int(q == d)) % modulus
                       for q, x in positions]

    def elimination_columns(own, reduced):
        for d in scales:
            a, b = coeffs[d]
            for polynomial in examples(d, d in compact or own):
                first = polynomial if not reduced else remainder(polynomial, polynomials[2], modulus)
                second = polynomial if not reduced else remainder(polynomial, polynomials[3], modulus)
                yield [a * x % modulus for x in first] + [b * x % modulus for x in second]

    compact_difference = (smith_index(compact_columns(True), len(positions), p, precision)
                          - smith_index(compact_columns(False), len(positions), p, precision))
    sizes = (2 * (degree + 1), sum(len(polynomials[d]) - 1 for d in pivots))
    differences = [smith_index(elimination_columns(True, reduced), size, p, precision)
                   - smith_index(elimination_columns(False, reduced), size, p, precision)
                   for reduced, size in zip((False, True), sizes)]
    assert differences == [compact_difference] * 2
    print(f"T={window}, D={degree}: relative length {compact_difference}, "
          f"elimination dimensions {sizes[0]} -> {sizes[1]}.")


if __name__ == "__main__":
    test_congruences()
    for test_window, degree in ((1, 4), (1, 6), (5, 21)):
        test_quotient(test_window, degree)
