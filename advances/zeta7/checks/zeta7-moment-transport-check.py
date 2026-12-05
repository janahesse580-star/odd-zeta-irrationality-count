"""Exact checks of the Mellin transport determinant and local ranks."""

from fractions import Fraction
from math import comb, factorial, prod


def add(left, right):
    result = left.copy()
    for exponent, value in right.items():
        result[exponent] = result.get(exponent, 0) + value
    return {exponent: value for exponent, value in result.items() if value}


def scale(poly, factor):
    return {exponent: factor * value for exponent, value in poly.items() if factor * value}


def multiply(left, right):
    result = {}
    for (i, r), a in left.items():
        for (j, s), b in right.items():
            exponent = (i + j, r + s)
            result[exponent] = result.get(exponent, 0) + a * b
    return result


def d(poly):
    """Euler derivative with D(log(1/x)) = -1."""
    return add(
        {(i, k): i * value for (i, k), value in poly.items()},
        {(i, k - 1): -k * value for (i, k), value in poly.items() if k},
    )


def powers(poly):
    result = [{(0, 0): 1}]
    for _ in range(4):
        result.append(multiply(result[-1], poly))
    return result


def integrands(n):
    harmonic = [Fraction(0)]
    for j in range(1, n + 1):
        harmonic.append(harmonic[-1] + Fraction(1, j))
    a = {(j, 0): comb(n, j)**2 for j in range(n + 1)}
    r = add({(j, 1): c for (j, _), c in a.items()},
            {(j, 0): 2 * c * (harmonic[j] - harmonic[n - j]) for (j, _), c in a.items()})
    ap, rp, dap, drp = map(powers, (a, r, d(a), d(r)))
    rows = []
    for h in range(5):
        row = []
        for j in range(5):
            coefficient = {}
            for s in range(max(0, j - 4 + h), min(h, j) + 1):
                left = multiply(ap[4 - h - j + s], rp[j - s])
                right = multiply(dap[h - s], drp[s])
                coefficient = add(coefficient, scale(multiply(left, right), comb(4 - h, j - s) * comb(h, s)))
            row.append(coefficient)
        rows.append(row)
    return rows


def moment_matrix(rows, m, jet=0):
    def moment(poly):
        return sum(Fraction(c * (-1)**jet * factorial(k + jet), factorial(jet) * (m + i + 1)**(k + jet + 1))
                   for (i, k), c in poly.items())
    return [[moment(poly) for poly in row] for row in rows]


def inverse_and_determinant(matrix):
    size = len(matrix)
    rows = [list(row) + [Fraction(i == j) for j in range(size)] for i, row in enumerate(matrix)]
    determinant = Fraction(1)
    for i in range(size):
        pivot = next(j for j in range(i, size) if rows[j][i])
        if pivot != i:
            rows[pivot], rows[i] = rows[i], rows[pivot]
            determinant = -determinant
        value = rows[i][i]
        determinant *= value
        rows[i] = [a / value for a in rows[i]]
        for j, row in enumerate(rows):
            if i != j:
                rows[j] = [a - row[i] * b for a, b in zip(row, rows[i])]
    return [row[size:] for row in rows], determinant


def rank_mod(rows, q):
    values = [[a.numerator * pow(a.denominator, -1, q) % q for a in row] for row in rows]
    rank = 0
    for i in range(len(values[0])):
        pivot = next((j for j in range(rank, len(values)) if values[j][i]), None)
        if pivot is not None:
            values[pivot], values[rank] = values[rank], values[pivot]
            inverse = pow(values[rank][i], -1, q)
            for j in range(rank + 1, len(values)):
                factor = values[j][i] * inverse
                values[j] = [(a - factor * b) % q for a, b in zip(values[j], values[rank])]
            rank += 1
    return rank


def observable_rank(n, m, q):
    size = 25
    identity = [[int(i == j) for j in range(size)] for i in range(size)]
    left = [[0] * size for _ in range(size)]
    right_nilpotent = [[0] * size for _ in range(size)]
    for h in range(5):
        for j in range(5):
            i = 5 * h + j
            if h < 4:
                left[i][i + 5] = 4 - h
                right_nilpotent[i][i + 5] = h - 4
            if h:
                right_nilpotent[i][i - 5] = h * n * n
            if j:
                left[i][i - 1] = -j
                right_nilpotent[i][i - 1] = j
            right_nilpotent[i][i] = 4 * n - 2 * n * h

    def matrix_product_mod(a, b):
        return [[sum(x * y for x, y in zip(row, col)) % q for col in zip(*b)] for row in a]

    nilpotent_powers = [identity]
    for _ in range(8):
        nilpotent_powers.append(matrix_product_mod(nilpotent_powers[-1], right_nilpotent))
    assert not any(any(row) for row in matrix_product_mod(nilpotent_powers[-1], right_nilpotent))
    state = identity
    observations = [state[4]]
    for t in range(m, m + 24):
        inverse_powers = [pow(t + 4 * n + 2, -r, q) for r in range(1, 10)]
        inverse = [[sum(c * a[i][j] for c, a in zip(inverse_powers, nilpotent_powers)) % q
                    for j in range(size)] for i in range(size)]
        forward_right = [[left[i][j] + (t + 1) * identity[i][j] for j in range(size)] for i in range(size)]
        state = matrix_product_mod(inverse, matrix_product_mod(forward_right, state))
        observations.append(state[4])
    return rank_mod(observations, q)


def main():
    determinants = 0
    for n in (1, 2, 3, 5):
        rows = integrands(n)
        values = []
        for m in range(8 * n + 4):
            inverse, determinant = inverse_and_determinant(moment_matrix(rows, m))
            expected = Fraction(prod(factorial(2 * n * h) for h in range(5)),
                                prod(range(m + 1, m + 4 * n + 2))**5)
            assert determinant == expected
            assert [comb(2 * n, n)**4 * a for a in inverse[0]] == [m + 1, 4, 0, 0, 0]
            values.append(inverse)
            determinants += 1
        for j in range(5):
            difference = [matrix[j] for matrix in values]
            for _ in range(2 * n * j + 2):
                difference = [[a - b for a, b in zip(right, left)] for left, right in zip(difference, difference[1:])]
            assert not any(any(vector) for vector in difference)

    ranks = 0
    zero = Fraction(0)
    for n, m, q in ((10, 5, 47), (12, 6, 59), (20, 10, 97), (52, 26, 251)):
        assert m + 4 * n + 1 < q < 6 * n and q > 4 * n
        rows = integrands(n)
        jets = [moment_matrix(rows, m, r) for r in range(5)]
        assert rank_mod(jets[0], q) == 3
        lifted = [[jets[i - j][h][k] if i >= j else zero
                   for j in range(5) for k in range(5)] for i in range(5) for h in range(5)]
        assert rank_mod(lifted, q) == 15
        ranks += 2

    n, m = 10, 5
    rows = integrands(n)
    jets = [moment_matrix(rows, m, j) for j in range(5)]
    state = []
    for j in range(5):
        for h in range(5):
            value = Fraction(2, 3) * jets[j][h][2]
            if j >= 1:
                value += Fraction(1, 4) * jets[j - 1][h][3]
            if j >= 2:
                value += Fraction(1, 12) * jets[j - 2][h][4]
            state.append(value)
    for q in (53, 67, 83):
        assert rank_mod([state], q) == 1
        if q < 6 * n:
            expected = [Fraction(2, 3) * jets[j - 2][h][4] if j >= 2 else zero
                        for j in range(5) for h in range(5)]
            assert rank_mod([[a - b for a, b in zip(state, expected)]], q) == 0
        ranks += 1

    corner = []
    for k in range(1, 6):
        matrix = [[Fraction(comb(5, i - j) if i >= j else 0) for j in range(k)]
                  for i in range(5 - k, 5)]
        _, determinant = inverse_and_determinant(matrix)
        corner.append(int(determinant))
    assert corner == [5, 50, 175, 70, 1]
    assert observable_rank(10, 5, 1009) == 25
    print(f"{determinants} exact determinants and inverse checks, {ranks} modular ranks, corner minors {corner}")
    print("Scalar observability rank 25 at n=10, m=5 modulo 1009")


if __name__ == "__main__":
    main()
