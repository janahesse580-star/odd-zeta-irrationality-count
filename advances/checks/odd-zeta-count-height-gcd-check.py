"""Exact checks for row-lattice divisors and the improved count constant."""

from fractions import Fraction
from itertools import combinations
from math import factorial, gcd, prod


def binomial(value, length):
    return prod((value - index for index in range(length)), start=Fraction(1)) / factorial(length)


def even_basis(value, index, n):
    blocks, tail = divmod(2 * index, n)
    positive = value + n // 2
    negative = -value + n // 2
    return (
        binomial(positive, n) ** blocks * binomial(positive, tail)
        + binomial(negative, n) ** blocks * binomial(negative, tail)
    )


def determinant(matrix):
    matrix = [list(row) for row in matrix]
    order = len(matrix)
    previous_pivot, sign = 1, 1
    for step in range(order - 1):
        pivot_row = next((row for row in range(step, order) if matrix[row][step]), None)
        if pivot_row is None:
            return 0
        if pivot_row != step:
            matrix[step], matrix[pivot_row] = matrix[pivot_row], matrix[step]
            sign = -sign
        pivot = matrix[step][step]
        for row in range(step + 1, order):
            for col in range(step + 1, order):
                numerator = matrix[row][col] * pivot - matrix[row][step] * matrix[step][col]
                quotient, remainder = divmod(numerator, previous_pivot)
                assert not remainder
                matrix[row][col] = quotient
            matrix[row][step] = 0
        previous_pivot = pivot
    return sign * matrix[-1][-1]


def scaled_row(n, degree, denominator, numerator, vector):
    point = Fraction(numerator, denominator)
    scale = denominator ** (degree + degree // (denominator - 1))
    row = [
        scale * coordinate * even_basis(point, index, n)
        for index in range(degree // 2 + 1)
        for coordinate in vector
    ]
    assert all(entry.denominator == 1 for entry in row)
    return [entry.numerator for entry in row]


def check_divisors():
    n, degree, rank = 4, 6, 2
    vectors = {2: (1, 0), 3: (0, 1), 5: (1, 1)}
    check_count, nonzero_count = 0, 0
    for outer_prime in (7, 11, 13, 17, 19):
        for residues in ((1, 1), (1, 2), (1, 3), (2, 3)):
            rows, rows_per_group, rows_per_square = [], {}, {}
            for denominator, vector in vectors.items():
                for index, residue in enumerate(residues, start=1):
                    step = next(k for k in range(index, index + denominator) if k % denominator)
                    numerator = denominator * residue + outer_prime * step
                    rows.append(scaled_row(n, degree, denominator, numerator, vector))
                    rows_per_group[denominator] = rows_per_group.get(denominator, 0) + 1
                    square = residue**2 % outer_prime
                    rows_per_square[square] = rows_per_square.get(square, 0) + 1
            group_divisor = prod(
                prime ** (count * (count - 1)) for prime, count in rows_per_group.items()
            )
            outer_depth = sum(
                sum(index // rank for index in range(count)) for count in rows_per_square.values()
            )
            total_divisor = group_divisor * outer_prime**outer_depth
            common_divisor = 0
            for columns in combinations(range(len(rows[0])), len(rows)):
                minor = determinant([[row[index] for index in columns] for row in rows])
                assert minor % total_divisor == 0
                common_divisor = gcd(common_divisor, minor)
                check_count += 1
                nonzero_count += minor != 0
            assert common_divisor > 0
    return check_count, nonzero_count


def log_bounds(value, terms=12):
    reduced = (value - 1) / (value + 1)
    partial = 2 * sum(reduced ** (2 * index + 1) / (2 * index + 1) for index in range(terms))
    remainder = 2 * reduced ** (2 * terms + 1) / ((2 * terms + 1) * (1 - reduced**2))
    return partial, partial + remainder


def check_constant():
    shape = Fraction(9, 2)
    alpha = Fraction(51, 100)
    beta = Fraction(3681, 10000)
    eta_factor = Fraction(99, 1000)
    a = Fraction(1, 2) / (1 - alpha)
    decay_lower = Fraction(901287, 500000)
    exact_lower = (
        Fraction(11, 4) * log_bounds(Fraction(11, 4))[0]
        - Fraction(7, 4) * log_bounds(Fraction(7, 4))[1]
    )
    assert exact_lower > decay_lower
    moment_fraction = shape * eta_factor / 2
    height = shape * (a / 2 - Fraction(1, 3)) * beta**3 / eta_factor
    margin = (1 - moment_fraction) * decay_lower - 1 - height
    assert margin == Fraction(13623223, 215600000000)
    constant = Fraction(3, 2) * alpha * beta
    assert constant == Fraction(563193, 2000000)
    return margin, constant


if __name__ == "__main__":
    checks, nonzero = check_divisors()
    margin, constant = check_constant()
    print(f"Checked {checks} maximal minors, including {nonzero} nonzero minors.")
    print(f"Certified exponent margin: {margin}; asymptotic constant: {constant}.")
