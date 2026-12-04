"""Check exact parameters and overlap ranks for shared large-prime blocks."""

from fractions import Fraction as Q
from itertools import combinations
from math import isqrt, prod
from pathlib import Path
from runpy import run_path


entropy_interval = run_path(str(Path(__file__).with_name('odd-zeta-count-finite-check.py')))['entropy_interval']


def is_prime(p):
    return p > 1 and all(p % d for d in range(2, isqrt(p)+1))


def row_reduce(matrix, columns):
    rows = [[Q(entry) for entry in row] for row in matrix]
    pivots = []
    for j in range(columns):
        start = len(pivots)
        pivot = next((i for i in range(start, len(rows)) if rows[i][j]), None)
        if pivot is None:
            continue
        rows[start], rows[pivot] = rows[pivot], rows[start]
        pivot_row = [entry / rows[start][j] for entry in rows[start]]
        rows[start] = pivot_row
        for i, row in enumerate(rows):
            if i != start and row[j]:
                factor = row[j]
                rows[i] = [a - factor*b for a, b in zip(row, pivot_row)]
        pivots.append(j)
    return rows[:len(pivots)], pivots


def nullspace(matrix, columns):
    rows, pivots = row_reduce(matrix, columns)
    kernel = []
    for j in range(columns):
        if j in pivots:
            continue
        vector = [0] * columns
        vector[j] = 1
        for row, pivot in zip(rows, pivots):
            vector[pivot] = -row[j]
        kernel.append(vector)
    return kernel


def rank(rows, columns):
    return len(row_reduce(rows, columns)[1])


def dot(row, vector):
    return sum(a*b for a, b in zip(row, vector))


def check_blocks(synthetic, lost_factors, zero_positions):
    large = (1_000_003, 1_000_033, 1_000_037, 1_000_039)
    cofactors = ((101, 107), (101, 109), (103, 107))
    prime_factors = [(p, a, b) for p in large for a, b in cofactors]
    denominators = [prod(factors) for factors in prime_factors]
    bound = 11_600_000_000
    assert all(is_prime(p) for factors in prime_factors for p in factors)
    assert all(4*bound < 5*b <= 5*bound for b in denominators)
    assert all((a*b)**100 <= bound**49 and p*p > bound for p, a, b in prime_factors)
    assert all(10*prod(q-1 for q in factors) >= 9*prod(factors) for factors in prime_factors)
    divisors = {}
    for factors in prime_factors:
        for size in range(1, len(factors)+1):
            for chosen in combinations(factors, size):
                divisors[prod(chosen)] = prod(q-1 for q in chosen)

    columns = len(denominators)
    r = columns//2
    exponents = range(r) if synthetic else range(3, 3+2*r, 2)
    coefficient_matrix = [[b**i if synthetic else b**i-1 for b in denominators] for i in exponents]
    for selected in combinations(range(columns), r):
        assert rank([[row[j] for j in selected] for row in coefficient_matrix], r) == r

    def incidence(d, b_list):
        return [int(b % d == 0) for b in b_list]

    extra = [incidence(d, denominators) for d in lost_factors]
    extra += [[int(i == j) for i in range(columns)] for j in zero_positions]
    kernel = nullspace(coefficient_matrix+extra, columns)
    assert kernel
    keep = [i for i in range(columns) if any(row[i] for row in kernel)]
    m0 = columns-len(keep)
    active = [denominators[i] for i in keep]
    active_matrix = [[row[i] for i in keep] for row in coefficient_matrix]
    assert rank(active_matrix, len(active)) == r
    lost = [d for d in divisors if all(dot(incidence(d, denominators), vector) == 0 for vector in kernel)]

    block_rows = []
    block_dimensions = []
    heavy_loss = 0
    for p in large:
        proper = [d for d in lost if d % p == 0 and any(b % d == 0 for b in active)]
        rows = [incidence(d, active) for d in proper]
        _, pivots = row_reduce(rows, len(active))
        assert all(any(row[j] for j in pivots) for row in rows)
        assert 10*sum(divisors[d] for d in proper) <= bound*len(pivots)
        block_rows.extend(rows)
        block_dimensions.append(len(pivots))
        heavy_loss += sum(divisors[d] for d in proper)

    v = sum(block_dimensions)
    assert v == rank(block_rows, len(active))
    ell = r + v - rank(active_matrix+block_rows, len(active))
    h = v-ell
    assert h <= r-m0-len(kernel)
    assert v <= 2*(h+1+max(block_dimensions)) + m0
    assert 10*heavy_loss <= bound*v

    inactive_cost = sum(divisors[d] for d in lost if not any(b % d == 0 for b in active))
    assert inactive_cost <= m0*bound
    # The synthetic Vandermonde rows include the all-ones vector. This test
    # exercises the case where some lost incidence rows meet the row space.
    if synthetic:
        assert ell > 0
    return len(lost), m0, ell


def constants():
    phi_ratio = prod(1-Q(1, p) for p in range(2, 101) if is_prime(p))
    assert phi_ratio > Q(3, 25)
    density = Q(19, 100)*Q(4, 5)*Q(3, 25)*Q(49, 100)
    assert density > Q(89, 10000) > 2*Q(11, 2500)
    assert 4*Q(59, 10)*2*Q(11, 2500) == Q(1298, 6250) < Q(21, 100)
    assert Q(60, 59)*Q(67, 100)**3 < Q(306, 1000)
    lower, _ = entropy_interval(Q(3, 2))
    assert lower > Q(5, 3)
    assert 1+Q(306, 1000)-Q(79, 100)*Q(5, 3) < 0
    assert Q(11, 2500)*Q(67, 100) == Q(737, 250000)


if __name__ == '__main__':
    constants()
    print('Certified density, degree, coefficient-height and real-decay inequalities.')
    tests = [
        check_blocks(False, (), ()),
        check_blocks(False, (1_000_003*101, 1_000_033), ()),
        check_blocks(False, (1_000_033*101, 1_000_037), (0,)),
        check_blocks(True, (1_000_003, 1_000_033, 1_000_037, 1_000_039), ()),
    ]
    print('Verified (lost divisors, inactive columns, row-space intersections):', tests)
