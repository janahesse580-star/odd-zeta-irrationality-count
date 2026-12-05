"""Exact finite checks with square-integer-valued input lattices."""

from fractions import Fraction as F
from itertools import combinations
from math import comb, factorial
from pathlib import Path
from runpy import run_path


PRIOR = run_path(str(Path(__file__).with_name("odd-zeta-count-round43-own-remainder-check.py")))


def valuation(value, p):
    value = F(value)
    assert value
    result = 0
    numerator, denominator = value.numerator, value.denominator
    while numerator % p == 0:
        numerator //= p
        result += 1
    while denominator % p == 0:
        denominator //= p
        result -= 1
    return result


def subtract(left, multiple, right):
    return [x - multiple*y for x, y in zip(left, right)]


def dot(left, right):
    return sum(x*y for x, y in zip(left, right))


def column_elimination(columns, p):
    remaining = [list(map(F, column)) for column in columns]
    echelon = []
    pivots = []
    for row in range(len(remaining[0]) if remaining else 0):
        candidates = [j for j, column in enumerate(remaining) if column[row]]
        if not candidates:
            continue
        position = min(candidates, key=lambda j: valuation(remaining[j][row], p))
        pivot = remaining.pop(position)
        echelon.append(pivot)
        pivots.append((row, valuation(pivot[row], p)))
        remaining = [subtract(column, column[row]/pivot[row], pivot)
                     if column[row] else column for column in remaining]
    return echelon, pivots


def integral_kernel(rows, dimension, p):
    basis = [[F(i == j) for i in range(dimension)] for j in range(dimension)]
    for row in rows:
        values = [dot(row, column) for column in basis]
        candidates = [j for j, value in enumerate(values) if value]
        if not candidates:
            continue
        i = min(candidates, key=lambda j: valuation(values[j], p))
        pivot = basis.pop(i)
        denominator = values.pop(i)
        basis = [subtract(column, value/denominator, pivot) if value else column
                 for column, value in zip(basis, values)]
    return basis


def intersect(left, right, p):
    left, _ = column_elimination(left, p)
    right, _ = column_elimination(right, p)
    rows = list(zip(*left, *([-x for x in column] for column in right)))
    coefficients = integral_kernel(rows, len(left) + len(right), p)
    return [[dot(vector, row[:len(left)]) for row in rows] for vector in coefficients]


def lengths(ambient, relations, p, maximum):
    ambient, pivots = column_elimination(ambient, p)
    base = sum(value for _, value in pivots)
    result = [0]
    for depth in range(1, maximum+1):
        scaled = [[p**depth*x for x in column] for column in ambient]
        _, current = column_elimination([*relations, *scaled], p)
        assert [row for row, _ in current] == [row for row, _ in pivots]
        result.append(sum(value for _, value in current)-base)
    return result


def psi_values(y, degree):
    values = [F(1)]
    product = F(1)
    for j in range(1, degree+1):
        product *= y-(j-1)**2
        values.append(2*product/factorial(2*j))
    return values


def linear_factor_columns(d, T, degree, old_degree):
    samples = [psi_values(F(x*x), degree) for x in range(degree+1)]
    root_values = [
        product(1-F(d*x, j)**2 for j in PRIOR["roots"](d, T))
        for x in range(degree+1)
    ]
    for j in range(old_degree+1):
        recovered = []
        for row, scale in zip(samples, root_values):
            recovered.append(scale*row[j]-dot(recovered, row))
        yield recovered


def product(values):
    result = F(1)
    for value in values:
        result *= value
    return result


def static_frame(scales, indices, p):
    compact = [d for d in scales if d % p]
    jordan = PRIOR["jordan_factor"]
    columns = {d: [jordan(d, i) for i in indices] for d in scales}

    def determinant(pair):
        x, y = (columns[d] for d in pair)
        return x[0]*y[1]-x[1]*y[0]

    pivot = min((pair for pair in combinations(compact, 2) if determinant(pair)),
                key=lambda pair: valuation(determinant(pair), p))
    a, b = (columns[d] for d in pivot)
    det = determinant(pivot)
    coordinates = {d: (F(b[1]*x-b[0]*y, det), F(a[0]*y-a[1]*x, det))
                   for d, (x, y) in columns.items()}
    e = max(-valuation(x, p) for column in coordinates.values() for x in column if x)
    _, invariants = column_elimination(list(coordinates.values()), p)
    sigma = -sum(value for _, value in invariants)
    assert 0 <= e <= sigma
    return pivot, coordinates, e, sigma


def coefficient_bound(p, a, n, j):
    gain = n if (2*j) % (p-1) else max(0, n-1-valuation(j, p))
    return 2*a*j+gain


def check_lattice(scales, indices, p, k, degree, maximum):
    T = p**k
    pivots, coordinates, e, sigma = static_frame(scales, indices, p)
    own = [d for d in scales if d % p == 0]
    compact = [d for d in scales if d % p]
    full = [[F(i == j) for i in range(degree+1)] for j in range(degree+1)]
    compact_rows = {d: [psi_values(F(j,d)**2, degree) for j in PRIOR["roots"](d,T)]
                    for d in compact}
    compact_kernels = {d: integral_kernel(rows, degree+1, p)
                       for d, rows in compact_rows.items()}
    short = {d: degree-sum(1 for _ in PRIOR["roots"](d,T)) for d in own}
    own_kernels = {d: list(linear_factor_columns(d, T, degree, short[d])) for d in own}

    def encode(selected):
        return [[a*x for a in coordinates[d] for x in polynomial]
                for d, basis in selected.items() for polynomial in basis]

    A = encode({**{d: full for d in compact}, **own_kernels})
    M = encode({**compact_kernels, **{d: full for d in own}})
    Q = encode({**compact_kernels, **own_kernels})
    minus = encode({**compact_kernels, **{d: full[:short[d]+1] for d in own}})
    F_intersection = intersect(A, M, p)
    actual = lengths(F_intersection, Q, p, maximum)
    reference = lengths(F_intersection, minus, p, maximum)

    def project(columns):
        return [[dot(row, column[i*(degree+1):(i+1)*(degree+1)])
                 for i, d in enumerate(pivots) for row in compact_rows[d]]
                for column in columns]

    reduced_intersection = intersect(project(A), project(M), p)
    reduced = lengths(reduced_intersection, project(Q), p, maximum)
    assert all(abs(x-y) <= (degree+1)*sigma for x, y in zip(actual, reduced))
    bound = min(k+3*valuation(d,p)-(p==3) for d in own)
    assert bound >= e
    assert actual[:bound-e+1] == reference[:bound-e+1]
    for depth in range(1,maximum+1):
        ranks = actual[depth]-actual[depth-1], reference[depth]-reference[depth-1]
        error = 0
        for d in own:
            a = valuation(d, p)
            losses = [j for j in range(1, degree-short[d]+1)
                      if coefficient_bound(p,a,k+a,j) < depth+e]
            error += min(max(losses,default=0),short[d]+1)
        assert abs(ranks[0]-ranks[1]) <= error
    print(f"T={T}, D={degree}, e={e}, sigma={sigma}: actual={actual[1:]}, "
          f"shortened={reference[1:]}, projected={reduced[1:]}")


def test_coefficients():
    cases = 0
    for p in (3,5,7,11,13):
        for a,k in ((1,0),(1,1),(1,2),(2,0)):
            for c in (1,2,3,7):
                if c%p == 0:
                    continue
                upper = k+a+40*a+1
                modulus = p**upper
                polynomial = PRIOR["root_polynomial"](p**a*c, p**k, p, modulus, 21)
                for j, value in enumerate(polynomial[1:],1):
                    assert value % p**coefficient_bound(p,a,k+a,j) == 0
                    cases += 1
    print(f"Verified enhanced bounds on {cases} own-root coefficients")


def modular_inverse(matrix, p, modulus):
    size = len(matrix)
    augmented = [list(row)+[int(i==j) for j in range(size)]
                 for i, row in enumerate(matrix)]
    for j in range(size):
        k = next(i for i in range(j, size) if augmented[i][j] % p)
        augmented[j], augmented[k] = augmented[k], augmented[j]
        inverse = pow(augmented[j][j], -1, modulus)
        augmented[j] = [inverse*x % modulus for x in augmented[j]]
        for i, row in enumerate(augmented):
            if i != j:
                augmented[i] = [x % modulus for x in subtract(row, row[j], augmented[j])]
    return [row[size:] for row in augmented]


def verify_mixed_indices():
    p, B, M = 23, 168, 72
    groups = {a: tuple(range(1+a%3, 19, 4))[:4+a%2]
              for a in range(1,p-1,2)}
    largest = max(map(len,groups.values()))
    assert 2*M<p*p and min(a+(p-1)*b for a, group in groups.items() for b in group)>=largest
    fibers = [[m for m in range(2,M+1) if m%p in (rho,p-rho)] for rho in range(1,(p+1)//2)]
    assert all(len(fiber)>=largest for fiber in fibers)
    assert any(len(fiber)>largest and len({m%p for m in fiber})==2 for fiber in fibers[1:])
    normalized_rows = []
    modulus = p**largest
    for a, group in groups.items():
        inverse = modular_inverse([[comb(b,j) for j in range(len(group))] for b in group],
                                  p,modulus)
        for j, coefficients in enumerate(inverse):
            values = []
            for m in range(2,B+1):
                raw = sum(c*(pow(m,a+(p-1)*b,modulus)-1)
                          for b,c in zip(group,coefficients))%modulus
                assert raw%p**j==0
                value = raw//p**j%p
                if m%p == 0:
                    expected = -int(j==0)
                else:
                    q = (pow(m,p-1,p*p)-1)//p
                    expected = pow(m,a,p)*pow(q,j,p)-int(j==0)
                assert (value-expected)%p==0
                values.append(value)
            normalized_rows.append([values[m-2] for m in range(2,M+1) if m%p])
    columns = [list(column) for column in zip(*normalized_rows)]
    rank = len(normalized_rows)
    for j in range(rank):
        k = next(i for i in range(j,len(columns)) if columns[i][j])
        columns[j], columns[k] = columns[k], columns[j]
        for i in range(j+1,len(columns)):
            ratio = columns[i][j]*pow(columns[j][j],-1,p)%p
            columns[i] = [x%p for x in subtract(columns[i],ratio,columns[j])]
    print(f"Mixed indices p={p}, B={B}: {rank} normalized rows, compact rank {rank}.")


if __name__ == "__main__":
    for m in range(1,6):
        assert static_frame((2,3,5),(1,1+4*5**m),5)[2:] == (m,m)
    print("Verified static gaps of depths 1–5 for p=5")
    test_coefficients()
    check_lattice((2,3,5),(1,21),5,0,4,4)
    check_lattice((2,3,5),(1,101),5,0,6,4)
    check_lattice((2,3,5,6,10),(3,5),5,0,6,5)
    verify_mixed_indices()
