"""Check the growing-elimination construction on exact modular instances."""

from collections import Counter
from fractions import Fraction as F
from math import isqrt


def floor(value):
    return value.numerator // value.denominator


def residues(x, modulus):
    return x.numerator * pow(x.denominator, -1, modulus) % modulus


def column(x, p, count):
    return [(pow(x, 2 * j + 1, p) - 1) % p for j in range(1, count + 1)]


def reduce_column(vector, basis, p):
    result = list(vector)
    for pivot, row in sorted(basis.items()):
        multiple = result[pivot]
        if multiple:
            result = [(a - multiple * b) % p for a, b in zip(result, row)]
    for pivot, value in enumerate(result):
        if value:
            inv = pow(value, -1, p)
            return pivot, [x * inv % p for x in result]
    return None


def select_pivots(p, count):
    bases = []
    for anchor in (0, residues(F(5, 2), p), residues(F(7, 2), p)):
        reduced = reduce_column(column(anchor, p, count), {}, p)
        assert reduced is not None
        i, row = reduced
        bases.append({i: row})
    pivots = []
    for m in range(p // 8 + 1, (p + 3) // 4):
        vector = column(m, p, count)
        reductions = [reduce_column(vector, basis, p) for basis in bases]
        if any(value is None for value in reductions):
            continue
        for basis, (i, row) in zip(bases, reductions):
            basis[i] = row
        pivots.append(m)
        if len(pivots) == count - 1:
            break
    assert len(pivots) == count - 1
    assert all(len(basis) == count for basis in bases)
    assert all(p < 8 * m and 4 * m < p for m in pivots)
    return tuple(pivots)


def invert(matrix, p):
    size = len(matrix)
    rows = [row[:] + [int(i == j) for j in range(size)] for i, row in enumerate(matrix)]
    for j in range(size):
        i = next(i for i in range(j, size) if rows[i][j])
        rows[j], rows[i] = rows[i], rows[j]
        unit = pow(rows[j][j], -1, p)
        rows[j] = [value * unit % p for value in rows[j]]
        for i, row in enumerate(rows):
            if i != j:
                rows[i] = [(a - row[j] * b) % p for a, b in zip(row, rows[j])]
    assert all(rows[i][:size] == [int(i == j) for j in range(size)] for i in range(size))
    return [row[size:] for row in rows]


def divisors(m):
    return {d for n in range(1, isqrt(m) + 1) if m % n == 0 for d in (n, m // n) if d > 1}


def nodes(d, offset):
    left = -d * (1 + offset)
    right = d * (1 - offset)
    return {F(j, d) for j in range(floor(left) + 1, -floor(-right)) if j % d}


def test_prime(p):
    assert all(p % d for d in range(2, isqrt(p) + 1))
    q, count = p ** 2, p // 1000
    pivots = select_pivots(p, count)
    matrix = [list(row) for row in zip(*(column(m, p, count) for m in (0, *pivots)))]
    inverse = invert(matrix, p)
    pivot_denominators = sorted(set.union(*(divisors(b) for b in pivots)))
    helpers = range(p // 4 + 1, (3 * p + 7) // 8)
    assignments = {}
    for d in pivot_denominators:
        coeff = [sum(row[j] for b, row in zip(pivots, inverse[1:]) if b % d == 0) % p
                 for j in range(count)]
        assert any(coeff)
        for h in helpers:
            weight = sum(a * b for a, b in zip(coeff, column(h, p, count))) % p
            if h % d and weight:
                assignments[d] = h, -weight % p
                break
        assert d in assignments

    checked = 0
    for t_width in (1, p, p ** 2):
        for b in sorted({0, min(1, t_width - 1), (t_width - 1) // 2, t_width - 1}):
            offset = F(b, t_width)
            pivot_nodes = set.union(*(nodes(d, offset) for d in pivots))
            for h, _ in set(assignments.values()):
                union = pivot_nodes | nodes(h, offset)
                image = {residues(x, q) for x in union}
                assert len(image) == len(union)
                assert max(Counter(r % p for r in image).values()) <= count
                checked += 1
        degree = (q * t_width - 1) // 2
        m1, m2 = (q - 2 * p + 5) // 2, (q - 2 * p + 7) // 2
        own = (p - 1) * t_width
        assert own + (t_width * p * count - 1) // 2 <= degree - 1
        assert (p - 1 + max(helpers) - 1 + sum(b - 1 for b in pivots)) * t_width < degree
        assert 2 * degree - own - (m1 + m2 - 2) * t_width == (p - 3) * t_width - 1 > 0
    print(f"p={p}: {count} eliminations, {len(pivot_denominators)} corrected denominators, "
          f"{checked} exact local injectivity checks")


if __name__ == "__main__":
    for prime in (2003, 5003, 10007, 20011):
        test_prime(prime)
