"""Exact own-axis boundary and mixed-static checks."""

from fractions import Fraction as F
from pathlib import Path
from runpy import run_path


BASE = run_path(str(Path(__file__).with_name("odd-zeta-count-round44-static-remainder-check.py")))
PRIOR = BASE["PRIOR"]


def log_floor(n, p):
    out = 0
    while n >= p:
        n //= p
        out += 1
    return out


def gamma(p, a, k, m):
    if m == 1 and p >= 5:
        return k + 3 * a
    return 2 * a * m + max(0, k + a - 1 - log_floor(m, p))


def factorial_valuation(n, p):
    out = 0
    while n:
        n //= p
        out += n
    return out


def units(n):
    return [[F(i == j) for i in range(n)] for j in range(n)]


def boundary(d, p, k, degree):
    a = BASE["valuation"](d, p)
    root_count = sum(1 for _ in PRIOR["roots"](d, p ** k))
    c = degree - root_count
    own = list(BASE["linear_factor_columns"](d, p ** k, degree, c))
    entries = 0
    for j, column in enumerate(own):
        for s, value in enumerate(column):
            if s <= c:
                value -= int(s == j)
                expected = gamma(p, a, k, 1)
            else:
                expected = (gamma(p, a, k, s - j)
                            + factorial_valuation(2 * s, p) - factorial_valuation(2 * j, p))
            if value:
                assert BASE["valuation"](value, p) >= expected
            entries += 1
    return own, c, entries


def boundary_costs(own, c, p, depth):
    image = [column[c + 1:] for column in own]
    n = len(image[0])
    if not n:
        return [(0, 0)] * (depth + 1)
    coker = BASE["lengths"](units(n), image, p, depth)
    out = [(0, 0)]
    for j in range(1, depth + 1):
        length = n * j - coker[j]
        multiplied = n * (j - 1) - coker[j - 1]
        out.append((length, length - multiplied))
    return out


def check_boundary():
    total = 0
    for d, p, k, c in ((3, 3, 0, 6), (9, 3, 1, 5), (5, 5, 1, 5),
                       (25, 5, 0, 4), (7, 7, 1, 3), (21, 7, 0, 8)):
        n = sum(1 for _ in PRIOR["roots"](d, p ** k))
        own, c, entries = boundary(d, p, k, c + n)
        total += entries
        best = []
        rank = min(c + 1, n)
        diag_val = 0
        for j in range(c - rank + 1, c + 1):
            row = j + n
            assert all(own[i][row] == 0 for i in range(j))
            v = BASE["valuation"](own[j][row], p)
            assert v == (2 * BASE["valuation"](d, p) * n
                         + factorial_valuation(2 * row, p) - factorial_valuation(2 * j, p))
            diag_val += v
        for P, (length, generators) in enumerate(boundary_costs(own, c, p, 14)):
            a = BASE["valuation"](d, p)
            charges = [max(0, P - gamma(p, a, k, m) - factorial_valuation(2 * m, p))
                       for m in range(1, n + c + 2)]
            assert length <= sum(charges) and generators <= sum(x > 0 for x in charges)
            assert length >= rank * P - diag_val
            best.append((length, generators))
        print(f'd={d}, p={p}, k={k}, short degree={c}: graph (length,generators) at P=14 {best[-1]}, '
              f'top triangular rank and determinant valuation ({rank},{diag_val})')
    print(f'exact scalar boundary entries checked: {total}')


def check_mixed(scales, indices, p, k, degree, deepest):
    window = p ** k
    _, coordinates, e, _ = BASE["static_frame"](scales, indices, p)
    own = [d for d in scales if d % p == 0]
    compact = [d for d in scales if d % p]
    full = units(degree + 1)
    compact_norm = {d: BASE["integral_kernel"](
        [BASE["psi_values"](F(j, d) ** 2, degree) for j in PRIOR["roots"](d, window)],
        degree + 1, p
    ) for d in compact}
    factors = {}
    omitted = {}
    costs = {}
    exponents = {}
    for d in own:
        transformed, c, _ = boundary(d, p, k, degree)
        factors[d] = transformed
        omitted[d] = full[:c + 1]
        e_d = max([0, *(-BASE["valuation"](x, p) for x in coordinates[d] if x)])
        exponents[d] = e_d
        costs[d] = boundary_costs(transformed, c, p, deepest + e_d)

    def encode(selected):
        return [[a * x for a in coordinates[d] for x in polynomial]
                for d, basis in selected.items() for polynomial in basis]

    m = encode({**compact_norm, **{d: full for d in own}})

    def relative(rel):
        a = encode({**{d: full for d in compact}, **rel})
        q = encode({**compact_norm, **rel})
        numerator = BASE["intersect"](a, m, p)
        return BASE["lengths"](numerator, q, p, deepest)

    actual = relative(factors)
    reference = relative(omitted)
    for P in range(1, deepest + 1):
        length_cap = sum(costs[d][P + exponents[d]][0] for d in own)
        layer_cap = sum(costs[d][P + exponents[d]][1] for d in own)
        assert abs(actual[P] - reference[P]) <= length_cap
        assert abs((actual[P] - actual[P - 1]) - (reference[P] - reference[P - 1])) <= layer_cap
    print(f'mixed scales={scales}, p={p}, T={window}, D={degree}, e={e}, e_d={exponents}: '
          f'true={actual[1:]}, reference={reference[1:]}')


if __name__ == '__main__':
    check_boundary()
    check_mixed((2, 3, 5), (1, 1 + 4 * 5 ** 4), 5, 0, 6, 9)
    check_mixed((2, 3, 5, 6, 10, 15), (1, 1 + 4 * 5 ** 4), 5, 0, 10, 9)
    check_mixed((2, 3, 5, 6, 10, 15), (5, 9), 5, 0, 10, 9)
