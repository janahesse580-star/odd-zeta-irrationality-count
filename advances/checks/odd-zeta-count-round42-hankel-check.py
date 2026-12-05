"""Exact dual Chebyshev-Pade check and fourth-depth boundary leakage."""

from math import comb, gcd
from pathlib import Path
from random import Random
from runpy import run_path

import numpy as np


HERE = Path(__file__).resolve().parent
BLOCK = run_path(str(HERE / "odd-zeta-count-round40-block-smith.py"))
THIRD = run_path(str(HERE / "odd-zeta-count-round41-hankel-check.py"))
P = 5


def product(a, b, cap, modulus):
    result = [0] * cap
    for i, x in enumerate(a[:cap]):
        if not x:
            continue
        for j, y in enumerate(b[: cap - i]):
            result[i + j] += x * y
    return [v % modulus for v in result]


def power(a, n, cap, modulus):
    result = [1] + [0] * (cap - 1)
    while n:
        if n % 2:
            result = product(result, a, cap, modulus)
        n //= 2
        if n:
            a = product(a, a, cap, modulus)
    return result


def unit_ratio(a, b, cap, modulus):
    result = []
    inverse = pow(b[0], -1, modulus)
    for j in range(cap):
        result.append(
            (a[j] - sum(x * y for x, y in zip(b[1 : j + 1], reversed(result))))
            * inverse % modulus
        )
    return result


def remove_prime(value):
    order = 0
    while value % P == 0:
        order += 1
        value //= P
    return order, value


def cheval(r, count, modulus):
    """[W^n] exp(r log(X)) + exp(-r log(X)), W=X^6+X^(-6)-2."""
    order, unit = 0, 2
    out = [unit]
    for n in range(count - 1):
        numerator = r * r - 36 * n * n
        denominator = 36 * (n + 1) * (4 * n + 2)
        en, un = remove_prime(numerator)
        ed, ud = remove_prime(denominator)
        order += en - ed
        assert order >= 0
        unit = unit * un * pow(ud, -1, modulus) % modulus
        out.append(unit * pow(P, order, modulus) % modulus)
    return out


def pad_matrix(window, degree, precision):
    modulus = P**precision
    short = degree - 4 * window + 1
    cutoff = 4 * window
    cap = cutoff + short
    e1, e2, e3, e4, e5 = [cheval(r, cap, modulus) for r in range(1, 6)]
    H3 = unit_ratio(e4, e2, cap, modulus)
    H6 = unit_ratio(e5, e1, cap, modulus)
    columns = []
    for e in (e3, e2, e1):
        for j in range(window - short):
            columns.append([0] * j + e[: cutoff - j])
    for e, ratio in ((e2, H3), (e1, H6)):
        for j in range(window):
            shift = max(0, j - short)
            series = ratio[max(0, short - j) : cap - j]
            columns.append([0] * shift + product(e, series, cutoff - shift, modulus))
    assert len(columns) == 5 * window - 3 * short
    return np.array(columns, dtype=np.int32).T.copy()


def smith_small(matrix, precision):
    """Return diagonal exponents below the precision and the clipped length."""
    active = [row[:] for row in matrix]
    modulus = 5**precision
    exponents = []
    d = 0
    while active and active[0] and d < precision:
        pivot = next(
            ((i, j) for i, row in enumerate(active) for j, v in enumerate(row) if v % 5),
            None,
        )
        if pivot is None:
            active = [[v // 5 for v in row] for row in active]
            d += 1
            modulus //= 5
            continue
        i, j = pivot
        active[0], active[i] = active[i], active[0]
        for row in active:
            row[0], row[j] = row[j], row[0]
        inverse = pow(active[0][0], -1, modulus)
        leading = [(value * inverse) % modulus for value in active[0]]
        active = [
            [(x - row[0] * y) % modulus for x, y in zip(row[1:], leading[1:])]
            for row in active[1:]
        ]
        exponents.append(d)
    return exponents


def leakage(cut, precision):
    modulus = P**precision
    width = 2 * (precision - 1)
    columns = []
    for m in range(cut, cut + width):
        reversed_coeff = power([1, 10, 35, 50, 25], m // 5, width + 1, modulus)
        columns.append(
            [reversed_coeff[m - i] if m - i <= width else 0
             for i in range(cut - width, cut)]
        )
    return smith_small([list(line) for line in zip(*columns)], precision)


def boundary_table():
    # q is modulo 125 because the reversed polynomial is 1 modulo 5.
    expected = {}
    for q in range(125):
        for r in range(5):
            cut = 5 * (125 + q) + r
            profile = tuple(leakage(cut, 4))
            expected.setdefault((q % 5, r), set()).add(profile)
    for q in range(5):
        print(q, [sorted(expected[q, r]) for r in range(5)])
    for d, profiles in [(218, ([1, 1], [1, 1], [1, 1, 3, 3])),
                        (427, ([], [2, 2], [2, 2, 3]))]:
        assert tuple(leakage(d, h) for h in (2, 3, 4)) == profiles
        assert tuple(leakage(d + 625, h) for h in (2, 3, 4)) == profiles


def compare():
    for T, D in ((5, 21), (25, 109), (125, 551)):
        precision = 4
        original = BLOCK["evaluation_matrix"](T, D, precision)
        reduced = pad_matrix(T, D, precision)
        first = BLOCK["smith_layers"](original, precision, panel_width=64)
        second = BLOCK["smith_layers"](reduced.T.copy(), precision, panel_width=64)
        assert first == second
        print(f"T={T}, D={D}: {original.shape} versus {reduced.shape}, layers={second}")


def right_kernel_dimensions():
    for k, expected in ((4, (9, 10, 21)), (5, (10, 10, 105)), (6, (9, 10, 521))):
        T, U = 5**k, 5**(k-1)
        D = (13 * (T + 2) + 2) // 3
        a3 = 2 * (D - 4*T) - 3 * U
        phases = [
            [THIRD["classify"](U % 6, u, w) for w in range(5)]
            for u in range(U)
        ]
        count_E = sum(point_types.count(2) == 1 for point_types in phases)
        count_F = sum(point_types.count(0) == 1 for point_types in phases)
        components = ((a3 + 1 - count_E) // 2, 10, (count_F + 1) // 2)
        assert components == expected
        n3 = (U - (61 if k % 2 else 59)) // 6
        assert sum(components) == n3 + 3 * (D - 4*T + 1) - T
        print(f"T={T}: right components C3, G, H = {components}")


def packet_transfer():
    """Compare the global Newton evaluation with its actual 25-digit packet."""
    rng = Random(4241)
    checked = 0
    for T in (125, 625, 3125):
        U, V = T // 5, T // 25
        degree = (13 * (T + 2) + 2) // 3
        a = 2 * (degree - 4 * T)
        modulus = 625
        valuation, unit, inverse = BLOCK["factorial_tables"](16 * T, modulus)

        def binomial(n, j):
            if n < 0:
                return (-1 if j % 2 else 1) * binomial(j - n - 1, j) % modulus
            if j > n:
                return 0
            e = int(valuation[n] - valuation[j] - valuation[n - j])
            return int(unit[n]) * int(inverse[j]) * int(inverse[n-j]) * pow(5, e, modulus) % modulus

        def sparse(cut):
            return {i: rng.randrange(modulus) for i in (0, cut, *(rng.randrange(cut + 1) for _ in range(11)))}

        def as_model(coefficients, v):
            by_block = {}
            for i, c in coefficients.items():
                high, low = divmod(i, U)
                by_block.setdefault(high, []).append((low, c))
            out = {}
            for high, entries in by_block.items():
                values = [
                    sum(c * binomial(v + V * y, i) for i, c in entries) % 25
                    for y in range(5)
                ]
                for j in range(5):
                    out[5 * high + j] = values[0]
                    values = [(y - x) % 25 for x, y in zip(values, values[1:])]
            return out

        def evaluate(coefficients, point):
            return sum(c * binomial(point, i) for i, c in coefficients.items()) % 625

        C, G = sparse(a), sparse(a)
        free = {
            b * T + i: c
            for b in range(8)
            for i, c in sparse(T - 1).items()
        }
        free.update({8 * T + i: c for i, c in C.items()})
        directions = THIRD["DIR"]
        mod = THIRD["MOD"]
        for v in (0, 1, V - 1, rng.randrange(V)):
            C_local, G_local, free_local = [as_model(q, v) for q in (C, G, free)]
            for y in range(5):
                for w in range(5):
                    r = v + V * (y + 5 * w)
                    rows = [(z, 6 // gcd(r + T*z, 6)) for z in range(-6, 6) if (r + T*z) % 6]
                    global_values = []
                    local_values = []
                    for z, d in rows:
                        for model, point, c, g, third in (
                            (global_values, r+T*z, C, G, free),
                            (local_values, y+5*w+25*z, C_local, G_local, free_local),
                        ):
                            cval = evaluate(c, point)
                            gval = evaluate(g, point)
                            d0, d1 = (mod(THIRD["F"](p), 5, 4) for p in directions[d][:2])
                            model.append(((2*cval+gval)*d0 - (cval+gval)*d1 + evaluate(third, point)) % 625)
                    assert all((a-b)%25 == 0 for a,b in zip(global_values, local_values))
                    kind = (r*T)%6
                    if kind not in (3, 4):
                        mu = THIRD["null1"](rows)
                        assert THIRD["bdot"](mu, global_values, 125) == THIRD["bdot"](mu, local_values, 125)
                    if kind in (0, 1):
                        shift = int(kind == 1)
                        lambdas = [mod(THIRD["NULL"][z+shift], 5, 4) for z,d in rows]
                        assert THIRD["bdot"](lambdas, global_values, 625) == THIRD["bdot"](lambdas, local_values, 625)
                    checked += 1
    print(f"Fourth-depth transfer on {checked} exact physical subdisks.")


if __name__ == "__main__":
    boundary_table()
    compare()
    right_kernel_dimensions()
    packet_transfer()
