"""Exact static and true-node checks for the consecutive leakage bands."""

from fractions import Fraction as F
from itertools import combinations
from math import comb, gcd, prod
from pathlib import Path
from random import Random
from runpy import run_path


OLD = run_path(str(Path(__file__).with_name("odd-zeta-count-round43-elimination-check.py")))


def valuation(value, p):
    value = F(value)
    if not value:
        return 10 ** 9
    n, d = value.numerator, value.denominator
    out = 0
    while n % p == 0:
        n //= p
        out += 1
    while d % p == 0:
        d //= p
        out -= 1
    return out


def mod(value, p):
    value = F(value)
    return value.numerator * pow(value.denominator, -1, p) % p


def hyperplane(bases, i0):
    n = len(bases)
    out = [F(0)] * n
    for b in bases:
        polynomial = [F(1)]
        for c in bases:
            if c != b:
                product = [F(0)] * (len(polynomial) + 1)
                for j, x in enumerate(polynomial):
                    product[j] -= c * c * x
                    product[j + 1] += x
                polynomial = product
        normalizer = b ** i0 * prod(b * b - c * c for c in bases if c != b)
        for j, x in enumerate(polynomial):
            out[j] += x / normalizer
    assert all(sum(x * b ** (2 * j) for j, x in enumerate(out)) == F(1, b ** i0)
               for b in bases)
    return out


def smith(matrix, p, precision):
    modulus = p ** precision
    a = [row[:] for row in matrix]
    result = []
    while a and a[0]:
        e, i, j = min((valuation(x, p), i, j) for i, row in enumerate(a)
                      for j, x in enumerate(row))
        assert e < precision
        a[0], a[i] = a[i], a[0]
        for row in a:
            row[0], row[j] = row[j], row[0]
        power = p ** e
        unit = pow(a[0][0] // power, -1, modulus // power)
        a = [[(x - (row[0] // power) * unit * y) % modulus
              for x, y in zip(row[1:], a[0][1:])] for row in a[1:]]
        result.append(e)
    return result


def chart():
    B, p, h, t, i0 = 200, 31, 4, 8, 7
    fiber, normalized = OLD["fiber"], OLD["normalized"]
    extra = {1, 2, 3, 4, 5, 6, 10, 12}
    pivots = []
    for rho in range(1, (p + 1) // 2):
        base = tuple(m for m in range(2, 61) if fiber(m, p) == rho)
        pool = tuple(m for m in range(61, 151, 2) if fiber(m, p) == rho)
        need = h + int(rho in extra) - len(base)
        if rho == 1:
            segment = next(base + suffix for suffix in combinations(pool, need)
                           if OLD["sign_at_zero"](base + suffix, p) != 1)
        else:
            segment = base + pool[:need]
        pivots.extend(segment)
    assert all(m % d or d in pivots for m in pivots for d in range(2, m))
    rank = len(pivots)
    anchor = normalized(1, p, h, t, i0)
    raw = [normalized(m, p, h, t, i0) for m in pivots]
    compact = [[(x - y) % p for x in row] for y, row in zip(anchor, zip(*raw))]
    inverse = OLD["rank_or_inverse"](compact, p, True)

    bases = tuple(range(1, B // p + 1))
    o = len(bases)
    eta = hyperplane(bases, i0)
    precision = i0 - h + 2 * o + 1
    modulus = p ** precision
    ep = normalized(p, p, h, t, i0, depth=precision)
    vectors = [[(x - y) % modulus for x, y in zip(
        normalized(p * b, p, h, t, i0, depth=precision), ep)] for b in bases[1:]]
    exponents = smith([list(row) for row in zip(*vectors)], p, precision)
    shifted = [e - (i0 - h) for e in exponents]
    assert all(2 * j <= x <= 2 * j + 2 for j, x in enumerate(shifted))
    for a in range(1, 2 * o + 1):
        expected = (sum(max(0, a - 2*j) for j in range(o))
                    - min(valuation(x, p) + max(0, a - 2*j) for j, x in enumerate(eta)))
        assert sum(max(0, a - e) for e in shifted) == expected
    ep_full = [(x - y) % modulus for x, y in zip(ep, normalized(1, p, h, t, i0, depth=precision))]
    assert smith([list(row) for row in zip(ep_full, *vectors)], p, precision) == [0, *exponents]

    top = max(2*j - valuation(x, p) for j, x in enumerate(eta))
    equation = [mod(x * F(p) ** (top - 2*j), p) for j, x in enumerate(eta)]
    first = next(j for j, x in enumerate(equation) if x)
    raw_dirs = []
    local_count = h * (p - 1) // 2
    for j in range(o):
        if j == first:
            continue
        row = [0] * rank
        row[local_count + j] = (-1) ** h
        row[local_count + first] = -(-1) ** h * equation[j] * pow(equation[first], -1, p) % p
        raw_dirs.append(OLD["vec"](inverse, row, p))
    assert OLD["rank_or_inverse"](list(map(list, zip(*raw_dirs))), p) == o - 1
    rng = Random(49)
    for _ in range(500):
        coefficients = [rng.randrange(p) for _ in raw_dirs]
        if not any(coefficients):
            continue
        vector = OLD["vec"](list(map(list, zip(*raw_dirs))), coefficients, p)
        active = sum(bool(x) for x in vector)
        assert active >= (t - o) * (h + 1)
    print(f'Toy chart p={p}, B={B}: composite Smith exponents={exponents}, '
          f'with pure p={[0, *exponents]}, joint residue support checked in 500 vectors.')
    dirs = {d: [sum(value for m, value in zip(pivots, v) if m % d == 0) % p
                for v in raw_dirs] for d in pivots}
    return B, p, pivots, dirs


def packet_values(theta, d, p):
    lo, hi = -F(d, p) - d * theta, F(d, p) - d * theta
    first = lo.numerator // lo.denominator + 1
    last = (hi.numerator + hi.denominator - 1) // hi.denominator
    result = [s * pow(d, -1, p) % p for s in range(first, last) if gcd(s, d) == 1]
    assert len(set(result)) == len(result)
    return result


def check_bands(data):
    _, p, pivots, dirs = data
    T = p
    q = p * T
    bands = ((0, 3), (3, 3), (6, 2), (9, 2))
    minima = [1000] * len(bands)
    for r in range(q):
        theta = F(r, q)
        roots = {d: packet_values(theta, d, p) for d in pivots}
        for j, (first, width) in enumerate(bands):
            matrix = [[x * comb(z, k) % p for k in range(first, first+width) for x in dirs[d]]
                      for d in pivots for z in roots[d]]
            value = OLD["rank_or_inverse"](matrix, p)
            minima[j] = min(minima[j], value)
    expected = [width * len(dirs[pivots[0]]) for _, width in bands]
    assert minima == expected
    print(f'All {q} true residue packets for T={T}: signed band minimum ranks {list(zip(bands,minima))}.')


def check_bad_multipliers():
    p, H, size, window, threshold = 997, 19, 38, 40, 11
    tally = 0
    bad = 0
    for a in range(1, p):
        values = sorted(a*z % p for z in range(size))
        cyclic = values + [v+p for v in values]
        hits = max(sum(v - s < window for v in cyclic[i:i+size])
                   for i, s in enumerate(values))
        pairs = sum(0 < (a*(i-j)) % p < window or p-window < (a*(i-j)) % p < p
                    for i in range(size) for j in range(size) if i != j)
        if hits >= threshold:
            bad += 1
            assert pairs >= threshold * (threshold-1)
        tally += pairs
    assert tally == size * (size - 1) * 2 * (window - 1)
    print(f'Bad multiplier exact census: {bad} / {p-1}, pair moment {tally}.')


if __name__ == "__main__":
    check_bands(chart())
    check_bad_multipliers()
