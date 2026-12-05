"""Exact checks for coarse phases, Toeplitz rows, and the bounded digit transfer."""

from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from math import comb, gcd, prod
from pathlib import Path
from runpy import run_path


def choose(x, j):
    if j < 0:
        return Q(0)
    return prod((x - i) / (i + 1) for i in range(j))


def reduce_p(value, modulus):
    value = Q(value)
    assert gcd(value.denominator, modulus) == 1
    return value.numerator * pow(value.denominator, -1, modulus) % modulus


def convolution(a, b, modulus):
    ans = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            ans[i + j] = (ans[i + j] + x * y) % modulus
    return ans


def digit_transfer(p, precision):
    modulus = p ** precision
    error = [0] + [comb(p, i) // p for i in range(1, p)]
    error_powers = [[1]]
    for _ in range(1, precision):
        error_powers.append(convolution(error_powers[-1], error, modulus))

    @lru_cache(maxsize=None)
    def states(alpha, digit, offset):
        alpha = Q(alpha)
        a0 = reduce_p(alpha, p)
        a1 = (alpha - a0) / p
        ans = []
        for n, error_power in enumerate(error_powers):
            target = a1 - n
            assert -2 * precision <= target <= 1
            unit = p ** n * reduce_p(choose(a1, n), modulus)
            factor = convolution([comb(a0, j) for j in range(a0 + 1)],
                                 error_power, modulus)
            for b, w in enumerate(factor):
                new_offset, remainder = divmod(digit + offset - b, p)
                if w and not remainder:
                    assert -2 * precision <= new_offset <= 0
                    ans.append((target, new_offset, unit * w % modulus))
        return ans

    @lru_cache(maxsize=None)
    def coefficient(alpha, m, offset=0):
        if not m:
            return int(offset == 0)
        quotient, digit = divmod(m, p)
        return sum(w * coefficient(target, quotient, new_offset)
                   for target, new_offset, w in states(alpha, digit, offset)) % modulus

    return coefficient


def check_digits():
    nchecks = 0
    for p, precision in ((3, 1), (3, 4), (5, 2), (7, 4), (11, 3)):
        coefficient = digit_transfer(p, precision)
        modulus = p ** precision
        for alpha in (Q(1, 2), Q(-3, 8), Q(1, 25) if p != 5 else Q(1, 7), Q(-precision)):
            exact = Q(1)
            for m in range(509):
                if m:
                    assert coefficient(alpha, m, -1) == reduce_p(exact, modulus)
                    nchecks += 1
                    exact *= (alpha - m + 1) / m
                assert coefficient(alpha, m) == reduce_p(exact, modulus)
                nchecks += 1
    print(f'exact digit-transfer checks: {nchecks}')


def check_toeplitz():
    nchecks = 0
    for p, h, precision in ((3, 3, 3), (5, 5, 2), (7, 7, 4)):
        modulus = p ** precision
        for alpha in (Q(1, 2), Q(3, 8), Q(2, 11), Q(5, 17)):
            for j in range(3 * h + 5):
                vals = [reduce_p(choose(alpha + k, j), modulus) for k in range(2 * h)]
                for i in range(2 * h):
                    assert vals[0] == reduce_p(choose(alpha, j - i), modulus)
                    vals = [(b - a) % modulus for a, b in zip(vals, vals[1:])]
                    nchecks += 1
    print(f'exact Toeplitz row checks: {nchecks}')


def nodes(h, theta, denominators):
    rows = set()
    for d in denominators:
        lo, hi = -h * d - d * theta, h * d - d * theta
        lo_int = lo.numerator // lo.denominator + 1
        hi_int = (hi.numerator + hi.denominator - 1) // hi.denominator
        for s in range(lo_int, hi_int):
            if gcd(s, d) == 1:
                rows.add((d, s))
    return rows


def check_breakpoints():
    compact = [2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 15, 16, 18, 20, 22, 24]
    cut = sorted({Q(0), Q(1)} | {Q(a, d) for d in compact for a in range(1, d) if gcd(a, d) == 1})
    weight = len(cut) - 2
    for h in (1, 7, 49):
        rows = nodes(h, Q(0), compact)
        assert len(rows) == 2 * h * weight
        old = rows
        changes = 0
        for i, (a, b) in enumerate(zip(cut, cut[1:])):
            new = nodes(h, (a + b) / 2, compact)
            assert len(old - new) == len(new - old) == int(i > 0)
            changes += len(old - new)
            old = new
        assert changes == weight
        print(f'h={h}: {len(rows)} rows, {changes} primitive breakpoints')


def subgroup(generators, modulus):
    out = {(0,) * len(generators[0])}
    for column in generators:
        out = {tuple((x + a * v) % modulus for x, v in zip(word, column))
               for word in out for a in range(modulus)}
    return out


def log_exact(n, p):
    count = 0
    while n > 1:
        n, r = divmod(n, p)
        assert not r
        count += 1
    return count


def truncation_length(full, short, p, precision, physical_modulus):
    shifted = [tuple(x * p ** precision for x in col) for col in full]
    l = subgroup(full, physical_modulus)
    n = subgroup([*short, *shifted], physical_modulus)
    assert n <= l
    return log_exact(len(l) // len(n), p)


def check_tail():
    p, full_depth = 3, 4
    outer = [(3, 3), (0, 9)]
    short = [(9, 36), (0, 27)]
    free_lengths = [0]
    for j in range(1, full_depth + 1):
        q = p ** j
        free_lengths.append(2 * j - log_exact(len(subgroup(outer, q)), p))
    free_layers = [b - a for a, b in zip(free_lengths, free_lengths[1:])]
    certificates = []
    for j in range(1, full_depth + 1):
        for precision in range(1, j + 1):
            true = truncation_length(outer, short, p, precision, p ** full_depth)
            delayed = truncation_length(outer, short, p, precision, p ** j)
            upper = sum(free_layers[j - precision:j])
            assert 0 <= true - delayed <= upper
            certificates.append((j, precision, true - delayed, upper))
    assert any(loss > 0 for _, _, loss, _ in certificates)
    print(f'exact delayed-precision loss certificates (J,P,loss,bound): {certificates}')


def check_free_tail():
    work = Path(__file__).resolve().parent
    packet = run_path(str(work / 'odd-zeta-count-round44-packet-examples.py'))
    p, cutoff, precision = 7, 25, 3
    chart = packet['exact_chart']()
    evaluate, layers = packet['matrix'], packet['smith_layers']
    even_zero = tuple(layers(evaluate(Q(0), p, cutoff, chart, precision,
                                     False, False, zero=True), p, precision))
    census = Counter()
    for theta, _, _ in packet['weights'](p ** 5, chart[2]):
        matrix = evaluate(theta, p, cutoff, chart, precision, False, False)
        census[tuple(layers(matrix, p, precision))] += 1
    assert even_zero[-1] == 0 and all(profile[-1] == 0 for profile in census)
    print(f'B24 full inner free layer profiles: even zero {even_zero}, '
          f'{sum(census.values())} open intervals {dict(census)}')


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--free-tail', action='store_true', help='also use NumPy and the R44 chart')
    args = parser.parse_args()
    check_digits()
    check_toeplitz()
    check_breakpoints()
    check_tail()
    if args.free_tail:
        check_free_tail()
