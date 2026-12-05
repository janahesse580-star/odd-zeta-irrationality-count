#!/usr/bin/env python3
"""Exact modular checks for the Abel layers and the surviving pointwise layer."""

from functools import lru_cache
from math import comb, isqrt, prod


OMEGA = ((1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1))


def prime(n):
    return n >= 2 and all(n % a for a in range(2, isqrt(n) + 1))


def roots(p):
    d = 2 * p - 1
    pool = {j for q in range(2, d + 1) if 8 * q > 3 * d and q != p and prime(q)
            for j in range(q, d + 1, q)}
    removed = pool - {u for u in range(1, p) if u in pool and u + p in pool}
    return d, tuple(j for j in range(1, d + 1) if j not in removed), removed


def depth_bound(kept, q):
    d = max(kept)
    power = q
    denom_depth = 0
    counts_by_power = []
    while power <= d:
        counts = [0] * power
        for root in kept:
            counts[root % power] += 1
        counts_by_power.append(counts)
        denom_depth += counts[0]
        power *= q
    period = power // q
    minimum = min(sum(counts[b % len(counts)] for counts in counts_by_power)
                  for b in range(period))
    return max(0, denom_depth - minimum), denom_depth


def local_values(kept, q, h, denom_depth, modulus):
    denominator = prod(kept) // q**denom_depth
    unit_inverse = pow(denominator, -1, modulus)
    divisor = q**(denom_depth - h)

    @lru_cache(maxsize=None)
    def value(s):
        numer = prod(j - s for j in kept) % (modulus * divisor)
        assert numer % divisor == 0
        return (numer // divisor) * unit_inverse % modulus

    return value


def coefficients(r, terms):
    result = [0] * (r + max(terms) + 1)
    for k in range(r + 1):
        for j, coeff in terms.items():
            result[k + j] += (-1)**k * comb(r, k) * coeff
    return result


def multiply(left, right, modulus):
    a, b = left
    c, d = right
    return (a * c - b * d) % modulus, (a * d + b * c + b * d) % modulus


def shifted(value, coeffs, s, modulus):
    result = [0, 0]
    for k, c in enumerate(coeffs):
        if c:
            v = c * value(s + k)
            a, b = OMEGA[k % 6]
            result[0] += a * v
            result[1] += b * v
    return tuple(x % modulus for x in result)


def abel(samples, u, modulus):
    result = [0, 0]
    phase = OMEGA[u % 6]
    a, b = 1 - phase[0], -phase[1]
    inverse_norm = pow(a*a + a*b + b*b, -1, modulus)
    moment = ((a + b) * inverse_norm % modulus, -b * inverse_norm % modulus)
    ratio = multiply(phase, moment, modulus)
    while samples:
        val = multiply(samples[0], moment, modulus)
        result = [(result[i] + val[i]) % modulus for i in (0, 1)]
        samples = [tuple((right[i] - left[i]) % modulus for i in (0, 1))
                   for left, right in zip(samples, samples[1:])]
        moment = multiply(moment, ratio, modulus)
    return tuple(result)


def test_layers():
    cases = [(41, 23, 2, 1, 1), (41, 23, 2, 2, 2), (41, 23, 2, 3, 4),
             (41, 23, 3, 1, 2), (41, 23, 3, 2, 3), (41, 23, 11, 1, 7),
             (53, 34, 11, 1, 3)]
    checks = 0
    saw_exact_bound = False
    for p, r, q, a, b in cases:
        _, kept, _ = roots(p)
        u = q**a
        t = 0
        while b % q**(t + 1) == 0:
            t += 1
        m = r // u
        precision = m + 2
        modulus = q**precision
        h, denom_depth = depth_bound(kept, q)
        value = local_values(kept, q, h, denom_depth, modulus)
        coeffs = coefficients(r, {0: 1, 2: -3, 3: 2})
        assert set(range(1, len(coeffs))) <= set(kept)
        top_degree = len(kept) + precision - 1
        evals = [shifted(value, coeffs, b + u * z, modulus) for z in range(top_degree + 1)]
        for i in (0, 1, 3, 6):
            pairs = []
            for z, pair in enumerate(evals):
                weight = pow((b + u * z) // q**t, i - 7, modulus)
                pairs.append(tuple(value * weight % modulus for value in pair))
            answer = abel(pairs, u, modulus)
            assert all(x % q**m == 0 for x in answer), (p, q, a, b, i, m, answer)
            saw_exact_bound |= any(x % q**(m + 1) for x in answer)
            checks += 1
    assert saw_exact_bound
    print(f"Abel shell checks: {checks}; at least one divisibility bound is exact")


def test_pointwise():
    checks, depths = 0, set()
    for p in (83, 127, 197, 293, 397):
        d, kept, removed = roots(p)
        for q in range(isqrt(d) + 1, d // 4):
            if not prime(q):
                continue
            h, denom_depth = depth_bound(kept, q)
            if not h:
                continue
            terms = {0: 1, 1: q + 1, q // 2: -2, q // 2 + 1: q - 1}
            coeffs = coefficients(d // 4, terms)
            value = local_values(kept, q, h, denom_depth, q)
            j0 = denom_depth - h
            difference = [sum((-1)**(j0-j) * comb(j0, j) * value(t + q*j)
                              for j in range(j0+1)) % q for t in range(q)]
            assert 0 < sum(bool(x) for x in difference) <= len(removed)
            assert any(any(shifted(value, coeffs, s, q)) for s in range(q*q))
            checks += 1
            depths.add(h)
            if checks >= 12 and max(depths) >= 2:
                break
        if checks >= 12 and max(depths) >= 2:
            break
    assert checks >= 12 and max(depths) >= 2
    print(f"Pointwise surviving layers: {checks}; tested depths {sorted(depths)}")


if __name__ == "__main__":
    test_layers()
    test_pointwise()
