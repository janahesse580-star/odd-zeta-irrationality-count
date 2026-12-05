"""Check the seventh-layer cancellation through the intervening prime ranges."""

from fractions import Fraction as F
from math import comb, prod
from pathlib import Path
from runpy import run_path


BASE = run_path(str(Path(__file__).with_name('zeta7-euler-multiphase-deletion-check.py')))
WEIGHTS, PHASES = BASE['COEFFICIENTS'], BASE['PHASES']
multiply, evaluate, mod = (BASE[key] for key in ('multiply', 'evaluate', 'mod'))


def offsets(r, t):
    return [(12*i, (-1)**i * comb(r, i) * comb(12*i+t, t)) for i in range(r+1)]


def compact_interpolation(values):
    result = [F(0)] * len(values)
    basis = [F(1)]
    row = values[:]
    for k in range(len(values)):
        for i, coefficient in enumerate(basis):
            result[i] += row[0] * coefficient
        row = [right-left for left, right in zip(row, row[1:])]
        basis = multiply(basis, [F(-k, k+1), F(1, k+1)])
    return result


def check_local(d, p, deleted, r, t):
    q, b = divmod(d, p)
    assert 1 <= q <= 5 and p*p > d and all(12*r < j < p for j in deleted)
    retained = [j for j in range(1, d+1) if j not in deleted]
    modulus = p**(q+1)
    p_free = prod(j//p if j % p == 0 else j for j in retained)
    denominator = pow(p_free, -1, modulus)
    shifts = offsets(r, t)

    def scaled(s, depth):
        value = 0
        for shift, coefficient in shifts:
            numerator = prod(j-s-shift for j in retained)
            value = (value + coefficient*numerator*denominator) % modulus
        divisor = p**(q-depth)
        assert value % divisor == 0
        return value // divisor % p

    compact = compact_interpolation([scaled(p*z, 0) for z in range(q+1)])
    for z in range(q+1, q+4):
        assert mod(evaluate(compact, z), p) == scaled(p*z, 0)
    assert compact[0] == 1
    layer = mod(BASE['inverse_jet'](compact)[6], p)
    separate = [mod(BASE['head'](compact, norm), p) for norm in PHASES]
    assert sum(a*b for a, b in zip(WEIGHTS, separate)) % p == 0
    for a in range(1, p):
        values = [layer * scaled(a+p*z, 1) * pow(a, -1, p) % p for z in range(q+1)]
        if not any(values):
            continue
        assert a % 12 == 0
        trace = [mod(2*values[0]+BASE['trace_evaluate'](values[1:], norm), p) for norm in PHASES]
        assert sum(c*v for c, v in zip(WEIGHTS, trace)) % p == 0
        separate = [(head-term) % p for head, term in zip(separate, trace)]
    return separate


def full_heads(d, p, deleted, r, t):
    original = BASE['product_polynomial'](j for j in range(1, d+1) if j not in deleted)
    poly = [F(0)] * len(original)
    for shift, coefficient in offsets(r, t):
        translated = [F(0)]
        for item in reversed(original):
            translated = multiply(translated, [shift, 1])
            translated[0] += item
        for i in range(len(poly)):
            poly[i] += coefficient * translated[i]
    while len(poly) > 1 and not poly[-1]:
        poly.pop()
    return [mod(p**7 * BASE['head'](poly, norm), p) for norm in PHASES]


if __name__ == '__main__':
    local = direct = 0
    for p, deleted, r in [(29, [24], 1), (41, [24, 36], 1), (53, [36, 48], 2)]:
        for q in range(1, 6):
            for b in (0, 1, 12*r-1, 12*r, max(deleted)-1, max(deleted), p-1):
                for t in (0, r):
                    d = q*p+b
                    predicted = check_local(d, p, deleted, r, t)
                    local += 1
                    if p == 29 and q in (1, 4) and b in (0, 23) and t == 1:
                        assert predicted == full_heads(d, p, deleted, r, t)
                        direct += 1
    print(f'{local} full-range local reductions, including {direct} direct exact rational-head comparisons.')
