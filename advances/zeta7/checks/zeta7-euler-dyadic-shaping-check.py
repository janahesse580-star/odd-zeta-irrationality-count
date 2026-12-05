"""Exact checks for dyadic shaping of the double-flat Beta seed."""

from fractions import Fraction as F
from pathlib import Path
from runpy import run_path


BASE = run_path(str(Path(__file__).with_name('zeta7-euler-integral-flat-beta-check.py')))
add, multiply, power = (BASE[name] for name in ('add', 'product', 'power'))
derivative, valuation = BASE['derivative'], BASE['base']['valuation']


def scaled(poly, factor):
    return [factor*c for c in poly]


def iterate_d(poly, degrees, twice_d_weight):
    for _ in range(degrees):
        poly = multiply(twice_d_weight, derivative(poly))
    return poly


def value(poly, x):
    total = F(0)
    for coefficient in reversed(poly):
        total = coefficient+x*total
    return total


def depth(poly):
    return max([0]+[-valuation(F(c), 2) for c in poly if c])


def in_v(poly):
    return [F(c, 2**j) for j, c in enumerate(poly)]


def verify_seed(sigma):
    assert all(F(c).denominator == 1 for c in sigma)
    assert sigma[0] == 0 and sum(sigma) == 1
    assert value(sigma, F(1, 2)) == value(derivative(sigma), F(1, 2)) == 0
    assert depth(in_v(sigma)) <= 4
    seed = BASE['transform'](sigma[1:])
    assert seed[:7] == [1, 0, 0, 4, 0, 0, 0]
    assert BASE['head'](seed) == 0


def formal_shapes():
    v = BASE['V']
    original_u = add(add(scaled(v, 1167), scaled(power(v, 2), -1637)), scaled(power(v, 3), 1092))
    base = add(BASE['SIGMA_0'], iterate_d(original_u, 7, v))
    verify_seed(base)
    assert depth(in_v(base)) == 4
    three_zeros = multiply(multiply(power([0, 1], 9), power([2, -1], 9)), power([-1, 1], 9))
    shapes = [base]
    for factor in ([1], [1, -1, 3], [0, 3, -2]):
        w = multiply(three_zeros, factor)
        correction = iterate_d([c*2**j for j, c in enumerate(w)], 7, v)
        assert depth(in_v(correction)) <= 3
        sigma = add(base, correction)
        verify_seed(sigma)
        shapes.append(sigma)
    return shapes


def check():
    shapes = formal_shapes()
    for n in range(1, 131):
        polynomial = iterate_d([0]*n+[1], 7, [0, 1, F(-1, 2)])
        assert depth(polynomial) <= 3

    for sigma in shapes:
        poly = BASE['beta'](2, 2, sigma)
        h = depth(in_v([0]+poly))
        head = BASE['head'](BASE['transform'](poly))
        assert h <= 16
        assert valuation(head, 2) >= -h-7*(len(poly).bit_length()-1)

    primes = [(10, 19), (24, 47), (28, 53), (30, 59)]
    for sigma, (a, p) in zip(shapes, primes):
        poly = BASE['beta'](a, a, sigma)
        assert p*p > len(poly)-1
        compact = BASE['blocks'](poly, p)
        for j, coefficient in enumerate(compact):
            assert coefficient % p == (sigma[j+1] if j+1 < len(sigma) else 0) % p
        for j, coefficient in enumerate([0]+poly):
            expected = sigma[j//p] if j % p == 0 and j//p < len(sigma) else 0
            assert (coefficient-expected) % p == 0

    print('Four exact seed heads, 130 dyadic differential monomials, four dyadic heads and four Beta reductions.')


if __name__ == '__main__':
    check()
