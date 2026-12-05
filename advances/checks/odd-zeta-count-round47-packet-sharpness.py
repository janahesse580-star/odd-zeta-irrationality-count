"""Independent finite differences for the first coupled Newton coefficient."""

from math import comb


def choose(n, k):
    return comb(n, k) if 0 <= k <= n else 0


def valuation(value, p):
    count = 0
    while value % p == 0:
        count += 1
        value //= p
    return count


def coefficient(r, width, i, j):
    return sum((-1)**(i-s) * comb(i, s) * choose(r + width*s, j)
               for s in range(i+1))


def first_tail(p, width, g, r, j):
    exponent = valuation(g, p)
    index = j - width * (g - 1)
    return g // p**exponent * sum((-1)**(a-1) * pow(a, -1, p) * choose(r, index-a*width//p)
                                 for a in range(1, p)) % p


def check(p, h, g):
    width = p**h
    divisor = p**(valuation(g, p) + 1)
    probes = sorted({0, 1, width//p-1, width//p, width-1})
    trials = 0
    for r in probes:
        for j in range(width*g):
            value = coefficient(r, width, g, j)
            assert value % divisor == 0
            assert value // divisor % p == first_tail(p, width, g, r, j)
            for i in (g+1, g+2):
                assert coefficient(r, width, i, j) % (p*divisor) == 0
            trials += 3
    witness = coefficient(0, width, g, width*(g-1) + width//p)
    assert valuation(witness, p) == valuation(g, p) + 1
    return trials


if __name__ == '__main__':
    cases = ((3,1,1), (3,2,2), (3,2,3), (3,2,9), (5,1,5), (5,2,3), (7,1,7), (7,2,4))
    trials = sum(check(*case) for case in cases)
    print(f'{len(cases)} cases, {trials} exact coefficients, all sharpness witnesses nonzero')
