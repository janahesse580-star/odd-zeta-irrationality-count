"""Exact checks for the physical-endpoint Euler multiplier and Chebyshev lift."""

from fractions import Fraction
from math import comb
from pathlib import Path
from runpy import run_path


base = run_path(str(Path(__file__).with_name('zeta7-euler-smooth-beta-check.py')))
product = base['product']
euler = base['euler']
beta_transform = base['beta_transform']
valuation = base['valuation']
residue = base['residue']
blocks = base['blocks']
smooth_polynomial = base['smooth_polynomial']


def power(polynomial, exponent):
    result = [1]
    for _ in range(exponent):
        result = product(result, polynomial)
    return result


def inverse_jet(f):
    assert f[0] == 1
    j = [Fraction(1)]
    for k in range(1, 7):
        j.append(-sum(f[i]*j[k-i] for i in range(1, min(k+1, len(f)))))
    return j


def head(f):
    h = product(f, inverse_jet(f))
    assert h[:7] == [1, 0, 0, 0, 0, 0, 0]
    return -euler(h[7:])


def dilate(f, scale):
    return [xi*scale**i for i, xi in enumerate(f)]


def add(left, right):
    size = max(len(left), len(right))
    return [(left[i] if i < len(left) else 0) + (right[i] if i < len(right) else 0)
            for i in range(size)]


def chebyshev_shifted(index):
    t0, t1 = [1], [-1, 2]
    for _ in range(index):
        t0, t1 = t1, add(product([-2, 4], t1), [-x for x in t0])
    return t0


def signed(polynomial, index):
    return [(-1)**index*x for x in polynomial]


def at_one_half(poly):
    return sum(x/Fraction(2**i) for i, x in enumerate(poly))


def boxes(poly, left, right, count):
    degree = len(poly)-1
    delta = (right-left)/count
    for box in range(count):
        a = left+box*delta
        coefficients = [sum(poly[i]*comb(i, j)*a**(i-j) for i in range(j, degree+1))*delta**j
                        for j in range(degree+1)]
        yield from (sum(coefficients[j]*Fraction(comb(k,j), comb(degree,j))
                        for j in range(k+1)) for k in range(degree+1))


def divide_by_central_root(poly):
    result, last = [], 0
    for value in poly:
        last = value+2*last
        result.append(last)
    assert result.pop() == 0
    return result


def compact_head_mod_square(poly, p):
    modulus = p*p
    running = [1]
    compressed = [0]*(len(poly)//p+2)
    for j, coefficient in enumerate(poly):
        if j:
            slope = -pow(j//p, -1, modulus) if j % p == 0 else -p*pow(j, -1, modulus)
            running = [value % modulus for value in product(running, [1, slope])]
            while len(running) > 1 and running[-1] == 0:
                running.pop()
        weight = residue(coefficient, modulus)
        for k, value in enumerate(running):
            compressed[k] = (compressed[k] + weight*value) % modulus
    return residue(head(compressed), modulus)


def main():
    lift_checks = invariance_checks = filtering_checks = beta_checks = 0
    for m in range(4):
        for b in range(5):
            for B in range(6):
                n = m+b+B+1
                p1 = [0]*(2*m+1) + signed(product(power([1, -2], B),
                                                       power([1, -2, 2], b)), B)
                p2 = [0]*m + signed(product(power([1, -2], b),
                                            chebyshev_shifted(n)), b)
                assert sum(p1) == sum(p2) == 1
                q1 = beta_transform(p1)
                q2 = beta_transform(p2)
                assert dilate(q1, 2) == q2
                order = min(B, b+n%2)
                f = add(dilate(q1, 1), [-x for x in q2])
                f = add(q1, f)
                assert f[0] == 1 and f[1] == 0
                for k in range(order):
                    assert euler([0]*k + f) == 0
                if order > 0:
                    k = [1, 1] + [0]*(order-1)
                    k[-1] += 3
                    assert head(product(f, k)) == head(f)
                    invariance_checks += 1
                lift_checks += 1

    seed = [5, -28, 48, -24]
    assert at_one_half(seed) == 0
    assert beta_transform(seed) == [1, 0, 0, 4]
    assert euler([0, 0, 0, 1]) == Fraction(-1, 8)
    assert head(beta_transform(seed)) == 0

    for p in (11, 13, 17, 19):
        for h in (1, 2):
            poly = power(seed, p) if h == 1 else product(power(seed, p),
                                                         power([-1, 2], p-2))
            f = beta_transform(poly)
            assert sum(poly) == 1 and len(poly) <= p*p
            q = dilate(f, p)
            assert min(valuation(x, p) for x in q) >= 0
            mask = power([1] + [0]*(p-2) + [-1], h)
            fm = product(f, mask)
            af, aq = head(f), head(q)
            assert head(fm) == af
            compact_prec = valuation(head(dilate(fm, p))-aq, p)-7
            assert compact_prec >= p-8
            nu = max(0, -min(valuation(x, p) for x in inverse_jet(f)))
            precision = min(h-nu, p-8)
            error = af-aq/p**7
            if precision > 0:
                modulus = p**precision
                eta_unit = sum((-1)**(s-1)*pow(s, -7, modulus)
                               for s in range(1, modulus+1) if s % p)
                half_sum = Fraction(eta_unit, 2)
                assert valuation(error-half_sum, p) >= precision
            else:
                assert valuation(error, p) >= precision
            assert all(residue(a-b, p) == 0 for a,b in zip(blocks(poly, p), seed))
            assert valuation(af, p) >= -6
            filtering_checks += 1

    sparse_checks = 0
    sparse_head = head([1, -1, -2])
    for p in (11, 13, 17, 19):
        f0 = beta_transform(power([-1, 2], p+1))
        g = [0, Fraction(1, p)]
        for a in range(2, p):
            g = product(g, [-a, 1])
        assert valuation(sum(g), p) == -1
        g[0] = 1
        f = product(f0, g)
        assert euler(f) == euler([0]+f) == 0
        corrected = product(f, [1, -1])
        assert head(corrected) == head(f)
        assert all(valuation(sum(c*a**i for i,c in enumerate(corrected)), p) >= 0
                   for a in range(1, 2*p))
        assert residue(p**7*head(f), p) == residue(sparse_head, p)
        sparse_checks += 1

    for a in (4, 6, 8, 10, 12):
        poly = smooth_polynomial(a, a, [0] + seed)
        assert sum(poly) == 1
        f = beta_transform(poly)
        assert all(euler([0]*j + f) == 0 for j in range(a))
        assert euler([0]*a + f) != 0
        af = head(f)
        for p in base['primes'](a+1, 2*a):
            if p*p > len(poly)-1:
                assert all(residue(b-c, p) == 0 for b,c in zip(blocks(poly, p), seed))
                assert valuation(af, p) >= -6
                beta_checks += 1

    double_seed = [Fraction(i, 5192) for i in (26335, -275305, 4793822, -54585748,
                   319602088, -1066937760, 2167704000, -2734361280, 2093427840,
                   -891475200, 162086400)]
    double_f = [1, 0, 0, 4, 0, 0, 0, 0, Fraction(991, 15576), 0, Fraction(67, 7788)]
    assert beta_transform(double_seed) == double_f
    assert head(double_f) == euler(double_f) == euler([0]+double_f) == 0
    sigma = [0]+double_seed
    quotient = divide_by_central_root(divide_by_central_root(double_seed))
    assert min(boxes(quotient, Fraction(0), Fraction(1), 64)) > 0
    assert max(boxes(sigma, Fraction(0), Fraction(1,2), 64)) < Fraction(31,100)
    assert max(boxes(sigma, Fraction(0), Fraction(13,20), 64)) < Fraction(1,2)
    assert min(boxes(sigma, Fraction(3,4), Fraction(1), 64)) > Fraction(1,2)
    assert max(boxes(sigma, Fraction(0), Fraction(1), 64)) < Fraction(109,100)
    derivative = [i*v for i,v in enumerate(sigma) if i]
    assert min(boxes(derivative, Fraction(13,20), Fraction(3,4), 64)) > 0

    sixth = []
    for a in (10, 12, 14, 16):
        poly = smooth_polynomial(a, a, sigma)
        for p in base['primes'](a+1, 2*a):
            if p*p > len(poly)-1 and 5192 % p:
                compact = compact_head_mod_square(poly, p)
                assert compact % p == 0
                sixth.append((a, p, compact//p))

    print(f'{lift_checks} exact Chebyshev lifts; {invariance_checks} arbitrary null multipliers; '
          f'{filtering_checks} prime-filter congruences; {sparse_checks} sparse masks; '
          f'{beta_checks} flat beta compact heads.')
    print('Double-flat sixth residues:', sixth)


if __name__ == '__main__':
    main()
