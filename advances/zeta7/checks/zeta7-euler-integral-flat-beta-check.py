"""Exact checks of an integral double-flat seed and the second compression."""

from fractions import Fraction as Q
from math import comb
from pathlib import Path
from runpy import run_path


base = run_path(str(Path(__file__).with_name('zeta7-euler-endpoint-filter-check.py')))
add, product, power = (base[name] for name in ('add', 'product', 'power'))
euler, transform, boxes = (base[name] for name in ('euler', 'beta_transform', 'boxes'))
head, residue, blocks = (base[name] for name in ('head', 'residue', 'blocks'))
compact_head_mod_square = base['compact_head_mod_square']
beta = base['smooth_polynomial']

SIGMA_0 = [0, 5, -28, 48, -24]
V = [0, 1, -1]
W = [1, -4, 4]


def scale(poly, x):
    return [x*a for a in poly]


def op_d(poly):
    return product(V, [i*x for i,x in enumerate(poly) if i])


def lift(length):
    alpha_d = [Q(1167*comb(1,j)*16 if j <= 1 else 0, 64)
               -Q(1637*comb(2,j)*4 if j <= 2 else 0, 64)
               +Q(1092*comb(3,j) if j <= 3 else 0, 64) for j in range(5)]
    alpha_d = [(-1)**j*x for j,x in enumerate(alpha_d)]
    denom = 2**(2*length-6)
    blend = Q(315*(denom//315), denom)
    alpha = scale(alpha_d, 1-blend)
    alpha[4] -= blend/630
    times_four = 4**length
    coefficients = [times_four*sum(alpha[i]*comb(length+j-i-1,j-i)
                                    for i in range(j+1)) for j in range(5)]
    assert all(c.denominator == 1 for c in coefficients)
    correction = add([0], scale(power(W,0), int(coefficients[0])))
    for j in range(1, 5):
        correction = add(correction, scale(power(W,j), int(coefficients[j])))
    u = product(power(V,length), correction)
    physical = u
    for _ in range(7):
        physical = op_d(physical)
    return u, add(SIGMA_0, physical)


def compressed_from_frobenius(sigma, a, n, p):
    sigma_p = power(sigma, p)
    sigma_up = [0]*(p*(len(sigma)-1)+1)
    sigma_up[::p] = sigma
    diff = [residue(Q(a-b)/p, p) for a,b in zip(sigma_p, sigma_up)]

    common = a*comb(a+n,n)
    assert common % p == 0
    power_j = power(sigma, a)
    truncation = [0]
    for j in range(a, a+n+1):
        if j != p:
            factor = (common//p)*(-1)**(j-a)*comb(n,j-a)*pow(j,-1,p) % p
            truncation = add(truncation, scale(add(power_j, scale(sigma_up,-1)), factor))
        if j < a+n:
            power_j = product(power_j, sigma)
    correction = blocks(add(diff,truncation)[1:],p)
    return add(sigma[1:],scale(correction,p))


def derivative(poly):
    return [j*x for j,x in enumerate(poly) if j]


def outer_checks():
    checked = tests = 0
    for a, sigma in ((12, SIGMA_0), (20, SIGMA_0), (24, SIGMA_0), (10, lift(3)[1])):
        poly = beta(a,a,sigma)
        s = [0]+poly
        d = len(sigma)-1
        m = 2*a*d
        slope = derivative(sigma)
        complement = add([1],scale(sigma,-1))
        denom = product(product(sigma,complement),slope)
        numerator = add(product(add([a-1],scale(sigma,1-2*a)),power(slope,2)),
                        product(product(sigma,complement),derivative(slope)))
        y = derivative(s)
        delta = add(product(denom,derivative(y)),scale(product(numerator,y),-1))
        assert not any(delta)
        offset_count = min(3*d, a-1)
        for p in base['base']['primes'](a*d+d+1, m-offset_count-2):
            if sigma[-1] % p == 0:
                continue
            run = 0
            for offset in range(offset_count):
                top = sum(s[p+offset+1:]) % p
                run = 0 if top else run+1
                assert run < 3*d-1
                checked += 1
            tests += 1
    return tests,checked


def main():
    for k, expected in enumerate(((Q(31,4),-Q(67,4)), (Q(251,16),-Q(375,16)),
                                  (Q(975,64),-Q(1103,64))), 1):
        h = transform(power(V,k)[1:])
        assert (euler([0]*8+h),euler(h)+16*euler([0]*6+h)) == expected

    for length in (3, 6, 10, 12, 16, 24):
        u,sigma = lift(length)
        assert not any(type(x) is not int for x in sigma)
        assert sigma[0] == 0 and sum(sigma) == 1
        s = [Q(1),0,0,4]+[0]*3+transform(u[1:])
        assert transform(sigma[1:]) == s
        assert euler(s) == euler([0]+s) == head(s) == 0

    assert min(boxes(SIGMA_0,Q(0),Q(1,2),64)) > -Q(4,100)
    assert max(boxes(SIGMA_0,Q(0),Q(1,2),64)) < Q(28,100)
    assert max(boxes(SIGMA_0,Q(0),Q(13,20),64)) < Q(49,100)
    assert min(boxes(SIGMA_0,Q(3,4),Q(1),64)) > Q(51,100)
    assert max(boxes(SIGMA_0,Q(0),Q(1),64)) < Q(109,100)
    derivative = [j*x for j,x in enumerate(SIGMA_0) if j]
    assert min(boxes(derivative,Q(13,20),Q(3,4),64)) > 0
    assert sum(Q(x,8**j) for j,x in enumerate(SIGMA_0)) == Q(141,512)

    cases = ((6,6,11,SIGMA_0), (8,8,13,SIGMA_0), (8,8,13,[0,1]),
             (8,8,13,[0,0,1]), (12,12,23,lift(3)[1]), (15,15,29,lift(3)[1]))
    for a,n,p,sigma in cases:
        p0 = beta(a,n,sigma)
        assert p**2 > len(p0)-1 and max(a,n) < p <= a+n
        block_prediction = compressed_from_frobenius(sigma,a,n,p)
        delta = add(block_prediction,scale(blocks(p0,p),-1))
        assert not any(x % p**2 for x in delta)
        block_prediction[0] += 1-sum(block_prediction)
        assert residue(head(transform(block_prediction)),p**2) == compact_head_mod_square(p0,p)
    print('Six integral flat seeds, seven old-quartic exact shape checks, six second-layer block checks.')
    p_count, offset_count = outer_checks()
    print(f'{p_count} outer-prime recurrences and {offset_count} exact tail sums.')


if __name__ == '__main__':
    main()
