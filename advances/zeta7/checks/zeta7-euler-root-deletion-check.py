"""Exact rational and residue checks for the positive Euler root deletion."""

from fractions import Fraction as Q
from math import factorial, lcm
from pathlib import Path
from runpy import run_path


def smooth(value, limit, primes):
    for p in primes:
        if p > limit:
            break
        while value % p == 0:
            value //= p
    return value == 1


def positive_kernel(roots):
    # Coefficients of xR(x) in u=x/(1+x).
    coefficients = [Q(0), Q(1)]
    for j in roots:
        updated = [Q(0)] * (len(coefficients) + 1)
        for m, coefficient in enumerate(coefficients):
            probability = Q(m, j)
            updated[m] += coefficient * (1 - probability)
            updated[m+1] += coefficient * probability
        assert min(updated) >= 0 and sum(updated) == 1
        coefficients = updated
    return coefficients[1:]


def denominator_defect(roots, p, valuation):
    e = max(int(valuation(j, p)) for j in roots)
    powers = [p**a for a in range(1, e+1)]
    counts = [[sum(j % q == t for j in roots) for t in range(q)] for q in powers]
    zero_count = sum(row[0] for row in counts)
    smallest = min(sum(row[t % q] for q, row in zip(powers, counts)) for t in range(p**e))
    return e, zero_count-smallest


def leading_odd_layer(roots, p, defect, helper):
    convolution, euler, residue = (helper[key] for key in ('convolution','euler','residue'))
    divisible = [j//p for j in roots if j % p == 0]
    compact = [Q(1)]
    for j in divisible:
        compact = convolution(compact, [Q(1), Q(-1, j)])
    j6 = residue(helper['inverse_jet'](compact)[6], p)
    output = 0
    for a in range(1,p):
        matches = [j for j in roots if j % p == a]
        if len(matches) != len(divisible)-defect:
            continue
        poly = [Q(1)]
        # Euler on z >= 0 is E evaluated on the translated polynomial z-1.
        for j in matches:
            poly = convolution(poly, [Q((j-a)//p+1,j), Q(-1,j)])
        coeff = 1
        for j in divisible:
            coeff = coeff*(-a)*pow(j,-1,p) % p
        for j in roots:
            if j % p not in (0,a):
                coeff = coeff*(j-a)*pow(j,-1,p) % p
        output += (-1)**(a-1)*pow(a,-1,p)*coeff*residue(euler(poly),p)
    return -j6*output % p


def check():
    helper = run_path(str(Path(__file__).with_name('zeta7-euler-jet-two-boosters-check.py')))
    primes = helper['primes']
    convolution, transform = helper['convolution'], helper['beta_transform']
    rational_head, valuation = helper['rational_head'], helper['valuation']
    odd_checks, nonzero_defects, worse_than_seven, residue_checks = 0, 0, 0, 0
    for r, d in ((8, 36), (10, 64), (12, 60), (16, 96), (18, 120), (20, 160)):
        ps = primes(2, d)
        roots = [j for j in range(1, d+1) if (j <= r or j % 2) and smooth(j, r, ps)]
        polynomial = [Q(1)]
        for j in roots:
            polynomial = convolution(polynomial, [Q(1), Q(-1, j)])
        assert transform(positive_kernel(roots)) == polynomial
        head = rational_head(polynomial)
        denominator = head.denominator
        dyadic_cap = valuation(factorial(r), 2) + 6*(r.bit_length()-1) + 1 + (d.bit_length()-1)
        assert valuation(head, 2) >= -dyadic_cap
        for p in ps:
            if p <= r:
                e, defect = denominator_defect(roots, p, valuation)
                if p != 2:
                    assert valuation(head, p) >= -max(7*e, 7*e-1+defect)
                    odd_checks += 1
                    nonzero_defects += defect > 0
                    worse_than_seven += valuation(head, p) < -7*e
                    if p*p > d and defect >= 2:
                        actual = helper['residue'](p**(6+defect)*head,p)
                        expected = leading_odd_layer(roots,p,defect,helper)
                        assert actual == expected, (r,d,p,actual,expected)
                        residue_checks += 1
            while denominator % p == 0:
                denominator //= p
            if p > r:
                assert valuation(head, p) >= 0
        assert denominator == 1 and lcm(*roots) % r == 0
    print(f'6 positive kernels checked; odd local bounds: {odd_checks}.')
    print(f'Nonzero count defects: {nonzero_defects}; actual depths above seven times scale: {worse_than_seven}.')
    print(f'Leading excess-depth residues checked: {residue_checks}.')


if __name__ == '__main__':
    check()
