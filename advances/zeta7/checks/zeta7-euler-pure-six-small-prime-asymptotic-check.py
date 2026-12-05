"""Verify the local Haar formulas against exact integer minima."""

from fractions import Fraction as F
from math import factorial, isqrt


def prime(n):
    return n >= 2 and all(n % m for m in range(2, isqrt(n)+1))


def valuation(n, q):
    assert n != 0
    exponent = 0
    while n % q == 0:
        n //= q
        exponent += 1
    return exponent


def root_sets(p, sigma):
    d = 2*p-1
    removed = {m for q in range(2, d+1) if q != p and q > sigma*d and prime(q)
               for m in range(q, d+1, q)}
    removed -= {t for t in range(1, p) if t in removed and t+p in removed}
    return d, {j for j in range(1, d+1) if j not in removed}, removed


def minimum_numerator_depth(roots, q):
    if len(roots) < q:
        return 0
    classes = [[] for _ in range(q)]
    for root in roots:
        quotient, residue = divmod(root, q)
        classes[residue].append(quotient)
    if any(not part for part in classes):
        return 0
    return min(len(part) + minimum_numerator_depth(part, q) for part in classes)


def residue_minimum(roots, q, d):
    modulus = q
    exponent = 1
    while modulus <= d:
        modulus *= q
        exponent += 1
    return min(sum(valuation(s-j, q) if s != j else exponent for j in roots)
               for s in range(modulus))


def exact_mean_numerator(roots, q, b):
    unit_mean = F(q, (q-1)**2)
    total = F(0)
    for root in roots:
        j = valuation(root, q)
        total += min(j,b) + (unit_mean if j == b else 0)
    return total


def truncated_numerator_mean(roots, q, b, precision):
    modulus = q**precision
    totals = sum(sum(valuation(s-j, q) if s != j else precision for j in roots)
                 for s in range(q**b, modulus, q**b) if s % q**(b+1))
    return F(totals, (q-1)*q**(precision-b-1))


def fixed_prime_constant(sigma, q):
    masses = {m: 1/F(m)-sigma for m in range(1, (1/sigma).__floor__()+1)
              if 1/F(m) > sigma}
    highest = max(valuation(m, q) for m in masses)
    return max(F(q, (q-1)**2)*sum(mass for m, mass in masses.items() if valuation(m,q) == b)
               - sum((valuation(m,q)-b)*mass for m, mass in masses.items() if valuation(m,q) > b)
               for b in range(highest+2))


def verify():
    assert fixed_prime_constant(F(3,8), 2) == F(9,8)
    for q in (3, 5, 7):
        assert fixed_prime_constant(F(3,8), q) == F(3,4)*F(q,(q-1)**2)
    minima = means = 0
    for sigma in (F(1,8), F(1,4), F(3,8)):
        for p in (19, 37, 73):
            d, kept, deleted = root_sets(p, sigma)
            for q in (2, 3, 5, 7, 11):
                denom = sum(valuation(j,q) for j in kept)
                minimum = minimum_numerator_depth(kept, q)
                assert minimum == residue_minimum(kept, q, d)
                minima += 1
                h = denom - minimum
                assert h >= 0
                for b in (0, 1, 2):
                    e = 1
                    while q**e <= d or e <= b:
                        e += 1
                    exact = exact_mean_numerator(kept, q, b)
                    truncated = truncated_numerator_mean(kept, q, b, e)
                    tail = F(sum(valuation(j,q) == b for j in kept), (q-1)**2*q**(e-b-1))
                    assert exact == truncated + tail
                    assert denom - exact <= h
                    denom_deleted = sum(valuation(j,q) for j in deleted)
                    assert valuation(factorial(d),q) == denom + denom_deleted
                    assert exact == exact_mean_numerator(range(1,d+1),q,b) - exact_mean_numerator(deleted,q,b)
                    means += 1
    print(f'{minima} exact pointwise minima and {means} conditional Haar identities')


if __name__ == '__main__':
    verify()
