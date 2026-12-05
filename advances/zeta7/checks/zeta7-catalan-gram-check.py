"""Exact checks for Catalan truncation moments and their local reductions."""

from fractions import Fraction as Q
from math import comb, factorial


def catalan_coefficient(j):
    return Q(comb(2*j, j), (j+1)*2**(2*j+1))


def residue(value, p):
    value = Q(value)
    return value.numerator*pow(value.denominator, -1, p) % p


def valuation(value, p):
    value = Q(value)
    if not value:
        return float('inf')
    a, b = value.numerator, value.denominator
    order = 0
    while a % p == 0:
        a //= p
        order += 1
    while b % p == 0:
        b //= p
        order -= 1
    return order


def coefficient_array(m):
    return [(-1)**k * sum(catalan_coefficient(j)*comb(j, k) for j in range(k, m))
            for k in range(m)]


def rational_part(prefix, coefficients):
    harmonic = sum(Q((-1)**(k-1), k**7) for k in range(1, prefix+1))
    tail = sum(c / (prefix+1+2*k)**7 for k, c in enumerate(coefficients))
    return -harmonic-tail


def inverse_root_block(q, p):
    return [(-1)**k * sum(Q(comb(2*j, j)*comb(j, k), 4**j) for j in range(k, q+1))
            for k in range(q+1)]


def seventh(prefix, q, p):
    pair = prefix // (2*p)
    tail = sum(c * sum(Q(1, (2*pair+2*j+1)**7) for j in range(k+1))
               for k, c in enumerate(inverse_root_block(q, p)))
    harmonic = sum(Q((-1)**(j-1), j**7) for j in range(1, 2*pair+1))
    return -harmonic-tail


def sixth(v, m, p):
    half = (p+1)//2
    entries = sum(Q((-1)**(half-h)*comb(m,h), half-h) for h in range(half-v))
    return -entries / (2*comb(m, half))


def next_beta(v, m):
    value = Q(1, v+1)
    for i in range(v):
        value *= Q(2*i+1, 2*m+2*i+3)
    return value


def check_differences():
    total = 0
    for j in range(24):
        for x in (1, 5, 13, 35):
            terms = sum(Q((-1)**k*comb(j,k), (x+2*k)**7) for k in range(j+1))
            complete = [Q(1)] + [Q(0)]*6
            product = 1
            for k in range(j+1):
                denominator = x+2*k
                product *= denominator
                for i in range(1, 7):
                    complete[i] += complete[i-1] / denominator
            assert terms == Q(2**j*factorial(j), product)*complete[6]
            assert valuation(catalan_coefficient(j)*terms, 2) >= -1-valuation(j+1, 2)
            total += 1
    return total


def check_prime_layers():
    tops = lifts = b_values = 0
    for p in (11, 13, 17, 19, 23, 29, 31, 37, 41):
        half = (p+1)//2
        for q in range(4):
            for b in {half, min(half+2,p-1),p-1}:
                m = q*p+b
                coefficients = coefficient_array(m)
                expected = inverse_root_block(q,p)
                for k, actual in enumerate(coefficients):
                    reduced = sum(c for j,c in enumerate(expected) if k < half+p*j)
                    assert residue(actual-reduced,p) == 0
                for prefix in range(0, 4*p, 2):
                    if prefix+2*m>=p*p:
                        continue
                    observed = rational_part(prefix,coefficients)
                    assert residue(p**7*observed-seventh(prefix,q,p), p) == 0
                    tops += 1
                    if q==0 and prefix < p-1:
                        assert residue(p**6*(observed+Q(1,p**7))-sixth(prefix//2,m,p),p) == 0
                        lifts += 1
                if q==0:
                    for v in range(half-2):
                        scale = Q(-comb(m,half-1),2*comb(m,half))
                        difference = sixth(v+1,m,p)-sixth(v,m,p)
                        assert residue(difference-scale*next_beta(v,m),p) == 0
                        b_values += 1
    return tops, lifts, b_values


def rank_mod(matrix, p):
    rows = [[residue(value, p) for value in row] for row in matrix]
    rank = 0
    for j in range(len(rows[0])):
        pivot = next((i for i in range(rank, len(rows)) if rows[i][j]), None)
        if pivot is None:
            continue
        rows[rank], rows[pivot] = rows[pivot], rows[rank]
        factor = pow(rows[rank][j], -1, p)
        for i in range(rank+1, len(rows)):
            scale = rows[i][j] * factor % p
            rows[i] = [(left-scale*right) % p for left, right in zip(rows[i], rows[rank])]
        rank += 1
    return rank


def check_radicals():
    checked = 0
    for p in (17, 19, 23, 29, 31, 37, 41, 43, 47):
        for m in range((p+1)//2, p-4):
            for size in range(1, min((p-m-2)//2-1, p//4-1)+1):
                differences = [next_beta(n,m)-next_beta(n+1,m) for n in range(2*size-1)]
                matrix = [[differences[i+j] for j in range(size)] for i in range(size)]
                transformed = [[(i+j+1)*(i+j+2)*matrix[i][j] for j in range(size)] for i in range(size)]
                for n, term in enumerate(differences):
                    expected = Q(3,2)*(n+1)*next_beta(n,m) + Q(2*m+1,2)*(n+2)*next_beta(n+1,m)
                    assert term*(n+1)*(n+2) == expected
                assert rank_mod(transformed,p) >= size-1
                assert 3*rank_mod(matrix,p) >= size-1
                checked += 1
    return checked


if __name__ == '__main__':
    differences = check_differences()
    tops, lifts, b_values = check_prime_layers()
    radicals = check_radicals()
    print(f'{differences} exact finite differences, {tops} seventh layers, {lifts} sixth layers, '
          f'{b_values} Beta differences, {radicals} radical rank comparisons.')
