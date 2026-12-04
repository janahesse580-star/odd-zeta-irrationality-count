"""Check exact constants, pointwise elimination, grouped heads and cofactor factors."""

from fractions import Fraction as Q
from itertools import combinations
from math import comb, factorial, gcd, isqrt, lcm, prod


def log_interval(x, terms=20):
    ratio = (x - 1) / (x + 1)
    assert 0 < ratio < 1
    lower = 2 * sum(ratio**(2*j + 1) / (2*j + 1) for j in range(terms))
    upper = lower + 2 * ratio**(2*terms + 1) / ((2*terms + 1) * (1 - ratio**2))
    return lower, upper


def entropy_lower(t):
    return (1 + t) * log_interval(1 + t)[0] - t * log_interval(t)[1]


def exact_constants():
    budget = Q(136) * Q(3, 25)**3
    assert budget == Q(3672, 15625) < Q(6, 25)
    assert entropy_lower(Q(3, 2)) > Q(5, 3)
    assert 1 + Q(6, 25) - Q(4, 5) * Q(5, 3) < 0
    assert Q(3, 25) * Q(3, 10) == Q(9, 250) > Q(1, 30)
    a = Q(501, 1000)
    assert 1 - a > 2*Q(249, 1000)
    assert 1 + a < Q(151, 100) and (1 - a*a)/2 < Q(3, 8)
    assert 4*Q(27, 200)*Q(3, 8) == Q(81, 400) < Q(21, 100)
    assert Q(1220, 27) * Q(19, 100)**3 == Q(418399, 1_350_000) < Q(31, 100)
    assert entropy_lower(Q(3, 2)) > Q(42, 25)
    assert 1 + Q(31, 100) - Q(79, 100) * Q(42, 25) < 0
    assert Q(19, 100) * Q(249, 1000) * Q(3, 2) == Q(14193, 200_000) > Q(7, 100)
    primes = [p for p in range(2, 301) if all(p % d for d in range(2, isqrt(p) + 1))]
    euler = prod(1 + Q(1, p*(p - 1)) for p in primes)
    tau = Q(7, 5)
    entropy = entropy_lower(tau)
    assert (1 - (1 + Q(1, 2000))*(tau + Q(1, 2))*Q(627, 1000)**2/euler)*entropy > 1
    assert euler * (1 - 1/entropy) / (tau + Q(1, 2)) > Q(628, 1000)**2


def primitive(b):
    return [Q(a, b) for a in range(1, b + 1) if gcd(a, b) == 1]


def multiply(left, right, limit=None):
    length = len(left) + len(right) - 1
    if limit is not None:
        length = min(length, limit)
    result = [0] * length
    for i, value in enumerate(left):
        for j, coefficient in enumerate(right[:max(0, length-i)]):
            result[i+j] += value * coefficient
    return result


def grid_root_polynomial(b, n, cutoff):
    result = [1]
    for theta in primitive(b):
        for nu in range(-n-cutoff, cutoff):
            root = Q(n, 2) + theta + nu
            result = multiply(result, [-int(b * root), b])
    assert all(coefficient == 0 for coefficient in result[1::2])
    return result


def evaluate(poly, x):
    value = 0
    for coefficient in reversed(poly):
        value = value * x + coefficient
    return value


def casoratian_check():
    n, cutoff = 4, 6
    polys = [grid_root_polynomial(b, n, cutoff) for b in (2, 3)]
    rank_dimension = len(polys)
    checked = 0
    for b in (2, 3):
        for theta in primitive(b):
            for nu in range(-n-cutoff, cutoff-rank_dimension):
                x = Q(n, 2) + theta + nu
                rows = [[evaluate(poly, x+j) for poly in polys] for j in range(rank_dimension + 1)]
                assert all(a*d == b*c for (a, b), (c, d) in combinations(rows, 2))
                checked += 1
    for j in (0, 1):
        x = Q(100 + j)
        a, b = [evaluate(poly, x) for poly in polys]
        c, d = [evaluate(poly, x+1) for poly in polys]
        assert a*d != b*c
    for left, right in combinations((3, 5, 7, 11), 2):
        a, b = left**3 - 1, right**3 - 1
        c, d = left**5 - 1, right**5 - 1
        assert a*d != b*c
    return checked


def partial_fractions(numerator, n, s):
    result = []
    for k in range(n+1):
        x0 = n//2 - k
        local = [sum(coef * comb(j, i) * x0**(j-i)
                     for j, coef in enumerate(numerator) if j >= i) for i in range(s)]
        for h in range(n+1):
            if h == k:
                continue
            delta = Q(h - k)
            series = [(-1)**i * comb(s+i-1, i) * delta**(-s-i) for i in range(s)]
            local = multiply(local, series, s)
        result.append([0] + [value * factorial(n)**s for value in local[::-1]])
    return result


def arithmetic_check():
    n, s, cutoff = 2, 21, 3
    grids = {b: grid_root_polynomial(b, n, cutoff) for b in (2, 3, 5)}
    a2 = multiply(grids[2], grids[5])
    a3 = multiply(grids[3], grids[5])
    numerators = {2: [124 * c for c in a2], 3: [124 * c for c in a3]}
    numerators[5] = [-(7*a2[j] if j < len(a2) else 0) - 26*a3[j] for j in range(len(a3))]
    assert all(sum((b**3-1) * poly[j] for b, poly in numerators.items() if j < len(poly)) == 0
               for j in range(len(a3)))
    d_n = lcm(*range(1, n+1))
    heads = 0
    for test in ([1], [0, 0, Q(1, 2), 0, Q(1, 2)]):
        zeta_three = 0
        raw_denominators = 0
        for b, poly in numerators.items():
            numerator = multiply(poly, test)
            assert len(numerator)-1 <= (n+1)*s-2
            series = partial_fractions(numerator, n, s)
            zeta_three += (b**3-1)*sum(row[3] for row in series)
            for i in range(1, s+1):
                assert all((row[i] * d_n**(s-i)).denominator == 1 for row in series)
                if i == 1 or i % 2 == 0:
                    assert sum(row[i] for row in series) == 0
            for k, row in enumerate(series):
                for nu in range(k):
                    for theta in primitive(b):
                        values = [d_n**s * row[i] / (nu+theta)**i for i in range(1, s+1)]
                        assert sum(values).denominator == 1
                        raw_denominators += sum(value.denominator > 1 for value in values)
                        heads += 1
        assert zeta_three == 0 and raw_denominators
    return heads


if __name__ == '__main__':
    exact_constants()
    print(f'Certified real exponents and counting constants; {casoratian_check()} exact cofactor roots.')
    print(f'Verified {arithmetic_check()} grouped rational head terms and primitive-grid zeta cancellation.')
