"""Exact balanced residue selection, determinant bound, and integer-valued cardinals."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from math import ceil, comb, floor, gcd, prod


def residue(x, q):
    return x.numerator*pow(x.denominator, -1, q) % q


def valuation(x, p):
    if x == 0:
        return float('inf')
    result = 0
    n, d = x.numerator, x.denominator
    while n%p == 0:
        n //= p
        result += 1
    while d%p == 0:
        d //= p
        result -= 1
    return result


def omega_power(d):
    result, divisor = 1, 2
    while divisor*divisor <= d:
        if d%divisor == 0:
            result *= 2
            while d%divisor == 0:
                d //= divisor
        divisor += 1
    return result*(2 if d>1 else 1)


def classes(roots, q):
    buckets = defaultdict(list)
    for root in roots:
        buckets[residue(root, q)].append(root)
    return tuple(buckets.values())


def select(roots, chosen, t, q, unique_modulus, p):
    if q >= unique_modulus:
        assert len(roots) == 1 and chosen in (0, 1)
        return roots[:chosen]
    groups = classes(roots, q*p)
    targets = [floor(t*len(group)) for group in groups]
    extras = chosen-sum(targets)
    for index, group in enumerate(groups):
        if extras and t*len(group) != targets[index]:
            targets[index] += 1
            extras -= 1
    assert extras == 0
    return [root for group, length in zip(groups, targets)
            for root in select(group, length, t, q*p, unique_modulus, p)]


def check(p, k, denominators, requested_per_residue):
    T = p**k
    roots = sorted(F(j,d) for d in denominators for j in range(-d*T,d*T) if gcd(j,d)==1)
    F_total = len(roots)//(2*T)
    s = min(requested_per_residue,2*F_total)
    t = F(s,2*F_total)
    delta = sum(map(omega_power, denominators))
    limit = 2*(max(denominators) if len(denominators)==1 else max(denominators)**2)
    a = 0
    while p**(a+1) <= limit:
        a += 1
    unique = p**(k+a+1)
    selected = sorted(root for group in classes(roots,T) for root in select(group,s,t,T,unique,p))
    n = len(selected)
    assert n == T*s
    eta = t*delta + int(t<1)
    exponent_bound = ceil(2*a*eta)
    length_bound = F(0)
    for h in range(1,k+a+1):
        q = p**h
        populations = Counter(residue(x,q) for x in selected)
        if h<=k:
            assert len(populations)==q and set(populations.values())=={n//q}
            continue
        assert all(abs(populations[i]-F(n,q))<=eta for i in range(q))
        length_bound += min(q*eta**2,n*eta)/2
    denominator = [prod(x-y for y in selected if x!=y) for x in selected]
    numerator = prod(x-y for i,x in enumerate(selected) for y in selected[:i])
    factorial = 1
    denominator_product = 1
    for j in range(1,n):
        factorial *= j
        denominator_product *= factorial
    length = valuation(numerator/F(denominator_product),p)
    assert 0<=length<=length_bound
    min_value = 0
    for x in range(n):
        if x in selected:
            continue
        total = prod(x-r for r in selected)
        min_value = min(min_value, *(valuation(total/(x-r)/d,p) for r,d in zip(selected,denominator)))
    assert min_value >= -exponent_bound
    print(f'p={p}, T={T}, d={denominators}, selected={n}, exact length={length}, '
          f'exact exponent={-min_value}, proved bounds {length_bound},{exponent_bound}', flush=True)


if __name__ == '__main__':
    for parameters in ((3,1,(8,),5), (3,2,(7,),12), (3,1,(2,4,7,8),13),
                       (5,1,(19,),18), (5,1,(7,12,16),22), (7,1,(15,17,22),10)):
        check(*parameters)
