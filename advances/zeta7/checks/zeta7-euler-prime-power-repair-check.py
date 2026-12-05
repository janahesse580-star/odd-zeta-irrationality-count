"""Exact checks for prime-power and high-mode Euler denominator repair."""

from fractions import Fraction
from math import comb, prod
from pathlib import Path
from runpy import run_path


base = run_path(str(Path(__file__).with_name('zeta7-euler-prime-block-repair.py')))
beta, product, power, transform, head, valuation = (base[name] for name in
    ('beta', 'product', 'power', 'transform', 'head', 'valuation'))
euler = base['base']['euler']
residue = base['base']['residue']


def exponent(n, p):
    e = 0
    while n >= p:
        n //= p
        e += 1
    return e


def block(poly, threshold, p, modulus):
    basis, running, total = [], [1], [0]*7
    for t in range(min(p, len(poly)-threshold)):
        if t:
            slope = -pow(threshold+t,-1,modulus)
            running = [x % modulus for x in product(running,[1,slope])[:7]]
        if t < 7:
            basis.append(running)
        for j,value in enumerate(running):
            total[j] = (total[j]+poly[threshold+t]*value) % modulus
    return basis,total


def arbitrary_repair(poly, primes, minimum=1, external=1):
    fixed = list(poly)
    n = len(poly)-1
    moduli = {p:p**(7*exponent(n,p)) for p in primes}
    schedule = sorted([(k,p) for p in primes for k in range(p,n+1,p) if k >= minimum],
                      reverse=True)
    completed = {}
    for k,p in schedule:
        modulus = moduli[p]
        basis,delta = block(fixed,k,p,modulus)
        delta = [-x % modulus for x in delta]
        size = len(basis)
        changes = [0]*size
        for i in reversed(range(size)):
            changes[i] = delta[i]*pow(basis[i][-1],-1,modulus) % modulus
            for j,value in enumerate(basis[i]):
                delta[j] = (delta[j]-changes[i]*value) % modulus
        assert not any(delta)
        protect = {q for j in range(k,k+size) for q in completed.get(j,())}
        guard = external*prod(moduli[q] for q in protect)
        order = (k+1)//2
        bump = [(-1)**i*comb(order,i) for i in range(order+1)]
        pivot = pow(guard*bump[-1],-1,modulus)
        for i in reversed(range(size)):
            weight = changes[i]*pivot % modulus
            if 2*weight > modulus:
                weight -= modulus
            for index,value in enumerate(bump,k+i-order):
                correction = guard*weight*value
                fixed[index] += correction
                if k <= index < k+i:
                    changes[index-k] -= correction
        assert not any(block(fixed,k,p,modulus)[1])
        completed.setdefault(k,[]).append(p)
    assert sum(fixed) == sum(poly) == 1
    assert all(not any(block(fixed,k,p,moduli[p])[1]) for k,p in schedule)
    return fixed,schedule


def compact(poly,p,modulus):
    assert p*p >= len(poly)
    running,full = [1],[0]*len(poly)
    for i,value in enumerate(poly):
        if i:
            slope = -pow(i//p,-1,modulus) if i % p == 0 else -p*pow(i,-1,modulus)
            running = [x % modulus for x in product(running,[1,slope])]
            while len(running)>1 and running[-1]==0:
                running.pop()
        for j,entry in enumerate(running):
            full[j] = (full[j]+value*entry) % modulus
    while len(full)>1 and full[-1]==0:
        full.pop()
    return full


def linear_head_coordinates(f):
    return (f+[0]*7)[1:7]+[-euler(f[7:])]


def solve_unit_matrix(columns, values, p, modulus):
    size = len(columns)
    rows = [[residue(x,modulus) for x in row]+[residue(y,modulus)]
            for row,y in zip(zip(*columns),values)]
    for j in range(size):
        k = next(i for i in range(j,size) if rows[i][j] % p)
        rows[j],rows[k] = rows[k],rows[j]
        unit = pow(rows[j][j],-1,modulus)
        rows[j] = [x*unit % modulus for x in rows[j]]
        for i in range(size):
            if i != j:
                q = rows[i][j]
                rows[i] = [(x-q*y) % modulus for x,y in zip(rows[i],rows[j])]
    return [row[-1] for row in rows]


def dyadic_shapes(b,c):
    shape = product(power([0,4,-4],b),power([1,-2],c))
    for _ in range(7):
        yield shape
        shape = product(shape,[1,-2])


def high_repair(poly, p, shapes, guard=1):
    modulus = p**7
    previous = compact(poly,p,modulus)
    bumps = [power(shape,p)[1:] for shape in shapes]
    assert max(map(len,bumps)) <= len(poly)
    columns = [linear_head_coordinates(compact(bump,p,modulus)) for bump in bumps]
    for column,shape in zip(columns,shapes):
        expected = linear_head_coordinates(transform(shape[1:]))
        assert all(not residue(Q-R,p) for Q,R in zip(column,expected))
    target = [-x for x in linear_head_coordinates(previous)]
    shifts = solve_unit_matrix([[guard*x for x in c] for c in columns],target,p,modulus)
    fixed = list(poly)
    for shift,bump in zip(shifts,bumps):
        weight = shift-modulus if 2*shift>modulus else shift
        for j,value in enumerate(bump):
            fixed[j] += guard*weight*value
    final = compact(fixed,p,modulus)
    assert final[0] == 1 and not any(residue(x,modulus) for x in linear_head_coordinates(final))
    assert all(valuation(x-y,2) >= j+1 for j,(x,y) in enumerate(zip(fixed,poly)))
    return fixed


def main():
    count = tails = 0
    for n in (10,18,26):
        poly = beta(n,n,[0,1])
        primes = (3,5,7,11)
        fixed,schedule = arbitrary_repair(poly,primes)
        x = head(transform(fixed))
        assert all(valuation(x,p)>=0 for p in primes)
        count += len(schedule)
        for lower in (8,13):
            fixed,_ = arbitrary_repair(poly,primes,minimum=lower)
            x = head(transform(fixed))
            for p in primes:
                bit = p*((lower+p-1)//p)
                low = fixed[:bit]
                normalized = [Fraction(c,sum(low)) for c in low]
                ref = head(transform(normalized))
                e0 = exponent(lower-1,p)
                assert valuation(x-ref,p) >= -6*e0
                assert valuation(x,p) >= -7*e0
                tails += 1

    shapes = list(dyadic_shapes(1,2))
    poly = beta(24,24,[0,5,-28,48,-24])
    small = (17,19)
    factor = prod(p**7 for p in small)
    for p in small:
        poly = high_repair(poly,p,shapes,factor//p**7)
    repaired,schedule = arbitrary_repair(poly,(29,31,37,41),external=factor)
    value = head(transform(repaired))
    assert all(valuation(value,p)>=0 for p in (*small,29,31,37,41))
    print(f'{count} prime-power block constraints; {tails} low-tail congruences; '
          f'2 high dyadic modes and {len(schedule)} guarded higher-prime blocks.')


if __name__ == '__main__':
    main()
