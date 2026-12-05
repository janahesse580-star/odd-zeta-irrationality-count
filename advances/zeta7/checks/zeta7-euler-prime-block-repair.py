"""Exact coefficient repair for large-prime Euler denominators."""

from pathlib import Path
from runpy import run_path
from math import comb, prod


base = run_path(str(Path(__file__).with_name('zeta7-euler-endpoint-filter-check.py')))
beta = base['smooth_polynomial']
transform = base['beta_transform']
product = base['product']
power = base['power']
head = base['head']
valuation = base['valuation']
primes = base['base']['primes']


def local_basis_and_sum(poly, k, p):
    modulus = p**7
    basis, running, total = [], [1], [0]*7
    for t in range(min(p, len(poly)-k)):
        if t:
            running = [x % modulus for x in product(running,[1,-pow(k+t,-1,modulus)])[:7]]
        if t < 7:
            basis.append(running)
        for j,value in enumerate(running):
            total[j] = (total[j]+poly[k+t]*value) % modulus
    return basis,total


def repair(poly, target_primes, dyadic=False):
    fixed = list(poly)
    degree = len(poly)-1
    schedule = {k:p for p in target_primes for k in range(p,degree+1,p)}
    assert all(p > 7 and p*p > degree for p in target_primes)
    assert len(schedule) == sum(degree//p for p in target_primes)
    for k,p in sorted(schedule.items(),reverse=True):
        modulus = p**7
        basis,wanted = local_basis_and_sum(fixed,k,p)
        wanted = [-x % modulus for x in wanted]
        coeff = [0]*len(basis)
        for t in reversed(range(len(basis))):
            coeff[t] = wanted[t]*pow(basis[t][-1],-1,modulus) % modulus
            for j,value in enumerate(basis[t]):
                wanted[j] = (wanted[j]-coeff[t]*value) % modulus
        assert not any(wanted)

        guard = prod(schedule[i]**7 for i in range(k+1,k+len(basis)) if i in schedule)
        if dyadic:
            order = (k+1)//4
            bump = product(power([0,4,-4],order),power([1,-2],k+1-2*order))[1:]
            start_at = 0
        else:
            order = (k+1)//2
            bump = [(-1)**i*comb(order,i) for i in range(order+1)]
            start_at = k-order
        pivot_inv = pow(guard*bump[-1],-1,modulus)
        for t in reversed(range(len(basis))):
            lift = coeff[t]*pivot_inv % modulus
            if 2*lift > modulus:
                lift -= modulus
            start = start_at+t
            for j,value in enumerate(bump,start):
                fixed[j] += guard*lift*value
                if k <= j < k+t:
                    coeff[j-k] -= guard*lift*value
        assert not any(local_basis_and_sum(fixed,k,p)[1])
    assert sum(fixed) == sum(poly) == 1
    assert all(not any(local_basis_and_sum(fixed,k,p)[1]) for k,p in schedule.items())
    if dyadic:
        assert all(valuation(x-y,2) >= j+1-6 for j,(x,y) in enumerate(zip(fixed,poly)))
    return fixed, schedule


def main():
    before_nonintegral = blocks = primes_checked = dyadic_checks = 0
    cases = (([0,5,-28,48,-24],6), ([0,5,-28,48,-24],8),
             ([0,1],20), ([0,0,1],16))
    for sigma,a in cases:
        poly = beta(a,a,sigma)
        target = list(p for p in primes(11,len(poly)-1) if p*p >= len(poly))
        fixed,schedule = repair(poly,target)
        before, after = head(transform(poly)), head(transform(fixed))
        assert all(valuation(after,p) >= 0 for p in target)
        balanced, _ = repair(poly,target,dyadic=True)
        assert all(valuation(head(transform(balanced)),p) >= 0 for p in target)
        dyadic_checks += 1
        before_nonintegral += sum(valuation(before,p) < 0 for p in target)
        blocks += len(schedule)
        primes_checked += len(target)
    print(f'{primes_checked} exact repaired prime valuations, {before_nonintegral} previously negative, '
          f'{blocks} simultaneous constrained blocks, {dyadic_checks} dyadic-norm repairs.')


if __name__ == '__main__':
    main()
