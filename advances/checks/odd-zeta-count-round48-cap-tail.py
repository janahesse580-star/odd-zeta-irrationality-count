"""Exact finite-prime comparisons for the uniform normalized tail bounds."""

from fractions import Fraction as F
from itertools import product
from math import prod


def moments(cap, primes, old):
    c_old = z_old = w_old = c_new = z_new = w_new = correction = F(0)
    for mask in product((False, True), repeat=len(primes)):
        mass = prod(F(1,p) if bit else F(p-1,p) for bit,p in zip(mask,primes))
        f = prod((F(p-1,p) for bit,p in zip(mask,primes) if bit), start=F(1))
        f_old = prod((F(p-1,p) for bit,p in zip(mask,primes) if bit and p in old), start=F(1))
        before, after = min(1/cap,1/f_old), min(1/cap,1/f)
        c_old += mass*before
        c_new += mass*after
        z_old += mass*f*before**2/2
        z_new += mass*f*after**2/2
        w_old += F(5,24)*mass*f**2*before**3
        w_new += F(5,24)*mass*f**2*after**3
        correction += mass*(1/f-1/f_old)
    return (c_old,z_old,w_old), (c_new,z_new,w_new), correction


if __name__ == '__main__':
    auxiliary = (2,3,5,7,11,13,17,19)
    checked = 0
    for count in range(1,len(auxiliary)):
        old = auxiliary[:count]
        tail = auxiliary[count:]
        exact = prod(1+F(1,p*(p-1)) for p in old)*(prod(1+F(1,p*(p-1)) for p in tail)-1)
        for cap in (F(1), F('.4363'), F(3,7), F(1,17), F(1,10**9)):
            previous, new, correction = moments(cap,auxiliary,old)
            assert correction == exact
            d_c, d_z, d_w = (a-b for a,b in zip(new,previous))
            assert 0<=d_c<=exact and 0<=d_z<=d_c and 0<=d_w<=F(5,8)*d_c
            for c,z,w in (previous,new):
                assert 0<=w<=F(5,12)*z and 0<z<=c/2
            checked += 1
    print(f'{checked} exact normalized tail comparisons pass')
