"""Exact finite-prime comparisons for the uniform normalized tail bounds."""

from fractions import Fraction as F
from itertools import product
from math import isqrt, prod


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
        w_old += F(1,3)*mass*f**2*before**3
        w_new += F(1,3)*mass*f**2*after**3
        correction += mass*(1/f-1/f_old)
    return (c_old,z_old,w_old), (c_new,z_new,w_new), correction


def prime_product_bounds(limit):
    prime = bytearray(b'\1')*(limit+1)
    prime[:2] = b'\0\0'
    for p in range(2,isqrt(limit)+1):
        if prime[p]:
            prime[p*p:limit+1:p] = b'\0'*((limit-p*p)//p+1)
    scale = 10**24
    low = high = scale
    for p in range(2,limit+1):
        if not prime[p]:
            continue
        denominator = p*(p-1)
        numerator = denominator+1
        low = low*numerator//denominator
        high = (high*numerator+denominator-1)//denominator
    # The tail logarithm is at most 1/limit. Its exponential is at most limit/(limit-1).
    return F(low,scale),F(high*limit,scale*(limit-1))


def arctan_bounds(q, terms=12):
    partial = sum(F((-1)**i,(2*i+1)*q**(2*i+1)) for i in range(terms))
    next_value = partial+F((-1)**terms,(2*terms+1)*q**(2*terms+1))
    return min(partial,next_value),max(partial,next_value)


if __name__ == '__main__':
    auxiliary = (2,3,5,7,11,13,17,19)
    checked = 0
    for count in range(1,len(auxiliary)):
        old = auxiliary[:count]
        tail = auxiliary[count:]
        exact = prod(1+F(1,p*(p-1)) for p in old)*(prod(1+F(1,p*(p-1)) for p in tail)-1)
        g = prod(1+F(1,p*(p-1)) for p in old)
        a = prod(1-F(1,p*p) for p in tail)
        b = prod(1-F(2,p*p)+F(1,p**3) for p in tail)
        ceiling = g*g*(1-a/2)**3/(a/2-b/3)
        for cap in (F(1), F('.4363'), F(3,7), F(1,17), F(1,10**9)):
            previous, new, correction = moments(cap,auxiliary,old)
            assert correction == exact
            d_c, d_z, d_w = (a-b for a,b in zip(new,previous))
            assert 0<=d_c<=exact and 0<=d_z<=d_c and 0<=d_w<=d_c
            for c,z,w in (previous,new):
                assert 0<=w<=F(2,3)*z and 0<z<=c/2
            c,z,w = previous
            for j in range(1,18):
                tau = z*j/17
                assert (c-tau)**3*tau/(z*z-tau*w) <= ceiling
            if cap == F(1,10**9):
                assert (c-z)**3*z/(z*z-z*w) == ceiling
            checked += 1
    print(f'{checked} exact normalized tail comparisons pass')
    g_low,g_high = prime_product_bounds(100_000)
    a,b = arctan_bounds(5),arctan_bounds(239)
    pi_low,pi_high = 16*a[0]-4*b[1],16*a[1]-4*b[0]
    low,high = 9*pi_low**2*g_low**2/64,9*pi_high**2*g_high**2/64
    assert F('1.73723')**3 < low < high < F('1.73725')**3
    print(f'arithmetic envelope in (1.73723, 1.73725): {float(low)**(1/3):.11f}..{float(high)**(1/3):.11f}')
