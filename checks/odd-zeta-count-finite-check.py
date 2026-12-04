"""Search for finite counts and certify each reported count with rational intervals."""

import argparse
from fractions import Fraction as Q
from functools import lru_cache
from math import floor, isqrt, log, sqrt
from decimal import Decimal


TAU = Q(7, 4)
STRIDE = 1 + 2 * TAU


def atanh_log(x):
    z = (x - 1) / (x + 1)
    lower = 2 * sum(z**(2*j + 1) / (2*j + 1) for j in range(24))
    upper = lower + 2*z**49 / (49*(1-z*z))
    return lower, upper


@lru_cache(maxsize=None)
def log_interval(x):
    x = Q(x)
    assert x >= 1
    k = 0
    while x >= 2:
        x /= 2
        k += 1
    small = atanh_log(x)
    two = atanh_log(Q(2))
    return tuple(a + k*b for a, b in zip(small, two))


def entropy_interval(t):
    low1, high1 = log_interval(1 + t)
    low2, high2 = log_interval(t)
    return (1 + t)*low1 - t*high2, (1 + t)*high1 - t*low2


def prime_list(bound):
    sieve = bytearray(b'\x01') * (bound + 1)
    sieve[0:2] = b'\x00\x00'
    for p in range(2, isqrt(bound) + 1):
        if sieve[p]:
            first = p*p
            sieve[first::p] = b'\x00' * ((bound-first)//p + 1)
    return [p for p in range(2, bound + 1) if sieve[p]]


def certify(s, r, prime, count, z, eta, entropy):
    assert 0 <= r < count and 2*r <= s-1 and eta > 0
    u = count - r
    d_numerator = STRIDE*(1 + eta)*z/u
    d_moment = STRIDE*eta*z
    assert d_numerator >= STRIDE*(prime - 1)
    decay = s - d_numerator - d_moment - 2
    assert decay > 0
    ell = Q(prime, prime-1) * log_interval(Q(prime))[1]
    low, high = entropy
    upper = s - decay*low + (d_numerator*(ell + high) + high)/eta
    assert upper < 0
    return upper


def scout(s):
    bound = int(s**(2/3)/2) + 10
    primes = prime_list(bound)
    entropy = entropy_interval(TAU)
    approx_i = float(sum(entropy)/2)
    step = float(STRIDE)
    best = (0, float('inf'), 0, 0, 0, 0)
    z = 0
    for k, p in enumerate(primes, 1):
        z += p-1
        cap = min((s-1)//2, k-1)
        lo = max(0, k - z//(p-1))
        ell = p*log(p)/(p-1)
        if lo > cap:
            continue

        def exponent(r):
            a = step*z/(k-r)
            b = step*z
            eta = sqrt((a*(ell + approx_i) + approx_i)/((a + b)*approx_i))
            d_numerator = a*(1 + eta)
            d_moment = b*eta
            value = s - (s-d_numerator-d_moment-2)*approx_i + (d_numerator*(ell+approx_i)+approx_i)/eta
            return value, eta

        if exponent(lo)[0] >= 0:
            continue
        while lo < cap:
            mid = (lo + cap + 1)//2
            if exponent(mid)[0] < 0:
                lo = mid
            else:
                cap = mid-1
        value, eta = exponent(lo)
        if (lo+1, -value) > (best[0], -best[1]):
            best = lo+1, value, p, k, z, eta

    count, _, prime, groups, z, approx_eta = best
    if not count:
        print(f's={s}: no parameters found in this search')
        return
    eta = Q(floor(approx_eta*10**8 + 1), 10**8)
    upper = certify(s, count-1, prime, groups, z, eta, entropy)
    cap = Decimal(floor(1000*upper) + 1)/1000
    print(f's={s}, N_s>={count}, largest_prime={prime}, groups={groups}, Z={z}, eta={eta}, '
          f'exponent upper < {cap:.3f}')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('cutoffs', type=int, nargs='*', default=[1001, 10001, 100001, 1000001, 10000001])
    args = parser.parse_args()
    for cutoff in args.cutoffs:
        if cutoff < 3 or cutoff % 2 == 0:
            parser.error('cutoffs must be odd integers of at least 3')
        scout(cutoff)
