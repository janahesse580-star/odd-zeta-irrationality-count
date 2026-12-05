"""Finite checks of the admissible residue shapes and the point-valuation inequality."""

from fractions import Fraction
from math import isqrt


def prime_sieve(limit):
    prime = bytearray(b'\1')*(limit+1)
    prime[:2] = b'\0\0'
    for p in range(2,isqrt(limit)+1):
        if prime[p]:
            start = p*p
            prime[start::p] = b'\0'*((limit-start)//p+1)
    return prime


def offsets(n, prime):
    return tuple(i for i in range((n+1)//2+1,n) if prime[i])


def check_local_factors(prime):
    for n in range(18,251):
        indices = offsets(n,prime)
        for p in range(2,n+1):
            if prime[p]:
                occupied = {i%p for i in indices}
                assert len(occupied)<p


def separated_roots(d,p_star,prime):
    deleted=set()
    for p in range(3*d//8+1,d+1):
        if prime[p] and p!=p_star:
            deleted.update(range(p,d+1,p))
    for a in range(1,p_star):
        if a in deleted and a+p_star in deleted:
            deleted.remove(a)
    return set(range(1,d+1))-deleted


def valuation(value,q):
    assert value
    count=0
    while value%q==0:
        value//=q
        count+=1
    return count


def check_actual_values(prime):
    count=0
    tested=set()
    for p_star in (30011,35023,40009,50021):
        assert prime[p_star]
        d=2*p_star-1
        kept=separated_roots(d,p_star,prime)
        for n in range(18,26):
            indices=offsets(n,prime)
            for q in range(d//(n+1)+1,(d-1)//n+1):
                if not prime[q]:
                    continue
                t=next((t for t in range(1,d//(2*(n+1))+1)
                        if all(prime[t+i*q] for i in indices)),None)
                if t is None:
                    continue
                s=t+(n+2)*q
                assert s>d and all(t+i*q not in kept for i in indices)
                residue_count=sum((t+j*q) in kept for j in range(n+1))
                assert sum(j*q in kept for j in range(1,n+1))==n
                actual=sum(valuation(s-k,q) for k in kept)-sum(valuation(k,q) for k in kept)
                assert actual==residue_count-n<=1-len(indices)
                count+=1
                tested.add(n)
                break
    assert len(tested)>=5
    print(f'Checked {count} complete integer evaluations in blocks {sorted(tested)}.')


if __name__=='__main__':
    prime=prime_sieve(110000)
    check_local_factors(prime)
    check_actual_values(prime)
    for n_max in (30,100,1000):
        lower=sum((Fraction(max(0,len(offsets(n,prime))-1),n*(n+1))
                   for n in range(18,n_max)),Fraction(0))
        print(n_max,float(lower))
