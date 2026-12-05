"""Exact finite verifications for a variable-denominator true mixed model."""

from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import comb, gcd, lcm


@lru_cache(None)
def patterns(deltas):
    hs=tuple((d-1)//2 for d in deltas)
    differences=set(abs(x-y) for x,y in combinations((0,*hs),2) if x!=y)
    cuts={F(0),F(1,2),*(F(j,d) for d in differences for j in range(1,(d+1)//2))}
    cuts=sorted(cuts)
    results=set()
    for left,right in zip(cuts,cuts[1:]):
        c=(left+right)/2
        shifts=sorted({F(0),F(1),*(h*c-int(h*c) for h in hs)})
        for lo,hi in zip(shifts,shifts[1:]):
            xi=(lo+hi)/2
            results.add(tuple((xi-h*c)//1 for h in hs))
    return tuple(sorted(results))


def rank_condition(omitted,p):
    np=p*p
    first=0
    two=0
    distinct=set()
    for r in omitted:
        r%=np
        if r in distinct:
            continue
        distinct.add(r)
        bit=1<<(r%p)
        two|=first&bit
        first|=bit
    return first.bit_count()==p and two.bit_count()>=p-2


def row_rank(rows,p):
    basis={}
    for row in rows:
        row=list(row)
        for i,value in enumerate(row):
            if not value:
                continue
            if i not in basis:
                inv=pow(value,-1,p)
                basis[i]=[x*inv%p for x in row[i:]]
                break
            row[i:]=[(x-value*y)%p for x,y in zip(row[i:],basis[i])]
    return len(basis)


def top_coefficient_rows(p):
    modulus=p*p
    return tuple(tuple((-1 if (j+x)%2 else 1)*comb(j,x)%p
                       for j in range(modulus-2*(p-1),modulus))
                 for x in range(modulus))


def verify(p,deltas,independent=False):
    modulus=p*p
    inverses=[pow(-d*pow(2,-1,modulus),-1,modulus) for d in deltas]
    rows=top_coefficient_rows(p) if independent else ()

    def passes(omitted):
        short=rank_condition(omitted,p)
        if independent:
            rank=row_rank([rows[x] for x in sorted({r%modulus for r in omitted})],p)
            assert short==(rank==2*(p-1))
        return short

    zero=[0,*[1+h*r for d,r in zip(deltas,inverses) for h in range(d+1)]]
    if not passes(zero):
        return None
    seen=0
    for pattern in patterns(deltas):
        for k in range(modulus):
            missing=[-1,0,*[1+(h-k-shift)*r for d,r,shift in zip(deltas,inverses,pattern)
                           for h in range(d)]]
            if not passes(missing):
                return None
            seen+=1
    return seen


def neighbors(p,exponent,deltas):
    possible={d:set() for d in deltas}
    for d,e in combinations(deltas,2):
        h=(e-d)//2
        mod=2*h
        m1=(pow(p,exponent,mod)-d)//2
        if gcd(m1,h)==1:
            possible[d].add(e)
            possible[e].add(d)
    return possible


def maximal_cliques(possible):
    def recursion(members,candidates,removed):
        if not candidates and not removed:
            yield tuple(sorted(members))
            return
        pivot=max(candidates|removed,key=lambda x:len(possible[x]&candidates),default=None)
        pool=candidates-(possible[pivot] if pivot is not None else set())
        for vertex in sorted(pool):
            yield from recursion(members|{vertex},candidates&possible[vertex],removed&possible[vertex])
            candidates.remove(vertex)
            removed.add(vertex)
    yield from recursion(set(),set(possible),set())


def exponent_period(p,deltas):
    period=1
    for d,e in combinations(deltas,2):
        mod=e-d
        assert gcd(mod,p)==1
        x=p%mod
        order=1
        while x!=1:
            order+=1
            x=x*p%mod
        period=lcm(period,order)
    return period


def search():
    for p in (7,11,13,17,19,23,29,31,37,41,43,47):
        ds=[d for d in range(1,2*p-3,2) if d%p and pow(-d*pow(2,-1,p),3,p)!=1]
        found=set()
        print('Searching',p,len(ds),flush=True)
        for exponent in range(1,180):
            families=sorted(maximal_cliques(neighbors(p,exponent,ds)),key=lambda t:-len(t))
            for deltas in families:
                if deltas in found or sum(deltas)+2<2*p-2:
                    continue
                found.add(deltas)
                answer=verify(p,deltas)
                if answer is not None:
                    print('CERTIFICATE',p,exponent,exponent_period(p,deltas),deltas,answer,flush=True)
                    return


def main():
    p=11
    deltas=(1,5,13,15)
    assert exponent_period(p,deltas)==6
    assert all(neighbors(p,1,deltas)[d]==set(deltas)-{d} for d in deltas)
    assert all(pow(-d*pow(2,-1,p),3,p)!=1 for d in deltas)
    assert len(patterns(deltas))==12
    assert verify(p,deltas,independent=True)==1452
    for a in (7,13,19):
        Q=p**a
        m=tuple((Q-d)//2 for d in deltas)
        assert all(gcd(x,y)==1 for x,y in combinations(m,2))
        limit=(Q-21)//2
        assert 2*limit-1==Q-22 and min(m)>limit
        own=(p-1)
        assert sum(x-1 for x in m)==2*Q-21
        for r in (0,1,4):
            T=p**r
            D=(Q*T-1)//2
            assert min((x-1)*T-1 for x in m)>D-own*T
            assert 2*min((x-1)*T-1 for x in m)>D
            assert 4*(D+1)-own*T-sum((x-1)*T for x in m)==11*T+2
    print('Verified 1453 exact ranks, 12 shifted patterns, 9 size and degree cases.')
    primes=[p for p in range(31,251) if not any(p%d==0 for d in range(2,int(p**.5)+1))]
    shifts=0
    for p in primes:
        h2=11 if p==67 else 7
        left={2*i*pow(5,-1,p)%p for i in range(5)}
        right={2*j*pow(h2,-1,p)%p for j in range(h2)}
        for k in range(p):
            assert len(left&{(x+k)%p for x in right})<=2
            shifts+=1
        for a in (2,3):
            Q=p**a
            anchors=tuple((Q-2*p+h)//2 for h in (5,h2))
            assert gcd(*anchors)==1
            assert all(m%p and pow(m,3,p)!=1 for m in anchors)
            limit=(Q-2*p+1)//2
            assert limit<min(anchors) and 2*limit-1==Q-2*p
            for T in (p,p*p):
                D=(Q*T-1)//2
                zeroes=[(m-1)*T-1 for m in anchors]
                assert min(zeroes)-(D-(p-1)*T)==(T-1)//2
                assert sum(zeroes)>D
                assert 2*(D+1)-(p-1)*T-sum((m-1)*T for m in anchors)>2
    print('Verified large-prime intersection and degree checks:',len(primes),'primes and',shifts,'translations.')


if __name__=='__main__':
    main()
