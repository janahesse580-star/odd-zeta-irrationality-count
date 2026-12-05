"""Compute a weighted degree defect by exact vector-matroid augmentation."""

from collections import Counter, deque
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import gcd


def rank(rows):
    basis = {}
    for row in rows:
        v = list(map(F,row))
        for pivot,b in basis.items():
            if v[pivot]:
                coeff = v[pivot]
                v = [a-coeff*x for a,x in zip(v,b)]
        pivot = next((i for i,x in enumerate(v) if x),None)
        if pivot is not None:
            scale = v[pivot]
            basis[pivot] = [x/scale for x in v]
    return len(basis)


def jordan(d,i):
    value = d**i
    remaining = d
    for p in range(2,d+1):
        if remaining%p:
            continue
        value = (value//p**i)*(p**i-1)
        while remaining%p==0:
            remaining //= p
    return value


def augment(labels, types, quotient_rank):
    slots = [set() for _ in types]
    unassigned = set(range(len(labels)))

    def independent(j, selected):
        support = frozenset(labels[x] for x in selected)
        return quotient_rank(types[j],support)==len(selected)

    while unassigned:
        predecessor = {e:None for e in unassigned}
        queue = deque(sorted(unassigned))
        endpoint = None
        while queue and endpoint is None:
            x = queue.popleft()
            for j,I in enumerate(slots):
                if x in I:
                    continue
                if independent(j,I|{x}):
                    endpoint = x,j
                    break
                for y in I:
                    if y not in predecessor and independent(j,(I-{y})|{x}):
                        predecessor[y] = x,j
                        queue.append(y)
        if endpoint is None:
            witness = frozenset(labels[x] for x in predecessor)
            multiplicities = Counter(labels)
            bad = sum(multiplicities[d] for d in witness)
            bad -= sum(quotient_rank(kind,witness) for kind in types)
            assert bad==len(unassigned)
            return len(unassigned),witness
        x,j = endpoint
        slots[j].add(x)
        while predecessor[x] is not None:
            prev,j = predecessor[x]
            slots[j].remove(x)
            slots[j].add(prev)
            x = prev
        unassigned.remove(x)
        assert all(independent(j,I) for j,I in enumerate(slots))
        assert sum(map(len,slots))==len(labels)-len(unassigned)==len(set.union(*slots))
    return 0,frozenset()


def test(scales,exponents,p,expected=None,allow_divisors=False):
    if allow_divisors:
        assert all(d in scales for m in scales for d in range(2,m) if m%d==0)
    scales = tuple(scales)
    r = len(exponents)
    u = len(scales)-r
    ground = frozenset(scales)
    jvalues = {d:tuple(jordan(d,i) for i in exponents) for d in scales}
    assert rank(jvalues.values())==r

    @lru_cache(None)
    def quotient_dimension(set_of_scales):
        return len(set_of_scales)-r+rank(jvalues[d] for d in ground-set_of_scales)

    @lru_cache(None)
    def quotient_rank(flag,chosen):
        return quotient_dimension(flag|chosen)-quotient_dimension(flag)

    weights = {d:sum(gcd(a,d)==1 for a in range(1,d+1)) for d in scales}
    own = tuple(d for d in scales if d%p==0)
    compact = tuple(d for d in scales if d%p)
    Z = sum(weights.values())
    maximum = max(weights[d] for d in own)
    assert u*maximum<=Z
    types = [frozenset()]*(Z-u*maximum)
    prior = 0
    for w in sorted({weights[d] for d in own}):
        flag = frozenset(d for d in own if weights[d]>=w)
        types.extend([flag]*(u*(w-prior)))
        prior = w
    labels = [d for d in compact for _ in range(u*weights[d])]
    compact_subsets = [frozenset(A) for k in range(len(compact)+1)
                       for A in combinations(compact,k)]
    brute = max(u*sum(weights[d] for d in A)-sum(quotient_rank(kind,A) for kind in types)
                for A in compact_subsets)
    unmatched,witness = augment(labels,types,quotient_rank)
    assert unmatched==brute
    if expected is not None:
        assert F(unmatched,u)==expected
    print(f"p={p}: slots={len(types)}, copies={len(labels)}, "
          f"pure defect per halfwidth={F(unmatched,u)}, witness={sorted(witness)}.")


if __name__=="__main__":
    test((2,41,43,82,86),(3,5),41,14,allow_divisors=True)
    test(tuple(range(2,13)),(3,5,7,9,11,13),3,1,allow_divisors=True)
    test((2,3,4,5,6,8,9,10,12),(3,5,7,9,11),3,allow_divisors=True)
