"""Exact full-grid certificate with support unions and finite tail moments."""

from fractions import Fraction as F
from functools import lru_cache
from math import ceil, floor, prod
from pathlib import Path
from runpy import run_path


PREVIOUS = run_path(str(Path(__file__).with_name("odd-zeta-count-multiple-support-check.py")))
WEIGHTED, BASE = PREVIOUS["WEIGHTED"], PREVIOUS["BASE"]
SMALL_CORE = (2, 3, 5)


def tail_zero_envelope(cap, primes, gamma, z_lo, *, private=False):
    trim_primes = WEIGHTED["TRIM_PRIMES"]
    assert set(primes) <= set(trim_primes)
    tail = [p for p in BASE["BASE"]["odd_primes"](997) if p not in trim_primes]
    mean = prod(1-F(1,p*p) for p in tail)
    second = prod(1-F(2,p*p)+F(1,p**3) for p in tail)
    precision = 10**12
    lower = F(floor(mean*precision), precision)
    upper = F(ceil(mean*precision), precision)
    second_upper = F(ceil(second*precision), precision)
    rows = [(weight*WEIGHTED["cap_length"](active, cap, primes), weight/2, density/weight)
            for active, density, weight in WEIGHTED["masks"](trim_primes)]
    lines = []
    for i in range(91):
        threshold = cap * F(i, 90)
        cost = F(0)
        for end, start, factor in rows:
            if end <= threshold:
                continue
            value = (end-threshold)**2 / 2
            derivative = (end**2-threshold**2) / 2
            remainder = (end+threshold)**2 / 8
            coefficient = derivative-2*remainder
            mean_bound = upper if coefficient >= 0 else lower
            quadratic = value-derivative+remainder+coefficient*mean_bound+remainder*second_upper
            bottom = max(F(0),start*lower-threshold)**2/(2*lower) if private else F(0)
            cost += factor * (min(value*upper, quadratic) - bottom)
        assert cost >= 0
        lines.append((-cost/z_lo, 1-gamma*threshold/z_lo))
    assert lines[-1][0] == 0 and all(slope > 0 for _, slope in lines)
    return lines


def private_envelope(cap, primes, gamma, z_lo):
    return tail_zero_envelope(cap, primes, gamma, z_lo, private=True)


def small_smooth_numbers(scale, core_primes):
    smooth = []
    for m in range(1, scale+1):
        rem = m
        for p in core_primes:
            while rem % p == 0:
                rem //= p
        if rem == 1:
            smooth.append(m)
    return smooth


@lru_cache(maxsize=None)
def component_weights(rows):
    """Largest union for each exact number of rows of one component."""
    best = [0] * (len(rows)+1)
    states = [(0,0)]
    for row in rows:
        states += [(mask | row, size+1) for mask,size in states]
    for mask,size in states:
        best[size] = max(best[size], mask.bit_count())
    return best


def cohort_savings(cutoff, cap, primes, size, core_primes, core_floor):
    """Subtract exact overlap savings on bounded components."""
    smooth = small_smooth_numbers(int(1/core_floor), core_primes)
    candidates = [b for b in smooth if b*core_floor <= F(1,2)]
    base_density = prod(1-F(1,p) for p in core_primes)
    extra = tuple(p for p in primes if p not in core_primes)
    savings = [F(0)] * size
    for active, density, _ in WEIGHTED["masks"](extra):
        limits = {m: WEIGHTED["cap_length"](set(active) | {p for p in primes if m%p == 0}, cap, primes)/m
                  for m in smooth}
        right = F(1,2)
        changes = {core_floor, right, *limits.values()}
        changes.update(cutoff/b for b in candidates)
        changes.update(F(1,2*b) for b in candidates)
        changes = sorted(t for t in changes if core_floor <= t <= right)
        for start, stop in zip(changes, changes[1:]):
            t = (start+stop)/2
            rows = [sum(1 << m for m in smooth if m%b == 0 and t <= limits[m])
                    for b in candidates if cutoff < b*t <= F(1,2)]
            if not rows:
                continue
            best = component_weights(tuple(sorted(rows)))
            counts = [mask.bit_count() for mask in rows]
            for q in range(size):
                separate = sum(max(0, count-q) for count in counts)
                joint = max(value-q*j for j,value in enumerate(best))
                assert 0 <= joint <= separate
                savings[q] += base_density*density*(stop-start)*(separate-joint)
    return savings


def outside_pair_gain(start, end, core_primes, core_floor):
    if start >= end:
        return F(0)
    density = prod(1-F(1,p) for p in core_primes)
    inside = density*sum(max(F(0), end/b-max(core_floor, start/b))
                         for b in small_smooth_numbers(int(end/core_floor), core_primes))
    assert 0 <= inside <= end-start
    return end-start-inside


def support_costs(cap, primes, mesh):
    assert cap >= F(1,2) and {2,3,5} <= set(primes)
    costs = PREVIOUS["costs_by_cutoff"](cap, primes, mesh)
    for k in (2,3,4):
        for b in (k,k+1):
            assert all(WEIGHTED["cap_length"]({p for p in primes if a*b%p == 0},cap,primes)
                       >= F(a*b,k*(k+1)) for a in range(1,k+1))
    for v,values in costs:
        if v >= F(1,7):
            core_primes, core_floor = SMALL_CORE, F(1,40)
        else:
            core_primes, core_floor = (*SMALL_CORE,7), F(1,20)
        combine = v >= F(1,10)
        savings = (cohort_savings(v,cap,primes,len(values),core_primes,core_floor)
                   if combine else [F(0)]*len(values))
        for k in (2,3,4):
            if k <= len(values):
                start, end = max(v/k, F(1,(k+1)**2)), F(1,k*(k+1))
                paired = max(F(0), end-start)
                if combine:
                    paired_outside = outside_pair_gain(start,end,core_primes,core_floor)
                    savings[k-1] += paired_outside
                savings[k-1] = max(savings[k-1], paired)
        for q,saving in enumerate(savings):
            values[q] -= saving
            assert values[q] >= 0
    return costs


def support_low_moments(cap, primes, mesh):
    """Normalized totient moments for d<=vB with more than q multiples."""
    correction = prod(1-F(1,p*p) for p in primes)
    masks = []
    for active, density, weight in WEIGHTED["masks"](primes):
        endpoints = sorted((WEIGHTED["cap_length"](set(active) | {p for p in primes if a%p == 0},
                                                  cap, primes)/a for a in range(1, mesh+1)), reverse=True)
        masks.append((density*weight/correction, [max(endpoint,F(1,mesh+1)) for endpoint in endpoints[:17]]))
    moments = []
    for i in range(1, mesh//2+1):
        v = F(i,mesh)
        row = [sum(weight*min(v,endpoints[q])**2 for weight,endpoints in masks) for q in range(17)]
        assert row[0] == v**2 and all(left >= right for left,right in zip(row,row[1:]))
        moments.append(row)
    return moments


if __name__ == "__main__":
    PREVIOUS["certify"](F(61,100), (2,3,5,7,11), F(34793,100000),
                        F(16880673,10**7), F(16880676,10**7),
                        zero_envelope=tail_zero_envelope, private_envelope=private_envelope,
                        support_costs=support_costs,
                        support_low_moments=support_low_moments)
