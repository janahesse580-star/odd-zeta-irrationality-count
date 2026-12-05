"""Exact coefficient certificate using the true endpoint of shared orbits."""

from fractions import Fraction as F
from functools import lru_cache
from math import ceil, floor, prod
from pathlib import Path
from runpy import run_path


JOINT = run_path(str(Path(__file__).with_name("odd-zeta-count-joint-orbit-check.py")))
OVERLAP, PREVIOUS, WEIGHTED, BASE = (JOINT[k] for k in ("OVERLAP", "PREVIOUS", "WEIGHTED", "BASE"))
CAP_PRIMES = JOINT["CAP_PRIMES"]
TRIM_PRIMES = WEIGHTED["TRIM_PRIMES"]


def endpoint(active, cap, primes, multiple=1):
    mask = set(active) | {p for p in primes if multiple % p == 0}
    return WEIGHTED["cap_length"](mask, cap, primes)/multiple


def private_envelope(cap, primes, gamma, z_lo):
    tail = [p for p in BASE["BASE"]["odd_primes"](997) if p not in TRIM_PRIMES]
    mean = prod(1-F(1,p*p) for p in tail)
    second = prod(1-F(2,p*p)+F(1,p**3) for p in tail)
    precision = 10**12
    mean_lo,mean_hi = F(floor(precision*mean),precision),F(ceil(precision*mean),precision)
    second_hi = F(ceil(precision*second),precision)
    full_mean = JOINT["tail_mean_lower"](TRIM_PRIMES)
    hinge = JOINT["hinge_integral"]
    rows = []
    for active, density, weight in WEIGHTED["masks"](TRIM_PRIMES):
        end = endpoint(active,cap,primes)
        shared = endpoint(active,cap,primes,2)
        triple = endpoint(active,cap,primes,3)
        rows.append((density,weight,end,shared,triple,2 if 2 in active else 1))

    lines = []
    for i in range(91):
        lam = cap*F(i,90)
        cost = F(0)

        def saving(left, right, weight, threshold):
            if left >= right:
                return F(0)
            return max(F(0),hinge(weight*full_mean,threshold,left,right)
                       -hinge(weight,threshold+lam,left,right))

        for density,weight,end,shared,triple,alpha in rows:
            top,bottom = weight*end,weight*shared
            if top <= lam:
                continue
            value = (top-lam)**2/(2*weight)
            derivative = (top**2-lam**2)/(2*weight)
            remainder = (top+lam)**2/(8*weight)
            coefficient = derivative-2*remainder
            bound = mean_hi if coefficient >= 0 else mean_lo
            quadratic = value-derivative+remainder+coefficient*bound+remainder*second_hi
            lower = max(F(0),bottom*mean_lo-lam)**2/(2*weight*mean_lo)
            upper = min(F(1,3),shared)
            split = max(F(1,4),min(upper,triple))
            saved = saving(F(1,3),shared,alpha*weight,lam)
            saved += saving(F(1,4),split,alpha*weight,alpha*lam)
            saved += saving(split,upper,alpha*weight,lam)
            cost += density*(min(value*mean_hi,quadratic)-lower-saved)
        assert cost >= 0
        lines.append((-cost/z_lo,1-gamma*lam/z_lo))
    assert lines[-1][0] == 0 and all(slope > 0 for _,slope in lines)
    return lines


def support_costs(cap, primes, mesh):
    costs = PREVIOUS["costs_by_cutoff"](cap,primes,mesh)
    for v,values in costs:
        if v >= F(1,7):
            core_primes,core_floor = (2,3,5),F(1,40)
        else:
            core_primes,core_floor = (2,3,5,7),F(1,20)
        combine = v >= F(1,10)
        savings = (OVERLAP["cohort_savings"](v,cap,primes,len(values),core_primes,core_floor)
                   if combine else [F(0)]*len(values))
        for k in (2,3,4):
            if k > len(values):
                continue
            left = max(v/k,F(1,(k+1)**2))
            right = min([F(1,k*(k+1))]+[endpoint((),cap,primes,a*b)
                                         for b in (k,k+1) for a in range(1,k+1)])
            if combine:
                savings[k-1] += OVERLAP["outside_pair_gain"](left,right,core_primes,core_floor)
            savings[k-1] = max(savings[k-1],right-left)
        for q,saving in enumerate(savings):
            values[q] -= saving
            assert values[q] >= 0
    return costs


def shared_masks(cap, primes):
    return [(active,density,weight,endpoint(active,cap,primes,2))
            for active,density,weight in WEIGHTED["masks"](primes)]


def support_low_moments(cap, primes, mesh):
    correction = prod(1-F(1,p*p) for p in primes)
    rows = []
    for active,density,weight,shared in shared_masks(cap,primes):
        endpoints = sorted((endpoint(active,cap,primes,k) for k in range(1,mesh+1)),reverse=True)
        rows.append((density*weight/correction,[min(shared,max(x,F(1,mesh+1))) for x in endpoints[:17]]))
    return [[sum(weight*min(v,ends[q])**2 for weight,ends in rows) for q in range(17)]
            for v in (F(i,mesh) for i in range(1,mesh//2+1))]


def geometry(cap, primes, gamma):
    correction = prod(1-F(1,p*p) for p in primes)
    rows = [(density,density*weight/correction,shared)
            for _,density,weight,shared in shared_masks(cap,primes)]
    high_rows = sorted(((weight*endpoint(active,cap,primes,2),density/weight)
                        for active,density,weight in WEIGHTED["masks"](TRIM_PRIMES)
                        ),reverse=True)

    def high_profile(gamma, max_y):
        mass = weight = square = F(0)
        for (edge,density),(next_edge,_) in zip(high_rows,high_rows[1:]+[(F(0),F(0))]):
            mass += density
            weight += density*edge
            square += density*edge**2
            left,right = max(F(0),weight-mass*edge),min(gamma*max_y,weight-mass*next_edge)
            if left < right:
                yield left/gamma,right/gamma,[(square-weight**2/mass)/2,
                                              weight*gamma/mass,-gamma**2/(2*mass)],mass
        if weight < gamma*max_y:
            yield weight/gamma,max_y,[square/2,F(0),F(0)],mass

    @lru_cache(maxsize=None)
    def low_mass(v):
        return sum(weight*min(v,shared)**2 for _,weight,shared in rows)

    endpoints = sorted({F(0),*(shared for _,_,shared in rows)})
    cardinality_segments = []
    for left,right in reversed(list(zip(endpoints,endpoints[1:]))):
        relevant = [(density,shared) for density,_,shared in rows if shared >= right]
        cardinality_segments.append((left,right,sum(density for density,_ in relevant),
                                    sum(density*shared for density,shared in relevant)))

    @lru_cache(maxsize=None)
    def cardinality_cutoff(y):
        for left,right,mass,first in cardinality_segments:
            v = (first-gamma*y)/mass
            if v >= left:
                assert v <= right
                return v
        return F(0)

    return {"shared_shape":low_mass(F(1,2)),"high_profile":high_profile,
            "high_ceiling":cap,"low_mass":low_mass,"cardinality_cutoff":cardinality_cutoff,
            "cardinality_mass":lambda y: low_mass(cardinality_cutoff(y))}


def certify(cap, gamma, lower, upper):
    PREVIOUS["certify"](cap,CAP_PRIMES,gamma,lower,upper,
                        zero_envelope=OVERLAP["tail_zero_envelope"],
                        private_envelope=private_envelope,support_costs=support_costs,
                        support_low_moments=support_low_moments,geometry=geometry(cap,CAP_PRIMES,gamma))


if __name__ == "__main__":
    certify(F(41,100), F(609,2000), F(17240128,10**7), F(17240131,10**7))
