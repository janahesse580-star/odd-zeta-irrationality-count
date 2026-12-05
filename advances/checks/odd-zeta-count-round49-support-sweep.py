"""Integrate overlap savings exactly over finite cap masks using affine cells."""

from argparse import ArgumentParser
from bisect import bisect_left
from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from math import prod
from pathlib import Path
from runpy import run_path
from time import perf_counter


def install(low, *, verify_sixteen=False):
    source = low['support_costs'].__globals__['OVERLAP']
    old = source['cohort_savings']
    masks = low['WEIGHTED']['masks']
    smooth_numbers = source['small_smooth_numbers']
    component_weights = source['component_weights']

    @lru_cache(None)
    def distribution(cap, primes, core):
        extra = tuple(p for p in primes if p not in core)
        grouped = defaultdict(F)
        for _, density, weight in masks(extra):
            grouped[cap/weight] += density
        knots = tuple(sorted(grouped))
        mass, first = [F(0)], [F(0)]
        for knot in knots:
            mass.append(mass[-1]+grouped[knot])
            first.append(first[-1]+grouped[knot]*knot)
        return knots,mass,first

    def geometric_savings(parameter, cutoff, size, smooth, candidates, phi, static):
        limits = {m:min(F(1,m), parameter/phi[m]) for m in smooth}
        changes = sorted(static | {v for v in limits.values() if min(static)<v<max(static)})
        savings = [F(0)]*size
        for start,stop in zip(changes,changes[1:]):
            middle = (start+stop)/2
            rows = [sum(1<<m for m in smooth if m%b==0 and middle<=limits[m])
                    for b in candidates if cutoff<b*middle<=F(1,2)]
            if not rows:
                continue
            best = component_weights(tuple(sorted(rows)))
            counts = [mask.bit_count() for mask in rows]
            for q in range(size):
                separate = sum(max(0,count-q) for count in counts)
                joint = max(value-q*j for j,value in enumerate(best))
                assert 0<=joint<=separate
                savings[q] += (stop-start)*(separate-joint)
        return savings

    def swept(cutoff, cap, primes, size, core, floor):
        assert set(core) <= set(primes)
        assert cap > 0 and 0 < floor <= F(1, 2)
        smooth = smooth_numbers(int(1/floor),core)
        candidates = [b for b in smooth if b*floor<=F(1,2)]
        static = {v for v in {floor,F(1,2),*(cutoff/b for b in candidates),
                              *(F(1,2*b) for b in candidates)} if floor<=v<=F(1,2)}
        phi = {m:m*prod(1-F(1,p) for p in core if m%p==0) for m in smooth}
        # Moving limits have the form min(1/m, parameter/phi[m]).
        # A change of order must be a crossing of a moving endpoint with a constant endpoint.
        constants = static | {F(1,m) for m in smooth}
        knots,mass,first = distribution(cap,primes,core)
        cutpoints = sorted({end*value for end in constants for value in phi.values()
                            if knots[0]<end*value<=knots[-1]})
        starts = [0] + [bisect_left(knots,x) for x in cutpoints]
        stops = starts[1:] + [len(knots)]
        savings = [F(0)]*size
        base_density = prod(1-F(1,p) for p in core)
        for start,stop in zip(starts,stops):
            if start==stop:
                continue
            weight = mass[stop]-mass[start]
            mean = (first[stop]-first[start])/weight
            values = geometric_savings(mean,cutoff,size,smooth,candidates,phi,static)
            for q,value in enumerate(values):
                savings[q] += value*base_density*weight
        return savings

    def verify():
        primes = (2,3,5,7,11,13)
        cap = F('.4363')
        cases = ((F(1,10),(2,3,5,7),F(1,20)), (F(1,8),(2,3,5,7),F(1,20)),
                 (F(1,5),(2,3,5),F(1,40)), (F(7,20),(2,3,5),F(1,40)))
        for cutoff,core,floor in cases:
            parameters = (cutoff,cap,primes,12,core,floor)
            assert swept(*parameters) == old(*parameters)
        print('Affine support sweep equals the original exact sums in four tests',flush=True)
        if verify_sixteen:
            cap_primes = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53)
            parameters = (F(1, 8), F('.43627'), cap_primes, 12, (2, 3, 5, 7), F(1, 20))
            start = perf_counter()
            result = swept(*parameters)
            after_sweep = perf_counter()
            original = old(*parameters)
            elapsed_original = perf_counter() - after_sweep
            assert result == original and any(result[1:])
            print('Sixteen-prime rational vectors agree, with positive savings beyond entry zero.')
            print(f'Elapsed: {after_sweep - start:.2f}s for aggregation, {elapsed_original:.2f}s originally.')

    verify()
    source['cohort_savings'] = swept
    return swept


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--sixteen-prime', action='store_true', help='compare one full sixteen-prime vector')
    args = parser.parse_args()
    low = run_path(str(Path(__file__).with_name('odd-zeta-count-low-threshold-check.py')))
    install(low, verify_sixteen=args.sixteen_prime)
