"""Exact suffix sums for the repeated cap endpoint mass evaluations."""

from bisect import bisect_right
from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from math import prod


class EndpointMass:
    def __init__(self, weights):
        self.knots = tuple(sorted({F(0), *weights}))
        self.suffix = []
        mass = first = square = F(0)
        for point in reversed(self.knots):
            self.suffix.append((mass, first, square))
            weight = weights.get(point, F(0))
            mass += weight
            first += weight * point
            square += weight * point**2
        self.suffix.reverse()
        self.square = square
        self.negative_costs = tuple(point * mass - first
                                    for point, (mass, first, _) in zip(self.knots, self.suffix))

    def right(self, value):
        assert value >= 0
        return self.suffix[bisect_right(self.knots, value) - 1]

    def cost(self, value):
        mass, first, _ = self.right(value)
        return first - value * mass

    def capped_square(self, value):
        mass, _, square = self.right(value)
        return self.square - square + mass * value**2

    def inverse_cost(self, target):
        index = bisect_right(self.negative_costs, -target) - 1
        if index < 0:
            return F(0)
        mass, first, _ = self.suffix[index]
        if not mass:
            assert target == 0
            return self.knots[index]
        value = (first - target) / mass
        assert self.knots[index] <= value <= self.knots[index + 1]
        return value


def configure(low):
    original_geometry = low['geometry']
    previous = low['support_costs'].__globals__['PREVIOUS']
    original_costs = previous['costs_by_cutoff']
    original_moments = low['support_low_moments']

    @lru_cache(None)
    def rows(cap, primes, mesh):
        bits = {p: 1 << index for index, p in enumerate(primes)}
        masks = [(sum(bits[p] for p in active), rho, f)
                 for active, rho, f in low['WEIGHTED']['masks'](primes)]
        cap_end = {mask: min(F(1), cap / f) for mask, _, f in masks}
        multiples = [(sum(bits[p] for p in primes if j % p == 0), F(1, j))
                     for j in range(1, max(mesh, 2) + 1)]
        return [(rho, f, cap_end[mask | multiples[1][0]] / 2,
                 tuple(sorted((cap_end[mask | mask_j] * inverse_j
                               for mask_j, inverse_j in multiples[:mesh]), reverse=True)))
                for mask, rho, f in masks]

    def costs(cap, primes, mesh):
        cutoffs = tuple(F(i, mesh) for i in range(1, mesh // 2 + 1))
        buckets = [defaultdict(F) for _ in range(mesh)]
        for density, _, _, endpoints in rows(cap, primes, mesh):
            for column, point in enumerate(endpoints):
                if point <= cutoffs[0]:
                    break
                buckets[column][min(point, F(1, 2))] += density
        profiles = [EndpointMass(bucket) for bucket in buckets]
        result = []
        for cutoff in cutoffs:
            tails = []
            for profile in profiles:
                value = profile.cost(cutoff)
                if not value:
                    break
                tails.append(value)
            tails.append(F(0))
            for j in range(len(tails) - 2, -1, -1):
                tails[j] += tails[j + 1]
            result.append((cutoff, tails))
        return result

    def moments(cap, primes, mesh):
        correction = prod(1 - F(1, p * p) for p in primes)
        minimum = F(1, mesh + 1)
        buckets = [defaultdict(F) for _ in range(17)]
        for density, f, shared, endpoints in rows(cap, primes, mesh):
            for bucket, point in zip(buckets, endpoints[:17]):
                bucket[min(shared, max(point, minimum))] += density * f / correction
        profiles = [EndpointMass(bucket) for bucket in buckets]
        return [[profile.capped_square(F(i, mesh)) for profile in profiles]
                for i in range(1, mesh // 2 + 1)]

    def geometry(cap, primes, gamma):
        unmodified = original_geometry(cap, primes, gamma)
        correction = prod(1 - F(1, p * p) for p in primes)
        weighted, unweighted = defaultdict(F), defaultdict(F)
        for density, f, shared, _ in rows(cap, primes, 2):
            weighted[shared] += density * f / correction
            unweighted[shared] += density
        squares = EndpointMass(weighted)
        count = EndpointMass(unweighted)

        def cardinality_cutoff(y):
            return count.inverse_cost(gamma * y)

        assert unmodified['shared_shape'] == squares.capped_square(F(1, 2))
        unmodified.update(low_mass=squares.capped_square, cardinality_cutoff=cardinality_cutoff,
                          cardinality_mass=lambda y: squares.capped_square(cardinality_cutoff(y)))
        return unmodified

    def verify():
        for cap, primes, mesh in ((F(41, 100), (2, 3), 24), (F(4363, 10000), (2, 3, 5, 7), 40)):
            assert costs(cap, primes, mesh) == original_costs(cap, primes, mesh)
            assert moments(cap, primes, mesh) == original_moments(cap, primes, mesh)
            gamma = F(3469728, 10000000)
            old, new = original_geometry(cap, primes, gamma), geometry(cap, primes, gamma)
            for value in (F(i, 127) for i in range(80)):
                assert old['low_mass'](value) == new['low_mass'](value)
                assert old['cardinality_cutoff'](value) == new['cardinality_cutoff'](value)
        print('Cap suffix sums match the original costs, moments and geometry', flush=True)

    verify()
    previous['costs_by_cutoff'] = costs
    low['support_low_moments'] = moments
    low['geometry'] = geometry
