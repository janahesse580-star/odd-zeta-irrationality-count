"""Exact interval certificate using selected multiples to bound row supports."""

from fractions import Fraction as F
from functools import lru_cache
from math import ceil, floor
from pathlib import Path
from runpy import run_path


WEIGHTED = run_path(str(Path(__file__).with_name("odd-zeta-count-weighted-caps-check.py")))
BASE = WEIGHTED["BASE"]


def costs_by_cutoff(cap, primes, mesh):
    endpoints = []
    for active, density, _ in WEIGHTED["masks"](primes):
        limits = []
        for multiple in range(1, mesh+1):
            combined = set(active) | {p for p in primes if multiple % p == 0}
            limit = WEIGHTED["cap_length"](combined, cap, primes) / multiple
            limits.append(min(F(1, 2), limit))
        endpoints.append((density, sorted(limits, reverse=True)))
    result = []
    for i in range(1, mesh//2+1):
        cutoff = F(i, mesh)
        size = max(sum(limit > cutoff for limit in limits) for _, limits in endpoints)
        costs = [F(0)] * (size + 1)
        for density, limits in endpoints:
            tail = F(0)
            for j in reversed(range(size)):
                tail += max(F(0), limits[j] - cutoff)
                costs[j] += density * tail
        result.append((cutoff, costs))
    return result


def rank_certificate(cap, primes, gamma, z_lo, z_all_hi, *, zero_envelope=None,
                     private_envelope=None, support_costs=costs_by_cutoff,
                     support_low_moments=None, mesh=80, geometry=None):
    geometry = geometry or {}
    spacing = WEIGHTED["spacing"](gamma)
    if zero_envelope is None:
        zero_envelope = WEIGHTED["zero_envelope"]
    lines = zero_envelope(cap, primes, gamma, z_lo)
    private_lines = private_envelope(cap, primes, gamma, z_lo) if private_envelope else lines
    ratio = z_all_hi / z_lo
    shared = ratio * geometry.get("shared_shape", F(1, 4))
    high_profile = geometry.get("high_profile", WEIGHTED["high_pieces"])
    high_pieces = list(high_profile(gamma, shared))
    high_ceiling = geometry.get("high_ceiling", F(1, 2))
    low_mass = geometry.get("low_mass", lambda v: v**2)
    cardinality_mass = geometry.get("cardinality_mass", lambda y: (F(1, 2)-gamma*y)**2)
    assert high_pieces[0][0] == 0 and high_pieces[-1][1] == shared
    assert all(left[1] == right[0] for left, right in zip(high_pieces, high_pieces[1:]))
    if geometry:
        assert all(0 <= loss[1]+2*loss[2]*x <= gamma*high_ceiling
                   for left,right,loss,_ in high_pieces for x in (left,right))
    reserve = F(1, 10**8)
    costs = support_costs(cap, primes, mesh)
    low_moments = support_low_moments(cap, primes, mesh) if support_low_moments else ()
    assert not low_moments or len(low_moments) == len(costs)
    small_gain = 1 - gamma*high_ceiling / z_lo
    assert small_gain > 0

    @lru_cache(maxsize=None)
    def retained(x):
        return max(intercept+slope*x for intercept,slope in lines)

    @lru_cache(maxsize=None)
    def private_retained(x):
        return max(intercept+slope*x for intercept,slope in private_lines)

    @lru_cache(maxsize=None)
    def high(y):
        for left, right, loss, _ in high_pieces:
            if left <= y <= right:
                return BASE["EVALUATE"](loss, y)
        raise AssertionError(y)

    @lru_cache(maxsize=None)
    def low_cutoff(x, y):
        r = gamma * y
        g = gamma * (1-x)
        left, right = 0, len(costs)-1
        while left < right:
            middle = (left+right)//2
            if any(k*r + cost <= g - reserve for k, cost in enumerate(costs[middle][1])):
                right = middle
            else:
                left = middle+1
        cap_choice = costs[left][0]
        assert any(k*r + cost <= g - reserve for k, cost in enumerate(costs[left][1]))
        assert g > reserve
        harmonic = y / BASE["EVALUATE"](spacing, x)
        return min(cap_choice, harmonic)

    @lru_cache(maxsize=None)
    def low_squared_cutoff(x, y):
        best = low_mass(low_cutoff(x, y))
        r = gamma * y
        budget = gamma * (1-x) - reserve
        for (_, excess), moments in zip(costs, low_moments):
            for q in reversed(range(len(moments))):
                if moments[q] >= best:
                    break
                extra = excess[q] if q < len(excess) else F(0)
                if q*r + extra <= budget:
                    best = moments[q]
                    break
        return best

    x_right = next(F(i, 1000) for i in range(1, 1000) if private_retained(F(i, 1000)) > shared)
    lowest_spacing = BASE["EVALUATE"](spacing, x_right)
    y_left = min(F(1, 100), small_gain*lowest_spacing**2/(2*ratio))
    assert 0 < y_left < shared and gamma*(1-x_right) > reserve
    pending = [(F(0), x_right, y_left, shared, 0)]
    minimum = F(1)
    accepted = skipped = depth_max = 0
    while pending:
        x0,x1,y0,y1,depth = pending.pop()
        a0 = retained(x0)
        a_private = private_retained(x0)
        if a_private+y0 >= shared or x0+y0 >= 1:
            skipped += 1
            continue
        y1 = min(y1, shared-a_private, 1-x0)
        # Cardinality requires the smallest h in the box; the other cutoffs
        # use the largest h and the smallest remaining coordinate budget.
        low = min(low_squared_cutoff(x1, y1), cardinality_mass(y0))
        gain = a0 + y0 - high(y0)/z_lo - ratio*low
        if gain > 0:
            minimum = min(minimum, gain)
            accepted += 1
            depth_max = max(depth_max, depth)
            continue
        assert depth < 42, (float(x0),float(x1),float(y0),float(y1),float(gain))
        if (x1-x0)*shared >= y1-y0:
            midpoint = (x0+x1)/2
            pending.extend(((x0,midpoint,y0,y1,depth+1),(midpoint,x1,y0,y1,depth+1)))
        else:
            midpoint = (y0+y1)/2
            pending.extend(((x0,x1,y0,midpoint,depth+1),(x0,x1,midpoint,y1,depth+1)))
    print(f"Rank certificate passed {accepted} boxes, discarded {skipped}; maximum depth {depth_max}.")
    print(f"Small-y cutoff {float(y_left):.10f}; minimum box margin {float(minimum):.10g}.")


def certify(cap, primes, gamma, lower, upper, *, zero_envelope=None,
            private_envelope=None, support_costs=costs_by_cutoff,
            support_low_moments=None, mesh=80, geometry=None):
    assert 0 < cap <= 1 and 0 < gamma < 1
    count, z_factor, w_factor = WEIGHTED["moment_factors"](cap, primes)
    arctan = BASE["LIMIT"]["arctan_bounds"]
    atan5,atan239 = arctan(F(1,5)),arctan(F(1,239))
    pi_lo,pi_hi = 16*atan5[0]-4*atan239[1],16*atan5[1]-4*atan239[0]
    z_all_lo,z_all_hi = 3/pi_hi**2,3/pi_lo**2
    z_lo,z_hi = z_factor*z_all_lo,z_factor*z_all_hi
    precision = 10**12
    rank_certificate(cap, primes, gamma, F(floor(precision*z_lo),precision),
                     F(ceil(precision*z_all_hi),precision), zero_envelope=zero_envelope,
                     private_envelope=private_envelope, support_costs=support_costs,
                     support_low_moments=support_low_moments, mesh=mesh, geometry=geometry)

    _, (psi_lo, psi_hi) = BASE["BASE"]["euler_intervals"](10_000_000)
    w_lo, w_hi = F(5, 24)*w_factor*psi_lo, F(5, 24)*w_factor*psi_hi
    v_lo,v_hi = z_lo**2/gamma-w_hi,z_hi**2/gamma-w_lo
    assert count > gamma and 0 < v_lo <= v_hi
    cube_lo = (count-gamma)**3 * 3*pi_lo**2/(16*v_hi)
    cube_hi = (count-gamma)**3 * 3*pi_hi**2/(16*v_lo)
    print(f"K={count}; approximate directed endpoints {float(cube_lo)**(1/3):.10f}, {float(cube_hi)**(1/3):.10f}.")
    assert lower**3 < cube_lo <= cube_hi < upper**3
    print(f"Proved coefficient in ({float(lower)}, {float(upper)}).")


if __name__ == "__main__":
    certify(F(5,8), (2,3,5,7,11), F(3357,10000), F(16782294,10**7), F(16782297,10**7))
