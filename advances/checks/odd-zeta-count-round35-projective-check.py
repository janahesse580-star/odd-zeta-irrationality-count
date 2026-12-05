"""Exact projective and integer-valued degree checks at odd own-denominator primes."""

from fractions import Fraction as F
from functools import reduce
from math import factorial, gcd, lcm, prod
from pathlib import Path
from runpy import run_path


ROOT = Path(__file__).resolve().parent
DEGREE = run_path(str(ROOT / "odd-zeta-count-round34-degree-check.py"))
BASE = DEGREE["BASE"]
valuation = BASE["valuation"]
smith = DEGREE["capped_smith"]


def primitive(direction):
    multiple = lcm(*(F(v).denominator for v in direction))
    entries = tuple(int(F(v) * multiple) for v in direction)
    divisor = reduce(gcd, entries)
    return tuple(v // divisor for v in entries)


def denominator(degree):
    return 1 if degree == 0 else factorial(2 * degree) // 2


def mod_fraction(value, p, precision):
    modulus = p**precision
    assert value.denominator % p
    return value.numerator * pow(value.denominator, -1, modulus) % modulus


def chart_parameters(nodes, p):
    nonsquare = next(c for c in range(1, p) if pow(c, (p - 1) // 2, p) == p - 1)
    directions = [primitive(l) for _, l in nodes]
    pairs = [(y.numerator, y.denominator) for y, _ in nodes]
    chart = [F(b, a - nonsquare * b) for a, b in pairs]
    return nonsquare, directions, pairs, chart


def newton_values(z, centers, degree):
    return [prod((z - a for a in centers[:j]),start=F(1)) / denominator(j)
            for j in range(degree+1)]


def round_trip(nodes, p, horizon, depth):
    nonsquare, directions, pairs, chart = chart_parameters(nodes,p)
    assert all(z.denominator % p for z in chart)
    own = sum(b % p == 0 for _, b in pairs)
    assert own == sum(z.numerator % p == 0 for z in chart) and 0 < own < len(nodes)
    rows, width = len(nodes), len(directions[0])
    scale = p**valuation(denominator(horizon), p, 80)
    centers = [F(1, j*j - nonsquare) for j in range(horizon)]
    polynomials = [[scale*q for q in newton_values(z,centers,horizon)] for z in chart]
    precision = depth + 2 * horizon + 16

    for d in range(horizon + 1):
        direct = [
            [value * a**j * b**(d-j) for j in range(d+1) for value in l]
            for (a,b),l in zip(pairs,directions)
        ]
        changed = [
            [mod_fraction(value*z**j,p,depth) for j in range(d+1) for value in l]
            for z,l in zip(chart,directions)
        ]
        assert smith(direct,p,depth) == smith(changed,p,depth)
        scaled_direct = []
        for (a,b),l in zip(pairs,directions):
            scaled_direct.append([
                mod_fraction(F(scale*b**(d-j),denominator(j)) *
                             prod(a-b*k*k for k in range(j)) * value,p,depth)
                for j in range(d+1) for value in l
            ])
        scaled_changed = [
            [mod_fraction(value*q,p,depth) for q in row[:d+1] for value in l]
            for row,l in zip(polynomials,directions)
        ]
        assert smith(scaled_direct,p,depth) == smith(scaled_changed,p,depth)

    base = [
        [mod_fraction(value*q,p,precision) for q in row for value in l]
        for row,l in zip(polynomials,directions)
    ]
    hull = [
        [mod_fraction(value*q*z**j,p,precision) for q in row for j in range(rows)
         for value in l]
        for row,z,l in zip(polynomials,chart,directions)
    ]
    zero_packet = [i for i,(a,b) in enumerate(pairs) if b % p == 0]
    complete_monomials = [
        [mod_fraction(value*chart[i]**j,p,depth) for j in range(own)
         for value in directions[i]]
        for i in zero_packet
    ]
    assert smith([hull[i] for i in zero_packet],p,depth) == smith(complete_monomials,p,depth)
    count = len(hull[0])
    powers, echelon, _ = BASE["pivots"]([a+b for a,b in zip(hull,base)],p,precision,count)
    assert max(powers)+depth < precision
    relative = [[v//p**e for v in row[count:]] for row,e in zip(echelon,powers)]
    capped = [[depth]*rows]
    for d in range(horizon+1):
        capped.append(smith([a[:(d+1)*width] for a in relative],p,depth))
    defects = 0
    for k in range(1, depth+1):
        f = [sum(min(k,e) for e in row) for row in capped]
        drops = [a-b for a,b in zip(f,f[1:])]
        for j in range(horizon):
            ramification = valuation(denominator(j+1)//denominator(j),p,80)
            assert drops[j+1] <= drops[j]+width*min(k,ramification)
            defects += drops[j+1] > drops[j]
    print(f"p={p}, rows={rows}, own={own}, degrees=0..{horizon}, "
          f"depth={depth}, uncompensated convexity exceptions={defects}.")


def check_compact_compression(nodes, p, degree_range):
    nonsquare,directions,pairs,chart = chart_parameters(nodes,p)
    own = [i for i,(_,b) in enumerate(pairs) if b % p == 0]
    compact = [i for i,(_,b) in enumerate(pairs) if b % p]
    line = directions[own[0]]
    assert all(directions[i] == line for i in own)
    pivot = next(j for j,val in enumerate(line) if val % p)
    change = []
    for l in directions:
        ratio = F(l[pivot],line[pivot])
        change.append([ratio]+[l[j]-ratio*line[j] for j in range(len(line)) if j != pivot])
    assert all(change[i] == [F(1)]+[F(0)]*(len(line)-1) for i in own)
    centers = [F(1,j*j-nonsquare) for j in range(max(degree_range))]
    precision = max(50,4*max(degree_range))
    totals = []
    first_layers = None
    for d in degree_range:
        if d < len(own):
            continue
        scale = p**valuation(denominator(d),p,precision)
        all_rows = []
        stripped = []
        for i,z in enumerate(chart):
            vals = newton_values(z,centers,d)
            all_rows.append([mod_fraction(v*q*(scale if i in own else 1),p,precision)
                             for q in vals for v in change[i]])
            if i in compact:
                factor = prod(z-chart[j] for j in own)
                assert factor.numerator % p and factor.denominator % p
                v,*remaining = change[i]
                restricted = [v*factor*q for q in vals[:d-len(own)+1]]
                restricted.extend(q*a for q in vals for a in remaining)
                stripped.append([mod_fraction(q,p,precision) for q in restricted])
        exponents = smith(all_rows,p,precision)
        if max(exponents) == precision:
            continue
        e_own = smith([all_rows[i] for i in own],p,precision)
        base_compact = [all_rows[i] for i in compact]
        e_compact = smith(base_compact,p,precision)
        e_stripped = smith(stripped,p,precision)
        assert all(max(e) < precision for e in (e_own,e_compact,e_stripped))
        assert sum(exponents) == sum(e_own)+sum(e_stripped)
        assert sum(e_stripped) >= sum(e_compact)
        if first_layers is None:
            columns = len(base_compact[0])
            pivots, rows, _ = BASE["pivots"](
                [a+b for a,b in zip(base_compact,stripped)],p,precision,columns
            )
            assert pivots == e_compact
            relative = [[v//p**e for v in row[columns:]] for e,row in zip(pivots,rows)]
            first_layers = [v for v in smith(relative,p,precision-max(pivots)) if v]
            assert sum(first_layers) == sum(e_stripped)-sum(e_compact)
        totals.append((d,sum(e_stripped)-sum(e_compact)))
    assert totals
    print(f"p={p}, (degree, extra index)={totals}; initial nonzero layers={first_layers}.")


if __name__ == "__main__":
    actual = BASE["roots"](4,tuple(range(2,6)),(3,5))
    for prime in (3,5,7):
        grid = actual if prime != 7 else BASE["roots"](2,(2,3,5,7),(3,5))
        round_trip(grid,prime,min(9,len(grid)-1),8)
        check_compact_compression(grid,prime,range(5,13))
    extra = [(F(k*k,3**(2*a)),(1,a)) for a,k in ((0,1),(0,2),(1,1),(1,2),(2,1),(2,2))]
    round_trip(extra,3,5,10)
    for n in (6,8,10,12,14,16):
        grid = BASE["roots"](n,(2,3,4,5),(3,5))
        ceil_average = (len(grid)+1)//2
        check_compact_compression(grid,5,range(ceil_average-1,ceil_average+4))
