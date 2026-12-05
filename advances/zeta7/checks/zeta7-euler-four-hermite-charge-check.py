"""Four-block Hermite rank/charge profiles in exact arithmetic."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from pathlib import Path
from runpy import run_path

OUT = Path(__file__).resolve().parent.parent / 'outputs'
WIDE = run_path(str(OUT / 'zeta7-euler-wide-block-profile-check.py'))
SHAPES = run_path(str(OUT / 'zeta7-euler-pure-six-seven-nine-next-check.py'))
PAIR = WIDE['PAIR']
ZERO = (F(0),) * 3
N = (0, 2, 3, 4, 5, 6, 7, 8, 10)

D = [((0,1,2,3),i,1,0) for i in (0,1)]
MATCHED = [
    (((0,1,2),i,1,0),((0,1,2),i+1,0,1),F(3,4)) for i in (2,4)
] + [
    (((0,1,3),i,1,0),((0,1,3),i+1,0,1),F(1,2)) for i in (3,5)
]
FULL = [((I,i,1,0), F(1,2), even)
        for I, phases, even in [((0,1,3,4),(3,5),False),((0,1,2,4),(2,4),True)]
        for i in phases]
HIGH = [((I,i,0,0), density)
        for I, phases, density in [((0,2,3),(0,4),F(1,2)),
                                    ((0,1,3),(3,5),F(1,2)),
                                    ((0,1,2),(2,4),F(3,4))]
        for i in phases]


def shape(mode):
    coefficients = SHAPES['integer_shape'](mode) + [(0,0)] * 4
    return tuple(F(x) for pair in coefficients[1:5] for x in pair)


def pivot(row):
    return next(i for i,val in enumerate(row) if val)


def subtract_multiple(row, direction, multiple):
    return tuple(a - multiple * b for a,b in zip(row,direction))


def reduce_row(row, basis):
    for index, direction in basis:
        if row[index]:
            row = subtract_multiple(row, direction, row[index])
    return row


def insert(basis, vec):
    vec = reduce_row(vec,basis)
    if not any(vec):
        return basis
    index = pivot(vec)
    vec = tuple(x/vec[index] for x in vec)
    answer = [(i,subtract_multiple(row,vec,row[index]) if row[index] else row)
              for i,row in basis]
    return tuple(sorted(answer+[(index,vec)]))


def zerosets():
    dense = ()
    for mode in D:
        dense = insert(dense,shape(mode))
    modes = tuple(dict.fromkeys([mode for v,d,_ in MATCHED for mode in (v,d)]
                                + [mode for mode,*_ in FULL]
                                + [mode for mode,_ in HIGH]))
    directions = [reduce_row(shape(mode), dense) for mode in modes]
    free = set(range(8)) - {i for i,_ in dense}
    free = sorted(free)
    directions = [tuple(v[i] for i in free) for v in directions]
    # Enumerate every flat of rank <= 5 over Q. The same flats occur in every
    # sufficiently large characteristic since the list of integer minors is fixed.
    flats = {()}
    known = set(flats)
    for _ in range(5):
        following = set()
        for basis in flats:
            for v in directions:
                combined = insert(basis,v)
                if combined not in known:
                    following.add(combined)
        known.update(following)
        flats = following
    bits = {tuple(not any(reduce_row(v,basis)) for v in directions) for basis in known}
    assert len(bits) == len(known)
    return modes, bits


def line_add(left,right):
    return tuple(a+b for a,b in zip(left,right))


def scaled(line,factor):
    return tuple(factor*x for x in line)


def at(line,x):
    return line[0]*x+line[1]


def patterns(lag, midpoint, modes, bits):
    ell_f = (F(-4),1-lag) if midpoint < (1-lag)/4 else (F(0),F(0))
    below = (F(4),lag-1) if midpoint > (1-lag)/4 else (F(0),F(0))
    ell_e = (F(-1),F('.25')) if midpoint < (F('.75')-lag)/3 else ell_f
    ell = (F(-1),F('.375')-lag) if midpoint > (1-lag)/4 else (F(3),F('-.625'))
    high = (F(2),F('-.375'))
    ans = {(scaled(ell,F(n,4)),)*2 for n in N}
    for zero in bits:
        is_zero = dict(zip(modes,zero))
        r = c = (F(0),F(0))
        optional = []
        for v,d,density in MATCHED:
            size = scaled(ell,density)
            other = scaled(below,density) if not is_zero[d] else (F(0),F(0))
            r,c = line_add(r,other),line_add(c,other)
            if not is_zero[v]:
                r,c = line_add(r,size),line_add(c,scaled(size,2))
            elif not is_zero[d]:
                r,c = line_add(r,scaled(size,2)),line_add(c,scaled(size,2))
            else:
                optional.append(size)
        for mode,density,even in FULL:
            if not is_zero[mode]:
                size = scaled(ell_f,density)
                if even:
                    size = line_add(size,scaled(ell_e,F(1,4)))
                r,c = line_add(r,size),line_add(c,size)
        for mode,density in HIGH:
            if not is_zero[mode]:
                size = scaled(high,density)
                r,c = line_add(r,size),line_add(c,size)
        for switch in product((0,1),repeat=len(optional)):
            extra = (sum(v[0] for v,s in zip(optional,switch) if s),
                     sum(v[1] for v,s in zip(optional,switch) if s))
            ans.add((line_add(r,extra),line_add(c,extra)))
    return ans


def pareto(candidates, lo, hi):
    values = sorted((at(r,lo),at(r,hi),-at(c,lo),-at(c,hi),r,c) for r,c in candidates)
    fronts = []
    for v in values:
        if not any(all(a<=b for a,b in zip(other[:4],v[:4])) for other in fronts):
            fronts.append(v)
    return [(r,c) for *_,r,c in fronts]


def crossings(lines,lo,hi):
    cuts = set()
    for (a,b),(c,d) in combinations(set(lines),2):
        if a!=c:
            x = (d-b)/(a-c)
            if lo<x<hi:
                cuts.add(x)
    return cuts


def add_profile(events, lo, hi, candidates):
    candidates = pareto(candidates,lo,hi)
    cuts = sorted({lo,hi} | crossings([r for r,c in candidates],lo,hi)
                         | crossings([c for r,c in candidates],lo,hi))
    for left,right in zip(cuts,cuts[1:]):
        m = (left+right)/2
        old = (F(0),F(0))
        for r,c in sorted(candidates,key=lambda rc:(at(rc[0],m),-at(rc[1],m))):
            if at(c,m)>at(old,m):
                PAIR['area_event'](events,left,right,r,line_add(c,scaled(old,-1)))
                old=c
    return len(candidates),len(cuts)-1


def top_with_exact_four(lag, auto, band, parsed):
    events = WIDE['top_events'](lag,F('.375')-lag,auto)
    lo,hi = band
    cuts = sorted({lo,hi} | {x for x in [(F('.75')-lag)/3,(1-lag)/4] if lo<x<hi})
    info = []
    for a,b in zip(cuts,cuts[1:]):
        m = (a+b)/2
        ell = (F(3),F('-.625')) if m < (1-lag)/4 else (F(-1),F('.375')-lag)
        removed = defaultdict(lambda:ZERO)
        PAIR['include'](removed,a,b,[scaled(ell,F(n,4)) for n in N])
        for point,poly in removed.items():
            events[point] = PAIR['add'](events[point],scaled(poly,-1))
        info.append(add_profile(events,a,b,patterns(lag,m,*parsed)))
    return events,info


if __name__ == '__main__':
    modes,bits = zerosets()
    print('directions',len(modes),'flats',len(bits),flush=True)
    for lag,auto,bands in [
        (F('.039'),(F('.334'),F('.3358')),[('.225','.249'),('.227','.248'),('.228','.2471')]),
        (F('.0414'),(F('.3334'),F('.33355')),[('.225','.249'),('.227','.248'),('.228','.246')]),
    ]:
        for a,b in bands:
            events,info=top_with_exact_four(lag,auto,(F(a),F(b)),(modes,bits))
            maximum,where = WIDE['sample_max'](events)
            cap = F(int(100000*maximum)+1,100000)
            print(lag,a,b,'maximum',maximum,'where',where,'cap',cap,'profiles',info,flush=True)
            print('verified cells',WIDE['check_exact_bound'](events,cap),flush=True)
