"""Recursive exact first-layer profiles for fractional root-grid cutoffs."""

from argparse import ArgumentParser
from bisect import bisect_left, bisect_right
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from math import ceil, comb, floor, gcd
from pathlib import Path
from runpy import run_path

import numpy as np


HERE = Path(__file__).resolve().parent
BOUNDARY = run_path(str(HERE / 'odd-zeta-count-round46-l26-boundary.py'))
EXAMPLES = BOUNDARY['EXAMPLES']
DIRECTIONS, FREE, COMPACT, OWN, _ = BOUNDARY['CHART']
CUTS = BOUNDARY['CUTS']
TOTIENT = EXAMPLES['OLD']['totient']
P = 7


def nodes(left, right, group):
    for d in COMPACT:
        for point in range(floor(-group*d-d*right)+1, ceil(group*d-d*left)):
            if gcd(point, d) == 1:
                yield d, point


def variable_nodes(group):
    result = []
    for d in COMPACT:
        end = group*d
        starts = range(floor(-end-F(d, 2))+1, -end)
        ends = range(floor(end-F(d, 2))+1, end)
        result.extend((d, point) for interval in (starts, ends) for point in interval if gcd(point, d) == 1)
    return sorted(result)


def reduce_rows(primary, extra, marks):
    remaining, projected, deleted, _ = BOUNDARY['quotient_with_rows'](primary, extra, marks, P)
    assert not np.any(remaining)
    return projected, deleted % P


def bottom(left, right, variable, base, tail, short, even):
    rows = [(d, point) for d, point in nodes(left, right, 1) if not even or point > 0]
    bounds = [base-2*TOTIENT(d) if short and d in OWN else base for d in FREE]
    primary = [(k, j) for k, length in enumerate(bounds) for j in range(length)]
    extra = [(k, length+j) for k, length in enumerate(bounds) for j in range(tail)]
    axes, degrees = np.array(primary+extra).T
    weights = {d: np.array([EXAMPLES['lift'](w, P) for w in v])[axes]
               for d, v in DIRECTIONS.items()}
    matrix = np.zeros((len(rows), len(axes)), dtype=np.int32)
    for i, (d, point) in enumerate(rows):
        values = EXAMPLES['values'](point, d, int(degrees.max()), P)
        if even:
            values = values+EXAMPLES['values'](-point, d, int(degrees.max()), P)
        matrix[i] = weights[d]*values[degrees] % P
    marks = np.zeros((len(rows), len(variable)), dtype=np.int32)
    indices = {node: j for j, node in enumerate(rows)}
    for column, node in enumerate(variable):
        if node in indices:
            marks[indices[node], column] = 1
    return reduce_rows(matrix[:, :len(primary)], matrix[:, len(primary):], marks)


def child_coordinate(node, residue):
    if node is None:
        return None
    d, point = node
    offset = point - d*residue
    return (d, offset//P) if offset % P == 0 else None


def quotient(group, left, right, variable, base, tail, short, even=False):
    if any(node is not None for node in variable):
        return reduce_packet(group, left, right, variable, base, tail, short, even)
    if not even:
        lo = bisect_right(CUTS, left)-1
        hi = bisect_left(CUTS, right)-1
        if left != right or left not in CUTS:
            left, right = (CUTS[lo]+CUTS[lo+1])/2, (CUTS[hi]+CUTS[hi+1])/2
    projected = unmarked(group, left, right, base, tail, short, even)
    return projected, np.zeros((len(projected), len(variable)), dtype=np.int32)


@lru_cache(None)
def unmarked(group, left, right, base, tail, short, even):
    return reduce_packet(group, left, right, [], base, tail, short, even)[0]


def reduce_packet(group, left, right, variable, base, tail, short, even):
    if group == 1:
        return bottom(left, right, variable, base, tail, short, even)
    child_group = group//P
    child_base, partial = divmod(base, P)
    child_tail = ceil(F(partial+tail, P))
    width = partial+tail
    lengths = [child_base-2*child_group*TOTIENT(d) if short and d in OWN else child_base for d in FREE]
    blocks, projections = [], []
    for residue in range((P+1)//2 if even else P):
        mapped = [child_coordinate(node, residue) for node in variable]
        future, dropped = quotient(child_group, (residue+left)/P, (residue+right)/P,
                                   mapped, child_base, child_tail, short, even and residue == 0)
        block = np.zeros((len(future), len(FREE)*width), dtype=np.int32)
        for axis, length in enumerate(lengths):
            for m in range(width):
                j, digit = divmod(m, P)
                target = width*axis+m
                block[:, target] += comb(residue, digit)*future[:, child_tail*axis+j]
                if even and residue:
                    # The reflected child has z -> -z-1. Terms below the child cutoff are already zero.
                    reflected = (-1)**(length+j)*comb(P-residue, digit)
                    for i in range(j+1):
                        coefficient = reflected*comb(length+j, j-i) % P
                        block[:, target] += coefficient*future[:, child_tail*axis+i]
        blocks.append(block % P)
        projections.append(dropped)
    matrix, marks = np.vstack(blocks), np.vstack(projections)
    low = [width*axis+j for axis in range(len(FREE)) for j in range(partial)]
    high = [width*axis+j for axis in range(len(FREE)) for j in range(partial, width)]
    return reduce_rows(matrix[:, low], matrix[:, high], marks)


def defect(model, removed, step):
    extra, marks = model
    prefix = [P*k+i for k in range(len(FREE)) for i in range(step)]
    matrix = np.column_stack((marks[:, removed], extra[:, prefix])) % P
    rank = len(EXAMPLES['OLD']['row_reduce'](matrix, P)[1])
    return len(extra)-rank


def run(group, start, exponent):
    openings = [(a, b) for a, b in zip(CUTS, CUTS[1:]) if b <= F(1, 2)]
    variable = variable_nodes(group)
    assert len(variable) == 86
    short, full = (quotient(group, F(0), F(1, 2), variable, start, P, mode) for mode in (True, False))
    short_zero, full_zero = (quotient(group, F(0), F(0), [], start, P, mode, even=True)
                             for mode in (True, False))
    scale = 7**exponent
    assert scale % group == 0
    window = scale//group
    for step in range(P+1):
        zero = defect(short_zero, [], step)-defect(full_zero, [], step)
        count, width, worst = zero, F(0), defect(short_zero, [], step)
        census = Counter()
        for a, b in openings:
            theta = (a+b)/2
            removed = [i for i, (d, point) in enumerate(variable)
                       if not -group*d-d*theta < point < group*d-d*theta]
            short_defect = defect(short, removed, step)
            relative = short_defect-defect(full, removed, step)
            assert relative >= 0
            census[relative] += 2
            width += (b-a)*relative
            count += relative*(ceil(window*b)-floor(window*a)-1)
            worst = max(worst, short_defect)
        print(f'cutoff {F(start+step, group)}, census {dict(census)}, coefficient {width/group}, '
              f'T=7^{exponent} N1 {count}, zero {zero}, worst short defect {worst}', flush=True)
        controls = {(7, 196): (F(17,88), 3247), (49,1379): (F(1447,18480),1315),
                    (343,9674): (F(103,25872),67)}
        if step == 0 and exponent == 5 and (group, start) in controls:
            assert (width/group, count) == controls[group, start]
        if step == P and (group, start) in controls:
            assert worst == 0 and count == 0


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--group', type=int, default=343)
    parser.add_argument('--start', type=int)
    parser.add_argument('--window-exponent', type=int, default=5)
    options = parser.parse_args()
    starts = {7:196, 49:1379, 343:9674}
    start = options.start if options.start is not None else starts.get(options.group)
    if start is None or options.group < 7 or 7**options.window_exponent % options.group:
        parser.error('choose a p-power group dividing the window and supply a cutoff numerator')
    run(options.group, start, options.window_exponent)
