"""Certify an eventual periodic phase law on the two repeating base-7 digits."""

from argparse import ArgumentParser
from bisect import bisect_left, bisect_right
from collections import Counter
from fractions import Fraction as F
from math import comb
from pathlib import Path
from runpy import run_path

import numpy as np


HERE = Path(__file__).resolve().parent
RULE = run_path(str(HERE / 'odd-zeta-count-round47-fractional-law.py'))
CUTS, FREE, P = (RULE[name] for name in ('CUTS', 'FREE', 'P'))
ROW_REDUCE = RULE['EXAMPLES']['OLD']['row_reduce']
PHASES = [(a+b)/2 for a,b in zip(CUTS,CUTS[1:])]
CHILDREN = [[bisect_right(CUTS, (r+phase)/P)-1 for r in range(P)] for phase in PHASES]
ZERO_CHILDREN = [bisect_right(CUTS, F(r,P))-1 for r in range((P+1)//2)]
LOWER_OFFSETS = range(5)


def canonical(matrix):
    reduced, _ = ROW_REDUCE(matrix % P, P)
    return tuple(tuple(int(e) for e in row) for row in reduced)


def bottom(short, base=28):
    signed = tuple(canonical(RULE['bottom'](phase, phase, [], base, 1, short, False)[0])
                   for phase in PHASES)
    even = canonical(RULE['bottom'](F(0), F(0), [], base, 1, short, True)[0])
    return signed, even


def joined(children, child_base, digit, even):
    width = digit+1
    blocks = []
    for residue, state in enumerate(children):
        border = np.array(state, dtype=np.int32).reshape((-1,len(FREE)))
        coefficients = [comb(residue, j) for j in range(width)]
        if even and residue:
            # The short own degree differs from the full degree by an even integer.
            coefficients = [a+(-1)**child_base*comb(P-residue,j) for j,a in enumerate(coefficients)]
        blocks.append((border[:,:,None]*np.array(coefficients)[None,None,:]).reshape((len(border), -1))
                      if len(border) else np.zeros((0,len(FREE)*width), dtype=np.int32))
    matrix = np.vstack(blocks) % P
    low = [width*k+j for k in range(len(FREE)) for j in range(digit)]
    high = [width*k+digit for k in range(len(FREE))]
    extra, _ = RULE['reduce_rows'](matrix[:,low], matrix[:,high], np.zeros((len(matrix),0),dtype=np.int32))
    return canonical(extra)


def step(state, child_base, digit):
    signed, zero = state
    next_signed = tuple(joined([signed[j] for j in group], child_base, digit, False)
                        for group in CHILDREN)
    next_zero = joined([zero, *(signed[j] for j in ZERO_CHILDREN[1:])], child_base, digit, True)
    return next_signed, next_zero


def ceiling_defect(rows):
    return sum(not any(row) for row in rows)


def with_offsets(states, base, digit):
    output = []
    for offset in LOWER_OFFSETS:
        displacement, cell = divmod(digit-offset, P)
        output.append(step(states[-displacement], base+displacement, cell))
    return tuple(output)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--steps', type=int, default=12)
    options = parser.parse_args()
    for a, b in zip(CUTS, CUTS[1:]):
        for r in range(P):
            assert bisect_right(CUTS, (r+a)/P) == bisect_left(CUTS, (r+b)/P)
    short_states = tuple(bottom(True,28-j) for j in LOWER_OFFSETS)
    full_states = tuple(bottom(False,28-j) for j in LOWER_OFFSETS)
    recorded = {}
    numerator = 28
    for exponent in range(options.steps+1):
        assert numerator == F(677,24)*P**exponent//1
        a, b = short_states[0]
        c, d = full_states[0]
        relative = [len(i)-len(j) for i,j in zip(a,c)]
        assert min(relative) >= 0
        if exponent >= 1:
            offset = 0 if numerator % 2 else 1
            assert len(short_states[offset][1]) == 0
            short_before, full_before = (len(states[offset+1][1]) for states in (short_states, full_states))
            assert short_before-full_before == (2 if exponent <= 3 else 1)
        key = (exponent%2, numerator%2, short_states, full_states)
        print(f'g=7^{exponent}, lower={F(numerator,P**exponent)}, '
              f'floor relative census {dict(sorted(Counter(relative).items()))}, '
              f'even short/full defects {[(len(i[1]),len(j[1])) for i,j in zip(short_states, full_states)]}, '
              f'max ceiling absolute defect '
              f'{max(ceiling_defect(i) for i in (*a,b))}', flush=True)
        if key in recorded:
            assert (recorded[key], exponent) == (5, 7)
            print(f'Exact phase-state cycle {recorded[key]} -> {exponent}', flush=True)
            break
        recorded[key] = exponent
        digit = (1,3)[exponent%2]
        short_states = with_offsets(short_states, numerator, digit)
        full_states = with_offsets(full_states, numerator, digit)
        numerator = P*numerator+digit
    else:
        raise AssertionError('No repeated phase state was found within the inspected prefix')


if __name__ == '__main__':
    main()
