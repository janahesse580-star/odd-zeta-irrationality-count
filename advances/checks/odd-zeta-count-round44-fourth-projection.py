"""Exact top-digit marking of two seven-disc charts modulo 7^4."""

from fractions import Fraction
from pathlib import Path
from runpy import run_path

import numpy as np


EXAMPLES = run_path(str(Path(__file__).with_name("odd-zeta-count-round44-packet-examples.py")))


def marked_profile(matrix, mark, p, precision):
    """Share eliminations below the highest digit, where marks first appear."""
    m = matrix.astype(np.int32, copy=True)
    note = mark.astype(np.int32, copy=True) % p
    modulus = p**precision
    lengths = []
    for digit in range(precision):
        if digit+1 == precision:
            tail = len(m)-len(EXAMPLES["OLD"]["row_reduce"](m,p)[1])
            augmented = np.column_stack((m,note))
            marked_tail = len(m)-len(EXAMPLES["OLD"]["row_reduce"](augmented,p)[1])
            return (lengths+[tail],lengths+[marked_tail])
        used = 0
        skipped = []
        for j in range(m.shape[1]):
            eligible = np.flatnonzero(m[used:,j] % p)
            if not eligible.size:
                skipped.append(j)
                continue
            i = used+int(eligible[0])
            m[[used,i]] = m[[i,used]]
            note[[used,i]] = note[[i,used]]
            inverse = pow(int(m[used,j]),-1,modulus)
            multiples = m[used+1:,j]*inverse % modulus
            m[used+1:,j:] = (m[used+1:,j:]-multiples[:,None]*m[used,j:])%modulus
            if skipped:
                m[used+1:,skipped] = (m[used+1:,skipped]-multiples[:,None]*m[used,skipped])%modulus
            note[used+1:] = (note[used+1:]-(multiples%p)[:,None]*note[used])%p
            used += 1
            if used==len(m):
                break
        lengths.append(len(m)-used)
        m = m[used:,skipped]
        assert not np.any(m%p)
        m //= p
        note = note[used:]
        modulus //= p
    raise AssertionError("positive precision required")


def run():
    p, group, cutoff, precision = 7, 7, 25, 4
    chart = EXAMPLES["exact_chart"]()
    _, free, _, own, _ = chart
    totient = EXAMPLES["OLD"]["totient"]
    marks = [group*cutoff*k+j for k,d in enumerate(free) if d in own
             for j in range(group*(cutoff-2*totient(d)),group*cutoff)]
    expected = {Fraction(0):[28,28,1,0],Fraction(1,48):[63,56,2,0]}
    for theta in (Fraction(0),Fraction(1,48)):
        matrix = EXAMPLES["matrix"](theta,p,cutoff,chart,precision,True,True,
                                    zero=(theta==0),group=group)
        full = EXAMPLES["matrix"](theta,p,cutoff,chart,1,False,True,
                                  zero=(theta==0),group=group)
        outer, marked = marked_profile(matrix, full[:,marks], p, precision)
        assert outer[:-1]==marked[:-1]
        assert outer==marked==expected[theta]
        print(f"theta={theta}, shape={matrix.shape}, outer={outer}, "
              f"marked={marked}, fourth mark={outer[-1]-marked[-1]}",flush=True)


if __name__ == "__main__":
    run()
