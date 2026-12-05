"""Exact P=3 inner profiles for the signed L=26 cutoff."""

from argparse import ArgumentParser
from bisect import bisect_right
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from math import gcd
from pathlib import Path
from runpy import run_path

import numpy as np


BASE = Path(__file__).resolve().parent
R45 = run_path(str(BASE / "odd-zeta-count-round45-packet-recursion.py"))
EXAMPLES = R45["EXAMPLES"]
CHART, CUTS = R45["CHART"], R45["CUTS"]
P, DIGITS, CUTOFF = 7, 3, 26
MODULUS = P**DIGITS


def bases(group):
    _,free,_,own,_ = CHART
    return [group*(CUTOFF-2*EXAMPLES["OLD"]["totient"](d) if d in own else CUTOFF)
            for d in free]


def bottom(theta,reserve,extra):
    directions,_,compact,_,_ = CHART
    c = bases(1)
    regular = [(k,j) for k,b in enumerate(c) for j in range(b-reserve)]
    boundary = [(k,b+j) for k,b in enumerate(c) for j in range(-reserve,extra)]
    kidx,jidx = np.array(regular+boundary).T
    rows = []
    for d in compact:
        weights = np.array([EXAMPLES["lift"](x,MODULUS) for x in directions[d]])[kidx]
        if isinstance(theta,tuple):
            a,b = theta
            start = -d-(d*b.numerator+b.denominator-1)//b.denominator+1
            end = d-d*a.numerator//a.denominator
        else:
            ceil = (d*theta.numerator+theta.denominator-1)//theta.denominator
            start = -d-ceil+1
            end = start+2*d
        for s in range(start,end):
            if gcd(s,d)==1:
                v = EXAMPLES["values"](s,d,int(jidx.max()),MODULUS)
                rows.append(weights*v[jidx]%MODULUS)
    a = np.array(rows,dtype=np.int32)
    h = len(regular)
    return R45["block_quotient"](a[:,:h],a[:,h:],a[:,:0],MODULUS)


def canonical(x):
    k = bisect_right(CUTS,x)
    return x if x==CUTS[k-1] else (CUTS[k-1]+CUTS[k])/2


@lru_cache(maxsize=None)
def union_quotient(a,b,group,reserve,extra):
    if group==1:
        return bottom((a,b),reserve,extra)
    child_group = group//P
    data = [
        union_quotient(canonical((r+a)/P),canonical((r+b)/P),child_group,DIGITS,DIGITS)
        for r in range(P)
    ]
    child_bases = bases(child_group)
    n = len(child_bases)
    rows = sum(len(B) for B,_,_ in data)
    columns = sum(B.shape[1] for B,_,_ in data)
    nchild_free = n*(DIGITS-1)
    latebase = columns+P*nchild_free
    regular = np.zeros((rows,latebase+n*(P-reserve)),dtype=np.int32)
    external = np.zeros((rows,n*(reserve+extra)),dtype=np.int32)
    row=col=0
    for r,(B,C,_) in enumerate(data):
        s = slice(row,row+len(B))
        regular[s,col:col+B.shape[1]] = B
        for k,L in enumerate(child_bases):
            Cp = C[:,k*2*DIGITS:(k+1)*2*DIGITS].astype(np.int64)
            qstart = columns+r*nchild_free+k*(DIGITS-1)
            regular[s,qstart:qstart+DIGITS-1] = Cp[:,:DIGITS-1]
            E = Cp[:,DIGITS-1:]
            cross,ordinary,late = R45["child_late_interface"](L,reserve,extra)
            q = [columns+r2*nchild_free+k*(DIGITS-1)+j
                 for r2 in range(P) for j in range(DIGITS-1)]
            regular[s,q] = (regular[s,q]+E@cross[r])%MODULUS
            regular[s,latebase+k*(P-reserve):latebase+(k+1)*(P-reserve)] = E@ordinary[r]%MODULUS
            external[s,k*(reserve+extra):(k+1)*(reserve+extra)] = E@late[r]%MODULUS
        row += len(B)
        col += B.shape[1]
    return R45["block_quotient"](regular,external,regular[:,:0],MODULUS)


def inner(theta,group):
    if isinstance(theta,tuple):
        M,C,_ = union_quotient(*theta,group,DIGITS-1,0)
    else:
        M,C,_ = R45["quotient"](theta,group,DIGITS-1,0,False)
    weights = np.tile(P**np.arange(1,DIGITS),len(bases(group)))
    m = np.column_stack([M,C*weights%MODULUS]).astype(np.int32)
    result = []
    for digit in range(DIGITS):
        q = P**(DIGITS-digit)
        m,_,_ = R45["block_quotient"](m,m[:,:0],m[:,:0],q)
        result.append(len(m))
        m //= P
    return result


def scan(group):
    zero = inner(F(0),group)
    print(f"g={group} signed zero: {zero}",flush=True)
    histogram = Counter()
    full = Counter()
    weighted_coefficient = F(0)
    finite_upper = zero[-1]
    window = 7**5//group
    for i,(a,b) in enumerate(zip(CUTS,CUTS[1:])):
        if a>=F(1,2):
            break
        result = inner((a+b)/2,group)
        histogram[result[-1]] += 2
        full[tuple(result)] += 2
        weighted_coefficient += (b-a)*result[-1]
        finite_count = (b.numerator*window+b.denominator-1)//b.denominator-a.numerator*window//a.denominator-1
        finite_upper += finite_count*result[-1]
        if result[-1] or (i+1)%10==0:
            print(f"chart {i+1}: {a}..{b}, profile {result}",flush=True)
    print(f"full census {sorted(full.items())}")
    print(f"top census {dict(histogram)}, upper coefficient {weighted_coefficient}, "
          f"finite T=7^5 upper {finite_upper}",flush=True)
    if group==49:
        assert zero == [123,110,0]
        assert dict(histogram) == {0:26,1:50,2:12}
        assert weighted_coefficient == F(697,1584)
        assert finite_upper == 151


def lower_examples():
    _,free,_,own,_ = CHART
    calc = R45["D"]["R44"]["marked_profile"]
    for g,theta,expected in ((1,F(2,7),([4,1],[4,0])),
                              (7,F(0),([9,3],[9,0]))):
        marks = [g*CUTOFF*k+j for k,d in enumerate(free) if d in own
                 for j in range(g*(CUTOFF-2*EXAMPLES["OLD"]["totient"](d)),g*CUTOFF)]
        O = EXAMPLES["matrix"](theta,P,CUTOFF,CHART,2,True,True,zero=(theta==0),group=g)
        L1 = EXAMPLES["matrix"](theta,P,CUTOFF,CHART,1,False,True,zero=(theta==0),group=g)
        answer = calc(O,L1[:,marks],P,2)
        assert answer==expected
        print(f"g={g},theta={theta}: outer {answer[0]}, marked {answer[1]}",flush=True)


if __name__=="__main__":
    shared = R45["quotient"].__wrapped__.__globals__
    shared.update(P_DIGITS=DIGITS,MODULUS=MODULUS,bases=bases,bottom=bottom)
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--group",type=int,choices=(7,49,343),default=49)
    parser.add_argument("--theta",type=F,default=F(1,48))
    parser.add_argument("--scan",action="store_true")
    parser.add_argument("--reference",action="store_true")
    parser.add_argument("--union",nargs=2,type=F)
    parser.add_argument("--lower",action="store_true")
    options = parser.parse_args()
    if options.lower:
        lower_examples()
    elif options.scan:
        scan(options.group)
    else:
        theta = tuple(options.union) if options.union else options.theta
        answer = inner(theta,options.group)
        print(f"g={options.group},theta={theta}: inner {answer}",flush=True)
        if options.reference:
            assert not options.union
            reference = EXAMPLES["matrix"](options.theta,P,CUTOFF,CHART,DIGITS,True,False,
                                           group=options.group)
            assert answer==EXAMPLES["smith_layers"](reference,P,DIGITS)
