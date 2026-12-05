"""Exact weighted p-adic chart lengths for the B=24, p=7 example."""

from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from math import gcd
from pathlib import Path
from runpy import run_path

import numpy as np


HERE = Path(__file__).resolve().parent
OLD = run_path(str(HERE / "odd-zeta-count-round44-elimination-check.py"))


def exact_solve(matrix, rhs):
    n = len(matrix)
    a = [[F(x) for x in m + y] for m, y in zip(matrix, rhs)]
    for j in range(n):
        pivot = next(i for i in range(j,n) if a[i][j])
        a[j],a[pivot] = a[pivot],a[j]
        unit = a[j][j]
        a[j] = [x/unit for x in a[j]]
        for i in range(n):
            if i!=j and a[i][j]:
                factor = a[i][j]
                a[i] = [x-factor*y for x,y in zip(a[i],a[j])]
    return [line[n:] for line in a]


def exact_chart():
    bound,p,low,rank = 24,7,5,10
    residue,free,compact,own = OLD["local_rows"](bound,p,low,rank)
    scales = sorted(compact+own)
    jordan = {}
    for d in scales:
        jordan[d] = [d**i-1-sum(jordan[e][k] for e in jordan if d%e==0)
                     for k,i in enumerate(range(low,low+2*rank,2))]
    pivot = [d for d in compact if d not in free]
    matrix = [[jordan[d][j] for d in pivot] for j in range(rank)]
    rhs = [[-jordan[d][j] for d in free] for j in range(rank)]
    directions = dict(zip(pivot,exact_solve(matrix,rhs)))
    for i,d in enumerate(free):
        directions[d] = [F(i==j) for j in range(len(free))]
    for d in compact+own:
        assert all(v.denominator%p for v in directions[d])
    for d in compact:
        assert [lift(v,p) for v in directions[d]] == residue[d].tolist()
    for j in range(rank):
        for k in range(len(free)):
            assert sum(jordan[d][j]*directions[d][k] for d in scales)==0
    return directions,free,compact,own,pivot


def lift(value, modulus):
    return value.numerator*pow(value.denominator,-1,modulus)%modulus


@lru_cache(maxsize=None)
def values(s,d,degree,modulus):
    t = F(1)
    out = [1]
    for j in range(degree):
        t = t*F(s-d*j,d*(j+1))
        out.append(lift(t,modulus))
    return np.array(out,dtype=np.int64)


def matrix(theta,p,cutoff,chart,precision,short,upper, zero=False,group=1):
    directions,free,compact,own,_ = chart
    modulus = p**precision
    columns = []
    for k,d in enumerate(free):
        base = group*(cutoff - (2*OLD["totient"](d) if short and d in own else 0))
        for j in range(base+precision-1 if upper else base):
            weight = max(0,j-base+1) if upper else max(0,j+precision-base)
            columns.append((k,j,p**weight))
    degree = max(j for _,j,_ in columns)
    coords = np.array([k for k,_,_ in columns])
    exponents = np.array([j for _,j,_ in columns])
    weights = np.array([v for _,_,v in columns])
    rows = []
    for d in compact:
        c = np.array([lift(x,modulus) for x in directions[d]])[coords]
        lower = -d*group - (d*theta.numerator+theta.denominator-1)//theta.denominator
        for s in range(lower+1,lower+2*d*group+1):
            if gcd(s,d)!=1 or (zero and s<=0):
                continue
            row = values(s,d,degree,modulus)
            if zero:
                row = row+values(-s,d,degree,modulus)
            rows.append(c*row[exponents]*weights%modulus)
    return np.array(rows,dtype=np.int64)


def smith_layers(M,p,precision):
    modulus = p**precision
    coker = []
    m = M.copy()
    for _ in range(precision):
        used = 0
        keep = []
        for j in range(m.shape[1]):
            nonzeros = np.flatnonzero(m[used:,j]%p)
            if not nonzeros.size:
                keep.append(j)
                continue
            i = used+nonzeros[0]
            m[[used,i]] = m[[i,used]]
            unit = pow(int(m[used,j]),-1,modulus)
            # Earlier skipped columns may become the next Smith pivots.
            weights = (m[used+1:,j]*unit)%modulus
            m[used+1:] = (m[used+1:]-weights[:,None]*m[used])%modulus
            used += 1
            if used==len(m):
                break
        coker.append(len(m)-used)
        m = m[used:,keep]
        assert not np.any(m%p)
        m //= p
        modulus //= p
    return coker


def weights(T,compact):
    cuts = sorted({F(0),F(1)} | {F(a,d) for d in compact
                                 for a in range(1,d) if gcd(a,d)==1})
    for a,b in zip(cuts,cuts[1:]):
        low = a.numerator*T//a.denominator
        high = (b.numerator*T+b.denominator-1)//b.denominator
        yield (a+b)/2,high-low-1,b-a
    assert all((x*T).denominator!=1 for x in cuts[1:-1])


def run(max_precision):
    p,T,cutoff = 7,7**5,25
    chart = exact_chart()
    _,free,compact,own,pivot = chart
    print(f"free={free}, compact={compact}, own={own}, unit pivots={pivot}",flush=True)
    data = {}
    for precision in range(1,max_precision+1):
        totals = {}
        for short in (False,True):
            for upper in (False,True):
                combined = np.array(smith_layers(matrix(
                    F(0),p,cutoff,chart,precision,short,upper,zero=True
                ),p,precision))*2
                tally = Counter()
                for theta,count,_ in weights(T,compact):
                    r = tuple(smith_layers(
                        matrix(theta,p,cutoff,chart,precision,short,upper),p,precision))
                    tally[r] += count
                    combined += np.array(r)*count
                assert not np.any(combined%2)
                combined //= 2
                totals[short,upper] = int(sum(combined))
                print(precision,"short" if short else "full","outer" if upper else "inner",
                      "layers",combined.tolist(),"sum",sum(combined),"charts",dict(tally),flush=True)
        inner = max(0,totals[True,True]-totals[False,False])
        outer = totals[True,False]
        data[precision] = inner,outer
        print(f"P={precision}: intrinsic length [{inner},{outer}]",flush=True)
        if precision>1:
            prev = min(data[i][1]+(precision-1-i)*data[1][1] for i in range(1,precision))
            print(f"N_{precision} >= {max(0,inner-prev)}",flush=True)
    assert data[1]==(72429,76468)


def top_digit(max_precision):
    p,T,cutoff = 7,7**5,25
    chart = exact_chart()
    _,free,compact,own,pivot = chart
    phases = [(F(0),2,F(0))]+list(weights(T,compact))
    for precision in range(2,max_precision+1):
        total = Counter()
        density = Counter()
        interval_count = Counter()
        zero_mark = None
        for theta,count,length in phases:
            O = matrix(theta,p,cutoff,chart,precision,True,True,zero=not theta)
            F1 = matrix(theta,p,cutoff,chart,1,False,True,zero=not theta)
            additions = [cutoff*k+j for k,d in enumerate(free) if d in own
                         for j in range(cutoff-2*OLD["totient"](d),cutoff)]
            aug = np.column_stack([O,p**(precision-1)*F1[:,additions]])
            a = smith_layers(O,p,precision)
            b = smith_layers(aug,p,precision)
            assert a[:-1]==b[:-1]
            delta = a[-1]-b[-1]
            assert delta>=0
            total[delta] += count
            if theta:
                density[delta] += length
                interval_count[delta] += 1
            else:
                zero_mark = delta
        amount = sum(i*n for i,n in total.items())
        assert amount%2==0
        print(f"Direct intrinsic N_{precision} >= {amount//2}; chart census {dict(total)}",flush=True)
        coefficient = sum(i*m for i,m in density.items())/2
        print(f"Open-interval coefficient {coefficient}; measure {dict(density)}; "
              f"chart count {dict(interval_count)}; zero mark {zero_mark}",flush=True)
        if precision==2:
            assert amount//2 == 18966
            assert coefficient == F(993,880)
            assert zero_mark == 1
            assert dict(interval_count) == {2:66,3:20,4:2}


def grouped_third(include_open):
    p,group,cutoff = 7,7,25
    chart = exact_chart()
    _,free,_,own,_ = chart
    marks = [group*cutoff*k+j for k,d in enumerate(free) if d in own
             for j in range(group*(cutoff-2*OLD["totient"](d)),group*cutoff)]
    samples = (F(0),F(1,48)) if include_open else (F(0),)
    for theta in samples:
        zero = theta==0
        O = matrix(theta,p,cutoff,chart,3,True,True,zero=zero,group=group)
        L1 = matrix(theta,p,cutoff,chart,1,False,True,zero=zero,group=group)
        outer = smith_layers(O,p,3)
        marked = smith_layers(np.column_stack([O,p*p*L1[:,marks]]),p,3)
        assert outer[:-1]==marked[:-1]
        if zero:
            assert outer == [28,28,1]
            assert marked == [28,28,0]
        else:
            assert outer == [63,56,2]
            assert marked == [63,56,0]
        print(f"Grouped theta={theta}, shape={O.shape}, layers={outer}, "
              f"marked={marked}, intrinsic third mark={outer[-1]-marked[-1]}",flush=True)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--precision",type=int,default=3)
    parser.add_argument("--top",action="store_true")
    parser.add_argument("--grouped-third",action="store_true")
    parser.add_argument("--include-open",action="store_true")
    options = parser.parse_args()
    if options.grouped_third:
        grouped_third(options.include_open)
    else:
        (top_digit if options.top else run)(options.precision)
