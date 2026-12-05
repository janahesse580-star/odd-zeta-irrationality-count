"""Evaluate all open rational packets after one modular common-row solve."""

from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as F
from math import gcd, lcm
from pathlib import Path
from runpy import run_path

import numpy as np


HERE = Path(__file__).resolve().parent
PACKET = run_path(str(HERE / "odd-zeta-count-round44-packet-examples.py"))
OLD = PACKET["OLD"]


def restrict_to_kernel(common, boundary, p, precision):
    """Return length of the common cokernel and boundary values of kernel generators."""
    modulus = p**precision
    a = np.array(common,dtype=np.int32,copy=True) % modulus
    b = np.array(boundary,dtype=np.int32,copy=True) % modulus
    saved = []
    layer_sizes = []
    for depth in range(precision):
        active_modulus = p**(precision-depth)
        used = 0
        keep = []
        for j in range(a.shape[1]):
            candidates = np.flatnonzero(a[used:,j]%p)
            if not candidates.size:
                keep.append(j)
                continue
            i = used+int(candidates[0])
            a[[i,used]] = a[[used,i]]
            inverse = pow(int(a[used,j]),-1,active_modulus)
            operations = a[used]*inverse%active_modulus
            operations[j] = 0
            pivot_boundary = b[:,j].copy()
            b = (b-pivot_boundary[:,None]*operations)%modulus
            if depth:
                saved.append(pivot_boundary*(modulus//p**depth)%modulus)
            row_factors = a[used+1:,j]*inverse%active_modulus
            a[used+1:] = (a[used+1:]-row_factors[:,None]*a[used])%active_modulus
            used += 1
            if used==len(a):
                keep.extend(range(j+1,a.shape[1]))
                break
        layer_sizes.append(len(a)-used)
        a = a[used:,keep]
        assert not np.any(a%p)
        a //= p
        b = b[:,keep]
    restricted = np.column_stack((b,*saved)) if saved else b
    return sum(layer_sizes),restricted,layer_sizes


def keys(theta, compact, group):
    return [(d,s) for d in compact
            for first in (-d*group-(d*theta.numerator+theta.denominator-1)//theta.denominator,)
            for s in range(first+1,first+2*d*group+1) if gcd(s,d)==1]


def row_sets(compact, group):
    common = [(d,s) for d in compact for s in range(-group*d,(group-1)*d+1) if gcd(s,d)==1]
    boundary = [(d,s) for d in compact for block in (-group-1,group-1)
                for s in range(block*d+1,(block+1)*d) if gcd(s,d)==1]
    weight = sum(map(OLD["totient"],compact))
    assert len(common)==(2*group-1)*weight and len(boundary)==2*weight
    return common,boundary


def row_values(rows, chart, p, precision, cutoff, group, marked, inner_depth=None):
    direction,free,_,own,_ = chart
    modulus = p**precision
    columns = []
    for index,b in enumerate(free):
        base = group*(cutoff-(2*OLD["totient"](b) if b in own else 0))
        if inner_depth is None:
            columns.extend((index,j,p**max(0,j-base+1)) for j in range(base+precision-1))
        else:
            columns.extend((index,j,p**max(0,j+inner_depth-base)) for j in range(base)
                           if j+inner_depth-base<precision)
    if marked:
        for index,b in enumerate(free):
            if b in own:
                columns.extend((index,j,modulus//p)
                               for j in range(group*(cutoff-2*OLD["totient"](b)),group*cutoff))
    indices, exponents, weights = map(np.array,zip(*columns))
    degree = int(max(exponents))
    coefficients = {d: np.array([PACKET["lift"](c,modulus) for c in w])[indices]
                    for d,w in direction.items()}
    data = np.empty((len(rows),len(columns)),dtype=np.int32)
    for i,(d,s) in enumerate(rows):
        values = PACKET["values"](s,d,degree,modulus)[exponents]
        data[i] = coefficients[d]*values*weights%modulus
    return data


def lengths(p, precision, cut, phase_rows, common, boundary, chart, group, marked, inner_depth=None):
    a = row_values(common,chart,p,precision,cut,group,marked,inner_depth)
    b = row_values(boundary,chart,p,precision,cut,group,marked,inner_depth)
    total,restricted,layers = restrict_to_kernel(a,b,p,precision)
    values = [total+sum(PACKET["smith_layers"](restricted[indices],p,precision))
              for indices in phase_rows]
    print(f"common {'marked' if marked else 'unmarked'} {a.shape}, layers={layers}, "
          f"boundary test space={restricted.shape}",flush=True)
    return values


def check_small():
    p, precision = 5,3
    test = np.random.default_rng(413)
    for rows,width in ((5,3),(4,7),(5,5),(0,4),(4,0)):
        for i in range(5):
            a = test.integers(0,p**precision,(rows,width),dtype=np.int32)*p**(i%3)
            b = test.integers(0,p**precision,(7,width),dtype=np.int32)
            common_len,reduced,_ = restrict_to_kernel(a,b,p,precision)
            for selection in ([0,1,2],[1,5],[0,2,3,4,5,6]):
                direct = np.vstack((a,b[selection]))
                assert common_len+sum(PACKET["smith_layers"](reduced[selection],p,precision)) == (
                    sum(PACKET["smith_layers"](direct,p,precision)))
    print("75 independent modular length comparisons passed",flush=True)


def zero_mark(chart, p, precision, cutoff, group):
    _,free,_,own,_ = chart
    outer = PACKET["matrix"](F(0),p,cutoff,chart,precision,True,True,zero=True,group=group)
    full = PACKET["matrix"](F(0),p,cutoff,chart,1,False,True,zero=True,group=group)
    omitted = [group*cutoff*k+j for k,d in enumerate(free) if d in own
               for j in range(group*(cutoff-2*OLD["totient"](d)),group*cutoff)]
    marked = np.column_stack((outer,p**(precision-1)*full[:,omitted]))
    plain_layers = PACKET["smith_layers"](outer,p,precision)
    marked_layers = PACKET["smith_layers"](marked,p,precision)
    assert plain_layers[:-1]==marked_layers[:-1]
    return plain_layers[-1]-marked_layers[-1]


def periodic_offsets(p, compact, phase, marks, zero, mean):
    period_modulus = lcm(*compact)
    intervals = [(theta-width/2,theta+width/2) for theta,_,width in phase]
    offsets = []
    q = 1
    while not offsets or q!=1:
        contribution = 0
        for (left,right),mark in zip(intervals,marks):
            below = q*left.numerator//left.denominator
            above = (q*right.numerator+right.denominator-1)//right.denominator
            contribution += mark*(above-below-1)
        offsets.append(zero+F(contribution,2)-q*mean/2)
        q = q*p%period_modulus
    return period_modulus,len(offsets),min(offsets),max(offsets)


def run(group, precision, upper_layer=False, cutoff=25):
    p, T = 7,7**5
    assert T%group==0
    chart = PACKET["exact_chart"]()
    compact = chart[2]
    phase = list(PACKET["weights"](T//group,compact))
    common,boundary = row_sets(compact,group)
    index = {row:i for i,row in enumerate(boundary)}
    phase_rows = [[index[row] for row in keys(theta,compact,group) if row in index]
                  for theta,_,_ in phase]
    assert all(len(rows)==len(boundary)//2 for rows in phase_rows)
    if upper_layer:
        assert precision>=2
        high = lengths(p,precision,cutoff,phase_rows,common,boundary,chart,group,False,precision)
        low = lengths(p,precision-1,cutoff,phase_rows,common,boundary,chart,group,False,precision)
        layers = [a-b for a,b in zip(high,low)]
        zero = PACKET["matrix"](F(0),p,cutoff,chart,precision,True,False,zero=True,group=group)
        zero_layer = PACKET["smith_layers"](zero,p,precision)[-1]
        mean = sum(layer*width for layer,(_,_,width) in zip(layers,phase))
        open_count = sum(layer*weight for layer,(_,weight,_) in zip(layers,phase))
        assert open_count%2==0 and layers==layers[::-1]
        if (group,precision,cutoff) in ((7,4,25),(7,2,27)):
            assert layers==[0]*88 and zero_layer==0
        if (group,precision,cutoff)==(7,3,26):
            assert Counter(layers)=={0:16,1:72} and zero_layer==0
            assert mean==F(9,11) and open_count//2==982
        print(f"group={group}, P={precision}: inner coker top census={dict(sorted(Counter(layers).items()))}, "
              f"mean={mean}, zero={zero_layer}, intrinsic upper={zero_layer+open_count//2}",flush=True)
        return
    unmarked = lengths(p,precision,cutoff,phase_rows,common,boundary,chart,group,False)
    marked = lengths(p,precision,cutoff,phase_rows,common,boundary,chart,group,True)
    profile = [a-b for a,b in zip(unmarked,marked)]
    assert profile==profile[::-1]
    census = Counter(profile)
    mean = sum(count*width for count,(_,_,width) in zip(profile,phase))
    open_contribution = sum(count*weight for count,(_,weight,_) in zip(profile,phase))
    assert open_contribution%2==0
    zero = zero_mark(chart,p,precision,cutoff,group)
    period = periodic_offsets(p,compact,phase,profile,zero,mean)
    print(f"group={group}, P={precision}, charts={dict(sorted(census.items()))}, mean={mean}, "
          f"open contribution={open_contribution//2}, zero={zero}, "
          f"lower bound={open_contribution//2+zero}",flush=True)
    print(f"period modulus/order={period[:2]}, exact offsets=[{period[2]},{period[3]}]",flush=True)
    if (group,precision,cutoff)==(1,2,25):
        assert mean==F(993,440) and open_contribution//2==18965 and zero==1
    if (group,precision,cutoff)==(7,2,25):
        assert census=={54:2,55:70,56:16}
        assert mean==F(7273,132) and open_contribution//2==66118 and zero==27
        assert period==(7920,60,F(-241,264),F(65,264))
    if (group,precision,cutoff)==(7,3,25):
        assert census=={0:16,1:70,2:2}
        assert mean==F(119,132) and open_contribution//2==1082 and zero==1
        assert period==(7920,60,F(-65,264),F(241,264))
    if (group,precision,cutoff)==(7,2,26):
        assert census=={7:60,8:8,9:16,10:4}
        assert mean==F(5059,660) and open_contribution//2==9198 and zero==3
        assert period==(7920,60,F(-3037,1320),F(-571,1320))
    if (group,precision,cutoff)==(7,4,25):
        assert profile==[0]*len(profile) and zero==0


def exact_first_layer(cutoff):
    p, T = 7,7**5
    chart = PACKET["exact_chart"]()
    compact = chart[2]
    phase = list(PACKET["weights"](T,compact))

    def defect(theta, short, zero=False):
        matrix = PACKET["matrix"](theta,p,cutoff,chart,1,short,True,zero=zero)
        return PACKET["smith_layers"](matrix,p,1)[0]

    short = [defect(theta,True) for theta,_,_ in phase]
    full = [defect(theta,False) for theta,_,_ in phase]
    short_zero, full_zero = defect(F(0),True,True), defect(F(0),False,True)
    average_short = sum(value*width for value,(_,_,width) in zip(short,phase))
    average_full = sum(value*width for value,(_,_,width) in zip(full,phase))
    marks = [a-b for a,b in zip(short,full)]
    assert min(marks)>=0 and marks==marks[::-1]
    zero = short_zero-full_zero
    exact = zero+F(sum(mark*weight for mark,(_,weight,_) in zip(marks,phase)),2)
    mean = average_short-average_full
    period = periodic_offsets(p,compact,phase,marks,zero,mean)
    if cutoff==27:
        assert (average_short,average_full)==(F(131,165),F(17,132))
        assert exact==5589 and zero==0
        assert period==(7920,60,F(-1999,1320),F(767,1320))
    if cutoff==28:
        assert mean==F(17,44) and exact==3247 and zero==0
        assert period==(7920,60,F(-73,88),F(73,88))
    print(f"cutoff={cutoff}, exact first layer T={T}: {exact}, even zero={zero}, "
          f"coefficient={mean/2}, census={dict(sorted(Counter(marks).items()))}",flush=True)
    print(f"period modulus/order={period[:2]}, exact offsets=[{period[2]},{period[3]}]",flush=True)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--group",type=int,choices=(1,7),default=1)
    parser.add_argument("--precision",type=int,choices=(2,3,4),default=2)
    parser.add_argument("--upper-layer",action="store_true")
    parser.add_argument("--cutoff",type=int,choices=(25,26,27,28),default=25)
    parser.add_argument("--exact-first-layer",action="store_true")
    args = parser.parse_args()
    check_small()
    if args.exact_first_layer:
        if args.cutoff not in (27,28):
            parser.error("--exact-first-layer requires a cutoff of 27 or 28")
        exact_first_layer(args.cutoff)
    else:
        run(args.group,args.precision,args.upper_layer,args.cutoff)
