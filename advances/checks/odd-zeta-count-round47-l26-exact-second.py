"""Exact relative L=26 second layer and L=25 third layer."""

from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as F
from math import gcd
from pathlib import Path
from runpy import run_path

import numpy as np


BASE = Path(__file__).resolve().parent
R46 = run_path(str(BASE / "odd-zeta-count-round46-l26-boundary.py"))
UNIONS, R45 = R46["UNIONS"], R46["R45"]
EXAMPLES, CHART, CUTS = R46["EXAMPLES"], R46["CHART"], R46["CUTS"]
P, DIGITS, MODULUS, CAP = 7, 2, 49, 26


def bases(group):
    _,free,_,own,_ = CHART
    totient = EXAMPLES["OLD"]["totient"]
    return [group*(CAP-2*totient(d) if d in own else CAP) for d in free]


def own_columns(group):
    return [(k,j) for k,b in enumerate(bases(group)) for j in range(b,group*CAP)]


def bottom(a,b,reserve,extra,exact=False):
    assert exact
    directions,_,compact,_,_ = CHART
    regular = [(k,j) for k,d in enumerate(bases(1)) for j in range(d-reserve)]
    boundary = [(k,d+j) for k,d in enumerate(bases(1)) for j in range(-reserve,extra)]
    marks = own_columns(1)
    kidx,jidx = np.array(regular+boundary+marks).T
    rows = []
    variable = []
    for d in compact:
        weights = np.array([EXAMPLES["lift"](x,MODULUS) for x in directions[d]])[kidx]
        start = -d-(d*b).__ceil__()+1
        end = d-(d*a).__floor__()
        lower,upper = -d-d*a,d-d*b
        for s in range(start,end):
            if gcd(s,d)!=1:
                continue
            if s<lower or s>upper:
                variable.append((len(rows),d,s))
            values = EXAMPLES["values"](s,d,int(jidx.max()),MODULUS)
            rows.append(weights*values[jidx]%MODULUS)
    m = np.array(rows,dtype=np.int32)
    h,c = len(regular),len(regular+boundary)
    notes = np.zeros((len(m),len(variable)+len(marks)),dtype=np.int32)
    for j,(i,_,_) in enumerate(variable):
        notes[i,j] = 1
    notes[:,len(variable):] = P**(DIGITS-1)*m[:,c:]%MODULUS
    keys = tuple((d,s) for _,d,s in variable)+tuple((1,j) for j in range(len(marks)))
    return (*R46["quotient_with_rows"](m[:,:h],m[:,h:c],notes,MODULUS)[:3],keys)


def direct(theta,group,even=False):
    dirs,_,compact,_,_ = CHART
    ordinary = [(k,j) for k,b in enumerate(bases(group)) for j in range(b)]
    marks = own_columns(group)
    kidx,jidx = np.array(ordinary+marks).T
    M = []
    nodes = []
    for d in compact:
        weights = np.array([EXAMPLES["lift"](x,MODULUS) for x in dirs[d]])[kidx]
        start = -group*d-(d*theta).__ceil__()+1
        for s in range(start,start+2*group*d):
            if gcd(s,d)!=1 or (even and s<=0):
                continue
            vals = EXAMPLES["values"](s,d,int(jidx.max()),MODULUS)
            if even:
                vals = vals+EXAMPLES["values"](-s,d,int(jidx.max()),MODULUS)
            M.append(weights*vals[jidx]%MODULUS)
            nodes.append((d,s))
    a = np.array(M,dtype=np.int32)
    return a[:,:len(ordinary)],P**(DIGITS-1)*a[:,len(ordinary):]%MODULUS


def direct_mark(theta,group,even=False):
    A,mark = direct(theta,group,even)
    return R46["coker_length"](A)-R46["coker_length"](np.column_stack([A,mark]))


def union(a,b,group):
    M,boundary,note,keys = R46["quotient"](a,b,group,0,0,True)
    assert boundary.shape[1]==0
    coordinate = [j for j,(d,s) in enumerate(keys) if d!=1]
    full = [j for j,(d,s) in enumerate(keys) if d==1]
    R46["verify_keys"](a,b,group,[keys[j] for j in coordinate])
    assert len(full)==group*len(own_columns(1))
    assert not np.any(note[:,full]%(P**(DIGITS-1)))
    assert not np.any(M%P)
    history = [len(M)]
    saved = []
    tail,surviving = M,note
    for digit in range(1,DIGITS):
        tail,_,surviving,removed = R46["quotient_with_rows"](
            tail//P,tail[:,:0],surviving,P**(DIGITS-digit),save=True
        )
        saved.extend(P**(DIGITS-digit)*(v%P**digit) for v in removed)
        history.append(len(tail))
    mixed = np.vstack([*saved,surviving])
    assert len(mixed)==len(M)
    return mixed,keys,coordinate,full,tuple(history)


def dropped_at(keys,coordinate,theta,group):
    return [j for j in coordinate if not
            -group*keys[j][0]-keys[j][0]*theta < keys[j][1] <
            group*keys[j][0]-keys[j][0]*theta]


def even_marks(notes,keys,full,group):
    lookup = {keys[c][1]:c for c in full}
    mark_degrees = own_columns(1)
    positions = {label:i for i,label in enumerate(mark_degrees)}
    reflected = np.zeros((len(notes),len(full)),dtype=np.int32)
    binomial = EXAMPLES["values"]
    for number,column in enumerate(full):
        j,r = divmod(keys[column][1],group)
        k,degree = mark_degrees[j]
        target = (-r)%group
        values = [int(binomial(-w-int(r!=0),1,degree,P)[degree])
                  for w in range(degree+1)]
        reflected[:,number] = notes[:,column]
        for i in range(degree+1):
            if (k,i) in positions:
                source = lookup[group*positions[k,i]+target]
                reflected[:,number] += values[0]*notes[:,source]
            values = [(b-a)%P for a,b in zip(values,values[1:])]
    return reflected%MODULUS


def run(group):
    a,b = F(0),F(1,2)
    eye,keys,coordinate,full,hist = union(a,b,group)
    print(f"group={group}, union short absolute profile {hist}, "
          f"boundary rows={len(coordinate)}, full marks={len(full)}",flush=True)
    origin = dropped_at(keys,coordinate,F(0),group)
    marks = even_marks(eye,keys,full,group)
    zero = R46["coker_length"](eye[:,origin])-R46["coker_length"](
        np.column_stack([eye[:,origin],marks]))
    if group<=7:
        assert zero==direct_mark(F(0),group,True)
    print(f"even zero mark {zero}",flush=True)
    census,measure = Counter(),Counter()
    finite = zero
    coefficient = F(0)
    W = 7**5//group
    for lo,hi in zip(CUTS,CUTS[1:]):
        if lo>=b:
            break
        theta = (lo+hi)/2
        dropped = dropped_at(keys,coordinate,theta,group)
        value = R46["coker_length"](eye[:,dropped])-R46["coker_length"](eye[:,dropped+full])
        assert value>=0
        if group<=7 and (lo,hi) in ((F(0),F(1,24)),(F(1,3),F(7,20))):
            expected = direct_mark(theta,group)
            assert expected==value,(theta,expected,value)
        census[value] += 2
        measure[value] += 2*(hi-lo)
        coefficient += (hi-lo)*value
        finite += UNIONS["count_points"](lo,hi,W)*value
    print(f"bidirectional chart census {dict(census)}, lengths by mark {dict(measure)}")
    print(f"coefficient per coarse W {coefficient}, coefficient per T {coefficient/group}, "
          f"T=7^5 N{DIGITS}={finite}",flush=True)
    return zero,census,measure,coefficient,finite


def initialize(cap=26,precision=2):
    global CAP,DIGITS,MODULUS
    CAP,DIGITS,MODULUS = cap,precision,P**precision
    UNIONS["initialize"]()
    qg = R46["quotient"].__wrapped__.__globals__
    qg.update(DIGITS=DIGITS,MODULUS=MODULUS,bottom=bottom,bases=bases)
    q45 = R45["quotient"].__wrapped__.__globals__
    q45.update(P_DIGITS=DIGITS,MODULUS=MODULUS)


if __name__=="__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--group",type=int,choices=(7,49))
    parser.add_argument("--cutoff",type=int,choices=(25,26),default=26)
    parser.add_argument("--precision",type=int,choices=(2,3),default=2)
    parser.add_argument("--zero-only",action="store_true")
    opts = parser.parse_args()
    initialize(opts.cutoff,opts.precision)
    g = opts.group or P**(DIGITS-1)
    assert (CAP,DIGITS) in ((25,3),(26,2))
    if opts.zero_only:
        assert g==7
        z = direct_mark(F(0),g,True)
        assert z==(7 if CAP==26 else 2)
        print(f"cutoff={CAP} even whole-window mark for T=7: {z}")
        raise SystemExit
    assert g >= P**(DIGITS-1)
    result = run(g)
    if (CAP,DIGITS,g)==(26,2,7):
        assert result==(7,{14:88},{14:F(1)},F(7),16807)
    if (CAP,DIGITS,g)==(25,3,49):
        histogram = {31:2,30:40,29:16,28:8,27:22}
        lengths = {31:F(1,12),30:F(389,990),29:F(317,1980),28:F(97,660),27:F(13,60)}
        assert result==(14,histogram,lengths,F(57379,3960),4969)
