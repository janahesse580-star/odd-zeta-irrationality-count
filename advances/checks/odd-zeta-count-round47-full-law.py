"""Exact relative Smith laws from full and short packet image coordinates."""

from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from math import comb, gcd
from pathlib import Path
from runpy import run_path

import numpy as np


BASE = Path(__file__).resolve().parent
SECOND = run_path(str(BASE / "odd-zeta-count-round47-l26-exact-second.py"))
UNIONS, R46, R45 = SECOND["UNIONS"], SECOND["R46"], SECOND["R45"]
CHART, CUTS, EXAMPLES = SECOND["CHART"], SECOND["CUTS"], SECOND["EXAMPLES"]
bases = SECOND["bases"]
P, DIGITS, CAP, MODULUS = 7, 3, 25, 343
multiply = R45["product"]


def raw_columns():
    """Fine probes needed for coarse full-only Newton columns."""
    return [(k,j) for k,b in enumerate(bases(1)) if b<CAP
            for j in range(b,CAP+DIGITS-1)]


def bottom(a,b,reserve,extra,exact=False):
    assert exact
    directions,_,compact,_,_ = CHART
    regular = [(k,j) for k,d in enumerate(bases(1)) for j in range(d-reserve)]
    boundary = [(k,d+j) for k,d in enumerate(bases(1)) for j in range(-reserve,extra)]
    raw = raw_columns()
    kidx,jidx = np.array(regular+boundary+raw).T
    rows = []
    variable = []
    for d in compact:
        weights = np.array([EXAMPLES["lift"](x,MODULUS) for x in directions[d]])[kidx]
        first,last = -d-(d*b).__ceil__()+1,d-(d*a).__floor__()
        low,high = -d-d*a,d-d*b
        for s in range(first,last):
            if gcd(s,d)!=1:
                continue
            if s<low or s>high:
                variable.append((len(rows),d,s))
            v = EXAMPLES["values"](s,d,int(jidx.max()),MODULUS)
            rows.append(weights*v[jidx]%MODULUS)
    a = np.array(rows,dtype=np.int32)
    h,c = len(regular),len(regular+boundary)
    notes = np.zeros((len(a),len(variable)+len(raw)),dtype=np.int32)
    for i,(j,_,_) in enumerate(variable):
        notes[j,i] = 1
    notes[:,len(variable):] = a[:,c:]
    keys = tuple((d,s) for _,d,s in variable)+tuple((1,j) for j in range(len(raw)))
    return (*R46["quotient_with_rows"](a[:,:h],a[:,h:c],notes,MODULUS)[:3],keys)


def smith_embed(matrix,note):
    """Embed coker into a free mod-p^P module and project note columns."""
    m,s = matrix,note
    rows,history = [],[]
    for d in range(DIGITS):
        m,_,s,removed = R46["quotient_with_rows"](
            m,m[:,:0],s,P**(DIGITS-d),save=bool(d)
        )
        if d:
            rows.extend(P**(DIGITS-d)*(v%P**d) for v in removed)
        history.append(len(m))
        m //= P
    return sum(history),np.vstack([*rows,s]),tuple(history)


@lru_cache(maxsize=None)
def reverse_power(g,i):
    a = np.array([1],dtype=np.int64)
    poly = np.array([comb(g,j)%MODULUS for j in range(g)],dtype=np.int64)
    for _ in range(i):
        a = np.convolve(a,poly)[:g*DIGITS]%MODULUS
    return a


@lru_cache(maxsize=None)
def mahler_block(g,i,b):
    """Fine degree i and coarse block b, rows by fine residue."""
    a = reverse_power(g,i)
    result = np.zeros((g,g),dtype=np.int32)
    for r in range(g):
        vals = np.convolve(a,np.array([comb(r,j)%MODULUS for j in range(r+1)]))%MODULUS
        for u in range(g):
            j = g*(i-b)+r-u
            if 0<=j<len(vals):
                result[r,u] = vals[j]
    return result


def full_notes(notes,keys,group):
    lookup = {s:i for i,(d,s) in enumerate(keys) if d==1}
    raw_index = {label:i for i,label in enumerate(raw_columns())}
    pieces = []
    for k,start in enumerate(bases(1)):
        for b in range(start,CAP):
            fine = [lookup[group*raw_index[k,i]+r] for i in range(b,b+DIGITS)
                    for r in range(group)]
            W = np.vstack([mahler_block(group,i,b) for i in range(b,b+DIGITS)])
            pieces.append(multiply(notes[:,fine],W,MODULUS))
    return np.column_stack(pieces)


def even_full(full,group):
    sections = []
    offset = 0
    for b in bases(1):
        m = group*(CAP-b)
        if not m:
            continue
        degrees = list(range(group*b,group*CAP))
        reflection = np.eye(m,dtype=np.int32)
        for j,degree in enumerate(degrees):
            sign = -1 if degree%2 else 1
            for i,lower in enumerate(degrees[:j+1]):
                reflection[i,j] = (
                    int(reflection[i,j])+sign*(comb(degree-1,lower-1)%MODULUS)
                )%MODULUS
        sections.append(multiply(full[:,offset:offset+m],reflection,MODULUS))
        offset += m
    assert offset==full.shape[1]
    return np.column_stack(sections)


def degree_profile(boundary,full):
    tests = [smith_embed(P**j*full%MODULUS,boundary)[:2] for j in range(DIGITS)]
    # For zero marked matrix, length in the chosen free ambient is DIGITS*n.
    tests.append((DIGITS*len(boundary),boundary))
    return tests


def layers(profiles,remove):
    values = []
    for total,notes in profiles:
        selected = notes[:,remove]
        values.append(total-DIGITS*len(notes)+R46["coker_length"](selected))
    return tuple(b-a for a,b in zip(values,values[1:]))


def direct_law(theta,group,even=False):
    directions,_,compact,_,_ = CHART
    short = [(k,m) for k,b in enumerate(bases(group)) for m in range(b)]
    extra = [(k,m) for k,b in enumerate(bases(group)) for m in range(b,group*CAP)]
    kidx,jidx = np.array(short+extra).T
    rows = []
    for d in compact:
        weights = np.array([EXAMPLES["lift"](x,MODULUS) for x in directions[d]])[kidx]
        first = -d*group-(d*theta).__ceil__()+1
        for s in range(first,first+2*d*group):
            if gcd(s,d)!=1 or (even and s<=0):
                continue
            v = EXAMPLES["values"](s,d,int(jidx.max()),MODULUS)
            if even:
                v = v+EXAMPLES["values"](-s,d,int(jidx.max()),MODULUS)
            rows.append(weights*v[jidx]%MODULUS)
    a = np.array(rows,dtype=np.int32)
    _,full,_ = smith_embed(a[:,:len(short)],a[:,len(short):])
    return layers(degree_profile(full[:,:0],full),[])


def run(group,zero_only=False,window=P**5,charts=False):
    a,b = F(0),F(1,2)
    M,C,E,keys = R46["quotient"](a,b,group,0,0,True)
    assert C.shape[1]==0
    _,notes,short = smith_embed(M,E)
    coordinate = [i for i,(d,s) in enumerate(keys) if d!=1]
    R46["verify_keys"](a,b,group,[keys[j] for j in coordinate])
    print(f"group={group}, short absolute half-union {short}",flush=True)
    full = full_notes(notes,keys,group)
    retained = {col:i for i,col in enumerate(coordinate)}
    boundary = notes[:,coordinate]
    origin = [retained[j] for j in SECOND["dropped_at"](keys,coordinate,F(0),group)]
    zero = layers(degree_profile(boundary[:,origin],even_full(full,group)),list(range(len(origin))))
    print(f"even zero relative layers {zero}",flush=True)
    if zero_only:
        return zero
    profiles = degree_profile(boundary,full)
    W = window//group
    census,weights = Counter(),Counter()
    finite = list(zero)
    coefficient = [F(0)]*DIGITS
    for lo,hi in zip(CUTS,CUTS[1:]):
        if lo>=b:
            break
        theta = (lo+hi)/2
        remove = [retained[j] for j in SECOND["dropped_at"](keys,coordinate,theta,group)]
        numbers = layers(profiles,remove)
        assert all(a>=b>=0 for a,b in zip(numbers,numbers[1:]))
        if charts:
            print(f"{lo}..{hi}: {numbers}",flush=True)
        census[numbers] += 2
        weights[numbers] += 2*(hi-lo)
        n = UNIONS["count_points"](lo,hi,W)
        for j,value in enumerate(numbers):
            finite[j] += n*value
            coefficient[j] += (hi-lo)*value/group
    print(f"bilateral census {dict(census)}, interval weights {dict(weights)}",flush=True)
    print(f"asymptotic per-T {[str(x) for x in coefficient]}, T={window} exact {finite}",flush=True)
    return zero,census,weights,coefficient,finite


if __name__=="__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--cutoff",type=int,choices=(25,26),default=25)
    parser.add_argument("--group",type=int,choices=(7,49))
    parser.add_argument("--zero-only",action="store_true")
    parser.add_argument("--check-direct",action="store_true")
    parser.add_argument("--window-exponent",type=int,default=5)
    parser.add_argument("--charts",action="store_true")
    opts = parser.parse_args()
    CAP = opts.cutoff
    DIGITS = 3 if CAP==25 else 2
    MODULUS = P**DIGITS
    SECOND["initialize"](CAP,DIGITS)
    R46["quotient"].__wrapped__.__globals__["bottom"] = bottom
    assert opts.window_exponent>=1
    window = P**opts.window_exponent
    group = opts.group or min(window,P**(DIGITS-1))
    zero_only = opts.zero_only or window==group
    assert group>=P**(DIGITS-1) or zero_only
    result = run(group,zero_only,window,opts.charts)
    if opts.check_direct:
        assert group==7
        direct = direct_law(F(0),group,True)
        assert direct==(result if zero_only else result[0])
        print(f"direct unweighted zero check {direct}",flush=True)
    if not zero_only:
        fine,coefficient = (([76468,71589,4969],[F(91,20),F(4217,990),F(1171,3960)])
                            if CAP==25 else ([19806,16807],[F(1037,880),F(1)]))
        assert result[-2]==coefficient
        if window==P**5:
            assert result[-1]==fine
    elif group==7:
        assert result==((28,27,2) if CAP==25 else (8,7))
