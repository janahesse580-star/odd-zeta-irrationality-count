"""Project the phase-dependent dropped observation rows into the union top."""

from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from math import gcd
from pathlib import Path
from runpy import run_path

import numpy as np


BASE = Path(__file__).resolve().parent
UNIONS = run_path(str(BASE / "odd-zeta-count-round46-l26-unions.py"))
PRIOR, R45 = UNIONS["PRIOR"], UNIONS["R45"]
CHART, CUTS = PRIOR["CHART"], PRIOR["CUTS"]
EXAMPLES = PRIOR["EXAMPLES"]
P, DIGITS, MODULUS = PRIOR["P"], PRIOR["DIGITS"], PRIOR["MODULUS"]
bases, canonical = PRIOR["bases"], PRIOR["canonical"]


def quotient_with_rows(m,cross,note,q,save=False):
    """Unit pivots of the scaled map, applying their integral lifts to rows."""
    eliminated = []
    while m.size:
        rr,cc = R45["pivot_panel"](m)
        if not len(rr):
            break
        rb = R45["complementary"](m.shape[0],rr)
        cb = R45["complementary"](m.shape[1],cc)
        multiply = R45["product"]
        inv = R45["block_inverse"](m[np.ix_(rr,cc)],q)
        route = multiply(m[np.ix_(rb,cc)],inv,q)
        m = (m[np.ix_(rb,cb)]-multiply(route,m[np.ix_(rr,cb)],q))%q
        cross = (cross[rb]-multiply(route,cross[rr],q))%q
        if save:
            eliminated.append(note[rr].copy())
        note = (note[rb]-multiply(route,note[rr],MODULUS))%MODULUS
    assert not np.any(m%P)
    return m,cross,note,eliminated


def bottom(a,b,reserve,extra,exact=False):
    directions,_,compact,_,_ = CHART
    regular = [(k,j) for k,d in enumerate(bases(1)) for j in range(d-reserve)]
    boundary = [(k,d+j) for k,d in enumerate(bases(1)) for j in range(-reserve,extra)]
    kidx,jidx = np.array(regular+boundary).T
    rows = []
    variable = []
    for d in compact:
        weights = np.array([EXAMPLES["lift"](x,MODULUS) for x in directions[d]])[kidx]
        start = -d-(d*b.numerator+b.denominator-1)//b.denominator+1
        end = d-d*a.numerator//a.denominator
        lower,upper = -d-d*a,d-d*b
        for s in range(start,end):
            if gcd(s,d)==1:
                if s<lower or s>upper:
                    variable.append((len(rows),d,s))
                vals = EXAMPLES["values"](s,d,int(jidx.max()),MODULUS)
                rows.append(weights*vals[jidx]%MODULUS)
    m = np.array(rows,dtype=np.int32)
    notes = np.zeros((len(m),len(variable)),dtype=np.int32)
    for j,(i,_,_) in enumerate(variable):
        notes[i,j] = 1
    h = len(regular)
    reduced = (quotient_with_rows(m[:,:h],m[:,h:],notes,MODULUS)[:3] if exact else
               R45["block_quotient"](m[:,:h],m[:,h:],notes,MODULUS))
    return (*reduced,
            tuple((d,s) for _,d,s in variable))


@lru_cache(maxsize=None)
def quotient(a,b,group,reserve,extra,exact=False):
    if group==1:
        return bottom(a,b,reserve,extra,exact)
    child_group = group//P
    data = [
        quotient(canonical((r+a)/P),canonical((r+b)/P),child_group,DIGITS,DIGITS,exact)
        for r in range(P)
    ]
    child_bases = bases(child_group)
    n = len(child_bases)
    rows = sum(len(B) for B,_,_,_ in data)
    columns = sum(B.shape[1] for B,_,_,_ in data)
    nmarks = sum(len(ids) for _,_,_,ids in data)
    nchild_free = n*(DIGITS-1)
    latebase = columns+P*nchild_free
    regular = np.zeros((rows,latebase+n*(P-reserve)),dtype=np.int32)
    external = np.zeros((rows,n*(reserve+extra)),dtype=np.int32)
    marked = np.zeros((rows,nmarks),dtype=np.int32)
    keys = []
    row=col=mark=0
    for r,(B,C,E0,ids) in enumerate(data):
        s = slice(row,row+len(B))
        regular[s,col:col+B.shape[1]] = B
        marked[s,mark:mark+len(ids)] = E0
        keys.extend((d,d*r+P*j) for d,j in ids)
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
        mark += len(ids)
    assert len(set(keys))==len(keys)
    reduced = (quotient_with_rows(regular,external,marked,MODULUS)[:3] if exact else
               R45["block_quotient"](regular,external,marked,MODULUS))
    return (*reduced,tuple(keys))


def verify_keys(a,b,group,keys):
    _,_,compact,_,_ = CHART
    direct = set()
    for d in compact:
        lo = -d*group - (b*d).__ceil__()+1
        hi = d*group - (a*d).__floor__()-1
        for s in range(lo,hi+1):
            if gcd(s,d)==1 and (s<-d*group-d*a or s>d*group-d*b):
                direct.add((d,s))
    assert direct==set(keys)


def profile(a,b,group,exact=False):
    M,C,E,keys = quotient(a,b,group,DIGITS-1,0,exact)
    verify_keys(a,b,group,keys)
    weights = np.tile(P**np.arange(1,DIGITS),len(bases(group)))
    m = np.column_stack([M,C*weights%MODULUS]).astype(np.int32)
    rank = []
    rows = []
    for digit in range(DIGITS):
        q = P**(DIGITS-digit)
        if exact:
            m,_,E,removed = quotient_with_rows(m,m[:,:0],E,q,save=bool(digit))
            if digit:
                rows.extend((D%P**digit)*(P**(DIGITS-digit)) for D in removed)
        else:
            m,_,E = R45["block_quotient"](m,m[:,:0],E,q)
        rank.append(len(m))
        m //= P
    if exact:
        rows.append(E)
        E = np.vstack(rows)
    return rank,E,keys


def coker_length(matrix):
    m = matrix.copy()
    length = 0
    for digit in range(DIGITS):
        q = P**(DIGITS-digit)
        m,_,_ = R45["block_quotient"](m,m[:,:0],m[:,:0],q)
        length += len(m)
        m //= P
    return length


def run(group,exact=False):
    a,b = F(0),F(1,2)
    history,top,keys = profile(a,b,group,exact)
    print(f"union profile {history}, variable boundary rows {len(keys)}",flush=True)
    if group==343:
        assert history==[890,743,2]
    count = Counter()
    bound = 0
    weight = F(0)
    for lo,hi in zip(CUTS,CUTS[1:]):
        if lo>=b:
            break
        theta = (lo+hi)/2
        removed = [j for j,(d,s) in enumerate(keys)
                   if not -group*d-d*theta < s < group*d-d*theta]
        if exact:
            probe = np.zeros((len(top),history[-1]),dtype=np.int32)
            if history[-1]:
                probe[-history[-1]:] = P**(DIGITS-1)*np.eye(history[-1],dtype=np.int32)
            reduced = top[:,removed]
            defect = coker_length(reduced)-coker_length(np.column_stack((reduced,probe)))
        else:
            pivot_count = len(EXAMPLES["OLD"]["row_reduce"](top[:,removed],P)[1])
            defect = history[-1]-pivot_count
        assert defect>=0
        count[defect] += 2
        weight += (hi-lo)*defect
        bound += UNIONS["count_points"](lo,hi,7**5//group)*defect
        if defect:
            print(f"{lo}..{hi}: remaining upper {defect}, dropped {len(removed)}",flush=True)
    print(f"bilateral upper census {dict(count)}, per coarse width coefficient {weight}, "
          f"T=7^5 contribution upper {bound}",flush=True)
    if exact:
        expected = {7:{1:72,0:16},49:{0:26,1:50,2:12},343:{0:88}}
        assert dict(count)==expected[group]
        assert len(keys)==86


def zeros():
    # For k=1 the signed zero may have more than its even summand.
    z = EXAMPLES["matrix"](F(0),P,PRIOR["CUTOFF"],CHART,DIGITS,True,False,
                            zero=True,group=7).astype(np.int32)
    profile = []
    for j in range(DIGITS):
        z,_,_ = R45["block_quotient"](z,z[:,:0],z[:,:0],P**(DIGITS-j))
        profile.append(len(z))
        z //= P
    assert profile==[14,9,0]
    print(f"even g=7 zero {profile}",flush=True)
    for g,target in ((49,[123,110,0]),(343,[854,700,0])):
        profile = PRIOR["inner"](F(0),g)
        assert profile==target
        print(f"signed g={g} zero {profile}",flush=True)


if __name__=="__main__":
    UNIONS["initialize"]()
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--group",type=int,choices=(7,49,343),default=343)
    parser.add_argument("--exact",action="store_true")
    parser.add_argument("--zeros",action="store_true")
    options = parser.parse_args()
    if options.zeros:
        zeros()
    else:
        run(options.group,options.exact)
