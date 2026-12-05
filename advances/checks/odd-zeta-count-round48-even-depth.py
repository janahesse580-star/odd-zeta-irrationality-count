"""Even-zero refinement of the exact modulo-49 degree threshold."""

from argparse import ArgumentParser
from fractions import Fraction as F
from functools import lru_cache
from math import comb, gcd
from pathlib import Path
from runpy import run_path

import numpy as np


R = run_path(str(Path(__file__).with_name("odd-zeta-count-round48-fractional-depth.py")))
P, MOD, RESERVE = R["P"], R["MOD"], R["RESERVE"]
EXAMPLES, CUTS, DEDUCTIONS = R["EXAMPLES"], R["CUTS"], R["DEDUCTIONS"]
FREE, DIRECTIONS, COMPACT = R["FREE"], R["DIRECTIONS"], R["COMPACT"]
EDGE = 2*RESERVE
ZERO_CHILDREN = [R["bisect_right"](CUTS,F(r,P))-1 for r in range((P+1)//2)]


@lru_cache(maxsize=None)
def bottom_even(n):
    lengths = [n-d for d in DEDUCTIONS]
    regular = [(k,j) for k,L in enumerate(lengths) for j in range(L-RESERVE)]
    ports = [(k,L+j) for k,L in enumerate(lengths) for j in range(-RESERVE,RESERVE)]
    kidx,jidx = np.array(regular+ports).T
    rows = []
    for d in COMPACT:
        weights = np.array([EXAMPLES["lift"](v,MOD) for v in DIRECTIONS[d]])[kidx]
        for s in range(1,d):
            if gcd(s,d)==1:
                vals = (EXAMPLES["values"](s,d,int(jidx.max()),MOD)
                        +EXAMPLES["values"](-s,d,int(jidx.max()),MOD))
                rows.append(weights*vals[jidx]%MOD)
    A = np.array(rows,dtype=np.int32)
    return R["smith_state"](A[:,:len(regular)],A[:,len(regular):])


@lru_cache(maxsize=None)
def reflection(length):
    # binom(-w-1,j) = (-1)^j sum_i binom(j,i) binom(w,i).
    offset = length+2*MOD-RESERVE
    refl = np.zeros((EDGE,EDGE),dtype=np.int64)
    for j in range(EDGE):
        degree = offset+j
        for i in range(j+1):
            refl[i,j] = (-1)**degree*comb(degree,j-i)%MOD
    return refl


@lru_cache(maxsize=None)
def join_even(nmod,gmod,digit,children):
    shift,part = divmod(digit-RESERVE,P)
    nvar = RESERVE+shift
    u = len(FREE)
    states = [R["state_rows"](c) for c in children]
    rows = sum(len(port) for port,_ in states)
    diagonal = []
    A = np.zeros((rows,u*(P*nvar+part)),dtype=np.int32)
    note = np.zeros((rows,u*EDGE),dtype=np.int32)
    row = 0
    for r,(ports,exponents) in enumerate(states):
        section = slice(row,row+len(ports))
        diagonal.extend(exponents)
        for k,d in enumerate(DEDUCTIONS):
            data = ports[:,k*EDGE:(k+1)*EDGE].astype(np.int64)
            base = k*(P*nvar+part)
            L = (nmod-d*gmod)%(2*MOD)
            Q,N,E = R["interface"](L%MOD,digit)
            copies = [(r,data)]
            if r:
                copies.append((P-r,data@reflection(L)%MOD))
            for pos,out in copies:
                direct = slice(base+pos*nvar,base+(pos+1)*nvar)
                A[section,direct] += out[:,:nvar]
                tail = out[:,nvar:]
                A[section,base:base+P*nvar] = (
                    A[section,base:base+P*nvar]+tail@Q[pos]
                )%MOD
                A[section,base+P*nvar:base+P*nvar+part] = (
                    A[section,base+P*nvar:base+P*nvar+part]+tail@N[pos]
                )%MOD
                note[section,k*EDGE:(k+1)*EDGE] = (
                    note[section,k*EDGE:(k+1)*EDGE]+tail@E[pos]
                )%MOD
        row += len(ports)
    D = np.diag([P**x%MOD for x in diagonal]).astype(np.int32)
    return R["smith_state"](np.column_stack([D,A%MOD]),note,
                            any(child[0] for child in children))


@lru_cache(maxsize=None)
def signed_at(h,n,j):
    if h==0:
        return R["bottom"](R["PHASES"][j],n)
    q,digit = divmod(n,P)
    children = tuple(signed_at(h-1,q,k) for k in R["CHILDREN"][j])
    return R["join"](q%MOD,P**(h-1)%MOD,digit,children)


@lru_cache(maxsize=None)
def even_at(h,n):
    if h==0:
        return bottom_even(n)
    q,digit = divmod(n,P)
    children = (even_at(h-1,q),*(signed_at(h-1,q,j) for j in ZERO_CHILDREN[1:]))
    return join_even(q%(2*MOD),P**(h-1)%(2*MOD),digit,children)


def window_search(steps):
    for h in range(1,steps+1):
        T = P**h
        low = (26*T-2)//2
        high = ((F(2221,84)*T).__floor__()-1)//2
        assert not R["killed"](even_at(h,2*low+1))
        assert R["killed"](even_at(h,2*high+1))
        while high-low>1:
            middle = (low+high)//2
            if R["killed"](even_at(h,2*middle+1)):
                high = middle
            else:
                low = middle
        expected = (((F(2221,84)*T).__floor__()-1)//2)-(3 if h==2 else 0)
        assert high==expected
        print(f"k={h} finite actual first square degree {high}, "
              f"physical cutoff ratio {F(2*high+1,T)}",flush=True)


def path(steps):
    offsets = tuple(range(-9,4))
    base,g = 27,1
    even = {j:bottom_even(base+j) for j in offsets}
    seen = {}
    for h in range(steps+1):
        if h:
            good = [j for j in offsets if (base+j)%2 and R["killed"](even[j])]
            e = min(good)
            if e-2 not in offsets:
                print(f"k={h}: threshold needs more than the tracked nine lower neighbors; "
                      f"even state at n={base+e} already killed",flush=True)
                break
            assert not R["killed"](even[e-2])
            assert e==(-6 if h==2 else 0)
            print(f"k={h}, n signed last bad {base}, even first good {base+e}, "
                  f"even shift {e}",flush=True)
        # The signed state cycle starts at h=4.
        if h>=4:
            key = (h%2,g%(2*MOD),base%(2*MOD),tuple(even.values()))
            if key in seen:
                assert (seen[key],h)==(4,6)
                print(f"certified even/signed state cycle {seen[key]}->{h}",flush=True)
                break
            seen[key] = h
        if h==steps:
            break
        target = (F(2221,84)*g*P).__floor__()
        eve = {}
        for d in offsets:
            shift,digit = divmod(target+d-P*base,P)
            sources = (even[shift],*(signed_at(h,base+shift,j) for j in ZERO_CHILDREN[1:]))
            eve[d] = join_even((base+shift)%(2*MOD),g%(2*MOD),digit,sources)
        even = eve
        base,g = target,g*P


def verify_direct():
    for n in (183,185):
        axes,jidx = np.array([(k,j) for k,d in enumerate(DEDUCTIONS)
                              for j in range(n-P*d)]).T
        rows = []
        for d in COMPACT:
            weights = np.array([EXAMPLES["lift"](v,MOD) for v in DIRECTIONS[d]])[axes]
            for s in range(1,P*d):
                if gcd(s,d)==1:
                    vals = (EXAMPLES["values"](s,d,int(jidx.max()),MOD)
                            +EXAMPLES["values"](-s,d,int(jidx.max()),MOD))
                    rows.append(weights*vals[jidx]%MOD)
        m = np.array(rows,dtype=np.int32)
        count = []
        for e in range(2):
            m,_,_=R["pivoted"](m,m[:,:0],P**(2-e))
            count.append(len(m))
            m //= P
        assert (count[-1]==0) == (n==185)
        print(f"direct even n={n}: {count}",flush=True)


if __name__=="__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--steps",type=int,default=9)
    parser.add_argument("--verify-direct",action="store_true")
    parser.add_argument("--window-search",action="store_true")
    args = parser.parse_args()
    if args.verify_direct:
        verify_direct()
    elif args.window_search:
        window_search(args.steps)
    else:
        path(args.steps)
