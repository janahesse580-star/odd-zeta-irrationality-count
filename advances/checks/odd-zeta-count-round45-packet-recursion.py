"""Recursive coarse-disc Smith projection, without full fine-node matrices."""

from argparse import ArgumentParser
from bisect import bisect_right
from fractions import Fraction as F
from functools import lru_cache
from math import gcd
from pathlib import Path
from runpy import run_path

import numpy as np


D = run_path(str(Path(__file__).with_name("odd-zeta-count-round45-packet-fourth.py")))
EXAMPLES = D["EXAMPLES"]
CHART, CUTS = D["CHART"], D["BRACKETS"]
P, P_DIGITS, MODULUS = D["P"], D["PRECISION"], D["MODULUS"]


def product(a,b,q):
    # Every factor and all partial sums are nonnegative integer values < 2^53.
    assert a.shape[1]*(q-1)**2 < 2**53
    return (a.astype(np.float64)@b.astype(np.float64) % q).astype(np.int32)


def pivot_panel(matrix):
    rows, columns = matrix.shape
    for left in range(0,columns,64):
        a = (matrix[:,left:left+64]%P).astype(np.int16)
        names = np.arange(rows)
        pivots = []
        for col in range(a.shape[1]):
            r = len(pivots)
            candidates = np.flatnonzero(a[r:,col])
            if not candidates.size:
                continue
            pick = r+int(candidates[0])
            a[[r,pick]],names[[r,pick]] = a[[pick,r]].copy(),names[[pick,r]].copy()
            weights = a[r+1:,col]*pow(int(a[r,col]),-1,P)%P
            a[r+1:,col:] = (a[r+1:,col:] - weights[:,None]*a[r,col:])%P
            pivots.append(left+col)
            if len(pivots)==rows:
                break
        if pivots:
            return names[:len(pivots)],np.array(pivots)
    return np.empty(0,dtype=np.int64),np.empty(0,dtype=np.int64)


def block_inverse(a,q):
    n = len(a)
    m = np.column_stack((a,np.eye(n,dtype=np.int32)))
    for j in range(n):
        pivot = next(i for i in range(j,n) if m[i,j]%P)
        m[[j,pivot]] = m[[pivot,j]]
        m[j] = m[j]*pow(int(m[j,j]),-1,q)%q
        w = m[:,j].copy()
        w[j] = 0
        m = (m - w[:,None]*m[j])%q
    return m[:,n:]


def complementary(size,selected):
    keep = np.ones(size,dtype=bool)
    keep[selected] = False
    return np.flatnonzero(keep)


def field_kernel(a):
    a,pivots = EXAMPLES["OLD"]["row_reduce"](a,P)
    free = complementary(a.shape[1],pivots)
    result = np.zeros((len(free),a.shape[1]),dtype=np.int32)
    result[np.arange(len(free)),free] = 1
    result[:,pivots] = -a[:len(pivots),free].T%P
    return result


def block_quotient(m,cross,marks,q,adjoint=False):
    while m.size:
        rows,cols = pivot_panel(m)
        if not len(rows):
            break
        rs,cs = complementary(m.shape[0],rows),complementary(m.shape[1],cols)
        inv = block_inverse(m[np.ix_(rows,cols)],q)
        projector = product(m[np.ix_(rs,cols)],inv,q)
        corner = m[np.ix_(rs,cs)]
        m = (corner-product(projector,m[np.ix_(rows,cs)],q))%q
        cross = (cross[rs]-product(projector,cross[rows],q))%q
        if not adjoint:
            marks = (marks[rs]-product(projector%P,marks[rows],P))%P
        else:
            remainder = marks[:,rs]
            equations = (marks[:,rows]+product(remainder,projector%P,P))%P
            marks = product(field_kernel(equations.T),remainder,P)
    assert not np.any(m%P)
    return m,cross,marks


def bases(group):
    _,free,_,own,_ = CHART
    return [group*(25-2*EXAMPLES["OLD"]["totient"](d) if d in own else 25) for d in free]


def bottom(theta,reserve,extra):
    directions,free,compact,own,_ = CHART
    c = bases(1)
    regular = [(k,j) for k,b in enumerate(c) for j in range(b-reserve)]
    cross = [(k,b+j) for k,b in enumerate(c) for j in range(-reserve,extra)]
    marks = [(k,j) for k,b in enumerate(c) for j in range(b,25)]
    kidx,jidx = np.array(regular+cross+marks).T
    rows = []
    for d in compact:
        weights = np.array([EXAMPLES["lift"](x,MODULUS) for x in directions[d]])[kidx]
        ceil = (d*theta.numerator+theta.denominator-1)//theta.denominator
        start = -d-ceil+1
        for s in range(start,start+2*d):
            if gcd(s,d)==1:
                v = EXAMPLES["values"](s,d,int(jidx.max()),MODULUS)
                rows.append(weights*v[jidx]%MODULUS)
    a = np.array(rows,dtype=np.int32)
    h,z = len(regular),len(regular)+len(cross)
    return block_quotient(a[:,:h],a[:,h:z],a[:,z:]%P,MODULUS)


@lru_cache(maxsize=None)
def child_late_interface(L,reserve,extra):
    """Output Q[L-4..L+3] from free Q[L-4..L-2] and late parent S."""
    first, out_first = L-P_DIGITS,L-1
    src = []
    for i in range(first,out_first):
        rhs = np.zeros((P,P*(P_DIGITS-1)),dtype=np.int64)
        rhs[np.arange(P),(P_DIGITS-1)*np.arange(P)+i-first] = 1
        for b,a in zip(range(first,i),src):
            rhs -= D["mahler_block"](i,b)@a
        src.append(D["unit_inverse"](D["mahler_block"](i,i))@rhs%MODULUS)
    coupling = np.zeros((P,P_DIGITS+1,P*(P_DIGITS-1)),dtype=np.int64)
    regular_S = np.zeros((P,P_DIGITS+1,P-reserve),dtype=np.int64)
    external_S = np.zeros((P,P_DIGITS+1,reserve+extra),dtype=np.int64)
    for i in range(out_first,L+P_DIGITS):
        j = i-out_first
        for b,a in zip(range(first,out_first),src):
            coupling[:,j] += D["mahler_block"](i,b)@a
        block = D["mahler_block"](i,L-1)
        regular_S[:,j] = block[:,:P-reserve]
        external_S[:,j,:reserve] = block[:,P-reserve:]
        external_S[:,j,reserve:] = D["mahler_block"](i,L)[:,:extra]
    return coupling%MODULUS,regular_S,external_S


@lru_cache(maxsize=None)
def quotient(theta,group,reserve,extra,adjoint=False):
    if group==1:
        a,b,c = bottom(theta,reserve,extra)
        return a,b,field_kernel(c.T) if adjoint else c
    child_group = group//P
    data = []
    for r in range(P):
        point = (r+theta)/P
        k = bisect_right(CUTS,point)
        phase = point if point==CUTS[k-1] else (CUTS[k-1]+CUTS[k])/2
        data.append(quotient(phase,child_group,P_DIGITS,P_DIGITS,adjoint))
    c = bases(child_group)
    n = len(c)
    crows = sum(len(B) for B,_,_ in data)
    ccols = sum(B.shape[1] for B,_,_ in data)
    mcols = sum(M.shape[0 if adjoint else 1] for _,_,M in data)
    qcols = n*(P_DIGITS-1)
    latebase = ccols+P*qcols
    regular = np.zeros((crows,latebase+n*(P-reserve)),dtype=np.int32)
    external = np.zeros((crows,n*(reserve+extra)),dtype=np.int32)
    marks = np.zeros((mcols,crows) if adjoint else (crows,mcols),dtype=np.int32)
    row=col=mark=0
    for r,(B,C,M) in enumerate(data):
        s = slice(row,row+len(B))
        regular[s,col:col+B.shape[1]] = B
        if adjoint:
            marks[mark:mark+len(M),s] = M
            mark += len(M)
        else:
            marks[s,mark:mark+M.shape[1]] = M
            mark += M.shape[1]
        for k,L in enumerate(c):
            Cp = C[:,k*2*P_DIGITS:(k+1)*2*P_DIGITS].astype(np.int64)
            qstart = ccols+r*qcols+k*(P_DIGITS-1)
            regular[s,qstart:qstart+P_DIGITS-1] = Cp[:,:P_DIGITS-1]
            E = Cp[:,P_DIGITS-1:]
            a,b,d = child_late_interface(L,reserve,extra)
            q = [ccols+r2*qcols+k*(P_DIGITS-1)+j
                 for r2 in range(P) for j in range(P_DIGITS-1)]
            regular[s,q] = (regular[s,q]+E@a[r])%MODULUS
            regular[s,latebase+k*(P-reserve):latebase+(k+1)*(P-reserve)] = E@b[r]%MODULUS
            external[s,k*(reserve+extra):(k+1)*(reserve+extra)] = E@d[r]%MODULUS
        row += len(B)
        col += B.shape[1]
    return block_quotient(regular,external,marks,MODULUS,adjoint)


def marked_profile(theta,group,verbose=True,adjoint=False):
    M,C,marks = quotient(theta,group,0,P_DIGITS-1,adjoint)
    weights = np.tile(P**np.arange(1,P_DIGITS),len(bases(group)))
    m = np.column_stack([M,C*weights%MODULUS]).astype(np.int32)
    outer,marked = [],[]
    if verbose:
        print(f"g={group}, theta={theta}: unit-quotient input {m.shape}",flush=True)
    for digit in range(P_DIGITS):
        q = P**(P_DIGITS-digit)
        m, _, marks = block_quotient(m,m[:,:0],marks,q,adjoint)
        outer.append(len(m))
        if digit==P_DIGITS-1:
            if adjoint:
                marked = outer[:-1]+[len(marks)]
            else:
                z = np.column_stack([m,marks])
                z, _, _ = block_quotient(z,z[:,:0],z[:,:0],P)
                marked = outer[:-1]+[len(z)]
        m //= P
    if verbose:
        print(f"outer={outer}, marked={marked}, fourth mark={outer[-1]-marked[-1]}",flush=True)
    return outer,marked


def inner_profile(theta,group):
    M,C,_ = quotient(theta,group,P_DIGITS-1,0,True)
    weights = np.tile(P**np.arange(1,P_DIGITS),len(bases(group)))
    m = np.column_stack([M,C*weights%MODULUS]).astype(np.int32)
    profile = []
    for digit in range(P_DIGITS):
        q = P**(P_DIGITS-digit)
        m, _, _ = block_quotient(m,m[:,:0],m[:,:0],q)
        profile.append(len(m))
        m //= P
    return profile


if __name__=="__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--theta",type=F,default=F(1,48))
    parser.add_argument("--group",type=int,choices=(7,49,343),default=7)
    parser.add_argument("--scan",action="store_true")
    parser.add_argument("--adjoint",action="store_true")
    parser.add_argument("--inner",action="store_true")
    opts = parser.parse_args()
    if opts.inner and opts.scan:
        zero = inner_profile(F(0),opts.group)
        print(f"signed zero inner {zero}",flush=True)
        count,maximum,coefficient = 0,0,F(0)
        for a,b in zip(CUTS,CUTS[1:]):
            if a>=F(1,2):
                break
            profile = inner_profile((a+b)/2,opts.group)
            maximum = max(maximum,profile[-1])
            coefficient += (b-a)*profile[-1]
            count += 2
            if profile[-1]:
                print(f"nonzero inner fourth {a}..{b}: {profile}",flush=True)
        print(f"scanned {count} open inner charts, fourth maximum {maximum}, coefficient {coefficient}")
        raise SystemExit
    if opts.inner:
        print(f"inner g={opts.group}, theta={opts.theta}: {inner_profile(opts.theta,opts.group)}")
        raise SystemExit
    if opts.scan:
        count = 0
        coefficient = F(0)
        maximum = 0
        for a,b in zip(CUTS,CUTS[1:]):
            if a>=F(1,2):
                break
            outer,marked = marked_profile((a+b)/2,opts.group,verbose=False,adjoint=opts.adjoint)
            delta = outer[-1]-marked[-1]
            maximum = max(maximum,outer[-1])
            coefficient += (b-a)*delta
            count += 2
            if delta:
                print(f"positive {a}..{b}: outer {outer}, marked {marked}",flush=True)
        print(f"scanned {count} open charts, outer fourth maximum {maximum}, weighted marks {coefficient}")
        raise SystemExit
    result = marked_profile(opts.theta,opts.group,adjoint=opts.adjoint)
    if opts.theta==F(1,48) and opts.group in (7,49):
        target = [63,56,2,0] if opts.group==7 else [445,434,20,0]
        assert result==(target,target)
