"""Exact grouped fourth projection using only the small Mahler boundary."""

from argparse import ArgumentParser
from bisect import bisect_right
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from math import comb, gcd
from pathlib import Path
from runpy import run_path

import numpy as np


BASE = Path(__file__).resolve().parent
R44 = run_path(str(BASE / "odd-zeta-count-round44-fourth-projection.py"))
EXAMPLES = R44["EXAMPLES"]
P = 7
PRECISION = 4
MODULUS = P**PRECISION
TAIL = PRECISION-1
CHART = EXAMPLES["exact_chart"]()
BRACKETS = sorted({F(0),F(1)} | {F(a,d) for d in CHART[2]
                                for a in range(1,d) if gcd(a,d)==1})


@lru_cache(maxsize=None)
def reversed_power(power):
    # Coefficients below the leading term of ((1+t)^7 - 1)^power.
    a = np.array([1],dtype=np.int64)
    b = np.array([comb(P,j) for j in range(P)],dtype=np.int64)
    for _ in range(power):
        a = np.convolve(a,b)[:P*(TAIL+1)]%MODULUS
    return a


@lru_cache(maxsize=None)
def mahler_block(i,b):
    out = np.zeros((P,P),dtype=np.int64)
    a = reversed_power(i)
    for r in range(P):
        c = np.convolve(a,np.array([comb(r,j) for j in range(r+1)]))%MODULUS
        for u in range(P):
            j = P*(i-b)+r-u
            if 0<=j<len(c):
                out[r,u] = c[j]
    return out


def unit_inverse(matrix):
    n = len(matrix)
    a = np.column_stack([matrix,np.eye(n,dtype=np.int64)])%MODULUS
    for j in range(n):
        pivot = next(i for i in range(j,n) if a[i,j]%P)
        a[[j,pivot]] = a[[pivot,j]]
        a[j] = a[j]*pow(int(a[j,j]),-1,MODULUS)%MODULUS
        c = a[:,j].copy()
        c[j] = 0
        a = (a-c[:,None]*a[j])%MODULUS
    return a[:,n:]


@lru_cache(maxsize=None)
def boundary(base):
    """Translate late prescribed child coefficients to all child tails."""
    first = base-TAIL
    source = []
    for i in range(first,base):
        v = np.zeros((P,P*TAIL),dtype=np.int64)
        # Late inputs initially ordered by child residue r, then by degree.
        v[np.arange(P),TAIL*np.arange(P)+i-first] = 1
        for b,a in zip(range(first,i),source):
            v -= mahler_block(i,b)@a
        source.append(unit_inverse(mahler_block(i,i))@v%MODULUS)
    derived = np.zeros((P,TAIL,P*TAIL),dtype=np.int64)
    extra = np.zeros((P,TAIL,TAIL),dtype=np.int64)
    for i in range(base,base+TAIL):
        for b,a in zip(range(first,base),source):
            derived[:,i-base] += mahler_block(i,b)@a
        extra[:,i-base] = mahler_block(i,base)[:,:TAIL]*(P**np.arange(1,TAIL+1))
    derived %= MODULUS
    extra %= MODULUS
    for j in range(TAIL):
        assert not np.any(derived[:,j]%(P**(j+1)))
        assert not np.any(extra[:,j]%(P**(j+1)))
    return derived,extra


def verify_blocks():
    checked = 0
    for base in (13,25,91,175,637,1225):
        for i in range(base-4,base+4):
            for b in range(base-4,base+1):
                actual = mahler_block(i,b)
                for r in range(P):
                    for u in range(P):
                        m = P*b+u
                        start = max(0,(m-r+P-1)//P)
                        value = sum(
                            (-1)**(i-k)*comb(i,k)*comb(P*k+r,m)
                            for k in range(start,i+1)
                        )
                        assert actual[r,u]==value%MODULUS
                        checked += 1
    print(f"Independently checked {checked} exact Mahler block entries.")


def child_columns(theta,group,chart):
    directions,free,compact,own,_ = chart
    bases = [group*(25-2*EXAMPLES["OLD"]["totient"](d) if d in own else 25)
             for d in free]
    regular = [(k,j) for k,b in enumerate(bases) for j in range(b-TAIL)]
    late = [(k,b-TAIL+j) for k,b in enumerate(bases) for j in range(TAIL)]
    high = [(k,b+j) for k,b in enumerate(bases) for j in range(TAIL)]
    marks = [(k,j) for k,b in enumerate(bases) for j in range(b,25*group)]
    kidx,jidx = np.array(regular+late+high+marks).T
    rows = []
    for d in compact:
        z = np.array([EXAMPLES["lift"](a,MODULUS) for a in directions[d]])[kidx]
        ceil = (d*theta.numerator+theta.denominator-1)//theta.denominator
        first = -d*group-ceil+1
        for s in range(first,first+2*d*group):
            if gcd(s,d)==1:
                f = EXAMPLES["values"](s,d,int(jidx.max()),MODULUS)
                rows.append(z*f[jidx]%MODULUS)
    rows = np.array(rows,dtype=np.int32)
    end_reg = len(regular)
    end_cross = end_reg+len(late)+len(high)
    return bases,rows[:,:end_reg],rows[:,end_reg:end_cross],rows[:,end_cross:]%P


def local_quotient(m, cross, marks):
    """Eliminate the fully local unit pivots, keeping other row data."""
    row = 0
    skip = []
    for j in range(m.shape[1]):
        eligible = np.flatnonzero(m[row:,j]%P)
        if not eligible.size:
            skip.append(j)
            continue
        i = row+int(eligible[0])
        for a in (m,cross,marks):
            a[[row,i]] = a[[i,row]]
        unit = pow(int(m[row,j]),-1,MODULUS)
        c = m[row+1:,j]*unit%MODULUS
        m[row+1:,j:] = (m[row+1:,j:]-c[:,None]*m[row,j:])%MODULUS
        if skip:
            m[row+1:,skip] = (m[row+1:,skip]-c[:,None]*m[row,skip])%MODULUS
        cross[row+1:] = (cross[row+1:]-c[:,None]*cross[row])%MODULUS
        marks[row+1:] = (marks[row+1:]-(c%P)[:,None]*marks[row])%P
        row += 1
        if row==len(m):
            break
    assert not np.any(m[row:,skip]%P)
    return m[row:,skip],cross[row:].copy(),marks[row:].copy()


@lru_cache(maxsize=None)
def child_quotient(phase,group):
    _, B, C, M = child_columns(phase,group,CHART)
    return local_quotient(B,C,M)


def reduced_packet(theta,group):
    _,free,_,own,_ = CHART
    bases = [group*(25-2*EXAMPLES["OLD"]["totient"](d) if d in own else 25)
             for d in free]
    data = []
    for r in range(P):
        endpoint = (r+theta)/P
        k = bisect_right(BRACKETS,endpoint)
        phase = endpoint if endpoint==BRACKETS[k-1] else (BRACKETS[k]+BRACKETS[k-1])/2
        data.append(child_quotient(phase,group))
    rr = sum(len(B) for B,_,_ in data)
    cc = sum(B.shape[1] for B,_,_ in data)
    mm = sum(M.shape[1] for _,_,M in data)
    a = len(bases)*TAIL
    reduced = np.zeros((rr,cc+(P+1)*a),dtype=np.int32)
    marks = np.zeros((rr,mm),dtype=np.int32)
    row=col=mark=0
    for r,(B,C,M) in enumerate(data):
        s = slice(row,row+len(B))
        reduced[s,col:col+B.shape[1]] = B
        marks[s,mark:mark+M.shape[1]] = M
        reduced[s,cc+r*a:cc+(r+1)*a] = C[:,:a]
        for k,b in enumerate(bases):
            derived,extra = boundary(b)
            E = C[:,a+k*TAIL:a+(k+1)*TAIL].astype(np.int64)
            q = [cc+child*a+k*TAIL+j for child in range(P) for j in range(TAIL)]
            reduced[s,q] = (reduced[s,q]+E@derived[r])%MODULUS
            reduced[s,cc+P*a+k*TAIL:cc+P*a+(k+1)*TAIL] = E@extra[r]%MODULUS
        row += len(B)
        col += B.shape[1]
        mark += M.shape[1]
    return reduced,marks


def run(theta,group,reference):
    M,marks = reduced_packet(theta,group)
    print(f"theta={theta}, packet={P*group}, reduced {M.shape}",flush=True)
    actual = R44["marked_profile"](M,marks,P,PRECISION)
    if reference:
        chart = EXAMPLES["exact_chart"]()
        compact_group = P*group
        O = EXAMPLES["matrix"](theta,P,25,chart,PRECISION,True,True,group=compact_group)
        F1 = EXAMPLES["matrix"](theta,P,25,chart,1,False,True,group=compact_group)
        _,free,_,own,_ = chart
        indexes = [compact_group*25*k+j for k,d in enumerate(free) if d in own
                   for j in range(compact_group*(25-2*EXAMPLES["OLD"]["totient"](d)),
                                  compact_group*25)]
        expect = R44["marked_profile"](O,F1[:,indexes],P,PRECISION)
        assert actual==expect
    a,b = actual
    print(f"outer={a}, marked={b}, fourth mark={a[-1]-b[-1]}",flush=True)
    return actual


def scan():
    histogram = Counter()
    weighted = F(0)
    for a,b in zip(BRACKETS,BRACKETS[1:]):
        if a>=F(1,2):
            break
        M,marks = reduced_packet((a+b)/2,1)
        outer, marked = R44["marked_profile"](M,marks,P,PRECISION)
        delta = outer[-1]-marked[-1]
        histogram[outer[-1],delta] += 2
        weighted += (b-a)*delta
        if delta:
            print("positive",a,b,outer,marked,flush=True)
    print(f"seven-disc bilateral census {dict(histogram)}, marked coefficient {weighted}",flush=True)


if __name__=="__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--theta",type=F,default=F(1,48))
    parser.add_argument("--child",type=int,choices=(1,7),default=1)
    parser.add_argument("--reference",action="store_true")
    parser.add_argument("--scan",action="store_true")
    parser.add_argument("--verify-blocks",action="store_true")
    args = parser.parse_args()
    if args.verify_blocks:
        verify_blocks()
    elif args.scan:
        scan()
    else:
        run(args.theta,args.child,args.reference)
