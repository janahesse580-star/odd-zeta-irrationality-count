"""Finite even-zero refinement of the mod-343 signed cutoff."""

from argparse import ArgumentParser
from bisect import bisect_right
from fractions import Fraction
from functools import lru_cache
from math import comb, gcd
import os
from pathlib import Path
from runpy import run_path

import numpy as np


HERE = Path(__file__).resolve().parent
os.environ['ZETA_ROUND49_RESERVE'] = '3'
D = run_path(str(HERE / 'odd-zeta-count-round49-hankel-dual.py'))
C = D['C']
P,PREC,MOD,R,U,WIDTH = (D[k] for k in ('P','PREC','MOD','R','U','WIDTH'))
E = run_path(str(HERE / 'odd-zeta-count-round48-even-depth.py'))
E['bottom_even'].__wrapped__.__globals__.update(R=C,P=P,MOD=MOD,RESERVE=R,EDGE=2*R,
                                                EXAMPLES=C['EXAMPLES'])
ZERO_CHILDREN = [bisect_right(C['CUTS'],Fraction(r,P))-1 for r in range((P+1)//2)]


@lru_cache(maxsize=None)
def reflection(length):
    offset = length+2*MOD-R
    rows = np.zeros((2*R,2*R),dtype=np.int64)
    for j in range(2*R):
        degree = offset+j
        for i in range(j+1):
            rows[i,j] = (-1)**degree*comb(degree,j-i)%MOD
    return rows


def mapped_even(nmod,gmod,digit,child_rows):
    shift,part = divmod(digit-R,P)
    nvar = R+shift
    regular,ports = [],[]
    for r,g in enumerate(child_rows):
        data = D['row_array'](g)
        keep = np.zeros((len(data),U*(P*nvar+part)),dtype=np.int32)
        side = np.zeros((len(data),WIDTH),dtype=np.int32)
        for k,deduction in enumerate(C['DEDUCTIONS']):
            piece = data[:,2*R*k:2*R*(k+1)]
            j = k*(P*nvar+part)
            lmod = (nmod-deduction*gmod)%(2*MOD)
            Q,N,E = C['interface'](lmod%D['PERIOD'],digit)
            copies = [(r,piece)]
            if r:
                copies.append((P-r,piece@reflection(lmod)%MOD))
            for pos,out in copies:
                tail = out[:,nvar:]
                keep[:,j:j+P*nvar] += tail @ Q[pos] % MOD
                keep[:,j+pos*nvar:j+(pos+1)*nvar] += out[:,:nvar]
                keep[:,j+P*nvar:j+P*nvar+part] += tail @ N[pos] % MOD
                side[:,2*R*k:2*R*(k+1)] += tail @ E[pos] % MOD
        regular.append(keep)
        ports.append(side)
    return D['project'](np.vstack(regular)%MOD,np.vstack(ports)%MOD)


@lru_cache(maxsize=None)
def join_even(nmod,gmod,digit,children):
    child_k,child_u,_ = zip(*children)
    len_k,(new_len_k,new_k) = mapped_even(nmod,gmod,digit,child_k)
    len_u,(new_len_u,new_u) = mapped_even(nmod,gmod,digit,child_u)
    old = sum(map(D['saved_length'],child_k))-sum(map(D['saved_length'],child_u))
    retained = old-len_k+len_u
    assert 0 <= new_len_k-new_len_u <= retained
    return (new_k,new_u,False) if retained == new_len_k-new_len_u else D['DEAD']


@lru_cache(maxsize=None)
def even_at(h,n):
    if h == 0:
        return D['base'](E['bottom_even'](n))
    q,digit = divmod(n,P)
    first = even_at(h-1,q)
    if first[2]:
        return D['DEAD']
    children = [first]
    for j in ZERO_CHILDREN[1:]:
        state = D['signed_at'](h-1,q,j)
        if state[2]:
            return D['DEAD']
        children.append(state)
    return join_even(q%(2*MOD),pow(P,h-1,2*MOD),digit,tuple(children))


def target(h,n):
    return D['killed'](even_at(h,n))


def cycle(start,period):
    lambda_num,lambda_den = 14011,539
    assert lambda_num*(P**period-1)*P**start%lambda_den==0

    def m(h):
        return lambda_num*P**h//lambda_den

    cutoffs = [m(h) for h in range(start,start+period+1)]
    increments = [v-P*u for u,v in zip(cutoffs,cutoffs[1:])]
    assert (cutoffs[-1]-cutoffs[0])%(2*MOD)==0
    assert (P**(start+period)-P**start)%(2*MOD)==0
    offsets = [{a,a-2} for a in (int(n%2==0) for n in cutoffs[:-1])]
    changed = True
    while changed:
        changed = False
        for i,d in enumerate(increments):
            old = len(offsets[i])
            followers = tuple(offsets[(i+1)%period])
            offsets[i].update((d+a)//P for a in followers)
            changed |= len(offsets[i]) != old
    for h in range(start):
        n = m(h) + int(m(h)%2==0) - 2*int(h==2)
        assert target(h,n) and not target(h,n-2), h
    for i,n in enumerate(cutoffs[:-1]):
        h = start+i
        first = n + int(n%2==0)
        assert target(h,first) and not target(h,first-2), h
    print(f'even cycle required offsets: {list(map(sorted,offsets))}',flush=True)
    end = start+period
    for a in sorted(offsets[0]):
        assert even_at(start,cutoffs[0]+a)==even_at(end,cutoffs[-1]+a), (a,'even')
        for j in range(len(C['PHASES'])):
            assert D['signed_at'](start,cutoffs[0]+a,j)==D['signed_at'](end,cutoffs[-1]+a,j), (a,j)
    print(f'certified finite even formula with state cycle from {start} to {end}',flush=True)


def direct(h,n):
    g = P**h
    assert g <= 7
    axes,degrees = np.array([(k,j) for k,d in enumerate(C['DEDUCTIONS'])
                             for j in range(n-g*d)]).T
    x = C['EXAMPLES']
    rows = []
    for d in C['COMPACT']:
        weight = np.array([x['lift'](v,MOD) for v in C['DIRECTIONS'][d]])[axes]
        for s in range(1,g*d):
            if gcd(s,d)==1:
                value = x['values'](s,d,int(degrees.max()),MOD)
                value = value + x['values'](-s,d,int(degrees.max()),MOD)
                rows.append(weight*value[degrees]%MOD)
    mat = np.array(rows,dtype=np.int32)
    for e in range(PREC):
        mat,_,_ = C['pivoted'](mat,mat[:,:0],P**(PREC-e))
        mat //= P
    assert target(h,n) == (len(mat)==0)
    print(f'direct {h=} {n=} {len(mat)} surviving third-layer factors',flush=True)


def main():
    parser = ArgumentParser()
    parser.add_argument('--target',nargs=2,type=int,action='append',default=[])
    parser.add_argument('--near',nargs=5,type=int,metavar='NUM DEN START STOP RADIUS')
    parser.add_argument('--cycle',nargs=2,type=int,metavar='START PERIOD')
    parser.add_argument('--direct',nargs=2,type=int,action='append',default=[])
    args=parser.parse_args()
    for h,n in args.target:
        print(f'{h=} {n=} even-good={target(h,n)}',flush=True)
    if args.near is not None:
        num,den,start,stop,radius = args.near
        for h in range(start,stop+1):
            n0 = num*P**h//den
            offsets = [a for a in range(-radius,radius+1) if (n0+a)%2]
            fail = [a for a in offsets if not target(h,n0+a)]
            good = [a for a in offsets if target(h,n0+a)]
            if not fail or not good:
                print(f'{h=} {n0=} no adjacent threshold in {offsets}',flush=True)
            else:
                a,b = max(fail),min(good)
                assert b == a+2
                print(f'{h=} first-even-good n={n0+b}, offset={b}',flush=True)
    if args.cycle is not None:
        cycle(*args.cycle)
    for h,n in args.direct:
        direct(h,n)


if __name__ == '__main__':
    main()
