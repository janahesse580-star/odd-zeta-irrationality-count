"""Canonical dual marked modules for the exact mod-343 threshold."""

from argparse import ArgumentParser
from fractions import Fraction
from functools import lru_cache
import os
from pathlib import Path
from runpy import run_path
from time import monotonic

import numpy as np


HERE = Path(__file__).resolve().parent
S = run_path(str(HERE / 'odd-zeta-count-round49-hankel.py'))
C = S['CORE']
P, PREC, MOD = 7, 3, 343
PERIOD = P**(PREC-1)
R = int(os.environ.get('ZETA_ROUND49_RESERVE', '3'))
assert R in (3,4)
C['interface'].__wrapped__.__globals__['RESERVE'] = R
U = len(C['FREE'])
WIDTH = 2*R*U
DEAD = ((), (), True)


def multiply(a, b, q):
    assert a.shape[1]*(MOD-1)**2 < 2**53
    value = a.astype(np.float64) @ b.astype(np.float64)
    exact = value.astype(np.int64)
    return (exact % q).astype(np.int32)


C['INPUT']['product'] = multiply


def row_form(rows, only_length=False):
    """Canonical generators choosing a minimal-valuation leftmost pivot."""
    a = rows.copy() % MOD
    rem = np.arange(a.shape[1])
    rank = length = 0
    unit = 1
    for e in range(PREC):
        q = MOD//unit
        while rem.size and rank < len(a):
            units = a[rank:,rem] % (P*unit) != 0
            cols = np.flatnonzero(np.any(units, axis=0))
            if not cols.size:
                break
            k = int(cols[0])
            j = rem[k]
            i = rank + int(np.argmax(units[:,k]))
            a[[rank,i]] = a[[i,rank]]
            a[rank] = a[rank]*pow(int(a[rank,j])//unit,-1,q) % MOD
            coeff = a[:,j]//unit
            coeff[rank] = 0
            a = (a-coeff[:,None]*a[rank]) % MOD
            length += PREC-e
            rank += 1
            rem = np.delete(rem,k)
        unit *= P
    if only_length:
        return length
    return (length,tuple(tuple(map(int,v)) for v in a[:rank]))


def length(generators):
    return sum(PREC-next(e for e in range(PREC)
                         if any(x % P**(e+1) for x in row)) for row in generators)


def row_array(generators):
    return np.array(generators,dtype=np.int32).reshape(-1,WIDTH)


def project(mat, note):
    """Return log_q image length of mat and canonical image of ker(mat) under note."""
    selected_length = 0
    marks = []
    for e in range(PREC):
        mat,note,removed = C['pivoted'](mat,note,P**(PREC-e))
        selected_length += (PREC-e)*sum(map(len,removed))
        if e:
            marks.extend(sub * P**(PREC-e) % MOD for sub in removed)
        mat //= P
    return selected_length,row_form(np.vstack(marks+[note]))


def mapped(nmod,gmod,digit,child_rows):
    shift,part = divmod(digit-R,P)
    nvar = R+shift
    rows = [row_array(g) for g in child_rows]
    regular,ports = [],[]
    for r,data in enumerate(rows):
        keep = np.full((len(data),U*(P*nvar+part)),0,dtype=np.int32)
        side = np.empty((len(data),WIDTH),dtype=np.int32)
        for k,deduction in enumerate(C['DEDUCTIONS']):
            piece = data[:,2*R*k:2*R*(k+1)]
            j = k*(P*nvar+part)
            Q,N,E = C['interface']((nmod-deduction*gmod)%PERIOD,digit)
            tail = piece[:,nvar:]
            keep[:,j:j+P*nvar] = tail @ Q[r] % MOD
            keep[:,j+r*nvar:j+(r+1)*nvar] += piece[:,:nvar]
            keep[:,j+P*nvar:j+P*nvar+part] = tail @ N[r] % MOD
            side[:,2*R*k:2*R*(k+1)] = tail @ E[r] % MOD
        regular.append(keep)
        ports.append(side)
    return project(np.vstack(regular)%MOD,np.vstack(ports))


def base(state):
    if state[0]:
        return DEAD
    ports,exponents = C['state_rows'](state)
    length_k, ker_k = row_form(ports * np.array([P**(PREC-e) for e in exponents],
                                               dtype=np.int32)[:,None])
    special = [P**max(1,PREC-e) for e in exponents]
    length_u, ker_u = row_form(ports * np.array(special,dtype=np.int32)[:,None])
    if length_k-length_u != exponents.count(PREC):
        return DEAD
    return ker_k,ker_u,False


@lru_cache(maxsize=None)
def saved_length(generators):
    return length(generators)


@lru_cache(maxsize=None)
def join(nmod,gmod,digit,children):
    child_k,child_u,_ = zip(*children)
    len_k,(new_len_k,new_k) = mapped(nmod,gmod,digit,child_k)
    len_u,(new_len_u,new_u) = mapped(nmod,gmod,digit,child_u)
    old_delta = sum(map(saved_length,child_k))-sum(map(saved_length,child_u))
    retained_delta = old_delta-len_k+len_u
    assert 0 <= new_len_k-new_len_u <= retained_delta
    return (new_k,new_u,False) if retained_delta == new_len_k-new_len_u else DEAD


@lru_cache(maxsize=None)
def signed_at(h,n,i):
    if h == 0:
        return base(S['BOTTOM'](S['PHASES'][i],n))
    q,digit = divmod(n,P)
    child = []
    for j in S['CHILDREN'][i]:
        state = signed_at(h-1,q,j)
        if state[2]:
            return DEAD
        child.append(state)
    return join(q%PERIOD,pow(P,h-1,PERIOD),digit,tuple(child))


@lru_cache(maxsize=None)
def killed(state):
    k,u,dead = state
    if dead:
        return False
    chosen = [2*R*k+j for k in range(U) for j in range(R)]
    deficit_k = saved_length(k)-row_form(row_array(k)[:,chosen],only_length=True)
    deficit_u = saved_length(u)-row_form(row_array(u)[:,chosen],only_length=True)
    return deficit_k == deficit_u


def verify(h,n):
    start = monotonic()
    a = [killed(signed_at(h,n,i)) for i in range(len(S['PHASES']))]
    print(f'dual {h=} {n=} bad={sum(not b for b in a)} ({monotonic()-start:.2f}s)',
          flush=True)
    b = [S['KILLED'](S['signed_at'](h,n,i)) for i in range(len(S['PHASES']))]
    assert a == b
    print(f'cross-checked {h=} {n=} ({monotonic()-start:.2f}s)', flush=True)


def cycle_proof(h,n,increments):
    """Check only the neighbouring cutoff rays required by a proposed cycle."""
    period = len(increments)
    assert period and all(-2*P <= d <= 3*P-1 for d in increments)
    offsets = [{0,1} for _ in increments]
    changed = True
    while changed:
        changed = False
        for k,d in enumerate(increments):
            old = len(offsets[k])
            following = tuple(offsets[(k+1)%period])
            offsets[k].update((d+a)//P for a in following)
            changed |= old != len(offsets[k])
    m=n
    for j,d in enumerate(increments):
        assert any(not killed(signed_at(h+j,m,i)) for i in range(len(S['PHASES'])))
        assert all(killed(signed_at(h+j,m+1,i)) for i in range(len(S['PHASES'])))
        m=P*m+d
    assert (m-n)%PERIOD==0 and (P**(h+period)-P**h)%PERIOD==0
    print(f'cycle required offsets: {list(map(sorted,offsets))}',flush=True)
    for a in sorted(offsets[0]):
        for i in range(len(S['PHASES'])):
            assert signed_at(h,n+a,i)==signed_at(h+period,m+a,i), (a,i)
    limit = (Fraction(n)+Fraction(m-P**period*n,P**period-1))/P**h
    print(f'certified period={period} and limit={limit}',flush=True)


def main():
    parser = ArgumentParser()
    parser.add_argument('--verify',nargs=2,type=int,action='append',default=[])
    parser.add_argument('--target',nargs=2,type=int,action='append',default=[])
    parser.add_argument('--continue-h3',type=int,metavar='STOP')
    parser.add_argument('--auto-cycle',action='store_true')
    parser.add_argument('--cycle',nargs='+',type=int,metavar='H,N,D...')
    args=parser.parse_args()
    for h,n in args.verify:
        verify(h,n)
    shared = S['bad_charts'].__globals__
    shared.update(signed_at=signed_at,KILLED=killed)
    for h,n in args.target:
        S['bad_charts'](h,n)
    if args.continue_h3 is not None:
        last_bad,hints = 8916,()
        path = [(3,last_bad)]
        seen = {}
        for h in range(4,args.continue_h3+1):
            low = P*(last_bad-(PREC-1))
            high = min(26*P**h,P*(last_bad+PREC))
            last_bad,hints = S['threshold'](h,low,high,hints)
            if args.auto_cycle:
                key = (last_bad%PERIOD,pow(P,h,PERIOD),hints)
                found = False
                for begin in seen.get(key,[]):
                    start,m = path[begin]
                    segment = path[begin:]+[(h,last_bad)]
                    steps = [v-P*u for (_,u),(_,v) in zip(segment,segment[1:])]
                    try:
                        cycle_proof(start,m,steps)
                    except AssertionError as failure:
                        print(f'cycle from {start} to {h} differs at {failure}',flush=True)
                    else:
                        found = True
                        break
                if found:
                    break
                seen.setdefault(key,[]).append(len(path))
                path.append((h,last_bad))
    if args.cycle is not None:
        h,n,*increments = args.cycle
        cycle_proof(h,n,increments)


if __name__ == '__main__':
    main()
