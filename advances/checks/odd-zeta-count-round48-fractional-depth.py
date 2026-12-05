"""Exact finite port states modulo p^P for fractional degree thresholds."""

from argparse import ArgumentParser
from bisect import bisect_right
from fractions import Fraction as F
from functools import lru_cache
from math import gcd
from pathlib import Path
from runpy import run_path

import numpy as np


HERE = Path(__file__).resolve().parent
INPUT = run_path(str(HERE / "odd-zeta-count-round45-packet-recursion.py"))
EXAMPLES = INPUT["EXAMPLES"]
DIRECTIONS, FREE, COMPACT, OWN, _ = INPUT["CHART"]
CUTS = INPUT["CUTS"]
PHASES = tuple((a+b)/2 for a,b in zip(CUTS,CUTS[1:]))
P = 7
PREC = 2
MOD = P**PREC
RESERVE = PREC+1
DEDUCTIONS = tuple(2*EXAMPLES["OLD"]["totient"](d) if d in OWN else 0 for d in FREE)
CHILDREN = tuple(tuple(bisect_right(CUTS,(r+theta)/P)-1 for r in range(P))
                 for theta in PHASES)


def pivoted(m,note,q):
    keep = []
    while m.size:
        rr,cc = INPUT["pivot_panel"](m)
        if not len(rr):
            break
        rb = INPUT["complementary"](m.shape[0],rr)
        cb = INPUT["complementary"](m.shape[1],cc)
        inverse = INPUT["block_inverse"](m[np.ix_(rr,cc)],q)
        mult = INPUT["product"]
        weights = mult(m[np.ix_(rb,cc)],inverse,q)
        m = (m[np.ix_(rb,cb)]-mult(weights,m[np.ix_(rr,cb)],q))%q
        keep.append(note[rr].copy())
        note = (note[rb]-mult(weights,note[rr],MOD))%MOD
    return m,note,keep


def port_reduce(rows,e):
    """Row operations within a fixed Smith exponent, preserving port labels."""
    a = rows.copy()%P**e
    row = 0
    untouched = list(range(a.shape[1]))
    while a[row:].size and np.any(a[row:]):
        part = a[row:,untouched]
        valuations = np.where(part%P,0,np.where(part%(P*P),1,np.where(part,2,PREC)))
        order = int(valuations.min())
        found = np.argwhere(valuations==order)[0]
        i,j = row+int(found[0]),untouched[int(found[1])]
        unit_power = P**order
        a[[row,i]] = a[[i,row]]
        inv = pow(int(a[row,j])//unit_power,-1,P**(e-order))
        a[row] = a[row]*inv%P**e
        c = a[:,j]//unit_power
        c[row] = 0
        a = (a-c[:,None]*a[row])%P**e
        untouched.remove(j)
        row += 1
    return tuple(sorted(tuple(map(int,line)) for line in a[:row])),len(a)-row


def smith_state(m,port,dead=False):
    output = [()]
    for e in range(PREC):
        m,port,removed = pivoted(m,port,P**(PREC-e))
        if e:
            if removed:
                reduced,_ = port_reduce(np.vstack(removed),e)
                output.append(reduced)
            else:
                output.append(())
        m //= P
    top,disconnected = port_reduce(port,PREC)
    output.append(top)
    return bool(dead or disconnected),tuple(output[1:])


def state_rows(state):
    _,groups = state
    ports,expo = [],[]
    for d,rows in enumerate(groups,1):
        ports.extend(rows)
        expo.extend([d]*len(rows))
    return np.array(ports,dtype=np.int32).reshape(-1,len(FREE)*2*RESERVE),expo


@lru_cache(maxsize=None)
def killed(state):
    if state[0]:
        return False
    port,expo = state_rows(state)
    chosen = [2*RESERVE*k+j for k in range(len(FREE)) for j in range(RESERVE)]
    diag = np.diag([P**e%MOD for e in expo]).astype(np.int32)
    m = np.column_stack([diag,port[:,chosen]])
    note = m[:,:0]
    for e in range(PREC):
        m,note,_ = pivoted(m,note,P**(PREC-e))
        m //= P
    return len(m)==0


@lru_cache(maxsize=None)
def bottom(theta,n):
    L = [n-d for d in DEDUCTIONS]
    regular = [(k,j) for k,l in enumerate(L) for j in range(l-RESERVE)]
    port = [(k,l+j) for k,l in enumerate(L) for j in range(-RESERVE,RESERVE)]
    kidx,jidx = np.array(regular+port).T
    rows = []
    for d in COMPACT:
        weight = np.array([EXAMPLES["lift"](v,MOD) for v in DIRECTIONS[d]])[kidx]
        first = -d-(theta*d).__ceil__()+1
        for s in range(first,first+2*d):
            if gcd(s,d)==1:
                values = EXAMPLES["values"](s,d,int(jidx.max()),MOD)
                rows.append(weight*values[jidx]%MOD)
    m = np.array(rows,dtype=np.int32)
    return smith_state(m[:,:len(regular)],m[:,len(regular):])


def mahler(i,b):
    return INPUT["D"]["mahler_block"](i,b)%MOD


@lru_cache(maxsize=None)
def interface(lmod,digit):
    l = lmod+MOD
    shift,part = divmod(digit-RESERVE,P)
    lo,mid = l-RESERVE,l+shift
    nvar = mid-lo
    S = []
    for j in range(lo,mid):
        src = np.zeros((P,P*nvar),dtype=np.int64)
        src[np.arange(P),nvar*np.arange(P)+j-lo] = 1
        for b,coefs in zip(range(lo,j),S):
            src -= mahler(j,b)@coefs
        inverse = INPUT["block_inverse"](mahler(j,j),MOD)
        S.append(inverse@src%MOD)
    Q = np.zeros((P,l+RESERVE-mid,P*nvar),dtype=np.int64)
    normal = np.zeros((P,l+RESERVE-mid,part),dtype=np.int64)
    port = np.zeros((P,l+RESERVE-mid,2*RESERVE),dtype=np.int64)
    for j,i in enumerate(range(mid,l+RESERVE)):
        for b,coefs in zip(range(lo,mid),S):
            Q[:,j] += mahler(i,b)@coefs
        normal[:,j] = mahler(i,mid)[:,:part]
        for t in range(2*RESERVE):
            b,u = divmod(P*l+digit-RESERVE+t,P)
            port[:,j,t] = mahler(i,b)[:,u]
    return Q%MOD,normal,port


@lru_cache(maxsize=None)
def join(nmod,gmod,digit,children):
    nport = 2*RESERVE
    shift,part = divmod(digit-RESERVE,P)
    nvar = RESERVE+shift
    u = len(FREE)
    states = [state_rows(k) for k in children]
    rows = sum(len(port) for port,_ in states)
    diag = []
    joint = np.zeros((rows,u*(P*nvar+part)),dtype=np.int32)
    ports = np.zeros((rows,u*nport),dtype=np.int32)
    row = 0
    for r,(cp,exponents) in enumerate(states):
        s = slice(row,row+len(cp))
        diag.extend(exponents)
        for k,d in enumerate(DEDUCTIONS):
            data = cp[:,k*nport:(k+1)*nport].astype(np.int64)
            base = k*(P*nvar+part)
            placeholders = [base+q for q in range(P*nvar)]
            direct = slice(base+r*nvar,base+(r+1)*nvar)
            joint[s,direct] = data[:,:nvar]
            tail = data[:,nvar:]
            Q,N,E = interface((nmod-d*gmod)%MOD,digit)
            joint[s,placeholders] = (joint[s,placeholders]+tail@Q[r])%MOD
            joint[s,base+P*nvar:base+P*nvar+part] = tail@N[r]%MOD
            ports[s,k*nport:(k+1)*nport] = tail@E[r]%MOD
        row += len(cp)
    D = np.diag([P**e%MOD for e in diag]).astype(np.int32)
    return smith_state(np.column_stack([D,joint]),ports,any(child[0] for child in children))


def step(states,n,g,digit):
    return tuple(join(n%MOD,g%MOD,digit,tuple(states[j] for j in children))
                 for children in CHILDREN)


def at_bottom(n):
    return tuple(bottom(theta,n) for theta in PHASES)


def bad(states):
    return sum(not killed(state) for state in states)


@lru_cache(maxsize=None)
def target_states(h,n):
    if h==0:
        return at_bottom(n)
    q,digit = divmod(n,P)
    return step(target_states(h-1,q),q,P**(h-1),digit)


def ray(cutoff,steps):
    n,g = cutoff-1,1
    state = at_bottom(n)
    seen = {}
    for h in range(steps+1):
        count = bad(state)
        print(f"ray h={h}, n={n}, bad signed charts {count}, "
              f"max ports {max(sum(map(len,s[1])) for s in state)}",flush=True)
        if not count:
            return
        key = (n%MOD,g%MOD,state)
        if key in seen:
            print(f"exact nonzero ray cycle {seen[key]}->{h}",flush=True)
            return
        seen[key] = h
        if h<steps:
            state = step(state,n,g,P-1)
            n,g = P*n+(P-1),P*g


def exact_path(steps):
    starting = 27 if PREC==2 else 26
    while not bad(at_bottom(starting)):
        starting -= 1
    while bad(at_bottom(starting+1)):
        starting += 1
    base = starting
    offsets = range(-3,4)
    nearby = {j:at_bottom(base+j) for j in offsets}
    assert bad(nearby[0]) and not bad(nearby[1])
    g = 1
    seen = {}
    digits = []
    for exponent in range(steps+1):
        print(f"h={exponent} g={g} last bad n={base} ratio={F(base,g)}, "
              f"phases bad {bad(nearby[0])}, higher {bad(nearby[1])}, "
              f"max ports {max(sum(map(len,s[1])) for states in nearby.values() for s in states)}",
              flush=True)
        if PREC==2 and 1<=exponent<=6:
            assert base==(F(2221,84)*g).__floor__()
        key = (g%MOD,base%MOD,tuple(nearby.values()))
        if key in seen:
            start = seen[key]
            cycle = digits[start:exponent]
            lead = F(starting)
            for j,digit in enumerate(digits[:start],1):
                lead += F(digit,P**j)
            periodic = sum(digit*P**(len(cycle)-j) for j,digit in enumerate(cycle,1))
            limit = lead+F(periodic,P**start*(P**len(cycle)-1))
            if PREC==2:
                assert (start,exponent,limit)==(4,6,F(2221,84))
            print(f"state cycle {start}->{exponent}, digits {digits}, exact limit {limit}",flush=True)
            return
        seen[key] = exponent
        if exponent==steps:
            break
        cache = {}

        def model(offset):
            if offset not in cache:
                q,digit = divmod(offset,P)
                cache[offset] = step(nearby[q],base+q,g,digit)
            return cache[offset]

        lo,hi = -P*(PREC-1),P*PREC
        assert bad(model(lo)) and not bad(model(hi))
        while hi-lo>1:
            middle = (lo+hi)//2
            if bad(model(middle)):
                lo = middle
            else:
                hi = middle
        digits.append(lo)
        nearby = {j:model(lo+j) for j in offsets}
        base = P*base+lo
        g *= P


def verify_direct():
    """Compare an actual seven-disc matrix with both adjacent state decisions."""
    assert PREC==2
    theta = F(1,48)
    child = [bisect_right(CUTS,(r+theta)/P)-1 for r in range(P)]
    for n,expected in ((185,[10,1]),(186,[9,0])):
        q,digit = divmod(n,P)
        state = join(q%MOD,1,digit,tuple(bottom(PHASES[x],q) for x in child))
        axes,jidx = np.array([(k,j) for k,d in enumerate(DEDUCTIONS) for j in range(n-P*d)]).T
        rows = []
        for d in COMPACT:
            weights = np.array([EXAMPLES["lift"](x,MOD) for x in DIRECTIONS[d]])[axes]
            first = -P*d-(theta*d).__ceil__()+1
            for s in range(first,first+2*P*d):
                if gcd(s,d)==1:
                    vals = EXAMPLES["values"](s,d,int(jidx.max()),MOD)
                    rows.append(weights*vals[jidx]%MOD)
        m = np.array(rows,dtype=np.int32)
        counts = []
        for e in range(PREC):
            m,_,_=pivoted(m,m[:,:0],P**(PREC-e))
            counts.append(len(m))
            m //= P
        assert counts==expected and killed(state)==(not counts[-1])
        print(f"direct n={n}, theta={theta}: {counts}",flush=True)


if __name__=="__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--steps",type=int,default=10)
    parser.add_argument("--precision",type=int,choices=(2,3),default=2)
    parser.add_argument("--verify-direct",action="store_true")
    parser.add_argument("--target",nargs=2,type=int,action="append",metavar=("H","N"))
    parser.add_argument("--ray",type=int)
    options = parser.parse_args()
    PREC = options.precision
    MOD,RESERVE = P**PREC,PREC+1
    for a,b in zip(CUTS,CUTS[1:]):
        for r in range(P):
            assert not any((r+a)/P < e < (r+b)/P for e in CUTS)
    if options.verify_direct:
        verify_direct()
    elif options.target:
        for h,n in options.target:
            count = bad(target_states(h,n))
            if PREC==3 and h==2 and n in (1271,1272,1273):
                assert count=={1271:88,1272:72,1273:62}[n]
            if PREC==3 and h==3 and n in (8915,8916,8917):
                assert count=={8915:88,8916:4,8917:0}[n]
            print(f"precision {PREC}, g={P**h}, n={n}: bad signed charts {count}",flush=True)
    elif options.ray is not None:
        ray(options.ray,options.steps)
    else:
        exact_path(options.steps)
