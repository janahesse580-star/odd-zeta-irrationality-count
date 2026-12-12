"""Independent small finite regression cases for the R50 estimates."""
if not __debug__:
    raise RuntimeError("This verifier needs Python assertions. Do not run with -O.")

from fractions import Fraction as F
from itertools import product
from math import gcd,prod
from pathlib import Path
from runpy import run_path

HERE=Path(__file__).resolve().parent
proof=run_path(str(HERE/'odd-zeta-count-round50-rank.py'))

def totients(B):
    phi=list(range(B+1))
    for p in range(2,B+1):
        if phi[p]==p:
            for d in range(p,B+1,p):
                phi[d]-=phi[d]//p
    return phi

def dual():
    small=totients(100)
    cases=0
    G31=prod(1+F(1,p*(p-1)) for p in proof['PRIMES'] if p<=31)
    assert G31*31/30<2
    for D in (3,5,7,8):
        T=[i for i in range(2,101) if small[i]<=D]
        # Check dual inequalities within a finite universe, without ever
        # using finite tests as proof of an asymptotic distribution.
        for bits in range(1<<len(T)):
            raw=[small[d] for i,d in enumerate(T) if bits>>i&1]
            v=sum(w*(D-w) for w in raw)
            rD=D*len(raw)-sum(raw)
            for a in (1,D//2,D):
                assert v>=a*rD-sum((a-small[i])*(D-small[i]) for i in T if small[i]<=a)
                cases+=1
    print('Finite dual inequalities',cases,flush=True)

def price_feasible():
    primes=proof['PRIMES'][:8]
    phi=totients(5000)
    f=[prod(F(p-1,p) for p in primes if m%p==0) for m in range(5001)]
    cases=0
    for B in (101,600,1555,5000):
        for c in map(F,('.39','.396157','.39634','.402','.405')):
            S={m for m in range(2,B+1) if m*f[m]<=B*c}
            for q in (2,3):
                a={}
                t={}
                e={}
                for m in sorted(S):
                    J={j for j in range(1,B//m+1) if j*m in S}
                    t[m]=len(J)
                    e[m]=max(q-t[m],0)*c/q
                    if 6*m>B:
                        assert J<={1,2,3,4,5}
                        mask={p for p in primes if m%p==0}
                        slopes={j:j*f[j*m] for j in J}
                        a[m]=proof['short_price'](c,q,mask,slopes,J,F(m,B))*F(phi[m],m)/f[m]
                    else:
                        a[m]=F(0)
                    assert 0<=a[m]<=c*(q-1)/q
                for d in S:
                    charge=a[d]+sum(max(0,a[d//j]-e[d//j]) for j in (2,3,5) if d%j==0 and d//j in S)
                    assert charge<=F(phi[d],B)
                    cases+=1
    print('True-weight row capacity checks',cases,flush=True)

def ordinal():
    hits=0
    for k in range(2,8):
        for t in product(range(2,6),repeat=k):
            s=sorted(t)
            for h in range(k):
                q=s[h]
                delta=sum(max(q-l,0) for l in t)
                assert delta==q*(h+1)-sum(s[:h+1])
                hits+=1
    print('Support order identities',hits,flush=True)

if __name__=='__main__':
    dual()
    price_feasible()
    ordinal()
