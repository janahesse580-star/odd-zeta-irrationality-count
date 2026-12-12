"""Standalone exact full-grid rank certificate. Python >=3.9 with Node.js >=18 on PATH."""
if not __debug__:
    raise RuntimeError("This verifier needs Python assertions. Do not run with -O.")

from fractions import Fraction as F
from math import prod, isqrt
from itertools import combinations
from functools import lru_cache
from argparse import ArgumentParser
from pathlib import Path
import subprocess
import shutil

def special(cap,primes):
    assert primes==PRIMES[:8] and cap==F('.396157')
    source=Path(__file__).with_name('odd-zeta-count-round50-cover-opt.js')
    result=subprocess.run([shutil.which('node'),str(source)],check=True,capture_output=True,text=True)
    print(result.stdout,flush=True)
    assert 'c=396157/1000000, D0=396157/1000000' in result.stdout
    assert 'PASS: exact coverage > 1/2.' in result.stdout

PRIMES=(2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53)
L=32
Q=64

def masks(primes):
    rows=[(frozenset(),F(1),F(1))]
    for p in primes:
        rows=[v for M,r,f in rows for v in ((M,r*(p-1)/p,f),(M|{p},r/p,f*(p-1)/p))]
    assert sum(r for M,r,f in rows)==1
    return rows

def short_price(cap,q,M,b,S,t):
    # Own row, and the squarefree quotients 2,3,5.
    lam=cap*(q-1)/q
    e=cap*max(q-len(S),0)/q
    if (3 in S and 2 in M) or (5 in S and (2 in M or 3 in M)):
        return min(lam,b[1]*t,e)
    a=min(lam,b[1]*t)
    if 2 in S:
        a2=min(lam,b[2]*t)
        if 4 in S:
            a2=min(a2,cap*(q-2)/q+max(F(0),b[4]*t-lam))
        a=min(a,e+b[2]*t-a2)
    for j in (3,5):
        if j in S:
            a=min(a,e+max(F(0),b[j]*t-lam))
    assert 0<=a<=lam
    return a

@lru_cache(None)
def short_integral(cap,q,M,b,top):
    start=F(1,6)
    fill=F(0)
    count=0
    bounds=sorted({start,*(x for x in top[1:] if x>start)})
    lam=cap*(q-1)/q
    for l,r in zip(bounds,bounds[1:]):
        S={j for j in range(1,6) if top[j]>=r}
        assert 1 in S
        e=cap*max(q-len(S),0)/q
        e2=cap*(q-2)/q
        lines={(0,lam),(0,e),(b[1],0),(b[2],e-lam),
               (b[2],e-e2),(b[2]-b[4],e-e2+lam),
               (b[3],e-lam),(b[5],e-lam)}
        cuts={l,r}
        for (m,h),(n,k) in combinations(lines,2):
            if m!=n:
                x=F(k-h,m-n)
                if l<x<r:
                    cuts.add(x)
        cuts=sorted(cuts)
        for u,v in zip(cuts,cuts[1:]):
            mid=(u+v)/2
            a=short_price(cap,q,M,b,S,mid)
            assert any(a==m*mid+h for m,h in lines)
            assert 2*a==short_price(cap,q,M,b,S,u)+short_price(cap,q,M,b,S,v)
            fill+=(v-u)*a
            count+=1
    return fill,count

def grid(cap,primes):
    assert F(1,3)<cap<=F(41,100) and primes[:3]==(2,3,5)
    fac=[frozenset(p for p in primes if j%p==0) for j in range(L+1)]
    K=Z=W=F(0)
    A=[F(0)]*4
    cells=[0]*4
    loss=[F(0)]*Q
    for M,rho,f in masks(primes):
        b=(F(0),)+tuple(f*j*prod(F(p-1,p) for p in fac[j]-M) for j in range(1,L+1))
        top=(0,)+tuple(min(F(1,j),cap/b[j]) for j in range(1,L+1))
        end=top[1]
        assert max(top)==end
        K+=rho*end
        Z+=rho*f*end**2/2
        W+=rho*f*f*end**3/3
        for q in (3,):
            val,cells0=short_integral(cap,q,M&{2,3,5},b[:6],top[:6])
            A[q]+=rho*val
            cells[q]+=cells0
        start=F(1,L+1)
        ends=sorted(x for x in top[1:] if x>start)
        steps=[(l,r,len(ends)-i) for i,(l,r) in enumerate(zip([start]+ends,ends)) if l<r]
        for q in range(4,Q):
            cost=f*start**2/2
            for l,r,t in steps:
                th=cap*max(q-t,0)/q
                if f*r>th:
                    cost+=((f*r-th)**2-max(F(0),f*l-th)**2)/(2*f)
            loss[q]+=rho*cost
    special(cap,primes)
    for q in (3,):
        print('q',q,'cells',cells[q],'floor(10^18 A/Z)',10**18*A[q]//Z,flush=True)
        assert q*A[q]>(q-1)*Z
    worst=max(range(4,Q),key=lambda q:q*loss[q])
    print('q=4..63 worst q',worst,'max q*loss/Z <',(10**12*worst*loss[worst]//Z+1),'/ 10^12',flush=True)
    assert worst*loss[worst]<Z
    Gp=prod(1+F(1,p*(p-1)) for p in primes)
    print('q>=64 cost ratio <',(10**12*(2+16*cap**2*Gp)//(Q*Z)+1),'/ 10^12',flush=True)
    assert 2+16*cap**2*Gp<Q*Z
    return K,Z,W

def pi_bounds():
    def atan(a):
        x=sum(F((-1)**i,(2*i+1)*a**(2*i+1)) for i in range(32))
        return x,x+F(1,65*a**65)
    l,h=atan(5)
    v,w=atan(239)
    return 16*l-4*w,16*h-4*v

def products(N=10**6):
    marks=bytearray(N+1)
    for p in range(2,isqrt(N)+1):
        if not marks[p]:
            marks[p*p::p]=b'\x01'*((N-p*p)//p+1)
    scale=10**35
    lo=hi=scale
    for p in range(2,N+1):
        if marks[p]:
            continue
        d=(p-1)*(p+1)**2
        lo+=lo//d
        hi+=(hi+d-1)//d
    return F(lo,scale),F(hi,scale)*F(2*N*N,2*N*N-1)

def coefficient(cap,primes,constants,goal):
    K,Z,W=constants
    pl,ph=pi_bounds()
    first=prod(1-F(1,p*p) for p in primes)
    second=prod(1-F(2,p*p)+F(1,p**3) for p in primes)
    lo,hi=products()
    zl=Z*6/ph**2/first
    zh=Z*6/pl**2/first
    wl=W*36/ph**4*lo/second
    wh=W*36/pl**4*hi/second
    g=F(10**12*zl//cap-1,10**12)
    assert 0<g<K and g*cap<zl
    vl,vh=zl**2/g-wh,zh**2/g-wl
    assert 0<vl<vh
    lc=(K-g)**3*3*pl**2/(16*vh)
    hc=(K-g)**3*3*ph**2/(16*vl)
    def cube_floor(x):
        a,b=0,2*10**12
        while a+1<b:
            m=(a+b)//2
            if m**3<=x*10**36:
                a=m
            else:
                b=m
        return a
    l,h=cube_floor(lc),cube_floor(hc)+1
    print('gamma times 10^12',g*10**12,'Z* times 10^12 floor',10**12*zl//1,flush=True)
    assert g == F('.330480387709')
    assert (l, h) == (1730833924012, 1730833924013)
    print('C times 10^12 in',l,h,flush=True)
    assert goal**3<lc<hc and F(l,10**12)**3<=lc<hc<F(h,10**12)**3

if __name__=='__main__':
    parser=ArgumentParser()
    parser.add_argument('cap',type=F,default=F('.396157'),nargs='?')
    parser.add_argument('n',type=int,default=8,nargs='?')
    parser.add_argument('goal',type=F,default=F('1.730833924012'),nargs='?')
    args=parser.parse_args()
    assert args.n == 8 and args.cap == F('.396157')
    pr=PRIMES[:args.n]
    print('Cap',args.cap,'mask primes',pr,flush=True)
    coefficient(args.cap,pr,grid(args.cap,pr),args.goal)
