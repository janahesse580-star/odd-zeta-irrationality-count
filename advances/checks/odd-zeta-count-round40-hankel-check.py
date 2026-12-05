"""Exact second-layer and own-factor checks on the balanced p=5 family."""

from fractions import Fraction as F
from functools import lru_cache
from math import comb, gcd, prod
from pathlib import Path
from random import Random
from runpy import run_path


OLD = run_path(str(Path(__file__).with_name("odd-zeta-count-round38-hankel-check.py")))
MOD = OLD["MOD"]
SMITH = OLD["SMITH"]


@lru_cache(maxsize=None)
def binom(n, j):
    if j<0:
        return 0
    if n<0:
        return (-1 if j%2 else 1)*comb(j-n-1,j)
    return comb(n,j)


@lru_cache(maxsize=None)
def lucas(n, j):
    if n<0:
        return (-1 if j%2 else 1)*lucas(j-n-1,j)%5
    if not j:
        return 1
    return comb(n%5,j%5)*lucas(n//5,j//5)%5


def mod_values(values, mod=25):
    return [MOD(F(v),5,1 if mod==5 else 2) for v in values]


def rank(rows):
    return sum(e==0 for e in SMITH(rows,5,1)) if rows else 0


def CRT_coefficients():
    vals = []
    for i in (3,5):
        ap,k,s = 5**i-1,2**i-1,3**i-1
        vals.append((s,(-F(ap,k),-F(ap),-F(s,k))))
    (s0,x),(s1,y)=vals
    D6 = tuple((a-b)/(s0-s1) for a,b in zip(x,y))
    D2 = tuple(a-s0*b for a,b in zip(x,D6))
    return {2:tuple(a/D2[-1] for a in D2),3:(0,0,1),6:tuple(a/D6[-1] for a in D6)}


def local_null():
    zs = (-5,-4,-3,-2,-1,1,2,3,4,5)
    ws = {z:5/prod((F(z-w) for w in zs if w!=z),start=F(1)) for z in zs}
    # At z=5 the unit-scaled difference has coefficient 1/2 modulo 5.
    scale = F(3*pow(MOD(ws[5],5,1),-1,5))
    return {z:scale*w for z,w in ws.items()}


def coefficient_check():
    directions = CRT_coefficients()
    assert {d:mod_values(row,5) for d,row in directions.items()}=={
        2:[0,1,1],3:[0,0,1],6:[3,0,1]}
    null = local_null()
    assert all(null[-z]==-w for z,w in null.items())
    assert all(not sum(w*binom(z,j) for z,w in null.items()) for j in range(9))
    assert [sum(MOD(F(w*directions[6//gcd(z,6)][i]*z),5,1)
                for z,w in null.items())%5 for i in (0,1)]==[1,1]
    assert sum(MOD(F(w*binom(z,9)*9),5,1) for z,w in null.items())%5==4

    rng = Random(4039)
    tested=0
    for T in (25,125,625):
        U=T//5
        bvalues = [0]+[((-1)**(i-1))*pow(i,-1,5)%5 for i in range(1,5)]
        for r in (0,T%6,6,12,18,24,T-1,T-2):
            if not 0<=r<T or r%6 not in (0,T%6):
                continue
            shift=0 if r%6==0 else 1
            roots = [(z-shift,6//gcd(r+T*(z-shift),6),w) for z,w in null.items()]
            assert all(d in directions for _,d,_ in roots)
            for coordinate in range(3):
                for b in ((0,) if coordinate<2 else (0,3,6,7,8)):
                    for a in (0,U-1,U,U+1,2*U+1,*[rng.randrange(T) for _ in range(3)]):
                        m=b*T+a
                        v=sum(MOD(F(w*directions[d][coordinate]*binom(r+T*z,m)),5,2)
                              for z,d,w in roots)%25
                        assert v%5==0
                        lower=sum(bvalues[i]*lucas(r,a-i*U)
                                  for i in range(1,5) if a>=i*U)%5
                        expected=lower if coordinate<2 else -lower if b==8 else 0
                        assert v//5==expected%5
                        tested += 1
    print(f"{tested} exact Bockstein entries modulo 25.")


def derivative_rank_check():
    for T in (125,625):
        D=((T+2)*13+2)//3
        U=T//5
        a=2*(D-4*T)
        values=[[((lucas(r,2*j)+lucas(-r,2*j))*3)%5 for j in range(a//2+1)]
                for r in range(T)]
        plane = (0,1,2,5) if T%6==1 else (0,1,4,5)
        restrictions=[values[r] for r in range((T+1)//2) if r%6 in plane]
        assert rank(restrictions)==len(restrictions)
        slopes=[]
        for r in range(1,(T+1)//2):
            if r%6 not in (0,T%6):
                continue
            z,u=divmod(r,U)
            slopes.append([sum(pow((z-t)%5,-1,5)*values[u+U*t][j]
                               for t in range(5) if t!=z)%5
                           for j in range(a//2+1)])
        observed=rank(restrictions+slopes)-len(restrictions)
        room=a//2+1-len(restrictions)
        assert observed<=room
        assert observed==room==(9 if a<4*U else 10)
        print(f"T={T}, D={D}: even F dimension {room}, exact derivative rank {observed}.")


def root_factors():
    checks=0
    for k in range(1,5):
        T=5**k
        modulus=5**(k+4)
        width=(k+3)//2+1
        for d in (5,10):
            coeff=[1]+[0]*(width-1)
            for b in range(1,d*T+1):
                if gcd(b,d)!=1:
                    continue
                value=(-d*d*pow(b*b,-1,modulus))%modulus
                for j in range(width-1,0,-1):
                    coeff[j]=(coeff[j]+value*coeff[j-1])%modulus
            assert all(v%5**(k+3)==0 for v in coeff[1:])
            if d==5:
                assert coeff[1] != 0
            checks += 1
    print(f"{checks} exact own-factor coefficient congruences, sharp for d=5.")


if __name__=="__main__":
    coefficient_check()
    derivative_rank_check()
    root_factors()
