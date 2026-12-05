"""Exact triple-block residues in the pure order-six sparse-root construction."""

from fractions import Fraction as F
from math import comb, factorial, prod
from pathlib import Path
from runpy import run_path


middle=run_path(str(Path(__file__).with_name('zeta7-euler-pure-six-middle-depth-check.py')))
base=middle['base']
field=middle['field']
roots_of_unity=middle['powers']()


def product_mod(values,q):
    z=1
    for x in values:
        z=z*x%q
    return z


def unit_denominator(kept,q):
    return product_mod((j//q if j%q==0 else j for j in kept),q)


def coeffs(power,poly):
    return [sum(a*(-1)**(k-j)*comb(power,k-j) for j,a in enumerate(poly)
                if 0<=k-j<=power) for k in range(power+len(poly))]


def quotient_by_vanishing_square(kept,q):
    poly=[pow(unit_denominator(kept,q),-1,q)]
    for j in kept:
        nxt=[0]*(len(poly)+1)
        for degree,value in enumerate(poly):
            nxt[degree]=(nxt[degree]+j*value)%q
            nxt[degree+1]=(nxt[degree+1]-value)%q
        poly=nxt
    answer=[0]*(len(poly)-2*q)
    for degree in range(len(poly)-1,2*q-1,-1):
        lead=poly[degree]
        offset=degree-2*q
        answer[offset]=lead
        poly[offset+q+1]=(poly[offset+q+1]+2*lead)%q
        poly[offset+2]=(poly[offset+2]-lead)%q
    return answer


def eval_mod(poly,t,q):
    z=0
    for a in reversed(poly):
        z=(z*t+a)%q
    return z


def triple_formula(d,r,a,q,poly,kept,deleted):
    c=coeffs(r,poly)
    b=d-3*q
    full=range(1,q)
    sole=[t for t in full if sum(t+i*q in kept for i in range((d-t)//q+1))==1]
    assert sole==[t for t in range(b+1,q) if t+q in deleted and t+2*q in deleted]
    assert all(t%6==0 for t in sole)
    N=pow(unit_denominator(kept,q),-1,q)
    rho={t:-product_mod((j-t for j in kept if j!=t),q)*N%q for t in sole}
    if q>r:
        x=sum(c[t]*rho[t] for t in sole if t<len(c))%q
        return 21,x**7%q,(x,)

    low=coeffs(r-q,poly)
    u=len(low)-1
    assert u<b and all(c[t]%q==0 for t in sole)
    assert all(c[t]%q==low[t]%q and c[t+q]%q==-low[t]%q for t in range(u+1))
    assert all(c[t]%q==0 for t in range(u+1,q))
    X=sum((c[t]//q)*rho[t] for t in sole)%q
    assert X == -sum(rho[t]*sum(a*pow(t-v,-1,q) for v,a in enumerate(low)) for t in sole)%q
    pairs=[t for t in range(1,u+1) if t+2*q in deleted and t+3*q in deleted]
    assert all((t+q)%6==0 for t in pairs)
    sig={t:product_mod((j-t for j in kept if j not in (t,t+q)),q)*N%q for t in pairs}
    Y=sum(low[t]*sig[t] for t in pairs)%q
    quotient=quotient_by_vanishing_square(kept,q)
    assert (X-Y+sum(a*eval_mod(quotient,j,q) for j,a in enumerate(low)))%q==0
    w=roots_of_unity[q%6]
    conjugate=roots_of_unity[-q%6]
    linear=field.add((X-Y,0),field.scale(conjugate,-Y))
    leading=(Y-X)*field.trace(field.multiply(roots_of_unity[2*q%6],
                                              middle['cyclopower'](linear,6,q)))%q
    if (q-(1 if q%3==1 else -1))%36:
        assert (leading==0)==(X==Y)
    return 14,leading,(X,Y)


def verify_arch():
    # x=(7-sqrt(33))/2 lies between these rational values.
    lower,upper=F(6277,10000),F(6278,10000)
    assert lower**2-7*lower+4>0>upper**2-7*upper+4
    r2=upper**2/(1-upper+upper**2)
    s2=(1-lower)**2/(1-lower+lower**2)
    assert 2**435*r2**200*s2**100<1
    log2=F(69,100)
    partial=sum(log2**j/factorial(j) for j in range(10))
    assert partial+log2**10/factorial(10)/(1-log2/11)<2
    assert F(435,600)*log2>F(1,2)


def solve(rows,q,dimension):
    answer=[0]*dimension
    pivot_columns=[]
    current=0
    for j in range(dimension):
        possible=[i for i in range(current,len(rows)) if rows[i][j]%q]
        if not possible:
            continue
        chosen=possible[0]
        rows[current],rows[chosen]=rows[chosen],rows[current]
        pivot=pow(rows[current][j],-1,q)
        rows[current]=[pivot*c%q for c in rows[current]]
        for i,row in enumerate(rows):
            if i!=current:
                rows[i]=[(a-row[j]*b)%q for a,b in zip(row,rows[current])]
        pivot_columns.append(j)
        current+=1
    for row in rows[current:]:
        assert row[-1]%q==0
    for i,j in enumerate(pivot_columns):
        answer[j]=rows[i][-1]
    return answer


def valuation(z,q):
    def part(n):
        e=0
        while n%q==0:
            n//=q
            e+=1
        return e
    return float('inf') if not z else part(z.numerator)-part(z.denominator)


def verify_repaired():
    for d,r,p,a,degree,targets in ((195,59,67,66,1,(53,59)),(233,72,79,78,2,(67,))):
        D0={k for z in base['primes_through'](d) if z>p for k in range(z,d+1,z)}
        deleted=D0|{a,a+p}
        kept=[j for j in range(1,d+1) if j not in deleted]
        crt_mod=p*p*prod(targets)
        out=[1]+[0]*degree
        for q in targets:
            _,_,initial=triple_formula(d,r,a,q,[1]+[0]*degree,kept,deleted)
            changes=[]
            for j in range(1,degree+1):
                unit=[1]+[int(k==j) for k in range(1,degree+1)]
                _,_,next_state=triple_formula(d,r,a,q,unit,kept,deleted)
                changes.append([(x-y)%q for x,y in zip(next_state,initial)])
            rows=[[column[i] for column in changes]+[-initial[i]] for i in range(2)]
            solution=solve(rows,q,degree)
            factor=crt_mod//q
            for j,x in enumerate(solution,1):
                out[j]=(out[j]+x*factor*pow(factor,-1,q))%crt_mod
        assert all(x%(p*p)==0 for x in out[1:])
        actual=base['exact_head'](d,r,field,deleted,coeffs(r,out))
        for q in targets:
            _,_,coordinates=triple_formula(d,r,a,q,out,kept,deleted)
            assert coordinates==(0,0) and valuation(actual,q)>=-7
        print('CRT', (d,r,p,a), out, [(q,valuation(actual,q)) for q in targets],flush=True)


def main():
    verify_arch()
    cases=[(124,37,43,42,41),(195,60,67,66,53),(195,60,67,66,59),
           (233,72,79,78,67),(474,146,163,150,139)]
    for d,r,p,a,q in cases:
        assert d<4*q and 3*q<d and 3*q>a+p and q<a and a+2*q<=d
        assert r<d-2*p<a<p and a%12==6
        D0={k for z in base['primes_through'](d) if z>p for k in range(z,d+1,z)}
        deleted=D0|{a,a+p}
        kept=[j for j in range(1,d+1) if j not in deleted]
        e,expected,coordinates=triple_formula(d,r,a,q,[1],kept,deleted)
        actual=base['exact_head'](d,r,field,deleted,coeffs(r,[1]))
        congruence=base['residue'](q**e*actual,q)
        assert expected==congruence
        print((d,r,p,a,q),e,coordinates,congruence,valuation(actual,q),flush=True)
    verify_repaired()


if __name__=='__main__':
    main()
