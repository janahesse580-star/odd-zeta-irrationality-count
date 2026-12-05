"""Exact arithmetic checks of common-window relative compact interpolation."""

from fractions import Fraction as F
from math import gcd


def reduce(x,mod):
    x=F(x)
    return x.numerator*pow(x.denominator,-1,mod)%mod


def dot(a,b,mod):
    return sum(x*y for x,y in zip(a,b))%mod


def add_row(basis,row,p):
    row=list(row)
    for j,x in enumerate(row):
        if not x:
            continue
        if j in basis:
            row[j:]=[(y-x*z)%p for y,z in zip(row[j:],basis[j])]
        else:
            c=pow(x,-1,p)
            return {**basis,j:tuple(c*y%p for y in row[j:])}
    return None


def inverse(matrix,p,mod):
    n=len(matrix)
    rows=[list(row)+[int(i==j) for j in range(n)] for i,row in enumerate(matrix)]
    for j in range(n):
        k=next(i for i in range(j,n) if rows[i][j]%p)
        rows[j],rows[k]=rows[k],rows[j]
        c=pow(rows[j][j],-1,mod)
        rows[j]=[c*x%mod for x in rows[j]]
        for i,row in enumerate(rows):
            if i!=j:
                c=row[j]
                rows[i]=[(a-c*b)%mod for a,b in zip(row,rows[j])]
    return [row[n:] for row in rows]


def exponent_col(m,n,mod):
    return [(pow(m,2*i+3,mod)-1)%mod for i in range(n)]


def arithmetic(p,L,n,mod,pivots=None):
    def col(m):
        return exponent_col(m,n,mod)

    if pivots is None:
        basis={}
        pivots=[]
        for b in range(L//2,1,-1):
            out=add_row(basis,[x%p for x in col(b)],p)
            if out is not None:
                basis=out
                pivots.append(b)
            if len(pivots)==n:
                break
    assert len(pivots)==n
    inv=inverse(tuple(zip(*(col(b) for b in pivots))),p,mod)
    he={h:tuple((-dot(row,col(h),mod))%mod for row in inv)
        for h in range(L//2+1,L+1) if h%p}
    P={d for b in pivots for d in range(2,b+1) if b%d==0}
    chosen={}
    for d in sorted(P):
        for h,coeff in he.items():
            unit=sum(x for b,x in zip(pivots,coeff) if b%d==0)%mod
            if h%d and unit%p:
                chosen[d]=(h,unit)
                break
        assert d in chosen
    return pivots,inv,he,chosen


def raw(m,T):
    return {F(j,m) for j in range(1,m*T) if j%m}


def prime_track(d,T):
    return {F(j,d) for j in range(1,d*T) if gcd(j,d)==1}


def separation(nodes,p,L,T):
    A=2*T*L*L
    q=1
    while p*q<=A:
        q*=p
    groups={}
    for x in {*nodes,*[-x for x in nodes]}:
        z=reduce(x,p*q)
        lows=groups.setdefault(z%q,set())
        assert z//q not in lows
        lows.add(z//q)
    fibres=max(map(len,groups.values()))
    assert fibres<=1+A//q<=p
    assert (q*fibres-1)//2<=A-1
    return len(groups),fibres


def even_values(x,D,mod):
    pos=neg=F(1)
    values=[1]
    for j in range(1,2*D+1):
        pos=pos*(x-(j-1))/j
        neg=neg*(-x-(j-1))/j
        if j%2==0:
            values.append(reduce((pos+neg)/2,mod))
    return values


def solve_even(nodes,D,p,mod):
    xs=tuple(sorted(nodes))
    matrix=[even_values(x,D,mod) for x in xs]
    basis={}
    slots=[]
    for j,col in enumerate(zip(*matrix)):
        out=add_row(basis,[x%p for x in col],p)
        if out is not None:
            basis=out
            slots.append(j)
        if len(slots)==len(xs):
            break
    assert len(slots)==len(xs)
    mat=[[row[j] for j in slots] for row in matrix]
    inv=inverse(mat,p,mod)
    coefs=[dot(row,[nodes[x] for x in xs],mod) for row in inv]
    reconstructed={x:dot(row,coefs,mod) for x,row in zip(xs,mat)}
    assert reconstructed==nodes
    return reconstructed,len(slots),max(slots)


def capped_scales(B):
    def weight(m):
        a=F(m)
        for ell in (2,3,5,7,11,13):
            if m%ell==0:
                a*=F(ell-1,ell)
        return a
    return [m for m in range(2,B+1) if weight(m)<=F(43*B,100)]


def complete_transfer(B,T,L,p,pivots):
    mod=p**3
    n=len(pivots)
    pivots,inv,he,chosen=arithmetic(p,L,n,mod,pivots)
    scales=capped_scales(B)
    assert set(range(2,L+1))<=set(scales)
    # Test the relative mechanism at a degree strictly below the full-window bound.
    D=min(2*T*L*L-1,B*T-1)
    cols={m:exponent_col(m,n,mod) for m in scales}
    elimination={m:tuple(-dot(row,cols[m],mod)%mod for row in inv)
                 for m in scales if m not in pivots}
    tracks={d:prime_track(d,T) for d in scales if d%p}
    data={h:{x:0 for x in raw(h,T)} for h,_ in chosen.values()}
    ledgers={}
    for d,points in tracks.items():
        for x in points:
            y=reduce(x*x,mod)
            original={m:(m**3+11*m*y+3*y*y)%mod for m in scales if m not in pivots}
            for j,b in enumerate(pivots):
                original[b]=sum(elimination[m][j]*v for m,v in original.items() if m in elimination)%mod
            assert all(sum(cols[m][i]*original[m] for m in scales)%mod==0 for i in range(n))
            moved=dict.fromkeys(scales,0)
            for m,v in original.items():
                b=m
                while b%p==0:
                    b//=p
                if b!=1:
                    moved[b]=(moved[b]+v)%mod
            target=sum(v for m,v in original.items() if m%d==0)%mod
            assert target==sum(v for m,v in moved.items() if m%d==0)%mod
            assert not any(moved[m] for m in scales if m%p==0)
            error=[-sum(cols[m][i]*moved[m] for m in scales)%mod for i in range(n)]
            for b,row in zip(pivots,inv):
                moved[b]=(moved[b]+dot(row,error,mod))%mod
            assert all(sum(cols[m][i]*moved[m] for m in scales)%mod==0 for i in range(n))
            residual=(target-sum(v for m,v in moved.items() if m%d==0))%mod
            if d in chosen:
                h,unit=chosen[d]
                assert h%d
                for j,obs in data.items():
                    obs[x]=residual*pow(unit,-1,mod)%mod if j==h else 0
            else:
                assert not residual
            ledgers[d,x]=residual
    attained={}
    for h,obs in data.items():
        separation(obs,p,L,T)
        attained[h]=solve_even(obs,D,p,mod)[0]
    for (d,x),target in ledgers.items():
        rebuilt=0
        for h,obs in attained.items():
            weight=int(h%d==0)+sum(c for c,b in zip(he[h],pivots) if b%d==0)
            if weight%mod:
                rebuilt+=weight*obs[x]
        assert rebuilt%mod==target
    return len(ledgers),len(chosen),len(data)


def main():
    for args in ((25,1,8,11,(4,)),(41,1,14,17,(4,6)),(41,2,14,17,(4,6))):
        print('Transfer, elimination, absolute helper reconstruction mod p^3',args,
              complete_transfer(*args))
    count=0
    proper=0
    for L,ps in ((100,(101,127,251,1009)),(151,(157,257,509))):
        for p in ps:
            pivots,_,_,chosen=arithmetic(p,L,L//10,p)
            proper+=len(set(chosen)-set(pivots))
            for T in (1,2,3,7,11):
                correction=set().union(*(raw(b,T) for b in pivots))
                for h in {h for h,_ in chosen.values()}:
                    separation(correction|raw(h,T),p,L,T)
                    count+=1
    # The separated rational grid lemma itself has no lower bound p>L.
    for p in (3,5,7):
        for T in (1,2,7):
            nodes=set().union(*(raw(l,T) for l in range(2,13) if l%p))
            separation(nodes,p,12,T)
            count+=1
    print('Separate node-list certificates:',count,'; proper-divisor routes:',proper)


if __name__=='__main__':
    main()
