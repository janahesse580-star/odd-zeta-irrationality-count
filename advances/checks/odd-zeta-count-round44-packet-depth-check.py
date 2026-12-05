"""Check fixed-depth packet restriction and lifting on true rational root grids."""

from fractions import Fraction as F
from functools import lru_cache
from math import comb, gcd


def reduce(value, modulus):
    value=F(value)
    return value.numerator*pow(value.denominator,-1,modulus)%modulus


@lru_cache(None)
def binomial_at(value,j,p,precision):
    """Exact by Vandermonde and k*C(delta,k)=delta*C(delta-1,k-1)."""
    if not j:
        return 1
    modulus=p**precision
    divisor=1
    while divisor*p<=j:
        divisor*=p
    representative=reduce(value,modulus*divisor)
    return comb(representative,j)%modulus


@lru_cache(None)
def packet_coeff(m,l,r,T):
    """Newton coefficients by exact finite differences, independently of Q(t)."""
    return sum((-1 if (l-k)%2 else 1)*comb(l,k)*comb(r+T*k,m)
               for k in range(l+1))


def roots(B,T,p):
    """Signed physical roots from genuine reduced denominator tracks."""
    return tuple(sorted(F(a,d) for d in range(2,B+1) if d%p
                        for a in range(-T*d+1,T*d) if gcd(a,d)==1))


def locate(x,T):
    r=reduce(x,T)
    return r,(x-r)/T


def verify_upper(B,T,p,P,M):
    modulus=p**P
    points=roots(B,T,p)
    packets={r:[] for r in range(T)}
    for x in points:
        r,z=locate(x,T)
        packets[r].append((x,z))
    comparisons=0
    vanishings=0
    for m in range(M+1):
        bound=min(m,m//T+P-1)
        for r,packet in packets.items():
            for l in range(m//T+1,bound+1):
                assert packet_coeff(m,l,r,T)%p**(l-m//T)==0
            for l in range(bound+1,m+1):
                assert packet_coeff(m,l,r,T)%modulus==0
                vanishings+=1
            coeff=[packet_coeff(m,l,r,T)%modulus for l in range(bound+1)]
            for x,z in packet:
                reconstructed=sum(c*binomial_at(z,l,p,P) for l,c in enumerate(coeff))
                assert reconstructed%modulus==binomial_at(x,m,p,P)
                comparisons+=1
    return comparisons,vanishings


def verify_graded(T,p,top):
    comparisons=0
    for j in range(top+1):
        assert packet_coeff(T*j,j,0,T)==1
        for l in range(T*j+1):
            c=packet_coeff(T*j,l,0,T)
            if l<j:
                assert c==0
            if l>j:
                assert c%p**(l-j)==0
            comparisons+=1
    return comparisons


def inverse_weights(j,T,p,P):
    modulus=p**P
    coeff=[1]
    for l in range(j+1,j+P):
        coeff.append(-sum(c*packet_coeff(T*i,l,0,T)
                          for i,c in enumerate(coeff,j))%modulus)
        assert coeff[-1]%p**(l-j)==0
    for l in range(T*(j+P-1)+1):
        new_coeff=sum(c*packet_coeff(T*i,l,0,T) for i,c in enumerate(coeff,j))
        assert new_coeff%modulus==int(l==j)
    return coeff


def precision_indicator(v,P,modulus):
    return sum(comb(2*P-1,i)*pow(v,i,modulus)*pow(1-v,2*P-1-i,modulus)
               for i in range(P,2*P))%modulus


def verify_lower(B,T,p,P,J):
    modulus=p**P
    comparisons=0
    first_layer=0
    even_comparisons=0
    pts=roots(B,T,p)
    where={x:locate(x,T) for x in pts}
    inverses=[inverse_weights(j,T,p,P) for j in range(J+1)]
    for r in range(T):
        lifted={}
        target={}
        for x in pts:
            s,z=where[x]
            v=binomial_at(x-r+T-1,T-1,p,P)
            assert v%p==int(s==r)
            I=precision_indicator(v,P,modulus)
            assert I==int(s==r)
            for j,coeff in enumerate(inverses):
                poly=sum(c*binomial_at(x-r,T*i,p,P) for i,c in enumerate(coeff,j))
                value=I*poly%modulus
                expect=int(s==r)*binomial_at(z,j,p,P)
                assert value==expect
                lifted[x,j]=value
                target[x,j]=expect
                comparisons+=1
                simple=binomial_at(x-r+T-1,T-1,p,1)*binomial_at(x-r,T*j,p,1)%p
                assert value%p==simple==int(s==r)*binomial_at(z,j,p,1)
                first_layer+=1
        if p!=2:
            halve=pow(2,-1,modulus)
            for x in pts:
                if x<0:
                    continue
                for j in range(J+1):
                    even=halve*(lifted[x,j]+lifted[-x,j])%modulus
                    expect=halve*(target[x,j]+target[-x,j])%modulus
                    assert even==expect
                    even_comparisons+=1
    return comparisons,first_layer,even_comparisons


def apply_block(matrix,vector,modulus):
    return [sum(a*b for a,b in zip(row,vector))%modulus for row in matrix]


def invert_block(matrix,p,modulus):
    n=len(matrix)
    rows=[list(row)+[int(i==j) for j in range(n)] for i,row in enumerate(matrix)]
    for j in range(n):
        k=next(i for i in range(j,n) if rows[i][j]%p)
        rows[j],rows[k]=rows[k],rows[j]
        inv=pow(rows[j][j],-1,modulus)
        rows[j]=[inv*x%modulus for x in rows[j]]
        for i in range(n):
            if i!=j:
                v=rows[i][j]
                rows[i]=[(x-v*y)%modulus for x,y in zip(rows[i],rows[j])]
    assert all(row[:n]==[int(i==j) for j in range(n)] for i,row in enumerate(rows))
    return [row[n:] for row in rows]


def solve_block_profile(blocks,diagonals,profile,count,modulus):
    solved=[]
    for i in range(count):
        rhs=profile[i].copy()
        for j,c in enumerate(solved):
            rhs=[(r-y)%modulus for r,y in zip(rhs,apply_block(blocks[i,j],c,modulus))]
        solved.append(apply_block(diagonals[i],rhs,modulus))
    return solved


def reconstruct_block(blocks,solved,i,T,modulus):
    result=[0]*T
    for j,c in enumerate(solved):
        result=[(v+w)%modulus for v,w in zip(result,apply_block(blocks[i,j],c,modulus))]
    return result


def verify_complete_blocks(B,T,p,P,L):
    """Invert over Z/p^P, independently of the isolated packet construction."""
    modulus=p**P
    count=L+P-1
    degree=count*T-1
    checked_rows=count+P+1
    blocks={}
    entries=0
    for i in range(checked_rows):
        for j in range(count):
            block=[]
            for r in range(T):
                row=[]
                for ell in range(T):
                    a=packet_coeff(T*j+ell,i,r,T)
                    if i<j:
                        assert a==0
                    elif i==j:
                        assert (a-comb(r,ell))%p==0
                    else:
                        assert a%p**(i-j)==0
                    row.append(a%modulus)
                    entries+=1
                block.append(row)
            blocks[i,j]=block

    diagonals=[invert_block(blocks[j,j],p,modulus) for j in range(count)]
    profiles=[[[((r+1)**3+7*(i+1)**2+11*r*i)%modulus for r in range(T)]
               for i in range(L)],
              [[int(r==(T-1)//2 and i==L-1)*(1+p)%modulus for r in range(T)]
               for i in range(L)]]
    if T<=3:
        profiles.extend([[[int(i==j and r==s) for r in range(T)] for i in range(L)]
                         for j in range(L) for s in range(T)])
    points=roots(B,T,p)
    global_values={x:[binomial_at(x,i,p,P) for i in range(degree+1)] for x in points}
    local_values={x:(r,[binomial_at(z,i,p,P) for i in range(L)])
                  for x in points for r,z in (locate(x,T),)}
    values=0
    coefficient_checks=0
    first_layer=0
    for profile in profiles:
        long=profile+[[0]*T for _ in range(checked_rows-L)]
        solved=solve_block_profile(blocks,diagonals,long,count,modulus)
        for i,c in enumerate(solved):
            if i>=L:
                assert all(value%p**(i-L+1)==0 for value in c)
            for ell,value in enumerate(c):
                expected=sum((-1 if (ell-r)%2 else 1)*comb(ell,r)*long[i][r]
                             for r in range(ell+1))
                assert (value-expected)%p==0
                first_layer+=1

        for i in range(checked_rows):
            assert reconstruct_block(blocks,solved,i,T,modulus)==long[i]
            coefficient_checks+=T
        coefficients=[value for block in solved for value in block]
        assert len(coefficients)==degree+1
        for x,(r,local) in local_values.items():
            got=sum(a*b for a,b in zip(coefficients,global_values[x]))%modulus
            expected=sum(profile[j][r]*v for j,v in enumerate(local))%modulus
            assert got==expected
            values+=1
    weights=[p**max(0,i+P-L) for i in range(L)]
    shortened=[[x*w%modulus for x in row] for row,w in zip(profiles[0],weights)]
    long=shortened+[[0]*T for _ in range(checked_rows-L)]
    solved=solve_block_profile(blocks,diagonals,long,L,modulus)
    assert all(value%w==0 for row,w in zip(solved,weights) for value in row)
    for i in range(checked_rows):
        assert reconstruct_block(blocks,solved,i,T,modulus)==long[i]
    coefficients=[value for row in solved for value in row]
    assert len(coefficients)==L*T
    for x,(r,local) in local_values.items():
        got=sum(a*b for a,b in zip(coefficients,global_values[x]))%modulus
        assert got==sum(row[r]*v for row,v in zip(shortened,local))%modulus

    return entries,len(profiles),values,coefficient_checks,first_layer,len(points),checked_rows*T


def main():
    cases=[(3,1,8,1,13,3),(3,1,8,4,13,3),(3,2,8,3,25,2),
           (5,1,7,4,17,3),(5,2,7,3,30,2),(2,2,7,4,13,2)]
    sums=[0]*6
    block_sums=[0]*7
    for p,k,B,P,M,J in cases:
        T=p**k
        u,v=verify_upper(B,T,p,P,M)
        w=verify_graded(T,p,J+P-1)
        a,b,c=verify_lower(B,T,p,P,J)
        totals=(u,v,w,a,b,c)
        sums=[m+n for m,n in zip(sums,totals)]
        print('p, T, P, B:',p,T,P,B,'  checks:',totals)
        blocks=verify_complete_blocks(B,T,p,P,J+1)
        block_sums=[m+n for m,n in zip(block_sums,blocks)]
        print('  Complete block checks:',blocks)
        binomial_at.cache_clear()
        packet_coeff.cache_clear()
    print('Totals (upper values, upper vanishing, graded, lower values, P=1 compatibility, even):',sums)
    print('Complete block totals (entries, profiles, root values, coefficients, P=1 compatibility,',
          'weighted root values, weighted coefficients):',block_sums)


if __name__=='__main__':
    main()
