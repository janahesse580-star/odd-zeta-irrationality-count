from fractions import Fraction as F
from math import comb, factorial, isqrt


def primes(lo, hi):
    return [p for p in range(max(2,lo),hi+1) if all(p%d for d in range(2,isqrt(p)+1))]


def convolution(a,b):
    out=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            out[i+j]+=x*y
    return out


def evaluate(poly,x):
    value=0
    for coefficient in reversed(poly):
        value=value*x+coefficient
    return value


def valuation(q,p):
    q=F(q)
    if not q:
        return float('inf')
    a,b=q.numerator,q.denominator
    result=0
    while a%p==0:
        a//=p
        result+=1
    while b%p==0:
        b//=p
        result-=1
    return result


def residue(q,p):
    q=F(q)
    return q.numerator*pow(q.denominator,-1,p)%p


def add_scaled(polynomial,other,scale):
    for i,x in enumerate(other):
        polynomial[i]+=scale*x


def beta_transform(coefficients):
    q=[F(0)]*len(coefficients)
    basis=[F(1)]
    for j,a in enumerate(coefficients):
        if j:
            basis=convolution(basis,[1,F(-1,j)])
        add_scaled(q,basis,a)
    return q


def inverse_jet(q):
    jet=[F(1)]
    for i in range(1,7):
        jet.append(-sum(q[k]*jet[i-k] for k in range(1,min(i+1,len(q))))/q[0])
    return jet


def euler(polynomial):
    values=[evaluate(polynomial,n) for n in range(1,len(polynomial)+1)]
    result=F(0)
    for j in range(len(values)):
        result+=F((-1)**j,2**(j+1))*values[0]
        values=[b-a for a,b in zip(values,values[1:])]
    return result


def rational_head(q):
    polynomial=convolution(q,inverse_jet(q))
    assert polynomial[:7]==[q[0]]+[0]*6
    return -euler(polynomial[7:])


def exact_dyadic_bound(m,degree,power_q0=0,integrated=False):
    e=(degree+1).bit_length()-1 if integrated else degree.bit_length()-1
    after=(degree+6).bit_length()-1
    return m+(13 if integrated else 6)*e+8*after+6*power_q0


def jet_base_checks():
    forced=0
    for m,b in [(4,2),(6,4),(8,4),(10,6),(14,6),(16,8),(22,10)]:
        p0=[0]*m+[comb(b,j)*(-2)**j for j in range(b+1)]
        q=beta_transform(p0)
        assert q[0]==1
        rational=rational_head(q)
        degree=m+b
        assert valuation(rational,2)>=-exact_dyadic_bound(m,degree)
        e=degree.bit_length()-1
        for p in primes(3,degree):
            bound=0
            while p**(bound+1)<=degree:
                bound+=1
            assert valuation(rational,p)>=-7*bound
            if 2*p<=degree:
                continue
            tail=sum(p0[p:])
            obtained=residue(p**7*rational,p)
            assert obtained==residue(F(tail**7,2),p), (m,b,p)
            forced+=bool(obtained)
    print(f"single-booster jet transform: {forced} exact seventh-layer residues")


def two_booster_checks():
    outer=middle=coeff_check=0
    balanced_upper=balanced_inner=large_prime_depth=0
    table=[]
    for n,m in [(2,2),(4,4),(8,6),(8,8),(8,10),(12,12),(16,16)]:
        L=2*n
        degree=m+L
        C=factorial(degree+1)//(factorial(m)*factorial(L))
        half=[(-1)**j*comb(n,j)*2**j for j in range(n+1)]
        three=[(-1)**j*comb(n,j)*4**j for j in range(n+1)]
        p0=[0]*m+convolution(half,three)
        q=beta_transform([F(C*a,j+1) for j,a in enumerate(p0)])
        e_i=convolution([comb(n,j) for j in range(n+1)],[comb(n,j)*3**j for j in range(n+1)])
        assert q[0]==sum(F((-1)**i*e_i[i]*comb(m+i,i),comb(L,i)) for i in range(L+1))
        assert q[0]>0
        if n in (4,8,16) and m in range(n-2,n+3,2):
            assert valuation(q[0],2)==valuation(C,2)
        head=rational_head(q)/q[0]
        assert valuation(head,2)>=-exact_dyadic_bound(m,degree,valuation(q[0],2),True)-valuation(q[0],2)
        for p in primes(degree+2,5000):
            if q[0].numerator%p:
                continue
            v = euler(q[1:])
            if valuation(q[1],p)==0 and valuation(v,p)==0:
                assert valuation(head,p)==-7*valuation(q[0],p), (m,n,p)
                large_prime_depth+=1
        positive=[(-1)**j*x for j,x in enumerate(p0[m:])]
        for j in range(1,L):
            assert (j+1)*positive[j+1]==6*(n-j)*positive[j]+8*(L-j+1)*positive[j-1]
            coeff_check+=1
        for p in primes(3,degree+1):
            ep=0
            while p**(ep+1)<=degree+1:
                ep+=1
            hp=max(0,ep+valuation(q[0],p)-valuation(C,p))
            assert valuation(head,p)>=-7*(ep+hp), (m,n,p)
            if m==n and n<p<=degree:
                assert valuation(p0[p-1],p)==0, (m,n,p)
                if 2*p-1<=degree:
                    assert valuation(p0[2*p-1],p)>0, (m,n,p)
                if 2*p>degree+1:
                    assert valuation(head,p)>=0, (m,n,p)
                    balanced_upper+=1
                elif 2*p<degree:
                    assert valuation(q[0],p)==0 and valuation(head,p)>=-3, (m,n,p)
                    balanced_inner+=1
            if p>max(m,L):
                if p>degree:
                    continue
                d=p-m-1
                assert residue(q[0],p)==residue(F(positive[d],comb(L,d)),p)
                if residue(q[0],p):
                    assert valuation(head,p)>=0
                    outer+=1
            elif max(m,(degree+1)//2)<p<=L and 2*p>degree+1:
                assert all(valuation(x,p)>=-1 for x in q)
                assert residue(p*q[0],p)==residue(C*p0[p-1],p)
                if residue(p*q[0],p):
                    assert valuation(q[0],p)==-1 and valuation(head,p)>=0
                    middle+=1
        table.append((m,n,valuation(q[0],2),max(0,-valuation(head,2)),len(str(head.denominator))))
    print(f"two boosters: {coeff_check} polynomial recurrence cases, {outer} outer and {middle} middle p-unit rational heads")
    print(f"balanced m=N: {balanced_upper} upper-band units and {balanced_inner} inner-band depth bounds")
    print(f"large prime factors of q0: {large_prime_depth} exact depth equalities")
    print("m,n,v2(q0),dyadic head depth,decimal digits of reduced head denominator")
    for row in table:
        print(*row)


if __name__ == '__main__':
    jet_base_checks()
    two_booster_checks()
