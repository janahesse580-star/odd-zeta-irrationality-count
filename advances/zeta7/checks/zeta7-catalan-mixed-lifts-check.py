"""Exact Catalan mixed sixth lifts and next Schur digits of the full determinant."""

from fractions import Fraction as F
from math import comb, factorial, prod
from pathlib import Path
from runpy import run_path


low = run_path(str(Path(__file__).with_name('zeta7-catalan-low-prime-blocks-check.py')))
isotropy = run_path(str(Path(__file__).with_name('zeta7-catalan-sixth-isotropy-check.py')))
base = low['base']
mod = base['residue']
rank = low['rank']
kernel = isotropy['kernel']


def fraction_mod(x, modulus):
    x = F(x)
    return x.numerator*pow(x.denominator, -1, modulus)%modulus


def valuation_int(x,p):
    if x == 0:
        return float('inf')
    n = 0
    while x%p == 0:
        x //= p
        n += 1
    return n


def determinant_mod(matrix,p,precision):
    modulus = p**precision
    rows = [[x%modulus for x in row] for row in matrix]
    order = 0
    val = 1
    for j in range(len(rows)):
        while True:
            pivot = next((i for i in range(j,len(rows)) if rows[i][j]%p),None)
            if pivot is not None:
                break
            order += 1
            if order >= precision:
                return 0
            for row in rows[j:]:
                row[j] //= p
            modulus //= p
            for row in rows[j:]:
                row[j:] = [x%modulus for x in row[j:]]
        if pivot != j:
            rows[pivot],rows[j] = rows[j],rows[pivot]
            val = -val
        value = rows[j][j]
        val = val*value%modulus
        inverse = pow(value,-1,modulus)
        for row in rows[j+1:]:
            factor = row[j]*inverse%modulus
            row[j:] = [(x-factor*y)%modulus for x,y in zip(row[j:],rows[j][j:])]
    return (val%modulus)*p**order


def inverse_mod(matrix,p):
    n = len(matrix)
    rows = [[x%p for x in row]+[int(i==j) for j in range(n)] for i,row in enumerate(matrix)]
    for j in range(n):
        pivot = next(i for i in range(j,n) if rows[i][j]%p)
        rows[j],rows[pivot] = rows[pivot],rows[j]
        inverse = pow(rows[j][j],-1,p)
        rows[j] = [x*inverse%p for x in rows[j]]
        for i in range(n):
            if i != j:
                coeff = rows[i][j]
                rows[i] = [(x-coeff*y)%p for x,y in zip(rows[i],rows[j])]
    return [row[n:] for row in rows]


def multiply(A,B,p):
    return [[sum(x*y for x,y in zip(row,col))%p for col in zip(*B)] for row in A]


def schur_next(p,m,k,l,delta,gamma,heads):
    removed = set(range(l*p+1,l*p+delta+1))
    outside = [{j:1} for j in range(k) if j not in removed]
    inside = []
    for i in range(delta):
        vector = {}
        for j,g in enumerate(gamma):
            vector[j*p+i+1] = g
            vector[j*p+i] = -g
        inside.append(vector)
    values = [fraction_mod(p**7*h,p**3) for h in heads]

    def entry(u,v):
        return sum(a*b*values[i+j] for i,a in u.items() for j,b in v.items())%p**3

    top = [[entry(u,v)%p for v in outside] for u in outside]
    cross = [[entry(u,v) for v in inside] for u in outside]
    bottom = [[entry(u,v) for v in inside] for u in inside]
    assert all(x%p==0 for row in cross+bottom for x in row)
    first = [[x//p for x in row] for row in bottom]
    vectors = kernel(first,p)
    if not vectors:
        return 0,0
    left = multiply([[x//p for x in row] for row in cross],list(zip(*vectors)),p)
    right = multiply(inverse_mod(top,p),left,p)
    product = multiply(list(zip(*left)),right,p)
    second = []
    for i,x in enumerate(vectors):
        row = []
        for j,y in enumerate(vectors):
            value = sum(x[a]*first[a][b]*y[b] for a in range(delta) for b in range(delta))
            assert value%p==0
            row.append((value//p-product[i][j])%p)
        second.append(row)
    return len(vectors),rank(second,p)


def harmonic(n):
    return sum((F(1,j) for j in range(1,n+1)),F(0))


def binomial_two_digits(q,b,ell,k,p):
    if k<=b:
        return comb(q,ell)*comb(b,k)*(1+p*(q*harmonic(b)-ell*harmonic(k)-(q-ell)*harmonic(b-k)))
    return p*(-1)**(k-b+1)*q*comb(q-1,ell)*F(factorial(b)*factorial(k-b-1),factorial(k))


def harmonic_lift(p,q,b,I,w):
    a = (p+1)//2
    alpha = F(1,2)
    m = q*p+b
    C_m = prod(alpha-j for j in range(m+1))/factorial(m)
    shift = int(w>=a)
    k = a-1-w+p*shift
    total = sum(
        (-1)**ell*binomial_two_digits(q,b,ell,k,p)
        / ((alpha-k-ell*p)*(2*I+2*ell+2*shift+1)**7)
        for ell in range((m-k)//p+1)
    )
    return -(-1)**((q+b-k)%2)*C_m/p*total


def two_corner_check(p,b,delta):
    a = (p+1)//2
    d = p-b-1
    q0 = comb(d+a,d)
    ell = min(delta,max(0,d-1))
    tau = max(0,2*delta-a-d)
    assert ell+tau <= delta
    f = []
    for n in range(2*delta):
        k = a-1-n+p*int(n>=a)
        polynomial = F(prod(a-1-n+j for j in range(1,d+1)),factorial(d))
        exact = F((-1)**k*comb(b,k),n+1)
        assert mod(polynomial/(n+1)-exact,p)==0
        f.append(mod(exact,p))
    for n in range(2*delta-1):
        leading = sum((-1)**j*comb(n,j)*(f[j+1]-f[j]+q0*pow((j+1)*(j+2),-1,p))
                      for j in range(n+1))
        trailing = sum((-1)**j*comb(n,j)*(int(j+1>=a)*f[j+1]-int(j>=a)*f[j])
                       for j in range(n+1))
        if n>d-2:
            assert leading%p==0
        if n<a+d-1:
            assert trailing%p==0
        if n==a+d-1:
            assert trailing%p!=0
    return tau


def verify():
    harmonic_cases = corner_cases = deeper = independent = 0
    for p in (13,17,19,23,29,37):
        for b in range((p+1)//2,p):
            for d in range(1,(p+1)//2):
                two_corner_check(p,b,d)
                corner_cases += 1
    actual_orders = []
    for p,q,b,L,s in [(13,0,10,1,4),(13,1,10,1,4),(17,0,11,1,5),
                     (17,0,14,1,6),(17,0,10,1,7),(19,0,14,1,8),
                     (23,1,20,1,11),(29,1,21,1,9)]:
        m = q*p+b
        k = L*p+s
        delta = min(s-1,p-s)
        weights = base['coefficient_array'](m)
        heads = [base['rational_part'](2*v,weights) for v in range(2*k-1)]
        for I in range(2*L+1):
            for w in range(min(p-1,2*k-2-p*I)):
                actual = p**6*(heads[p*I+w+1]-heads[p*I+w])
                assert fraction_mod(actual-harmonic_lift(p,q,b,I,w),p*p)==0, (p,q,b,I,w)
                harmonic_cases += 1
        c = [low['top_moment'](q,i) for i in range(2*L+2)]
        A = [right-left for left,right in zip(c,c[1:])]
        gamma = low['monic_coefficients'](A,L,p)
        e,second_rank = schur_next(p,m,k,L,delta,gamma,heads)
        assert e>0
        precision = delta+e+7 if second_rank==e else delta+7
        modulus = p**precision
        det = []
        for x in (0,1,2):
            matrix = [[fraction_mod(p**7*(heads[i+j]+x),modulus) for j in range(k)] for i in range(k)]
            det.append(determinant_mod(matrix,p,precision))
        assert det[0]==det[1]==det[2]
        independent += 1
        rv = valuation_int(det[0],p)
        if second_rank==e:
            assert rv==delta+e
            deeper += 1
        else:
            assert rv>delta+e
        actual_orders.append((p,q,b,L,s,delta,e,second_rank,rv))
    return harmonic_cases,corner_cases,deeper,independent,actual_orders


if __name__ == '__main__':
    print('Harmonic cases, corner checks, exact deeper, X-independent, orders:',verify())
