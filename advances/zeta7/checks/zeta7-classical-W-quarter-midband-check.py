from collections import Counter
from fractions import Fraction as F
from math import comb, factorial, isqrt, prod


def mul3(f,g):
    return [sum(f[i]*g[j-i] for i in range(j+1)) for j in range(4)]


def powers3(x, exponent):
    coeffs = [F(1)]
    for j in range(1,4):
        coeffs.append(coeffs[-1]*F(exponent-j+1,j))
    if not x:
        assert exponent >= 0
        return [F(int(j == exponent)) for j in range(4)]
    return [coeffs[j]*x**(exponent-j) if coeffs[j] else F(0) for j in range(4)]


def jets(n,k,monomial_degree):
    factor = [F(n-2*k),F(2),F(0),F(0)]
    factor = mul3(factor,powers3(F(n,2)-k,monomial_degree))
    for a in range(n):
        factor = mul3(factor,powers3(F(1,2)+a-k,6))
    for j in range(-n,2*n+1):
        if j != k:
            factor = mul3(factor,powers3(F(j-k),-4))
    return factor


def primes(lo, hi):
    return [p for p in range(lo,hi+1) if p >= 2 and
            all(p%j for j in range(2,isqrt(p)+1))]


def val(n,p):
    power = 0
    while n and n%p==0:
        n //= p
        power += 1
    return power


def mod(value,modulus):
    return value.numerator*pow(value.denominator,-1,modulus)%modulus


def harmonic(m,weight):
    return sum(F(1,j**weight) for j in range(1,m+1))


def classical_moments(n, shift=0):
    harmonic_table = {(j,h): harmonic(j+shift,h) for j in range(3*n+1) for h in range(5,9)}
    basic = [jets(n,j-n,0) for j in range(3*n+1)]
    for i in range(2*n+1):
        parts = [mul3(part,powers3(F(3*n,2)-j,2*i)) for j,part in enumerate(basic)]
        target = 360*sum(part[1] for part in parts)
        constant = -sum(prod(range(ell,ell+4))*part[4-ell]*harmonic_table[j,ell+4]
                        for j,part in enumerate(parts) for ell in range(1,5))
        yield constant,target


def profile_pivots(moments,n,p,value,precision=22,scale=12):
    modulus = p**precision
    moments = [mod(p**scale*(c+value*a),modulus) for c,a in moments]
    rows = [[moments[i+j] for j in range(n)] for i in range(n)]
    pivots = []
    for k in range(n):
        power,i,j = min((val(rows[i][j],p),i,j) if rows[i][j] else (precision,i,j)
                        for i in range(k,n) for j in range(k,n))
        if power == precision:
            pivots.extend([precision-scale]*(n-k))
            break
        pivots.append(power-scale)
        rows[k],rows[i] = rows[i],rows[k]
        for row in rows:
            row[k],row[j] = row[j],row[k]
        factor = p**power
        inv = pow(rows[k][k]//factor,-1,modulus//factor)
        for i in range(k+1,n):
            coef = rows[i][k]//factor*inv % (modulus//factor)
            if coef:
                for j in range(k+1,n):
                    rows[i][j] = (rows[i][j]-coef*rows[k][j])%modulus
    return pivots


def bad_pair_value(n,p,b,r):
    a = 3*n-p
    x = F(3*n,2)-b
    roots = [n+F(1,2)+i-b for i in range(n)]
    c = prod(z**6 for z in roots)/F((factorial(b)*factorial(a-b))**4)
    return c*2*x**(2*r+1)


def binom_square_collision(n,p):
    assert n%4==0 and 3*n//2<p<7*n/4
    s, d = n//4,p-3*n//2
    L = (p-n-1)//2
    a, b = L+d-1,L+s-d
    upper = 2*L-1
    left,right = comb(upper,a)%p,comb(upper,b)%p
    return left,right


def check_samples():
    exact_complete = 0
    exceptional = {2,3,5,7,11,13,23,37,359,463,16963,22271,87317,676411}
    for n in (8,12,16,20,24,28,32):
        s = n//4
        moments = list(classical_moments(n,s))
        for p in primes(3*n//2+1,2*n-1):
            a = 3*n-p
            B = 2*n-p+1
            J = max(0,a-(p-s)+1)
            U = max(0,min(s,2*p-3*n-s-1))
            if J:
                for r,(constant,target) in enumerate(moments):
                    expected = -F(5385,32)*sum(bad_pair_value(n,p,b,r) for b in range(p-s,a+1))
                    assert mod(p**12*constant-expected,p) == 0
                    assert mod(p**12*target,p) == 0
            fixed = profile_pivots(moments,n,p,F(0))
            other = profile_pivots(moments,n,p,F(5,2))
            assert fixed.count(-12)==J or p in (3,5,359)
            if not J:
                assert fixed.count(-11)==B
                assert fixed.count(-8)==U
            print(n,p,'B,J,U',B,J,U,'v',sum(fixed),'hist',sorted(Counter(fixed).items()),
                  'same-X',fixed==other,flush=True)
            if 4*p<7*n and p not in exceptional:
                if J:
                    M = 2*p-3*n-1
                    full = {-12:J,-11:B-2*J,-10:J,-8:J,-7:B-2*J+M,-6:J}
                else:
                    full = {-11:B,-8:U,-7:B+s-U,-6:U}
                assert sum(full.values())==n+1
                expected_full = [grade for grade,count in sorted(full.items()) for _ in range(count)]
                assert profile_pivots(moments,n+1,p,F(0))==expected_full, (n,p,expected_full)
                assert profile_pivots(moments,n+1,p,F(5,2))==expected_full, (n,p,expected_full)
                exact_complete += 2
                left,right = binom_square_collision(n,p)
                if expected_full[-1] == -6:
                    assert (sum(fixed)==sum(expected_full)+6) == ((left*left-right*right)%p!=0)
    print('Complete K=n+1 exact flag profiles:',exact_complete)
    left,right = binom_square_collision(728,1229)
    assert left and right and (left+right)%1229==0
    print('K=n exact binomial-square collision: n=728,p=1229, residues',left,right)


if __name__ == '__main__':
    check_samples()
