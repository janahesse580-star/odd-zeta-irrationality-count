"""Check auxiliary and intermediate-prime valuations of the triple-lobe kernel."""

from fractions import Fraction
from math import comb, factorial, prod


def convolution(a, b, modulus):
    return [sum(a[j]*b[i-j] for j in range(i+1)) % modulus for i in range(3)]


def pole_jets(n, p, modulus):
    scale_exponent = 6*(n//p)
    scale_unit = pow(factorial(n)//p**(n//p), 6, modulus)
    indices = [*range(n+1), *range(2*n,3*n+1)]
    for j in indices:
        alpha = scale_exponent
        x = 3*n//2-j
        jets = [scale_unit*x % modulus, scale_unit*p % modulus, 0]
        for other in indices:
            if other == j:
                continue
            factor = other-j
            if factor % p == 0:
                alpha -= 3
                factor //= p
                step = 1
            else:
                step = p
            inverse = pow(factor,-1,modulus)
            multiplier = pow(inverse,3,modulus)
            ratio = inverse*step % modulus
            jets = convolution(jets,[multiplier,-3*ratio*multiplier,6*ratio*ratio*multiplier],modulus)
        yield j,alpha,jets,[x*x % modulus,2*x*p % modulus,p*p % modulus]


def modular_moments(n, shift, count, p, precision):
    assert p*p > 3*n+shift
    modulus = p**precision
    poles = list(pole_jets(n,p,modulus))
    cap = max(0,max(7-alpha for _,alpha,_,_ in poles))
    harmonic = scaled_harmonics(3*n+shift,p,modulus)
    constant,target = [0]*count,[0]*count
    for j,alpha,jets,monomial in poles:
        a = pow(p,cap+alpha-7,modulus)
        b = 360*pow(p,cap+alpha,modulus) % modulus
        weights = [(-prod(range(3-k,7-k))*harmonic[7-k][j+shift]*a) % modulus
                   for k in range(3)]
        for d in range(count):
            constant[d] = (constant[d]+sum(u*v for u,v in zip(jets,weights))) % modulus
            target[d] = (target[d]+b*jets[0]) % modulus
            jets = convolution(jets,monomial,modulus)
    return constant,target,cap


def scaled_harmonics(limit, p, modulus):
    output = {}
    for order in (5,6,7):
        values = [0]
        scale = p**order
        for k in range(1,limit+1):
            if k % p:
                next_value = scale*pow(k,-order,modulus)
            else:
                next_value = pow(k//p,-order,modulus)
            values.append((values[-1]+next_value) % modulus)
        output[order] = values
    return output


def determinant_valuation(matrix, p, precision):
    modulus = p**precision
    valuation = 0
    profile = [0]
    while matrix:
        pivot = next(((i,j) for i,row in enumerate(matrix)
                      for j,value in enumerate(row) if value % p),None)
        if pivot is None:
            assert modulus > p, 'insufficient precision'
            valuation += len(matrix)
            profile.append(0)
            modulus //= p
            matrix = [[value//p for value in row] for row in matrix]
            continue
        profile[-1] += 1
        i,j = pivot
        pivot_row = matrix.pop(i)
        inverse = pow(pivot_row[j],-1,modulus)
        for row in matrix:
            factor = row.pop(j)*inverse % modulus
            row[:] = [(entry-factor*other) % modulus
                      for entry,other in zip(row,pivot_row[:j]+pivot_row[j+1:])]
    return valuation, profile


def probe(n,p,points=(0,1,2,-1),precision=23):
    size = 3*n//2
    constant,target,cap = modular_moments(n,n//16,2*size-1,p,precision)
    modulus = p**precision
    results = []
    for x in points:
        moments = [(a+x*b) % modulus for a,b in zip(constant,target)]
        value,profile = determinant_valuation([moments[i:i+size] for i in range(size)],p,precision)
        results.append(value-cap*size)
        print(f'n={n}, p={p}, X={x}: exact {results[-1]}, local rank profile {profile}',flush=True)
    return results


def check_laurent():
    values = []
    for k in (1,3,5):
        jet = [sum(Fraction(comb(k,i))*(-Fraction(1,2))**(k-i)*comb(2+j-i,2)
                   for i in range(min(k,j)+1)) for j in range(3)]
        # The Laurent jet at v=-1/2 has an extra minus from (v-1/2)^(-3),
        # which cancels the minus from the truncated harmonic head.
        values.append(sum(c*prod(range(r,r+4)) for c,r in zip(jet,range(3,0,-1))))
    assert values == [-240,0,3]
    assert values[0]*values[2]-values[1]**2 == -720
    assert 360*24-120**2 == -5760


def check_budgets():
    f = Fraction
    intervals = [(f(2),f(33,16),f(31,2),f(-2)), (f(33,16),f(37,16),f(157,8),f(-4)),
                 (f(37,16),f(75,32),f(231,8),f(-8)), (f(75,32),f(41,16),f(153,4),f(-12)),
                 (f(41,16),f(49,16),f(735,16),f(-15))]
    outer = sum(offset*(hi-lo)+slope*(hi**2-lo**2)/2 for lo,hi,offset,slope in intervals)
    assert outer + f(1,2) == f(4125,512)
    lower = f(49,32)
    upper = f(2)
    refined = f(27,2)*(upper-lower)-(upper**2-lower**2)/2
    assert refined == f(11265,2048)


if __name__ == '__main__':
    check_laurent()
    check_budgets()
    assert probe(64,149) == [-83*64//8]*4
    for prime in [101,103,107,113,127]:
        assert probe(64,prime,points=(0,1)) == [-678]*2
