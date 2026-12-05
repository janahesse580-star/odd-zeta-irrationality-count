"""Check the leading X derivative on the p-adically orthogonalized tail."""

from math import comb, factorial
from pathlib import Path
from runpy import run_path

directory = Path(__file__).parent
published = directory / 'zeta7-classical-two-lobe-kernel-check.py'
source = published if published.exists() else directory / 'zeta7-triple-lobe-modular-check.py'
base = run_path(str(source))


def inverse(matrix,p,modulus):
    size = len(matrix)
    rows = [row + [int(i==j) for j in range(size)] for i,row in enumerate(matrix)]
    for i in range(size):
        k = next(k for k in range(i,size) if rows[k][i] % p)
        rows[i],rows[k] = rows[k],rows[i]
        z = pow(rows[i][i],-1,modulus)
        rows[i] = [z*x % modulus for x in rows[i]]
        for k in range(size):
            if k!=i:
                z = rows[k][i]
                rows[k] = [(x-z*y) % modulus for x,y in zip(rows[k],rows[i])]
    return [row[size:] for row in rows]


def multiply(a,b,modulus,size):
    return [sum(a[j]*b[i-j] for j in range(len(a)) if 0<=i-j<len(b)) % modulus
            for i in range(size)]


def shifted(x,n,power,p):
    return [comb(power,i)*pow(x,power-i,p) % p if i<=power else 0 for i in range(n)]


def check(n,p):
    precision = 20
    modulus = p**precision
    core_modulus = p**7
    size = 3*n//2
    shift = n//16
    constant,target,cap = base['modular_moments'](n,shift,2*size-1,p,precision)
    pair_positive = [j for j in range(2*n-p,n+1) if 3*n-p>2*j]
    pair = [pow((3*n-p-2*j)*pow(2,-1,modulus),2,modulus) for j in pair_positive]
    single_x = [3*n//2-j for j in range(n+p+1,3*n+1)]
    single = [x*x % modulus for x in single_x]
    sites = [(y,k,9) for y in pair for k in (0,1)]
    sites.extend((y,0,7) for y in single)
    sites.extend((y,1,5) for y in single)
    first = len(sites)
    d = size-first
    assert d == p-3*n//2-1
    evaluation = [[comb(i,k)*pow(y,i-k,modulus) % modulus if i>=k else 0
                   for i in range(first)] for y,k,_ in sites]
    polys = list(map(list,zip(*inverse(evaluation,p,modulus))))
    weights = [w for _,_,w in sites] + [3]*d
    tail = [1]
    for y in pair+single:
        tail = multiply(tail,[y*y,-2*y,1],modulus,len(tail)+2)
    for i in range(d):
        polys.append([0]*i+tail)

    def matrix_entry(i,j,moments):
        return sum(a*b*moments[k+l] for k,a in enumerate(polys[i]) if a
                   for l,b in enumerate(polys[j]) if b) % modulus

    normalized = []
    for i in range(first):
        row = []
        for j in range(size):
            needed = cap-(weights[i]+weights[j])//2
            value = matrix_entry(i,j,constant)
            assert value % p**needed == 0
            row.append(value//p**needed % core_modulus)
        normalized.append(row)
    head_inverse = inverse([row[:first] for row in normalized],p,core_modulus)
    orthogonal = []
    for t in range(d):
        col = [row[first+t] for row in normalized]
        corrected = polys[first+t] + [0]*(size-len(polys[first+t]))
        for i in range(first):
            coefficient = sum(a*b for a,b in zip(head_inverse[i],col)) % core_modulus
            coefficient *= p**((weights[i]-3)//2)
            for j,u in enumerate(polys[i]):
                corrected[j] = (corrected[j]-coefficient*u) % modulus
        orthogonal.append(corrected)

    unit = pow(factorial(n),6,p)
    def h3(x,j):
        jet = shifted(x,4,2*j+1,p)
        for root in range(-d,d+1):
            jet = multiply(jet,shifted(x-root,4,2,p),p,4)
        for root in range(d+1,n//2):
            for sign in (-1,1):
                jet = multiply(jet,shifted(x-sign*root,4,3,p),p,4)
        return unit*jet[3] % p

    for i in range(d):
        for j in range(d):
            polynomial = multiply(orthogonal[i],orthogonal[j],modulus,2*size-1)
            value = sum(a*b for a,b in zip(polynomial,target)) % modulus
            assert value % p**(cap+4) == 0, (n,p,i,j,value)
            actual = value//p**(cap+4) % p
            c = sum(h3(x,i+j) for x in range(-d,d+1))
            predicted = 45*pow(4,-1,p)*c % p
            assert actual == predicted, (n,p,i,j,actual,predicted)
    print(f'n={n}, p={p}: all {d*d} derivative entries agree',flush=True)


def check_parameter(n,p,y0):
    precision = 19
    modulus = p**precision
    field = p**(precision-7)
    size = 3*n//2
    shift = n//16
    constant,target,cap = base['modular_moments'](n,shift,2*size-1,p,precision)
    assert all(x%p**7 == 0 for x in target)
    moments = [(a+y0*b//p**7) % field for a,b in zip(constant,target)]
    collapse = 3*y0*pow(4*(3*y0-2),-1,field) % field
    pair_positive = [j for j in range(2*n-p,n+1) if 3*n-p>2*j]
    pair = [pow((3*n-p-2*j)*pow(2,-1,field),2,field) for j in pair_positive]
    singles = [(3*n//2-j)**2 for j in range(n+p+1,3*n+1)]
    sites = [(x,k,9) for x in pair for k in (0,1)]
    sites.extend((x,0,7) for x in singles)
    sites.extend((x,1,5) for x in singles)
    first = len(sites)
    d = size-first
    evaluation = [[comb(i,k)*pow(y,i-k,field) % field if i>=k else 0
                   for i in range(first)] for y,k,_ in sites]
    polys = list(map(list,zip(*inverse(evaluation,p,field))))
    weights = [w for _,_,w in sites] + [3]*d
    tail = [1]
    for x in pair:
        c = collapse*p*p
        tail = multiply(tail,[(x-c)**2,-2*(x+c),1],field,len(tail)+2)
    for x in singles:
        tail = multiply(tail,[x*x,-2*x,1],field,len(tail)+2)
    for i in range(d):
        polys.append([0]*i+tail)

    normalized = []
    for i,poly in enumerate(polys):
        moment_vec = [sum(v*moments[j+k] for k,v in enumerate(poly)) % field
                      for j in range(size)]
        row = []
        for j,other in enumerate(polys):
            value = sum(a*b for a,b in zip(moment_vec,other)) % field
            needed = cap-(weights[i]+weights[j])//2
            assert value%p**needed == 0,(n,p,y0,i,j,value)
            row.append(value//p**needed % p)
        normalized.append(row)
    head_inverse = inverse([row[:first] for row in normalized[:first]],p,p)
    unit = pow(factorial(n),6,p)

    def h3(x,j):
        jet = shifted(x,4,2*j+1,p)
        for root in range(-d,d+1):
            jet = multiply(jet,shifted(x-root,4,2,p),p,4)
        for root in range(d+1,n//2):
            for sign in (-1,1):
                jet = multiply(jet,shifted(x-sign*root,4,3,p),p,4)
        return unit*jet[3] % p

    for i in range(d):
        for j in range(d):
            row = normalized[first+i][:first]
            col = [x[first+j] for x in normalized[:first]]
            correction = sum(row[u]*head_inverse[u][v]*col[v]
                             for u in range(first) for v in range(first))
            actual = (normalized[first+i][first+j]-correction) % p
            c = sum(h3(x,i+j) for x in range(-d,d+1))
            predicted = 15*pow((3*y0-2)**2,-1,p)*c % p
            assert actual == predicted, (n,p,y0,i,j,actual,predicted)
    print(f'n={n}, p={p}, Y={y0}: all {d*d} symbolic-layer entries agree',flush=True)


if __name__ == '__main__':
    for n,p in [(16,29),(32,53),(32,59),(32,61)]:
        check(n,p)
    for n,p in [(16,29),(32,53),(32,59)]:
        for parameter in [1,2,3,pow(2,-1,p)]:
            check_parameter(n,p,parameter)
