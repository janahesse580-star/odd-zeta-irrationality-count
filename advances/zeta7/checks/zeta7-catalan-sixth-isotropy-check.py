"""Exact checks for the Catalan sixth-layer isotropy bound."""

from fractions import Fraction as F
from itertools import combinations
from math import comb, factorial, isqrt
from pathlib import Path
from random import Random
from runpy import run_path


base = run_path(str(Path(__file__).with_name('zeta7-catalan-gram-check.py')))


def primes(upper):
    return [p for p in range(5, upper+1) if all(p % k for k in range(2,isqrt(p)+1))]


def reduced_rows(matrix, prime):
    rows = [[base['residue'](value, prime) for value in row] for row in matrix]
    pivots = []
    width = len(rows[0])
    for j in range(width):
        i = len(pivots)
        pivot = next((k for k in range(i,len(rows)) if rows[k][j]), None)
        if pivot is None:
            continue
        rows[i], rows[pivot] = rows[pivot], rows[i]
        inverse = pow(rows[i][j], -1, prime)
        rows[i] = [v*inverse % prime for v in rows[i]]
        for k, row in enumerate(rows):
            if k != i:
                factor = row[j]
                rows[k] = [(a-factor*b) % prime for a,b in zip(row,rows[i])]
        pivots.append(j)
    return rows,pivots


def kernel(matrix, prime):
    rows, pivots = reduced_rows(matrix, prime)
    result = []
    for j in range(len(rows[0])):
        if j in pivots:
            continue
        vector = [0]*len(rows[0])
        vector[j] = 1
        for i,k in enumerate(pivots):
            vector[k] = -rows[i][j] % prime
        result.append(vector)
    return result


def rank(matrix, prime):
    return len(reduced_rows(matrix,prime)[1])


def beta_moments(b, count):
    row = [F(1)]
    for n in range(count-1):
        row.append(row[-1]*F(2*n+1, 2*b+2*n+3))
    return row


def check_local_ranks():
    paired = unpaired = isotropy = 0
    for p in primes(79):
        for k in range(3, min(9,(p-1)//4)+1):
            h = k-1
            for b in range(p):
                complete = b >= (p+1)//2
                if not complete and b+2*k-2 > (p-1)//2:
                    continue
                a = beta_moments(b,2*h+1)
                u = [value/(j+1) for j,value in enumerate(a)]
                r = [left-right for left,right in zip(u,u[1:])]
                shifted = [a[j]-2*a[j+1]+a[j+2] for j in range(2*h-2)]
                assert shifted == [(j+1)*r[j]-(j+3)*r[j+1] for j in range(2*h-2)]
                radical = kernel([[r[i+j] for j in range(h-1)] for i in range(h)],p)
                beta = [[shifted[i+j] for j in range(h-1)] for i in range(h-1)]
                beta_mod = [[base['residue'](value,p) for value in row] for row in beta]
                for f in radical:
                    for g in radical:
                        assert not sum(
                            f[i]*g[j]*beta_mod[i][j] for i in range(h-1) for j in range(h-1)
                        ) % p
                        isotropy += 1
                t = min(h-1,max(0,p-b-2)) if complete else h-1
                assert rank(beta,p) == t
                assert rank([[r[i+j] for j in range(h)] for i in range(h)],p) >= (t+1)//2
                if complete:
                    endpoint = h-min(h,max(0,p-b-2))
                    assert rank([[r[i+j] for j in range(h)] for i in range(h)],p) >= endpoint
                    paired += 1
                else:
                    unpaired += 1
    return paired,unpaired,isotropy


def check_principal_witnesses():
    verified = 0
    compressed = 0
    rng = Random(749)
    for p,q,b,k in [(17,0,15,4), (23,0,20,4), (31,0,17,5),
                    (23,1,12,4), (29,1,2,4), (37,2,4,4)]:
        m = q*p+b
        h = k-1
        a = beta_moments(b,2*h)
        u = [value/(j+1) for j,value in enumerate(a)]
        r = [left-right for left,right in zip(u,u[1:])]
        rank_r = rank([[r[i+j] for j in range(h)] for i in range(h)],p)
        coefficients = base['coefficient_array'](m)
        heads = [base['rational_part'](2*v,coefficients) for v in range(2*k-1)]
        transformed = [sum((-1)**j*comb(n,j)*heads[j] for j in range(n+1)) for n in range(2*k-1)]
        bottom = [[p**6*transformed[i+j] for j in range(1,k)] for i in range(1,k)]
        assert rank(bottom,p) == rank_r
        witness = next(indices for indices in combinations(range(1,k),rank_r)
                       if rank([[p**6*transformed[i+j] for j in indices] for i in indices],p)==rank_r)
        full = (0,*witness)
        for x in (0, 1, 2):
            scaled = [[(p**7 if i==0 else p**6)*(transformed[i+j]+(x if i==j==0 else 0))
                       for j in full] for i in full]
            assert rank(scaled,p) == len(full)
            verified += 1

        size = min(2,rank_r)
        for _ in range(40):
            B = [[rng.randrange(p) for _ in range(size)] for _ in range(h)]
            gram = [[sum(B[i][a]*bottom[i][j]*B[j][b] for i in range(h) for j in range(h))
                     for b in range(size)] for a in range(size)]
            if rank(gram,p) < size:
                continue
            C = [[1]+[0]*size]+[[0]+row for row in B]
            for x in (0, 1, 2):
                matrix = [[transformed[i+j]+(x if i==j==0 else 0) for j in range(k)] for i in range(k)]
                scaled = [[(p**7 if a==0 else p**6)*sum(
                            C[i][a]*matrix[i][j]*C[j][b] for i in range(k) for j in range(k))
                           for b in range(size+1)] for a in range(size+1)]
                assert rank(scaled,p) == size+1
                compressed += 1
            break
        else:
            raise AssertionError('No exact finite-field compression witness')
    return verified,compressed


def check_rates():
    kappa = F(1,20)
    qmax = 3
    mass = 2-F(1,qmax+1)-4*kappa*sum(F(1,2*q+1) for q in range(1,qmax+1))
    lower = 3*kappa*mass+kappa**2/2*sum(F(1,q+1) for q in range(qmax+1))
    typical = 3*kappa*(mass-kappa/2*sum(F(1,q+1) for q in range(qmax+1)))
    assert sum(F(3)**j/factorial(j) for j in range(10)) > 20
    upper = kappa**2*(F(3,2)+3+4*kappa)
    assert lower > F(244,1000) and typical > F(234,1000) and upper == F(47,4000)
    return lower,typical,upper


if __name__ == '__main__':
    print('Paired and unpaired ranks, isotropy, actual witnesses, rates:',
          check_local_ranks(),check_principal_witnesses(),check_rates())
