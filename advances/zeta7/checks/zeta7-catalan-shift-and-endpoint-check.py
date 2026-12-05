"""Exact checks of the shifted Catalan prime bands and endpoint minors."""

from fractions import Fraction as Q
from math import comb, prod
from pathlib import Path
from runpy import run_path


base = run_path(str(Path(__file__).with_name('zeta7-catalan-gram-check.py')))
coefficients, rational_part = (base[name] for name in ('coefficient_array', 'rational_part'))
residue, next_beta, valuation = (base[name] for name in ('residue', 'next_beta', 'valuation'))


def primes(upper):
    return [p for p in range(2, upper+1) if all(p % j for j in range(2, int(p**0.5)+1))]


def rising(a, n):
    return prod(a+i for i in range(n))


def determinant(rows, p):
    rows = [[residue(x, p) for x in row] for row in rows]
    result = 1
    for j, row in enumerate(rows):
        pivot = next((k for k in range(j, len(rows)) if rows[k][j]), None)
        if pivot is None:
            return 0
        if pivot != j:
            rows[j], rows[pivot] = rows[pivot], rows[j]
            result = -result
        value = rows[j][j]
        result = result*value % p
        inverse = pow(value, -1, p)
        for next_row in rows[j+1:]:
            factor = next_row[j]*inverse % p
            for k in range(j, len(row)):
                next_row[k] = (next_row[k]-factor*rows[j][k]) % p
    return result


def beta_uniform_shifted(m, n):
    return -Q(2*m+1,n+2)*(1-Q(rising(m+1,n+2), rising(Q(2*m+1,2),n+2)))


def cauchy_inverse(h, i, j):
    parts = [Q(rising(k+2,h), prod(k-l for l in range(h) if k!=l)) for k in (i,j)]
    return parts[0]*parts[1]/(i+j+2)


def endpoint_entry(d, n):
    if n+2>d:
        return Q(0)
    return Q(rising(-d,n+2), (n+2)*rising(-d-Q(1,2),n+2))


def endpoint_tests():
    checked, full_heads = 0, 0
    exceptional = []
    for p in primes(67)[5:]:
        for m in range((p+1)//2, p):
            d=p-m-1
            for h in range(1, min(8,(p-1)//4-1)+1):
                length=max(0,min(h,d-1))
                direct = [[beta_uniform_shifted(m,i+j) for j in range(h)] for i in range(h)]
                for i in range(h):
                    for j in range(h):
                        n=i+j
                        original=sum((-1)**t*comb(n,t)*(next_beta(t,m)-next_beta(t+1,m)) for t in range(n+1))
                        assert original==direct[i][j]
                        assert residue(direct[i][j]-(2*d+1)*(Q(1,n+2)-endpoint_entry(d,n)),p)==0
                hilbert = [[Q(1,i+j+2) for j in range(h)] for i in range(h)]
                reduced = [[int(i==j)-sum(endpoint_entry(d,i+k)*cauchy_inverse(h,k,j)
                                      for k in range(length)) for j in range(length)] for i in range(length)]
                predicted = (pow(2*d+1,h,p)*determinant(hilbert,p)*determinant(reduced,p)) % p
                assert predicted == determinant(direct,p)
                if d<=1:
                    assert predicted != 0
                if d==2:
                    assert bool(predicted)==bool((15-2*h*h*(h+1)*(h+1))%p)
                    if not predicted:
                        exceptional.append((p,m,h))
                if h<=3 and (d<=2 or m==(p+1)//2):
                    c=coefficients(m)
                    v=[p**7*rational_part(2*n,c) for n in range(2*h+1)]
                    scaled=[[v[0]]+[v[j]-v[j-1] for j in range(1,h+1)]]
                    for i in range(1,h+1):
                        differences = [(v[i+j]-2*v[i+j-1]+v[i+j-2])/p for j in range(1,h+1)]
                        scaled.append([(v[i]-v[i-1])/p]+differences)
                    a=(p+1)//2
                    unit=residue(Q(comb(m,a-1),2*comb(m,a)),p)
                    assert determinant(scaled,p)==(-pow(unit,h,p)*predicted)%p
                    full_heads+=1
                checked+=1
    return checked,full_heads,exceptional


def shifted_tests():
    checked = 0
    prime_list=primes(250)
    for m in (13,18,24,31,50,90):
        tail=coefficients(m)
        r=2*m
        heads = [rational_part(r+2*v,tail) for v in range(2*(m//3)-1)]
        for size in range(2,m//3+1):
            bottom=(4*m+4*size-5)//3+1
            for p in prime_list:
                if not bottom<=p<=r:
                    continue
                for head in heads[:2*size-1]:
                    assert valuation(head+Q(1,p**7),p)>=0
                    checked+=1
    return checked


def exceptional_depth():
    tail = coefficients(16)
    entries = [rational_part(2*v, tail) for v in range(5)]
    constant = determinant_at(entries, 0)
    linear = determinant_at(entries, 1) - constant
    assert valuation(constant, 19) == -18
    assert valuation(linear, 19) >= -17


def determinant_at(entries, x):
    a, b, c, d, e = [entry+x for entry in entries]
    return a*c*e + 2*b*c*d - c**3 - a*d*d - b*b*e


if __name__ == '__main__':
    endpoint, direct, examples = endpoint_tests()
    shifted = shifted_tests()
    exceptional_depth()
    print(f'{endpoint} endpoint determinant residues, {direct} actual scaled determinants, {shifted} exact seven-layer shifted entries.')
    print(f'Rank-one endpoint correction exceptions: {examples}.')
    print('The m=16, p=19, K=3 determinant has exact depth 18 on all 19-integral X.')
