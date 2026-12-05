"""Exact local checks of Catalan Gram blocks when p can be smaller than K."""

from fractions import Fraction as F
from math import comb, factorial, prod
from pathlib import Path
from runpy import run_path


base = run_path(str(Path(__file__).with_name('zeta7-catalan-gram-check.py')))
mod = base['residue']
rank = base['rank_mod']


def top_moment(q, i):
    harmonic = sum(F((-1)**(j-1),j**7) for j in range(1,2*i+1))
    terms = base['inverse_root_block'](q,None)
    tail = sum(d*sum(F(1,(2*i+2*j+1)**7) for j in range(ell+1))
               for ell,d in enumerate(terms))
    return -harmonic-tail


def signed_beta(q, i):
    return sum(F((-1)**ell*comb(q,ell),(2*i+2*ell+1)**7) for ell in range(q+1))


def monic_coefficients(a, l, p):
    rows = [[mod(a[i+j],p) for j in range(l)]+[-mod(a[i+l],p)] for i in range(l)]
    for j in range(l):
        i = next(i for i in range(j,l) if rows[i][j]%p)
        rows[i],rows[j] = rows[j],rows[i]
        inverse = pow(rows[j][j],-1,p)
        rows[j] = [x*inverse%p for x in rows[j]]
        for i in range(l):
            if i != j:
                scale = rows[i][j]
                rows[i] = [(x-scale*y)%p for x,y in zip(rows[i],rows[j])]
    return [row[-1]%p for row in rows]+[1]


def first_lift(p,q,b,l,delta,gamma):
    m = q*p+b
    C_m = prod(F(1,2)-j for j in range(m+1))/factorial(m)
    constant = mod(-(-1)**(q+b)*C_m/p,p)
    W = [mod(sum(gamma[i]*gamma[j]*signed_beta(q,i+j+shift)
                 for i in range(l+1) for j in range(l+1)),p) for shift in (0,1)]
    assert all(W)
    a = (p+1)//2
    row = []
    for w in range(2*delta):
        shift = int(w>=a)
        k = a-1-w+p*shift
        f = F((-1)**k*comb(b,k),w+1)
        row.append(W[shift]*mod(f,p))
    return [[constant*(row[i+j+1]-row[i+j])%p for j in range(delta)] for i in range(delta)]


def check_blocks():
    heads_tested = bound_cases = exact_top = lifts = high_mix = full_depth = 0
    cases = [
        (17,1,13,1,(0,1,3,8,14,16)),
        (17,2,13,2,(3,9,14)),
        (19,1,17,1,(0,2,8,17)),
        (23,0,12,1,(4,10,16,21)),
        (23,1,21,2,(2,10,19)),
        (29,2,17,1,(5,12,21,27)),
    ]
    for p,q,b,l,remainders in cases:
        m = q*p+b
        max_k = l*p+max(remainders)
        assert p*p > 2*m+4*max_k
        coefficients = base['coefficient_array'](m)
        heads = [base['rational_part'](2*v,coefficients) for v in range(2*max_k-1)]
        c = [top_moment(q,i) for i in range(2*l+2)]
        a = [right-left for left,right in zip(c,c[1:])]
        for v, head in enumerate(heads):
            assert mod(p**7*head-c[v//p],p) == 0
            heads_tested += 1
        for s in remainders:
            k = l*p+s
            delta = min(s-1,p-s) if s else 0
            observed_top = rank([[p**7*heads[i+j] for j in range(k)] for i in range(k)],p)
            assert observed_top <= k-delta
            bound_cases += 1

            leader_size = l+bool(s)
            if (
                rank([[c[i+j] for j in range(leader_size)] for i in range(leader_size)],p) != leader_size
                or rank([[a[i+j] for j in range(l)] for i in range(l)],p) != l
                or (s and rank([[a[i+j] for j in range(l+1)] for i in range(l+1)],p) != l+1)
            ):
                continue
            assert observed_top == k-delta
            exact_top += 1
            if not delta:
                continue

            gamma = monic_coefficients(a,l,p)
            expected = first_lift(p,q,b,l,delta,gamma)
            observed = []
            for i in range(delta):
                row = []
                for j in range(delta):
                    value = sum(gamma[u]*gamma[v]*(
                        heads[p*(u+v)+i+j+2]-2*heads[p*(u+v)+i+j+1]+heads[p*(u+v)+i+j]
                    ) for u in range(l+1) for v in range(l+1))
                    row.append(mod(p**6*value,p))
                observed.append(row)
            assert observed == expected, (p,q,b,l,s,observed,expected)
            lifts += 1
            high_mix += 2*delta-1 >= (p+1)//2
            full_depth += rank(observed,p) == delta
    return heads_tested,bound_cases,exact_top,lifts,high_mix,full_depth


def saving(kappa, q):
    left = F(1,q+1)
    right = min(2*kappa,F(2,2*q+1))
    if right <= left:
        return F(0)
    points = {left,right}
    for j in range(1,int(2*kappa/left)+2):
        point = 2*kappa/j
        if left<point<right:
            points.add(point)
    points = sorted(points)
    answer = 0
    for a,b in zip(points,points[1:]):
        center = (a+b)/2
        nearest = int(kappa/center+F(1,2))
        answer += abs(kappa*(b-a)-nearest*(b*b-a*a)/2)
    return answer


def check_budget():
    kappa = F(1,3)
    assert saving(kappa,1) == F(1,24)
    assert sum(saving(kappa,q) for q in range(1,41)) > F(1,20)


if __name__ == '__main__':
    check_budget()
    print('Actual entries, top bounds, exact tops, lifts, mixed lifts, full-depth instances:',
          check_blocks())
