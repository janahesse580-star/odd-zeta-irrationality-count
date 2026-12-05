"""Exact fixed-frame and symmetric-stencil Smith checks."""

from fractions import Fraction as F
from functools import lru_cache
from math import factorial
from pathlib import Path
from runpy import run_path


OLD = run_path(str(Path(__file__).with_name("odd-zeta-count-round36-projective-shift-check.py")))
SMITH = OLD["SMITH"]
ORD = OLD["ord_p"]
MOD = OLD["MODULAR"]
ROOTS = OLD["roots"]
CHART = OLD["coordinate_chart"]
NEWTON = OLD["even_newton"]


def identity(size):
    return [[int(i==j) for j in range(size)] for i in range(size)]


def product(A,B,modulus):
    cols = list(zip(*B))
    return [[sum(x*y for x,y in zip(row,col))%modulus for col in cols] for row in A]


def power(A,n,modulus):
    answer = identity(len(A))
    while n:
        if n%2:
            answer = product(answer,A,modulus)
        n //= 2
        if n:
            A = product(A,A,modulus)
    return answer


def polynomial(coefficients,A,modulus):
    answer = [[0]*len(A) for _ in A]
    for coefficient in reversed(coefficients):
        answer = product(answer,A,modulus)
        for i in range(len(A)):
            answer[i][i] = (answer[i][i]+coefficient)%modulus
    return answer


@lru_cache(maxsize=None)
def shift_matrix(N,h,p,precision):
    columns = []
    for j in range(N):
        coeff = []
        for x in range(N):
            y = (NEWTON(F(x)+h,j)+NEWTON(F(x)-h,j))/2
            y -= sum(c*NEWTON(F(x),i) for i,c in enumerate(coeff))
            coeff.append(y)
        assert all(not a for a in coeff[j+1:])
        columns.append([MOD(x,p,precision) for x in coeff])
    return [list(row) for row in zip(*columns)]


def companion(W):
    d = len(W)-1
    out = [[0]*d for _ in range(d)]
    for j in range(d-1):
        out[j+1][j] = 1
    for i in range(d):
        out[i][-1] = -W[i]
    return out


def check_companion():
    samples = 0
    precision = 100
    for p in (3,5,7):
        modulus = p**precision
        for N in (2,3,4,7,12,17):
            Q = shift_matrix(N,F(1),p,precision)
            for j in range(N):
                Q[j][j] = (Q[j][j]-1)%modulus
            assert all(Q[j-1][j]%p for j in range(1,N))
            shapes = (
                ((p,1),0,(1,)),
                ((p*p,2*p,1),2,(1,1)),
                ((p**3,p+p*p,1),1,(1,2)),
                ((p,0,1),0,(F(1,2),F(1,2))),
            )
            for W,a,slopes in shapes:
                j = len(W)-1
                first = polynomial([p**a*w for w in W],Q,modulus)
                expected = SMITH(power(companion(W),N,modulus),p,precision)
                assert all(e<precision for e in expected)
                actual = SMITH(first,p,precision)
                assert actual==[a]*(N-j)+[a+e for e in expected]
                assert all(abs(e-N*s)<=2 for e,s in zip(expected,slopes))
                samples += 1
    print(f"{samples} exact cyclic/companion Smith comparisons.")


def check_eisenstein_shifts():
    samples = 0
    precision = 70
    for p,k,h in ((3,0,F(1)),(3,1,F(3)),(3,2,F(9,2)),(5,1,F(10,7)),(7,0,F(3,2))):
        q = p**k
        for N in sorted({2,max(1,q-1),q,q+1,2*q+1}):
            shift = shift_matrix(N,h,p,precision)
            for j in range(N):
                shift[j][j] = (shift[j][j]+p-1)%p**precision
            exponents = SMITH(shift,p,precision)
            if N<q:
                assert exponents==[1]*N
            else:
                v,r = divmod(N,q)
                assert exponents==[0]*(N-q)+[v]*(q-r)+[v+1]*r
            samples += 1
    print(f"{samples} exact Eisenstein-shift profiles.")


def kernel_on_compact(own,compact,p):
    own = [row[:] for row in own]
    compact = [row[:] for row in compact]
    width = len(own[0])
    level = 0
    for i in range(min(len(own),width)):
        pivot,r,c = min((ORD(own[r][c],p),r,c)
                        for r in range(i,len(own)) for c in range(i,width))
        if pivot>=1_000_000:
            break
        level += 1
        own[i],own[r] = own[r],own[i]
        for row in own+compact:
            row[i],row[c] = row[c],row[i]
        for j in range(i+1,width):
            scale = own[i][j]/own[i][i]
            assert ORD(scale,p)>=0
            if scale:
                for row in own+compact:
                    row[j] -= scale*row[i]
    assert level==len(own)
    return [row[level:] for row in compact]


def actual_cap(p,T,D,mode,caps):
    scales = (2,3,4,5)
    own_den = tuple(d for d in scales if d%p==0)
    directions = CHART(scales,(3,5),own_den,p)
    rows = [[],[]]
    for d in scales:
        lam = directions[d]
        for x in ROOTS(d,T):
            y = x*x
            g = y-1
            if mode=="base":
                lead = lam
            elif mode=="frame":
                lead = (g*lam[0],g*lam[1]+y*lam[0])
            else:
                lead = tuple(g*g*a for a in lam)
            rows[d%p!=0].append([a*NEWTON(x,j) for a in lead for j in range(D+1)])
    own,compact = rows
    return relative_caps(own,compact,p,caps)


def relative_caps(own,compact,p,caps):
    ker_compact = kernel_on_compact(own,compact,p)
    precision = caps+35
    C = [[MOD(a,p,precision) for a in row] for row in compact]
    K = [[MOD(a,p,precision) for a in row] for row in ker_compact]
    expected = SMITH(C,p,precision)
    assert max(expected)<precision-caps
    baseline = sum(expected)
    result = {}
    for P in range(1,caps+1):
        truncated = SMITH([k+[p**P*a for a in c] for k,c in zip(K,C)],p,precision)
        assert max(truncated)<precision
        result[P] = sum(truncated)-baseline
    return result


def check_real_frame():
    caps = 9
    for p,T,D in ((3,2,9),(3,3,13),(5,2,10)):
        base, frame, low, high = (
            actual_cap(p,T,D,"base",caps),
            actual_cap(p,T,D,"frame",caps),
            actual_cap(p,T,D-1,"scalar",caps),
            actual_cap(p,T,D+1,"base",caps),
        )
        assert low==actual_cap(p,T,D-1,"base",caps)
        delta = [1]+[factorial(2*j)//2 for j in range(1,D+2)]
        m = 2*sum(ORD(F(delta[j+2],delta[j]),p) for j in range(D))
        for P in range(1,caps+1):
            assert abs(low[P]-frame[P])<=m+4*P
            assert abs(high[P]-frame[P])<=m+4*P
            assert abs(base[P]-frame[P])<=m+6*P
        print(f"p={p}, T={T}, D={D}: actual cap {base[caps]}, rational-frame cap {frame[caps]}.")


def check_one_sided():
    raw_directions = OLD["DIRECTIONS"]
    for p,q,T in ((5,7,4),(5,7,5)):
        wp,wq = p-1,q-1
        D = (T+1)*(wp+wq//2)
        defect = T*wq-(D-T*wp+1)
        scales = (2,p,q,2*p)
        g = (F(-(p**3-1),7),F(-(p**3-1)),F(-(q**3-1),7))
        original = raw_directions(scales,(3,))
        assert all(g[0]*a+g[1]*b+g[2]*c==value
                   for a,b,c,value in zip(original[p],original[2*p],original[q],original[2]))
        A,B,C = (1,0,0),(0,1,0),(0,0,1)
        coords = {p:A,2*p:B,q:C,2:g}
        assert ORD(g[0],p)==0
        base_sum = [a+b for a,b in zip(A,B)]
        moved = {q:base_sum,2:C}
        own = []
        old = []
        new = []
        for d in scales:
            direction = coords[d]
            for x in ROOTS(d,T):
                basis = [NEWTON(x,j) for j in range(D+1)]
                row = [a*y for a in direction for y in basis]
                if d%p==0:
                    own.append(row)
                else:
                    old.append(row)
                    new.append([a*y for a in moved[d] for y in basis])
        cap = 9
        baseline = relative_caps(own,old,p,cap)
        transformed = relative_caps(own,new,p,cap)
        for P in range(1,cap+1):
            assert baseline[P]<=T*P
            guaranteed = sum(max(0,defect-2*((j-1)//2)) for j in range(1,P+1))
            assert transformed[P]>=guaranteed
        print(f"p={p}, q={q}, T={T}, D={D}, pure defect {defect}: "
              f"old/new cap at {cap} are {baseline[cap]}/{transformed[cap]}.")


if __name__=="__main__":
    check_companion()
    check_eisenstein_shifts()
    check_real_frame()
    check_one_sided()
