"""Exact truncated-totient bounds and actual mixed low-repair tests."""

from fractions import Fraction as F
from itertools import product
from math import gcd, prod


P0 = (2, 3, 5, 7, 11, 13)
P1 = P0+(17, 19, 23, 29, 31, 37, 41)


def ROOTS(denoms,T):
    return [(d,F(j,d)) for d in denoms for j in range(1,T*d+1) if gcd(j,d)==1]


def VP(value,p):
    if not value:
        return float("inf")
    a, b, v = abs(value.numerator), value.denominator, 0
    while a%p==0:
        v += 1
        a //= p
    while b%p==0:
        v -= 1
        b //= p
    return v


def INVERT(rows, rank_columns):
    mat = [list(map(F,row)) for row in rows]
    rank = 0
    for j in range(rank_columns):
        i = next((i for i in range(rank,len(mat)) if mat[i][j]),None)
        if i is None:
            continue
        mat[rank],mat[i] = mat[i],mat[rank]
        pivot = mat[rank][j]
        mat[rank] = [x/pivot for x in mat[rank]]
        for i,row in enumerate(mat):
            if i != rank and row[j]:
                c = row[j]
                mat[i] = [x-c*y for x,y in zip(row,mat[rank])]
        rank += 1
    return rank,mat


def ADD(left,right):
    result = list(left)+[F(0)]*max(0,len(right)-len(left))
    for j,a in enumerate(right):
        result[j] += a
    return result


def MUL(left,right):
    result = [F(0)]*(len(left)+len(right)-1)
    for i,a in enumerate(left):
        for j,b in enumerate(right):
            result[i+j] += a*b
    return result


def SCALE(poly,a):
    return [a*b for b in poly]


def EVAL(poly,y):
    value = F(0)
    for a in reversed(poly):
        value = value*y+a
    return value


def CONTENT(poly,p):
    return min(VP(EVAL(poly,F(j*j)),p) for j in range(2*len(poly)-1))


def POLY(nodes):
    poly = [F(1)]
    for x in nodes:
        poly = MUL(poly,(-x*x,F(1)))
    return poly


def density():
    cap, lo, hi, odd_end = F(43,100), F(53,250), F(107,500), F(11,50)
    low_mass = high_mass = low_weight = odd_band = F(0)
    for flags in product((False,True),repeat=len(P1)):
        rho = prod((F(1,p) if flag else 1-F(1,p) for p,flag in zip(P1,flags)),start=F(1))
        f0 = prod((1-F(1,p) for p,flag in zip(P0,flags) if flag),start=F(1))
        f1 = prod((1-F(1,p) for p,flag in zip(P1,flags) if flag),start=F(1))
        L = min(F(1),cap/f0)
        a, b = min(L,lo/f1), min(L,hi/f1)
        low_mass += rho*a
        high_mass += rho*b
        low_weight += rho*f1*b*b/2
        if not flags[0]:
            odd_band += rho*(min(L,odd_end/f1)-b)
    eliminated = F(59646467,80080000)-F(3337,10000)
    assert low_mass < eliminated < F(156,157)*high_mass
    assert high_mass == F(926404682807262978322436843533,2238510536140112387112960000000)
    assert low_weight < F(443,10000)
    assert odd_band == F(855594778437265321,221194927472640000000)
    assert F(156,157)*odd_band > F(1,300)
    print("Dense constants:", float(low_mass), float(high_mass), float(low_weight), float(odd_band))


def residue(x, modulus):
    return x.numerator*pow(x.denominator,-1,modulus) % modulus


def uniform_product_samples():
    p, T, a, L = 5, 25, 2, 3
    actual = [x for _,x in ROOTS((2,3),T)]
    raw = POLY(actual)
    normalized = SCALE(raw,F(1,p**CONTENT(raw,p)))
    forbidden = {residue(sign*x,T*p**a) for sign in (-1,1) for x in actual}
    samples = [r+T*j for r in range(T)
               for j in [v for v in range(1,p**a+1) if (r+T*v)%(T*p**a) not in forbidden][:L]]
    assert len(samples) == L*T
    assert all(sum(x%T==r for x in samples)==L for r in range(T))
    assert all(VP(EVAL(normalized,F(x*x)),p)<=2*(len(actual)//T)*a for x in samples)
    print(f"Product inverse: {len(samples)} balanced artificial nodes, "
          f"max phase-factor valuation {max(VP(EVAL(normalized,F(x*x)),p) for x in samples)}.")


def degree(poly):
    return max((j for j,a in enumerate(poly) if a),default=-1)


def mat_vec(matrix, vectors):
    result = []
    for row in matrix:
        total = [F(0)]
        for coefficient, poly in zip(row,vectors):
            if coefficient:
                total = ADD(total,SCALE(poly,coefficient))
        result.append(total)
    return result


def local_data(denoms,T,p):
    store = {}
    for d in denoms:
        nodes = tuple(x for _,x in ROOTS((d,),T))
        factor = POLY(nodes)
        normalized = SCALE(factor,F(1,p**CONTENT(factor,p)))
        cards = []
        for i,x in enumerate(nodes):
            base = POLY([z for j,z in enumerate(nodes) if j!=i])
            cards.append(SCALE(base,1/EVAL(base,x*x)))
        store[d] = nodes, normalized, cards
    return store


def interpolate(d, poly, store):
    nodes, _, cards = store[d]
    out = [F(0)]
    for x,c in zip(nodes,cards):
        out = ADD(out,SCALE(c,EVAL(poly,x*x)))
    return out


def descend(denoms, parameters, store):
    polys = {}
    for d in sorted(denoms,reverse=True):
        secondary = [F(0)]
        for m,f in polys.items():
            if m%d==0:
                secondary = ADD(secondary,f)
        primary = MUL(store[d][1],parameters.get(d,[F(0)]))
        polys[d] = ADD(primary,SCALE(interpolate(d,secondary,store),-1))
    return polys


def root_values(d, terms, store):
    nodes, _, _ = store[d]
    return [sum(EVAL(f,x*x) for m,f in terms.items() if m%d==0) for x in nodes]


def actual_mixed_indices():
    p, T, D = 5,5,51
    scales = tuple(m for m in range(2,13) if m%p)
    pivots, free = (2,3,4), (6,7,8,9,11,12)
    indices = (3,7,11)
    C = [[m**i-1 for m in scales] for i in indices]
    C_piv = [[m**i-1 for m in pivots] for i in indices]
    C_free = [[m**i-1 for m in free] for i in indices]
    identity = [[int(i==j) for j in range(3)] for i in range(3)]
    rank, square = INVERT([a+b for a,b in zip(C_piv,identity)],3)
    assert rank==3
    inv = [row[3:] for row in square]
    store = local_data(scales,T,p)
    q = {h:[F(0)]*(D-len(store[h][0]))+[F(j+1)] for j,h in enumerate(pivots)}
    targets = [ADD(MUL(store[h][1],q[h]),[F(1),F(j+2)]) for j,h in enumerate(pivots)]
    pivot_kernel = descend(pivots,q,store)
    assert all(not any(root_values(h,pivot_kernel,store)) for h in pivots)
    remainder = [ADD(G,SCALE(pivot_kernel[h],-1)) for G,h in zip(targets,pivots)]
    assert all(degree(f)<len(store[h][0]) for f,h in zip(remainder,pivots))
    assert all(degree(q[h])+len(store[h][0])==D for h in pivots)
    print("Mixed elimination remainder degrees:",[degree(f) for f in remainder])

    high = descend(free,{12:[F(1),F(1)]},store)
    assert any(high[6]) and all(not any(root_values(d,high,store)) for d in free)
    carried = mat_vec([[-a for a in row] for row in inv],
                      mat_vec(C_free,[high[m] for m in free]))
    solution = high|dict(zip(pivots,carried))
    assert all(not any(f) for f in mat_vec(C,[solution[m] for m in scales]))
    assert all(not any(root_values(d,solution,store)) for d in free)
    print("Actual high pair 6|12 transfers into the low root coordinates:",
          [sum(v!=0 for v in root_values(d,solution,store)) for d in pivots])

    d = 3
    for m in (7,9,11):
        automatic = [F(-sum(a*(m**i-1) for a,i in zip(row,indices))) for row in inv]
        coeff = int(m%d==0)+sum(a for a,h in zip(automatic,pivots) if h%d==0)
        if coeff:
            break
    else:
        raise AssertionError("no scalar carrier")
    poly = [F(0)]
    for idx,(x,cardinal) in enumerate(zip(store[d][0],store[d][2])):
        val = F(idx+1)/(coeff*EVAL(store[m][1],x*x))
        poly = ADD(poly,SCALE(cardinal,val))
    observable = MUL(store[m][1],poly)
    assert degree(observable)<=D
    lifted = {h:SCALE(observable,a) for h,a in zip(pivots,automatic)}|{m:observable}
    assert root_values(d,lifted,store) == list(range(1,len(store[d][0])+1))
    assert all(not any(root_values(h,lifted,store)) for h in free)
    print(f"Single true low track d={d} repaired by clean partner m={m}.")


if __name__ == "__main__":
    density()
    uniform_product_samples()
    actual_mixed_indices()
