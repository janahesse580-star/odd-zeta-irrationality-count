"""Check compact dual-cardinal bounds in true rational grids."""

from fractions import Fraction as F
from math import gcd, prod


def vp(x, p):
    x = F(x)
    if not x:
        return float("inf")
    val, a, b = 0, abs(x.numerator), x.denominator
    while a % p == 0:
        a //= p
        val += 1
    while b % p == 0:
        b //= p
        val -= 1
    return val


def roots(denominators, halfwidth):
    return [(d, F(j, d)) for d in denominators
            for j in range(1, halfwidth*d + 1) if gcd(j, d) == 1]


def value(z, zeros):
    return prod((z*z-x*x for x in zeros), start=F(1))


def cardinal(nodes, pivot, p):
    others = [x for x in nodes if x != pivot]
    content = min(vp(value(F(z), others), p) for z in range(2*len(others) + 1))
    assert content < float("inf")
    return others, content, vp(value(pivot, others), p)-content


def floor_log_p(x, p):
    h = 0
    while x >= p:
        x //= p
        h += 1
    return h


def residue(x, q):
    return x.numerator * pow(x.denominator, -1, q) % q


def check_profiles():
    p, T = 5, 19
    denoms = (2, 3, 6, 7)
    F_count = len(roots(denoms, 1))
    H = floor_log_p(2*T*max(denoms)**2, p)
    nodes = [x for _, x in roots(denoms, T)]
    budget = 4*(F_count+1)*H
    largest_balanced = largest_packet = count = 0
    for pivot in nodes[::11]:
        _, _, balanced = cardinal(nodes, pivot, p)
        assert balanced <= budget
        largest_balanced = max(largest_balanced, balanced)
        packet = [x for x in nodes if residue(x, 25) == residue(pivot, 25)]
        others, content, depth = cardinal(packet, pivot, p)
        exact_collision_count = sum(
            min(len(others), F_count*(T//p**h + 1))*2 for h in range(1, H+1)
        )
        assert depth <= exact_collision_count
        assert all(vp(value(F(z), others), p) >= content
                   for z in range(2*len(others)+1, 2*len(others)+8))
        largest_packet = max(largest_packet, depth)
        count += 1
    print(f"{count} balanced/packet dual bounds, max exact depths {largest_balanced}/{largest_packet}.")


def binomial_even(y, j):
    if j == 0:
        return F(1)
    from math import factorial
    return prod((y-k*k for k in range(j)), start=F(1))/F(factorial(2*j)//2)


def unit_own(d, T, y):
    return prod((1-F(d*d, b*b)*y for b in range(1, d*T+1) if gcd(b, d) == 1),
                start=F(1))


def unsaturated():
    p, D, T, d = 3, 3, 1, 3
    x, y = F(1, 13), F(10, 13)
    yy = x*x, y*y
    full = min(vp(binomial_even(yy[1],j)-binomial_even(yy[0],j),p) for j in range(D+1))
    local = D-len(roots((d,), T))
    assert full > 0 and local == 1
    depth = min(vp(unit_own(d,T,yy[1])*binomial_even(yy[1],j)
                   -unit_own(d,T,yy[0])*binomial_even(yy[0],j),p)-full
                for j in range(local+1))
    _, _, delta = cardinal((x,y), x, p)
    assert (full, depth, delta-full) == (1, 1, 1)
    print("Unsaturated true grid: ambient coefficient depth -1 and exact relative height 1.")


def invert(matrix, pivot_count=None):
    mat = [list(map(F,row)) for row in matrix]
    k = len(mat[0])
    rank = 0
    for col in range(k if pivot_count is None else pivot_count):
        pivot = next((i for i in range(rank,len(mat)) if mat[i][col]), None)
        if pivot is None:
            continue
        mat[rank], mat[pivot] = mat[pivot], mat[rank]
        a = mat[rank][col]
        mat[rank] = [x/a for x in mat[rank]]
        for i in range(len(mat)):
            if i != rank and mat[i][col]:
                b = mat[i][col]
                mat[i] = [x-b*y for x,y in zip(mat[i],mat[rank])]
        rank += 1
        if rank == len(mat):
            break
    return rank, mat


def dot(left, right):
    return sum(a*b for a,b in zip(left,right))


def check_cohort(indices):
    S, p, T, D = (2,3,4,5,6,8,9,10,12), 5, 4, 36
    low, high = (2,3), (8,9,12)
    own = tuple(d for d in S if d%p == 0)
    original_support = {m for m in S if any(m%d == 0 for d in high+own)}
    assert len(original_support) <= len(S)-len(indices)
    indicators = {d:[int(m%d == 0) for m in S] for d in S}
    frame = [[m**i-1 for m in S] for i in indices] + [indicators[d] for d in high+own]
    assert invert(frame)[0] == len(frame)
    identity = [[int(i==j) for j in range(len(S))] for i in range(len(S))]
    for row in identity:
        if invert(frame+[row])[0] > len(frame):
            frame.append(row)
    k = len(S)
    rank, inverse = invert([row+ident for row,ident in zip(frame,identity)],k)
    assert rank == k
    vectors = []
    for j in range(len(indices),k):
        v = [row[k+j] for row in inverse]
        scale = p**int(max(0,-min(vp(a,p) for a in v)))
        vectors.append([scale*a for a in v])
    ambient = roots(tuple(d for d in S if d%p),T)
    cases = 0
    for track in low+high:
        v = next(v for v in vectors if dot(indicators[track],v))
        watched = [d for d in high if dot(indicators[d],v)]
        active_own = [d for d in own if dot(indicators[d],v)]
        assert len(watched)+len(active_own) <= 1
        cap = D-len(roots(active_own,T))
        padded = [x for _,x in roots(low+tuple(watched),T)]
        assert len(padded)-1 <= cap
        pivot = next(x for d,x in ambient if d == track)
        zeros, content, delta = cardinal(padded,pivot,p)
        w = vp(dot(indicators[track],v),p)
        precision = w+delta+1
        sum_eval = F(0)
        for d,x in ambient:
            q = F(1) if d in low+high else F(p**precision)
            unit = prod((unit_own(d_own,T,x*x) for d_own in active_own), start=F(1))
            assert vp(unit,p)==0
            sum_eval += q*dot(indicators[d],v)*unit*value(x,zeros)/p**content
        assert vp(sum_eval,p)==precision-1
        cases += 1
    print(f"Mixed I={indices}: {cases} true dual cardinal certificates with jointly separated tracks.")


if __name__ == "__main__":
    check_profiles()
    unsaturated()
    check_cohort((3,5))
    check_cohort((3,13))
