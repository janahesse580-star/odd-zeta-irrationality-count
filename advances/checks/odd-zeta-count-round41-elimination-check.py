"""Exact paid-blocker interpolation and relative depth checks."""

from fractions import Fraction as F
from functools import lru_cache
from math import prod
from pathlib import Path
from runpy import run_path


HERE = Path(__file__).resolve().parent
OLD = run_path(str(HERE/"odd-zeta-count-round40-elimination-check.py"))
SMITH = run_path(str(HERE/"odd-zeta-count-round39-elimination-check.py"))["diagonalize"]
ROOTS, VP, INVERT = OLD["roots"], OLD["vp"], OLD["invert"]


def multiply(left, right):
    out = [F(0)]*(len(left)+len(right)-1)
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            out[i+j] += a*b
    return out


def polynomial(nodes):
    out = [F(1)]
    for x in nodes:
        out = multiply(out, (-x*x, F(1)))
    return out


def evaluate(poly, y):
    result = F(0)
    for a in reversed(poly):
        result = result*y+a
    return result


def content(poly, p):
    return min(VP(evaluate(poly, F(j*j)), p) for j in range(2*len(poly)-1))


def scale(poly, unit):
    return [unit*x for x in poly]


def add(poly, more):
    result = list(poly) + [F(0)]*max(0, len(more)-len(poly))
    for j, a in enumerate(more):
        result[j] += a
    return result


def vector_frame():
    scales = (2, 3, 5, 6, 10)
    rows = [[m**i-1 for m in scales] for i in (3, 5)]
    gamma = {d: [int(m%d == 0) for m in scales] for d in scales}
    rows += [gamma[d] for d in (5, 10, 3)]
    identity = [[int(i==j) for j in range(5)] for i in range(5)]
    rank, inv = INVERT([row+e for row, e in zip(rows, identity)], 5)
    assert rank == 5
    basis = [tuple(row[5+j] for row in inv) for j in range(2, 5)]
    images = {d: tuple(sum(a*b for a,b in zip(gamma[d], v)) for v in basis) for d in scales}
    assert images[5] == (1,0,0) and images[10] == (0,1,0)
    assert min(VP(a,5) for v in basis for a in v) >= 0
    return images


def solve(T, D, stages, chosen_target):
    p = 5
    directions = vector_frame()
    prev, forms = [], [[F(0)] for _ in range(3)]
    global_bound, conflicts = 0, 0
    for tracks, coordinate in stages:
        nodes = ROOTS(tracks,T)
        earlier = [x for d,x in prev if directions[d][coordinate]]
        conflicts += len(earlier)
        blocker = polynomial(earlier)
        blocker = scale(blocker, F(1, p**content(blocker,p)))
        own = [d for d in (5,10) if directions[d][coordinate]]
        own_nodes = [x for _,x in ROOTS(own,T)]
        assert len(own_nodes)+len(earlier)+len(nodes)-1 <= D
        own_factor = [F(1)]
        for x in own_nodes:
            own_factor = multiply(own_factor, (F(1),-1/(x*x)))
        factor = multiply(own_factor, blocker)
        data = []
        for d,x in nodes:
            y = x*x
            past = sum(c*evaluate(f,y) for c,f in zip(directions[d],forms))
            a = directions[d][coordinate]*evaluate(factor,y)
            assert a
            data.append((chosen_target(d,x)-past)/a)
        q = [F(0)]
        stage_bound, loss = 0, 0
        for i, ((d,x),a) in enumerate(zip(nodes,data)):
            poly = polynomial([y for j,(_,y) in enumerate(nodes) if i != j])
            denominator = evaluate(poly,x*x)
            q = add(q,scale(poly,a/denominator))
            stage_bound = max(stage_bound, VP(denominator,p)-content(poly,p))
            loss = max(loss, VP(directions[d][coordinate]*evaluate(factor,x*x),p))
        global_bound += stage_bound+loss
        forms[coordinate] = add(forms[coordinate],multiply(factor,q))
        prev.extend(nodes)
        for d,x in prev:
            v = sum(c*evaluate(f,x*x) for c,f in zip(directions[d],forms))
            assert v == chosen_target(d,x)
        for d,x in ROOTS((5,10),T):
            assert sum(c*evaluate(f,x*x) for c,f in zip(directions[d],forms)) == 0
    assert all(content(poly,p) >= -global_bound for poly in forms)
    return forms, global_bound, conflicts


def as_mod(a, modulus):
    return a.numerator*pow(a.denominator,-1,modulus) % modulus


@lru_cache(None)
def even_values(y, degree):
    numerator = F(1)
    denominator = 1
    values = [F(1)]
    for j in range(1,degree+1):
        numerator *= y-(j-1)**2
        if j > 1:
            denominator *= (2*j)*(2*j-1)
        values.append(numerator/denominator)
    return tuple(values)


def relative_profile(T,D,nodes):
    directions = vector_frame()
    p, precision = 5, 8
    modulus = p**precision
    matrices = []
    for compressed in (False, True):
        rows = [[] for _ in nodes]
        for c in range(3):
            own = [(5,),(10,),()][c] if compressed else ()
            kd = len(ROOTS(own,T))
            for row,(d,x) in zip(rows,nodes):
                y = x*x
                factor = prod((OLD["unit_own"](u,T,y) for u in own), start=F(1))
                row.extend(as_mod(directions[d][c]*factor*v, modulus)
                           for v in even_values(y,D)[:D-kd+1])
        matrices.append(rows)
    unit, carried = SMITH(matrices[0],p,precision,matrices[1])
    assert len(unit) == len(nodes)
    carried = [[x//p**e for x in row] for e,row in zip(unit,carried)]
    exponents, _ = SMITH(carried,p,precision-max(unit))
    assert len(exponents) == len(nodes)
    return exponents


def cyclic_blocks():
    p, T, D = 5, 5, 49
    directions = vector_frame()
    tracks = (2,3,6)
    groups = [ROOTS((d,),T) for d in tracks]
    matrix = [list(directions[d]) + [int(i==j) for j in range(3)]
              for i,d in enumerate(tracks)]
    rank, inv = INVERT(matrix,3)
    assert rank == 3
    dual = [tuple(row[3+j] for row in inv) for j in range(3)]
    local, cardinals = [], []
    for nodes in groups:
        polys, losses = [], []
        for idx, (_,x) in enumerate(nodes):
            poly = polynomial([y for j,(_,y) in enumerate(nodes) if j != idx])
            denominator = evaluate(poly,x*x)
            losses.append(VP(denominator,p)-content(poly,p))
            polys.append(scale(poly,1/denominator))
        local.append(max(losses))
        cardinals.append(polys)
    E = max(local)
    huge = p**(2*E+5)
    vectors = [tuple(p**2*a+b for a,b in zip(dual[0],dual[1])),
               tuple(a+huge*b for a,b in zip(dual[1],dual[2])),
               tuple(a+huge*b for a,b in zip(dual[2],dual[0]))]
    assert min(VP(a,p) for v in vectors for a in v) >= 0
    weights = [-2-local[0],2*E+5-local[1],2*E+5-local[2]]
    potentials = [0,weights[0],0]
    assert sum(weights) > 0 and weights[0] < 0
    exact_rebased = [[] for _ in range(sum(map(len,groups)))]
    for j, (v, nodes, polys) in enumerate(zip(vectors,groups,cardinals)):
        own = tuple(d for d in (5,10) if sum(a*b for a,b in zip(directions[d],v)))
        assert len(ROOTS(own,T))+len(nodes)-1 <= D
        for idx, ((d,x),poly) in enumerate(zip(nodes,polys)):
            coeff = sum(a*b for a,b in zip(directions[d],v))
            factor = prod((OLD["unit_own"](u,T,x*x) for u in own),start=F(1))
            row = 0
            for i, test in enumerate(groups):
                for ii, (d_y,y) in enumerate(test):
                    dot = sum(a*b for a,b in zip(directions[d_y],v))
                    unit = prod((OLD["unit_own"](u,T,y*y) for u in own),start=F(1))
                    entry = dot*unit*evaluate(poly,y*y)/(coeff*factor)
                    if i == j:
                        assert entry == int(idx == ii)
                    entry *= F(p)**(potentials[j]-potentials[i])
                    assert VP(entry,p) >= 0
                    exact_rebased[row].append(as_mod(entry,p))
                    row += 1
    mod_exponents, _ = SMITH(exact_rebased,p,1)
    assert mod_exponents == [0]*sum(map(len,groups))
    print(f"Actual cyclic chart: {sum(map(len,groups))} rows, "
          f"cardinal losses={local}, cycle weights={weights}, det a unit.")


def main():
    stages = [((6,),0), ((3,),2), ((2,),2)]
    T,D = 4,24
    pivot = F(1,2)
    forms,E,conflicts = solve(T,D,stages,lambda d,x:F(x == pivot))
    assert conflicts > 0 and sum(any(poly) for poly in forms) == 1
    degree = max(j for poly in forms for j,a in enumerate(poly) if a)
    assert degree == 5*T-1
    assert degree+1+F(5,2) >= 5*T
    actual = relative_profile(T,D,ROOTS((2,3,6),T))
    assert max(actual) <= E
    print(f"Full real grid: {conflicts} prior conflicts, certified E={E}, "
          f"true max={max(actual)}, cardinal degree={degree}.")

    T,D = 25,109
    stages = [((3,),2),((2,),2)]
    _,E,conflicts = solve(T,D,stages,lambda d,x:F(d)+x)
    assert conflicts > 0
    actual = relative_profile(T,D,ROOTS((2,3,6),T))
    retained = relative_profile(T,D,ROOTS((2,3),T))
    omitted, own = 2*T,8*T
    assert max(retained) <= E
    assert [e for e in actual if e] == [1,2,2,2]
    assert sum(e>E for e in actual) <= min(omitted,own)
    for P in range(1,12):
        assert sum(min(e,P) for e in actual) <= own*min(P,E)+min(own,omitted)*max(0,P-E)
    print(f"Partial subset: retained relative max={max(retained)}, omitted={omitted}, "
          f"certified E={E}, full exponents={[e for e in actual if e]}.")
    cyclic_blocks()


if __name__ == "__main__":
    main()
