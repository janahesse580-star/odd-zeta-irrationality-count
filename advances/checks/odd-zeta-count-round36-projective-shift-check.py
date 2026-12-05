"""Check even integer-valued shift depth and compact compression transfer."""

from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import factorial, gcd, lcm, prod
from pathlib import Path
from runpy import run_path


HERE = Path(__file__).resolve().parent
PROJECTIVE = run_path(str(HERE / "odd-zeta-count-round35-projective-check.py"))
DEGREE = PROJECTIVE["DEGREE"]
BASE = DEGREE["BASE"]
PRIMITIVE = PROJECTIVE["primitive"]
PIVOTS = BASE["pivots"]
SMITH = DEGREE["capped_smith"]
MODULAR = PROJECTIVE["mod_fraction"]
DIRECTIONS = run_path(str(HERE / "odd-zeta-count-round29-packets-check.py"))["directions"]


def generalized_binomial(x, j):
    return prod((x-i for i in range(j)), start=F(1))/factorial(j)


def ord_p(value, p):
    if not value:
        return 1_000_000
    out = 0
    top, bottom = value.numerator, value.denominator
    while top % p == 0:
        out += 1
        top //= p
    while bottom % p == 0:
        out -= 1
        bottom //= p
    return out


@lru_cache(maxsize=None)
def even_newton(x, j):
    if j == 0:
        return F(1)
    return 2*prod((x*x-i*i for i in range(j)), start=F(1))/factorial(2*j)


def check_shift_depth():
    tested = 0
    for p in (3,5,7,11):
        for k in range(3):
            q = p**k
            for h in (F(q), F(2*q, p+2)):
                for D in sorted({1, max(1,q//2), max(1,(q+q//p)//2), q, q+1}):
                    expected = min(2*k-a-b for a in range(k+1) for b in range(k+1)
                                   if p**a + p**b <= 2*D)
                    realized = ord_p(F(0),p)
                    degrees = range(D+1) if D<=5 else (0,1,D//2,D)
                    for n in degrees:
                        # Small cases compare the entire lattice. Larger
                        # cases check sampled basis values and the witness.
                        for x in range(2*n+1 if D<=5 else 5):
                            x = F(x)
                            diff = (even_newton(x+h,n)+even_newton(x-h,n))/2-even_newton(x,n)
                            realized = min(realized,ord_p(diff,p))
                    optimal_j = min(p**a+p**b for a in range(k+1) for b in range(k+1)
                                    if p**a+p**b <= 2*D and 2*k-a-b==expected)
                    witness = generalized_binomial(h,optimal_j)+generalized_binomial(-h,optimal_j)
                    assert ord_p(witness,p) == expected
                    if D<=5:
                        assert realized == expected
                    else:
                        assert realized >= expected
                    tested += 1
    print(f"{tested} exact depth formulas and witnesses.")


def inverse(matrix, p):
    size = len(matrix)
    table = [[*map(F,row), *(F(i==j) for j in range(size))]
             for i,row in enumerate(matrix)]
    for j in range(size):
        pivot = next((i for i in range(j,size) if ord_p(table[i][j],p)==0), None)
        if pivot is None:
            return None
        table[j], table[pivot] = table[pivot], table[j]
        factor = table[j][j]
        table[j] = [a/factor for a in table[j]]
        for i in range(size):
            if i != j:
                factor = table[i][j]
                table[i] = [a-factor*b for a,b in zip(table[i],table[j])]
    return [row[size:] for row in table]


def coordinate_chart(scales, exponents, own, p):
    directions = {d:PRIMITIVE(row) for d,row in DIRECTIONS(scales,exponents).items()}
    u = len(next(iter(directions.values())))
    standards = [tuple(int(i==j) for i in range(u)) for j in range(u)]
    for extras in combinations(standards,u-len(own)):
        change = inverse([*(directions[d] for d in own), *extras],p)
        if change is not None:
            break
    assert change is not None
    converted = {d:tuple(sum(row[i]*change[i][j] for i in range(u)) for j in range(u))
                 for d,row in directions.items()}
    for i,d in enumerate(own):
        assert converted[d] == standards[i]
    return converted


def roots(d, width):
    return [F(j,d) for j in range(1,int(width*d)+1) if gcd(j,d)==1]


def check_shift_graph():
    tested = 0
    for p in (3,5,7):
        for d in range(p,64,p):
            for other in range(p,64,p):
                predicted = ord_p(F(d),p)==ord_p(F(other),p) and (
                    other%d==0 or d%4==2 and other%2 and other%(d//2)==0)
                common = lcm(d,other)
                actual = False
                for t in range(common):
                    if t % p**ord_p(F(common),p):
                        continue
                    shifted = [(j*(common//d)+sign*t)*other
                               for j in range(1,d) if gcd(j,d)==1 for sign in (1,-1)]
                    if all(a%common==0 and gcd(a//common,other)==1 for a in shifted):
                        actual = True
                        break
                assert bool(predicted)==actual
                tested += 1
    print(f"{tested} exact primitive-orbit shift classifications.")


def check_stencil_detection():
    for p in (3,5,7,11):
        half = F(1,2)
        shifts = (half,p**2*half,half+p**2)
        nodes = (F(0),)+shifts+tuple(-x for x in shifts)
        for i,point in enumerate(nodes[:len(shifts)+1]):
            restrictions = [(p**ord_p(point-z,p),z) for z in nodes if z!=point]
            degree = sum(h for h,_ in restrictions)
            assert degree<=4*len(shifts)*max(shifts)*2
            factors = [(h,generalized_binomial(z,h),
                        generalized_binomial(point,h)-generalized_binomial(z,h))
                       for h,z in restrictions]
            assert all(ord_p(unit,p)==0 for _,_,unit in factors)
            def cardinal(x):
                return prod(((generalized_binomial(x,h)-offset)/unit
                             for h,offset,unit in factors),start=F(1))
            values = [(cardinal(x)+cardinal(-x)) / (1 if i else 2)
                      for x in nodes[:len(shifts)+1]]
            assert [MODULAR(x,p,1) for x in values] == [
                int(i==j) for j in range(len(shifts)+1)]
    print("16 exact even stencil cardinal rows.")


def check_stencil_at_compact_root():
    tested = 0
    for p in (53,59,61):
        shifts = (F(0),F(1,2),F(p,2),F(p+1,2))
        signed = tuple(dict.fromkeys((*shifts,*(-x for x in shifts))))
        d = 5
        x = next(a for a in roots(d,p) if
                 all(ord_p(2*a+h+k,p)==0 for h in signed for k in signed))
        nodes = tuple(x+h for h in signed)+tuple(-x-h for h in signed)
        for i,h0 in enumerate(shifts):
            point = x+h0
            restrictions = [(p**ord_p(point-z,p),z) for z in nodes if z!=point]
            degree = sum(h for h,_ in restrictions)
            assert degree<=4*(len(shifts)-1)*p*2+2*(len(shifts)-1)+1
            factors = [(j,generalized_binomial(z,j),
                        generalized_binomial(point,j)-generalized_binomial(z,j))
                       for j,z in restrictions]
            def cardinal(y):
                return prod(((generalized_binomial(y,j)-offset)/unit
                             for j,offset,unit in factors),start=F(1))
            def even(y):
                return cardinal(y)+cardinal(-y)
            values = [(even(x+h)+even(x-h))/2 for h in shifts]
            assert [MODULAR(f,p,1) for f in values]==[
                (1 if not i else pow(2,-1,p)) if i==j else 0 for j in range(len(shifts))]
            tested += 1
    print(f"{tested} exact stencil rows witnessed at actual compact roots.")


def check_conjugation():
    tested = 0
    for D in range(1,7):
        for exponent in range(D+1):
            for x,h,c in ((F(3,7),F(1,2),2),(F(7,5),F(3,11),3)):
                z = 1/(x*x-c)
                initial = [F(int(j==exponent)) for j in range(D+1)]
                terms = initial[:]
                total = z**exponent
                for r in range(1,D+1):
                    next_terms = [F(0)]*(D+1)
                    for j,value in enumerate(terms[:D]):
                        k = D-j
                        next_terms[j+1] += 2*k*(2*k-1)*value
                        if k>=2:
                            next_terms[j+2] += 4*c*k*(k-1)*value
                    terms = next_terms
                    total += h**(2*r)*sum(a*z**j for j,a in enumerate(terms))/factorial(2*r)
                original = z**D*(((x+h)**2-c)**(D-exponent)
                                  +((x-h)**2-c)**(D-exponent))/2
                assert total==original
                tested += 1
    print(f"{tested} exact projective conjugations.")


def compare(p, q, n):
    assert p!=q and p>2 and q>2
    scales = (2, min(p,q), max(p,q), min(2*p,2*q), max(2*p,2*q))
    own = (p,2*p)
    width = F(n,2)
    half = F(1,2)
    directions = coordinate_chart(scales,(3,5),own,p)
    u = len(next(iter(directions.values())))
    compact = [(x,d) for d in scales if d not in own for x in roots(d,width)]
    own_roots = [roots(d,width) for d in own]
    # For both off-diagonal transvections simultaneously, their constant
    # leading matrix [[1,1],[p,1]] is a p-adic unit.
    trimmed = [roots(d,width-half) for d in own]
    b = sum(len(full)-len(core) for full,core in zip(own_roots,trimmed))
    assert b
    for i,grid in enumerate(trimmed):
        for x in grid:
            assert all(abs(x+sign*half) in own_roots[1-i] for sign in (-1,1))

    precision = 42
    caps = 12
    modulus = p**precision
    inv2 = pow(2,-1,modulus)
    R = len(compact)+sum(map(len,own_roots))
    start_degree = {(3,6):14,(5,8):30,(7,10):63}
    D0 = max((R-1)//u,max(map(len,own_roots)),start_degree.get((p,n),0))
    for D in range(D0,D0+14):
        unrestricted = [(i,j) for i in range(u) for j in range(D+1)]
        kernel = [(i,j) for i in range(u)
                  for j in range(D+1-(len(own_roots[i]) if i<len(own) else 0))]
        core_kernel = [(i,j) for i in range(u)
                       for j in range(D+1-(len(trimmed[i]) if i<len(own) else 0))]

        denominators = [1]+[factorial(2*j)//2 for j in range(1,D+1)]
        powers = [p**ord_p(F(v),p) for v in denominators]
        extra_modulus = modulus*powers[-1]
        inverse_units = [pow(v//a,-1,modulus) for v,a in zip(denominators,powers)]

        @lru_cache(maxsize=None)
        def newton_row(x):
            z = MODULAR(x*x,p,precision+ord_p(F(powers[-1]),p))
            values = [1]
            numerator = 1
            for j in range(1,D+1):
                numerator = (numerator*(z-(j-1)**2))%extra_modulus
                assert numerator%powers[j]==0
                values.append(numerator//powers[j]*inverse_units[j]%modulus)
            return values

        @lru_cache(maxsize=None)
        def root_factor(i,x,core):
            if i>=len(own):
                return 1
            d = own[i]
            points = trimmed[i] if core else own_roots[i]
            first = d*d*MODULAR(x*x,p,precision)
            result = 1
            for a in points:
                num = int(d*a)
                result = result*(first-num*num)%modulus
            return result

        def scalar(i,j,x,core):
            return root_factor(i,x,core)*newton_row(x)[j]%modulus

        rows = []
        for x,d in compact:
            lam = [MODULAR(value,p,precision) for value in directions[d]]
            base = [lam[i]*newton_row(x)[j] for i,j in unrestricted]
            raw = [lam[i]*scalar(i,j,x,False) for i,j in kernel]
            moved = []
            for a,(i,j) in zip(raw,kernel):
                if i>=2:
                    moved.append(a)
                    continue
                stencil = (scalar(i,j,x+half,False)+scalar(i,j,x-half,False))*inv2%modulus
                moved.append(a+lam[1-i]*(p if i==0 else 1)*stencil)
            core = [lam[i]*scalar(i,j,x,True) for i,j in core_kernel]
            rows.append([f%modulus for f in base+raw+moved+core])
        m = len(unrestricted)
        try:
            norm, echelon, _ = PIVOTS(rows,p,precision,m)
        except AssertionError:
            continue
        assert max(norm)+caps+3 < precision
        row_width = len(kernel)
        blocks = [[],[],[]]
        for row,v in zip(echelon,norm):
            assert all(a%p**v==0 for a in row[m:])
            data = [a//p**v for a in row[m:]]
            blocks[0].append(data[:row_width])
            blocks[1].append(data[row_width:2*row_width])
            blocks[2].append(data[2*row_width:])
        full = [SMITH(block,p,caps+3) for block in blocks]
        if max(full[0])==caps+3:
            continue
        actual,moved,core = full
        for P in range(1,caps+1):
            f,g,z = (sum(min(a,P) for a in block) for block in full)
            assert 0<=f-z<=b*P and 0<=g-z<=b*P
            assert abs(f-g)<=b*P
        assert max(moved)<caps+3
        print(f"p={p}, q={q}, n={n}, D={D}, full rank R={R}, b={b}, "
              f"compact excess {sum(actual)}/{sum(moved)}/{sum(core)}, "
              f"deepest {max(actual)}/{max(moved)}, caps 1..{caps}.")
        return [sum(actual),sum(moved),sum(core)]
    raise AssertionError("Expected full actual and transported row rank")


if __name__ == "__main__":
    check_shift_depth()
    check_shift_graph()
    check_stencil_detection()
    check_stencil_at_compact_root()
    check_conjugation()
    results = [compare(*case) for case in ((3,5,6),(5,7,8),(7,11,10))]
    assert any(a for a,_,_ in results)
