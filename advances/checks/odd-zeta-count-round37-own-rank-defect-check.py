"""Exact rank-defect and deep relative Smith checks on true five-scale grids."""

from fractions import Fraction as F
from math import factorial, gcd
from pathlib import Path
from runpy import run_path


OLD = run_path(str(Path(__file__).with_name("odd-zeta-count-round36-projective-shift-check.py")))
ROOTS = OLD["roots"]
CHART = OLD["coordinate_chart"]
ORD = OLD["ord_p"]
MOD = OLD["MODULAR"]
PIVOTS = OLD["PIVOTS"]
SMITH = OLD["SMITH"]
DIRECTIONS = OLD["DIRECTIONS"]


def jordan(m,i):
    if m==1:
        return 1
    return m**i-sum(jordan(d,i) for d in range(1,m) if m%d==0)


def exact_rank(rows):
    rows = [list(map(F,row)) for row in rows]
    basis = []
    for row in rows:
        for j,old in basis:
            if row[j]:
                row = [a-row[j]*b for a,b in zip(row,old)]
        j = next((j for j,a in enumerate(row) if a),None)
        if j is not None:
            basis.append((j,[a/row[j] for a in row]))
    return len(basis)


def check_capacity_oracle(scales, exponents, p):
    size = len(scales)
    own = [i for i,d in enumerate(scales) if d%p==0]
    compact = [i for i in range(size) if i not in own]
    weights = [sum(gcd(a,d)==1 for a in range(1,d)) for d in scales]
    allweight = sum(weights)
    M = F(allweight,size-len(exponents))
    wstar = max(weights[i] for i in own)
    assert wstar<=M
    dirs = DIRECTIONS(scales,exponents)
    J = {i:tuple(jordan(d,j) for j in exponents) for i,d in enumerate(scales)}
    for i in own:
        d = scales[i]
        power = ORD(F(d),p)
        c = d//p**power
        assert J[i]==tuple(p**((power-1)*j)*(p**j-1)*jordan(c,j) for j in exponents)
    tasks = []
    previous = 0
    for level in sorted(set(weights[i] for i in own)):
        subset = sum(1<<i for i in own if weights[i]>=level)
        tasks.append((level-previous,subset))
        previous = level
    masks = [sum(1<<compact[j] for j in range(len(compact)) if code>>j&1)
             for code in range(1<<len(compact))]
    used = set(masks)
    used.update(subset for _,subset in tasks)
    used.update(A|subset for A in masks for _,subset in tasks)
    ranks = {}
    for A in used:
        before = [i for i in range(size) if A>>i&1]
        after = [i for i in range(size) if not A>>i&1]
        from_jordan = len(before)-len(exponents)+exact_rank(J[i] for i in after)
        actual = exact_rank(dirs[scales[i]] for i in before)
        assert actual==from_jordan
        ranks[A] = actual
    top = sum(weight*ranks[subset] for weight,subset in tasks)
    deficiency = {
        A:sum(weights[i] for i in compact if A>>i&1)+top
        -(M-wstar)*ranks[A]-sum(weight*ranks[A|subset] for weight,subset in tasks)
        for A in masks
    }
    for A in masks:
        for B in masks:
            assert deficiency[A]+deficiency[B]<=deficiency[A|B]+deficiency[A&B]
    print(f"p={p}, scales={size}, {len(used)} exact Jordan ranks, "
          f"max pure capacity defect per T={max(deficiency.values())}.")
    return max(deficiency.values())


def compact_rows(p, q, T, D, precision):
    scales = (2,min(p,q),max(p,q),min(2*p,2*q),max(2*p,2*q))
    own = (p,2*p)
    directions = CHART(scales,(3,5),own,p)
    compact = [(x,d) for d in scales if d not in own for x in ROOTS(d,T)]
    own_numerators = [tuple(int(x*d) for x in ROOTS(d,T)) for d in own]
    length = len(own_numerators[0])
    assert len(own_numerators[1]) == length == T*(p-1)
    mod = p**precision
    denominators = [1]+[factorial(2*j)//2 for j in range(1,D+1)]
    powers = [p**ORD(F(a),p) for a in denominators]
    max_exponent = ORD(F(powers[-1]),p)
    extended_mod = mod*powers[-1]
    units = [pow(b//a,-1,mod) for a,b in zip(powers,denominators)]
    limits = (D-length,D-length,D)
    rows = []
    for x,d in compact:
        lam = [MOD(e,p,precision) for e in directions[d]]
        y = MOD(x*x,p,precision+max_exponent)
        newton = [1]
        numerator = 1
        for j in range(1,D+1):
            numerator = numerator*(y-(j-1)**2)%extended_mod
            assert numerator%powers[j]==0
            newton.append(numerator//powers[j]*units[j]%mod)
        pure = [lam[i]*newton[j]%mod for i,H in enumerate(limits) for j in range(H+1)]
        factors = []
        for d0,nums in zip(own,own_numerators):
            f = 1
            for a in nums:
                f = f*(d0*d0*y-a*a)%mod
            factors.append(f)
        actual = [lam[i]*newton[j]*f%mod
                  for i,(H,f) in enumerate(zip(limits,(*factors,1))) for j in range(H+1)]
        full = [lam[i]*aj%mod for i in range(3) for aj in newton]
        rows.append(full+actual+pure)
    return rows, compact, directions, limits


def pure_rank(compact, directions, limits):
    p = 1_000_000_007
    matrix = []
    for x,d in compact:
        y = MOD(x*x,p,1)
        vals = [MOD(v,p,1) for v in directions[d]]
        matrix.append([a*pow(y,j,p)%p for a,H in zip(vals,limits) for j in range(H+1)])
    return sum(e==0 for e in SMITH(matrix,p,1))


def relative(p,q,T,D,caps,precision=65):
    source,compact,directions,limits = compact_rows(p,q,T,D,precision)
    width = 3*(D+1)
    norms,rows,_ = PIVOTS(source,p,precision,width)
    assert len(norms)==len(compact)
    part = sum(H+1 for H in limits)
    assert max(norms)+caps < precision
    primary,reference = [],[]
    for row,e in zip(rows,norms):
        power = p**e
        flat = row[width:]
        assert all(x%power==0 for x in flat)
        primary.append([x//power for x in flat[:part]])
        reference.append([x//power for x in flat[part:]])
    actual = SMITH(primary,p,caps)
    pure = SMITH(reference,p,caps)
    if max(actual)>=caps:
        return None
    s = 2*T*(q-1)+T*(p-1)-2*(D+1)
    if s<=0:
        return None
    exact_defect = len(compact)-pure_rank(compact,directions,limits)
    assert exact_defect==s
    assert sum(e==caps for e in pure)>=s
    for P in range(1,caps+1):
        assert sum(e>=P for e in actual)>=s-2*((P-1)//2)
    assert sum(actual)>=s*(s+1)//2
    print(f"p={p}, q={q}, T={T}, D={D}: full joint rank {len(compact)+2*T*(p-1)}, "
          f"pure defect {s}, true nonzero Smith depth {[a for a in actual if a]}.")
    return s


def search(p,q,T,D0,D1,caps):
    for D in range(D0,D1+1):
        obtained = relative(p,q,T,D,caps)
        if obtained:
            return obtained
    raise AssertionError((p,q,T,D0,D1,caps))


if __name__ == "__main__":
    assert check_capacity_oracle((2,5,7,10,14),(3,5),5)==2
    assert check_capacity_oracle((2,7,11,14,22),(3,5),7)==4
    check_capacity_oracle(tuple(range(2,13)),(3,5,7,9,11,13),3)
    assert relative(5,7,4,30,18)==2
    assert relative(7,11,5,63,18)==2
    assert search(5,7,5,36,38,26)>=2
