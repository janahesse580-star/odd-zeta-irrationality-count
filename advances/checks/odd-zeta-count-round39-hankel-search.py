"""Probe zero-capacity five-scale systems with exact modular Smith arithmetic."""

from fractions import Fraction as F
from math import factorial, gcd
from pathlib import Path
from runpy import run_path


OLD = run_path(str(Path(__file__).with_name("odd-zeta-count-round37-own-rank-defect-check.py")))
FRAME = run_path(str(Path(__file__).with_name("odd-zeta-count-round38-hankel-check.py")))


def probe(p, q, T, margin, cap):
    M = F(2*(p-1)+2*(q-1)+1,3)
    D = -(-(T*M).numerator//(T*M).denominator)+margin
    precision = cap+25
    rows, compact, directions, limits = OLD["compact_rows"](p,q,T,D,precision)
    width = 3*(D+1)
    try:
        norms, normalized, _ = OLD["PIVOTS"](rows,p,precision,width)
    except AssertionError:
        return None
    assert len(norms)==len(compact)
    part = sum(H+1 for H in limits)
    matrices = [[],[]]
    for row, valuation in zip(normalized,norms):
        factor = p**valuation
        columns = row[width:]
        assert all(x%factor==0 for x in columns)
        matrices[0].append([x//factor for x in columns[:part]])
        matrices[1].append([x//factor for x in columns[part:]])
    cap = min(cap,precision-max(norms))
    data = [OLD["SMITH"](A,p,cap) for A in matrices]
    print(f"p={p},q={q},T={T},D={D},M={M}: "
          f"actual (sum,max)={(sum(data[0]),max(data[0]))}, "
          f"pure (sum,max)={(sum(data[1]),max(data[1]))}, "
          f"cap={cap}, pure rational deficiency "
          f"{len(compact)-OLD['pure_rank'](compact,directions,limits)}",flush=True)
    return data


def packing_check():
    p,q,T,D = 5,7,4,30
    own = (p,2*p)
    compact = (2,q,2*q)
    directions = FRAME["CHART"]((2,q,p,2*q,2*p),(3,5),own,p)
    phases = [(d,a) for d in compact for a in range(1,d) if gcd(d,a)==1]
    bounds = (D-T*(p-1),D-T*(p-1),D)
    capacities = tuple((d+1)//T for d in bounds)
    assert sum(capacities)==len(phases)
    colors = [i for i,n in enumerate(capacities) for _ in range(n)]
    assigned = dict(zip(phases,colors))
    nodes = [(x,d,assigned[d,int(d*x)%d]) for d in compact for x in FRAME["ROOTS"](d,T)]
    counts = [sum(j==i for _,_,j in nodes) for i in range(3)]
    assert all(n<=H+1 for n,H in zip(counts,bounds))
    cap = 450
    mod = p**cap
    data = []
    for x,d,color in nodes:
        coordinates = []
        for j,n in enumerate(counts):
            unit = 1
            if j<2:
                for root in FRAME["ROOTS"](own[j],T):
                    numerator = int(root*own[j])
                    unit = unit*FRAME["MOD"](1-own[j]**2*x*x/numerator**2,p,cap)%mod
            coordinates.append([unit*FRAME["MOD"](FRAME["NEWTON"](x,k),p,cap)%mod
                                for k in range(n)])
        data.append((d,color,coordinates))

    def det_valuation(theta):
        matrix = []
        for d,color,coordinates in data:
            lam = [(1-theta)*a+theta*F(j==color)
                   for j,a in enumerate(directions[d])]
            matrix.append([FRAME["MOD"](a,p,cap)*z%mod
                           for a,col in zip(lam,coordinates) for z in col])
        smith = FRAME["SMITH"](matrix,p,cap)
        return sum(smith) if max(smith)<cap else cap

    direct = 0
    for i in range(3):
        xs = [x for x,_,j in nodes if j==i]
        direct += sum(FRAME["ORD"](y*y-x*x,p) for k,x in enumerate(xs) for y in xs[k+1:])
        direct -= sum(FRAME["ORD"](F(factorial(2*j)//2),p) for j in range(1,len(xs)))
    assert det_valuation(1)==direct
    results = []
    for digits in (1,2,3,4):
        L = digits
        while p**(L-digits)<=len(nodes):
            L += 1
        for t in range(1,len(nodes)+2):
            theta = p**digits*t
            v = det_valuation(theta)
            if v<=direct+len(nodes)*L and v<cap:
                results.append((digits,theta,v))
                break
        else:
            raise AssertionError(digits)
    print(f"Exact packed five-scale determinant: valuation {direct} at θ=1; "
          f"near literal directions (digits, θ, valuation)={results}.",flush=True)


def digit_check():
    p,q=5,3
    coords_for_rows = []
    values = []
    for i in (3,5):
        a,b,c = p**i-1,2**i-1,q**i-1
        coords_for_rows.append((-F(a,b),-F(a),-F(c,b)))
        values.append(c)
    left,right = coords_for_rows
    slope = tuple((a-b)/(values[0]-values[1]) for a,b in zip(left,right))
    constant = tuple(a-values[0]*s for a,s in zip(left,slope))
    directions = {2:tuple(FRAME["MOD"](x,p,1) for x in constant),
                  3:(0,0,1),6:tuple(FRAME["MOD"](x,p,1) for x in slope)}
    assert directions=={2:(0,1,1),3:(0,0,1),6:(3,0,1)}

    def lucas(n,k):
        if n<0:
            return (-1 if k%2 else 1)*lucas(k-n-1,k)%p
        from math import comb
        val=1
        while k:
            val=val*comb(n%p,k%p)%p
            if not val:
                return 0
            n,k=n//p,k//p
        return val

    def rank(rows):
        return sum(e==0 for e in FRAME["SMITH"](rows,p,1)) if rows else 0

    for Tmod in (1,5):
        for r in range(6):
            roots = [(z,6//gcd(r+Tmod*z,6)) for z in range(-6,6)
                     if (r+Tmod*z)%6]
            assert len(roots)==10
            for d in directions:
                assert rank([[lucas(z,j) for j in range(6)] for z,t in roots if t==d]) == \
                    sum(t==d for _,t in roots)
            rows = [[*directions[d][:2],*(lucas(z,j) for j in range(9))]
                    for z,d in roots]
            assert rank(rows)==(9 if r in (0,Tmod) else 10)
            phase=(r if Tmod==1 else -r)%6
            if phase in (0,1):
                kernel=((4,1,0),(1,0,1))
            elif phase in (2,5):
                kernel=((2,4,1),)
            else:
                kernel=((0,0,1),)
            bulk=[row[2:10] for row in rows]
            assert rank(bulk)==8
            for x,y,z in kernel:
                assert rank([b+[(x*row[0]+y*row[1]+z*row[10])%p]
                             for row,b in zip(rows,bulk)])==8
    T=25
    D=109
    full, cut = [],[]
    for J in range(1,6*T+1):
        if J%6==0:
            continue
        direction = directions[6//gcd(J,6)]
        j_values = [(lucas(J,2*j)+lucas(-J,2*j))*pow(2,-1,p)%p for j in range(D+1)]
        full.append([a*f%p for a in direction for f in j_values])
        limits = (D-4*T,D-4*T,D)
        cut.append([a*f%p for a,H in zip(direction,limits) for f in j_values[:H+1]])
    assert rank(full)==5*T
    first_defect = 5*T-rank(cut)
    assert first_defect>=T//6-2
    print(f"All 12 local Lucas frames checked; exact even first-layer defect {first_defect} "
          f"for T={T}, D={D}.",flush=True)

    def residual(rows,bulk):
        matrix = [[a%p for a in row] for row in rows]
        used=0
        for j in range(bulk):
            source = next((i for i in range(used,len(matrix)) if matrix[i][j]),None)
            if source is None:
                continue
            matrix[used],matrix[source] = matrix[source],matrix[used]
            scale = pow(matrix[used][j],-1,p)
            matrix[used] = [a*scale%p for a in matrix[used]]
            for i in range(used+1,len(matrix)):
                factor = matrix[i][j]
                if factor:
                    matrix[i] = [(a-factor*b)%p for a,b in zip(matrix[i],matrix[used])]
            used += 1
        return [row[bulk:] for row in matrix[used:]]

    def compressed_digit_rank(T,D):
        a = 2*(D-4*T)
        b = 2*D-8*T
        assert a==b and 0<=a<T
        even_value = lambda r,j:(lucas(r,2*j)+lucas(-r,2*j))*pow(2,-1,p)%p
        local={}
        for r in range(6):
            roots = [(z,6//gcd(r+T*z,6)) for z in range(-6,6) if (r+T*z)%6]
            local[r] = residual([[*(lucas(z,j) for j in range(8)),
                                  *directions[d][:2],lucas(z,8)] for z,d in roots],8)
        self_roots = [(z,6//gcd(T*z,6)) for z in range(1,6)]
        self_residual = residual([[*(even_value(z,j) for j in range(4)),
                                   *directions[d][:2],even_value(z,4)] for z,d in self_roots],4)
        matrix=[]
        for r in range((T+1)//2):
            rv = [even_value(r,j) for j in range(a//2+1)]
            for row in (self_residual if not r else local[r%6]):
                matrix.append([a*v%p for a in row for v in rv])
        return len(matrix)-rank(matrix)

    for T,D in ((25,109),(125,551)):
        deficit=compressed_digit_rank(T,D)
        assert deficit==((T-1)//6 if T%6==1 else (T-5)//6)
        if T==25:
            assert deficit==first_defect
        print(f"Local residual calculation at T={T},D={D}: exact even first layer {deficit}.",
              flush=True)

    period_checks=0
    for T in (5,25):
        for subset in range(1,1<<6):
            c=subset.bit_count()
            ceiling=(c*T+5)//6
            inds=[r for r in range(T) if subset>>(r%6)&1]
            assert rank([[lucas(r,j) for j in range(ceiling+1)] for r in inds])==len(inds)
            period_checks += 1
    print(f"{period_checks} exact periodic binomial interpolation ranks.",flush=True)


def general_digit_check():
    from math import comb
    checked=0
    for p,q in ((13,7),(37,19),(61,31),(73,37)):
        L=p+1
        for Tmod in (1,L-1):
            admissible=0
            for r in range(L):
                zs=(-p,0,p,-p-1,-1,p-1)
                if any((r+Tmod*z)%L in (0,q) for z in zs):
                    continue
                coeff=(1,-2,1,1,-2,1)
                assert sum(c*((r+Tmod*z)%2) for c,z in zip(coeff,zs))%p==0
                for j in range(2*p):
                    def bmod(n):
                        if n<0:
                            return (-1 if j%2 else 1)*comb(j-n-1,j)%p
                        return comb(n,j)%p
                    assert sum(c*bmod(z) for c,z in zip(coeff,zs))%p==0
                image_r=(Tmod-r)%L
                assert all((image_r+Tmod*z)%L not in (0,q) for z in zs)
                admissible += 1
            assert admissible==L-8
            checked += admissible
    print(f"{checked} exact nonzero-circle second-difference relations across four prime pairs.",
          flush=True)


if __name__=="__main__":
    packing_check()
    digit_check()
    general_digit_check()
    assert OLD["check_capacity_oracle"]((2,3,5,6,10),(3,5),5)==0
    assert OLD["check_capacity_oracle"]((2,7,13,14,26),(3,5),13)==0
    for T in (3,5,8,12,16,20):
        probe(5,3,T,2,75)
    for T in (3,5,7):
        probe(13,7,T,2,80)
