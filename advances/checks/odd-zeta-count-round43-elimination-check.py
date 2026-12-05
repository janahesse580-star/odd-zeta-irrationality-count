"""Verify the structured low projection and its actual signed root packets."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, gcd, prod


def density():
    primes = (2,3,5,7,11,13,17,19,23,29,31,37,41)
    c, lo, hi = F(43,100), F(53,250), F(107,500)
    base = fill = anchors = clean = F(0)
    for flags in product((0,1),repeat=len(primes)):
        rho = prod((F(1,p) if bit else 1-F(1,p) for p,bit in zip(primes,flags)),start=F(1))
        f0 = prod((1-F(1,p) for p,bit in zip(primes[:6],flags) if bit),start=F(1))
        f1 = prod((1-F(1,p) for p,bit in zip(primes,flags) if bit),start=F(1))
        L = min(F(1),c/f0)
        base += rho*min(L,lo/f1)
        if not flags[0]:
            fill += rho*(min(L,hi/f1)-min(L,lo/f1))
            band = rho*(min(L,F(11,50)/f1)-min(L,hi/f1))
            clean += band
            if flags[1]:
                anchors += band
    r = F(59646467,80080000)-F(3337,10000)
    assert base < r < base+fill
    assert fill == F(855594778437265321,663584782417920000000)
    assert anchors == F(122227825491037903,73731642490880000000)
    assert F("0.00083") < clean*F("0.215") and clean < F("0.003869")
    print("Dense densities:",float(base),float(fill),float(base+fill),float(anchors),float(clean))


def rank_or_inverse(matrix,p,inverse=False):
    n, m = len(matrix),len(matrix[0])
    a = [list(row)+([int(i==j) for j in range(n)] if inverse else [])
         for i,row in enumerate(matrix)]
    r = 0
    for j in range(m):
        idx = next((i for i in range(r,n) if a[i][j]%p),None)
        if idx is None:
            continue
        a[r],a[idx] = a[idx],a[r]
        pivot = pow(a[r][j],-1,p)
        a[r] = [x*pivot%p for x in a[r]]
        for i in range(n):
            if i!=r and a[i][j]:
                c = a[i][j]
                a[i] = [(x-c*y)%p for x,y in zip(a[i],a[r])]
        r += 1
        if r==n:
            break
    if inverse:
        assert r==n==m
        return [row[m:] for row in a]
    return r


def vec(matrix,v,p):
    return [sum(a*b for a,b in zip(row,v))%p for row in matrix]


def fiber(m,p):
    r = m%p
    return min(r,p-r)


def normalized(m,p,h,t,i0,depth=1):
    ys = [r*r for r in range(1,(p+1)//2)]
    y = m*m
    modulus = p**depth
    rows = []
    for a in ys:
        common = prod(y-b for b in ys if b!=a)
        for ell in range(h):
            raw = m**i0*(y-a)**ell*common**h
            assert raw%p**ell==0
            rows.append(raw//p**ell%modulus)
    value = m**i0*prod(y-a for a in ys)**h
    assert value%p**h==0
    return rows+[value//p**h*pow(y,j,modulus)%modulus for j in range(t)]


def sign_at_zero(pivots,p):
    ys = [(m*m-1)//p %p for m in pivots]
    terms = []
    for i,y in enumerate(ys):
        unit = prod((-z)*pow((y-z)%p,-1,p)%p for j,z in enumerate(ys) if j!=i)
        terms.append((1 if pivots[i]%p==1 else -1)*unit)
    return sum(terms)%p


def example():
    B,p,h,t,i0 = 200,31,4,8,7
    anchors = (153,159,165)
    targets = tuple(m//3 for m in anchors)
    extra = {1,2,3,4,5,6,10,12}
    assert len(extra)==t
    assert all(fiber(m,p) in extra for m in anchors)
    scales = tuple(m for m in range(2,B+1) if m%p)
    base = tuple(m for m in scales if m<=60)
    fillers = tuple(m for m in scales if 60<m<=150 and m%2)
    pivots = []
    for s in range(1,(p+1)//2):
        forced = tuple(m for m in base if fiber(m,p)==s)
        pool = tuple(m for m in fillers if fiber(m,p)==s)
        need = h + int(s in extra)-len(forced)
        assert 0<=need<=len(pool)
        if s==1:
            chosen = next(forced+add for add in combinations(pool,need)
                          if sign_at_zero(forced+add,p)!=1)
        else:
            chosen = forced+pool[:need]
        pivots.extend(chosen)
    P = set(pivots)
    assert all(all(m%d or d in P for d in range(2,m)) for m in pivots)
    assert all(all(m%d or d in P for d in range(2,m)) for m in anchors)
    E1 = normalized(1,p,h,t,i0)
    raw = [normalized(m,p,h,t,i0) for m in pivots]
    E = [list(col) for col in zip(*raw)]
    E_inv = rank_or_inverse(E,p,True)
    alpha0 = vec(E_inv,E1,p)
    assert sum(alpha0)%p!=1
    assert all(fiber(m,p)==1 for m,a in zip(pivots,alpha0) if a)
    CP = [[(x-y)%p for x in row] for y,row in zip(E1,E)]
    CP_inv = rank_or_inverse(CP,p,True)
    observed = []
    for m in anchors:
        a = vec(CP_inv,[(x-y)%p for x,y in zip(normalized(m,p,h,t,i0),E1)],p)
        assert all(fiber(b,p) in (1,fiber(m,p)) for b,z in zip(pivots,a) if z)
        observed.append([int(m%d==0)-sum(z for b,z in zip(pivots,a) if b%d==0)
                         for d in targets])
    assert [[r%p for r in row] for row in observed] == [
        [int(i==j) for i in range(len(targets))] for j in range(len(targets))]
    for c in range(1,B//p+1):
        terms = [(p*c,1)]
        if c==1:
            terms += [(1,-1)]
        elif all(c%d for d in range(2,c)):
            terms += [(p,-1),(c,-1),(1,1)]
        elif c in (4,6):
            if c==4:
                terms += [(2*p,-1),(4,-1),(2,1)]
            else:
                terms += [(3*p,-1),(2*p,-1),(p,1),(6,-1),(3,1),(2,1),(1,-1)]
        result = [0]*len(E1)
        for m,b in terms:
            result = [(x+b*y)%p for x,y in zip(result,normalized(m,p,h,t,i0))]
        coeff = vec(CP_inv,result,p)
        assert all(fiber(m,p)<=B//p for m,z in zip(pivots,coeff) if z)
        if c>1:
            depth = i0-h
            assert all(all(x==0 for x in normalized(m,p,h,t,i0,depth))
                       for m,_ in terms if m%p==0)
            for T in (1,p):
                q = p*T
                units = [j for j in range(1,c*T) if gcd(j,c)==1]
                residues = [s*j*pow(c,-1,q)%q for j in units for s in (-1,1)]
                assert len(residues)==len(set(residues))
    print(f"Toy exact local chart: r'={len(pivots)}, targets={targets}, "
          f"cross matrix identity, anchor sum={sum(alpha0)%p}.")
    return p,anchors,targets


def packets(p,anchors,targets):
    T = 1
    q = p*T
    counts = []
    for m,d in zip(anchors,targets):
        packets = defaultdict(list)
        positive = []
        for den in (m,d):
            for num in range(1,T*den):
                if gcd(num,den)!=1:
                    continue
                positive.append(F(num,den))
                for s in (-1,1):
                    x = F(s*num,den)
                    a = x.numerator*pow(x.denominator,-1,q)%q
                    z = (x-a)/q
                    packets[a].append(z.numerator*pow(z.denominator,-1,p)%p)
        assert all(len(set(rows))==len(rows) for rows in packets.values())
        width = max(map(len,packets.values()))
        D = (q*width-1+1)//2
        rows = []
        for x in positive:
            a = x.numerator*pow(x.denominator,-1,p*p)%(p*p)
            b = -a % (p*p)
            row = []
            for j in range(D+1):
                n = 2*j
                value = comb(a%p,n%p)*comb(a//p,n//p)+comb(b%p,n%p)*comb(b//p,n//p)
                row.append(value%p)
            rows.append(row)
        assert rank_or_inverse(rows,p)==len(rows)
        counts.append((d,len(rows),width,D))
    print(f"True even packet ranks (d,rows,max packet,D): {counts}.")


if __name__ == "__main__":
    density()
    packets(*example())
