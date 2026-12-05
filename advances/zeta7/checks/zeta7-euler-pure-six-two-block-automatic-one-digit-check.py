"""Verify all four compact directions and the actual automatic-band head."""

from fractions import Fraction as F
from pathlib import Path
from runpy import run_path


ROOT = Path(__file__).parent
TWO = run_path(str(ROOT / 'zeta7-euler-pure-six-two-block-hensel-check.py'))
TRIPLE, BASE, FIELD = (TWO[name] for name in ('TRIPLE','BASE','FIELD'))
COEFFS = TWO['COEFFS']


def finite_geometry():
    primes = BASE['primes_through'](850)
    for p in primes:
        if not 90 < p < 400:
            continue
        d = 2*p-1
        R, L = (3*d)//8-1, d//100
        deleted = {j for b in primes if 8*b>3*d and b!=p for j in range(b,d+1,b)}
        deleted -= {j for j in deleted if j<p and j+p in deleted}
        kept = [j for j in range(1,d+1) if j not in deleted]
        for q in primes:
            if not F(334,1000) < F(q,d) < F(346,1000):
                continue
            try:
                groups,low = TWO['phase_groups'](kept,q,R)
            except AssertionError:
                continue
            lows = [t for t in low if t>=L]
            phases = {t*pow(q,-1,6)%6:t for t in lows}
            high = [t for group in groups for t in group]
            H = R-q-L+1
            if set(phases) == {3,5} and len(lows)+len(high) <= H:
                return d,p,q,R,L,H,deleted,kept,lows,phases,high,groups
    raise AssertionError('No finite geometry with both low and high pairs')


def verify():
    d,p,q,R,L,H,D,K,lows,phases,high,groups = finite_geometry()
    r = q
    sigma_inverse = pow(TRIPLE['unit_denominator'](K,q),-1,q)
    cols = []
    for j in range(L,L+H):
        poly = COEFFS(r-q,[0]*j+[p*p]+[0]*(L+H-1-j))
        cols.append([poly[t] for t in lows]
                    +[sum(c*pow(t-v,-1,q) for v,c in enumerate(poly)) for t in high])
    targets = lows+high

    def delta(t,scalar):
        values = [scalar if s==t else 0 for s in targets]
        return [0]*L+[p*p*v for v in TRIPLE['solve']([list(row)+[b] for row,b in zip(zip(*cols),values)],q,H)]

    def compact(P):
        return TWO['normalized_compact'](K,COEFFS(r,P),q)

    high_modes = [delta(t,-pow(group[t],-1,q)) for group in groups for t in [next(iter(group))]]
    low_modes = []
    for rho in (3,5):
        t = phases[rho]
        unit = sigma_inverse*TRIPLE['product_mod']((j-t for j in K if j%q!=t),q)%q
        low_modes.append(delta(t,pow(unit,-1,q)))
    def flatten(F):
        return [x for pair in F[1:] for x in pair]

    modes = high_modes+low_modes
    a0 = [1]+[0]*(L+H-1)
    columns = [flatten(compact(P)) for P in modes]
    assert columns[0][2:] == columns[1][2:] == [0,0]
    for i in (0,2):
        a,b = columns[i][i],columns[i][i+1]
        c,d0 = columns[i+1][i],columns[i+1][i+1]
        assert (a*d0-b*c)%q
    initial = flatten(compact(a0))
    coeff = TRIPLE['solve']([list(row)+[-v] for row,v in zip(zip(*columns),initial)],q,4)
    repaired = [v+sum(a*t for a,t in zip(coeff,coords)) for v,coords in zip(a0,zip(*modes))]
    assert compact(repaired) == [FIELD.one,FIELD.zero,FIELD.zero]
    heads = [BASE['exact_head'](d,r,FIELD,D,COEFFS(r,P)) for P in (a0,repaired)]
    depths = tuple(TRIPLE['valuation'](A,q) for A in heads)
    assert depths[0] >= -7 and depths[1] >= -4 and depths[1] > depths[0]
    assert F(30931,9000)-3*F(96,10000)==F(153359,45000)
    print(f'd={d}, q={q}, all four directions, exact valuations {depths}', flush=True)


if __name__=='__main__':
    verify()
