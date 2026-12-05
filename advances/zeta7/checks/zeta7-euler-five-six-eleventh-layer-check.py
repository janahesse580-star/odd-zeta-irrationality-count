"""Check the extra linear-jet repair and the eleventh-layer Abel residue."""

from functools import lru_cache
from pathlib import Path
from runpy import run_path


OLD = run_path(str(Path(__file__).with_name('zeta7-euler-pure-six-five-six-check.py')))
BASE, TRIPLE, FIELD, W, SECOND = (OLD[k] for k in ('BASE','TRIPLE','FIELD','W','SECOND'))
ADD, SCALE, MUL, MULPOLY, ABEL = (OLD[k] for k in ('ADD','SCALE','MUL','MULPOLY','ABEL'))
COEFFS = OLD['COEFFS']


def normalized_sum(kept,shifts,q,nu,start,depth,precision,jet):
    scalar = q**(nu-depth)
    modulus = q**precision
    width = nu-depth+precision
    unit = pow(SECOND['prod_unit_mod'](kept,q,modulus),-1,modulus)
    work = scalar*modulus
    out = [FIELD.zero]*width
    for k,c in enumerate(shifts):
        if not c:
            continue
        values = jet(k+start,work,width)
        out = [ADD(x,SCALE(W[k%6],c*a,work),work)
               for x,a in zip(out,values)]
    assert all(value%scalar==0 for pair in out for value in pair)
    return [tuple((value//scalar)*unit%modulus for value in pair) for pair in out]


def verify(d,p,q,r,L,H,e):
    nu = e+4
    R = r+L+H-1
    deleted,kept,nodes = OLD['geometry'](d,p,q,R,e)
    zero = [0]*L
    origin = [1]+[0]*(L+H-1)
    basis = [[0]*j+[p*p]+[0]*(L+H-1-j) for j in range(L,L+H)]

    def coordinates(P):
        return OLD['coordinates'](nodes,COEFFS(r-e*q,P),q,e)

    @lru_cache(maxsize=None)
    def jet(start,modulus,length):
        return SECOND['numerator'](kept,start,q,modulus,length)

    columns = [coordinates(P) for P in basis]
    initial = coordinates(origin)
    rows = [[col[shape] for col in columns]+[-value] for shape,value in initial.items()]
    step1 = [a+b for a,b in zip(origin,zero+[p*p*x for x in TRIPLE['solve'](rows,q,H)])]
    assert not any(coordinates(step1).values())
    h1 = normalized_sum(kept,COEFFS(r,step1),q,nu,0,1,1,jet)
    digits = [OLD['shape_sum'](col,q,nu)[1] for col in columns]
    rows = [list(row)+[-b] for row,b in zip(zip(*digits),h1[1])]
    step2 = [a+b for a,b in zip(step1,zero+[q*p*p*x for x in TRIPLE['solve'](rows,q,H)])]
    shifts = COEFFS(r,step2)
    h = normalized_sum(kept,shifts,q,nu,0,1,1,jet)
    assert h[1]==FIELD.zero

    unit = FIELD.zero
    modulus = q*q
    for b in range(1,q):
        Q = normalized_sum(kept,shifts,q,nu,b,3,2,jet)
        inverse = pow(b,-1,modulus)
        product = MULPOLY(Q,[(inverse,0),(-q*inverse**2,0)],modulus)
        value = ABEL(product,q,0,modulus)
        unit = ADD(unit,MUL(W[b%6],value,modulus),modulus)
    assert all(a%q==0 for a in unit)
    moment = ADD(ABEL(h[1:],q,1,q),tuple(a//q for a in unit),q)
    leading = FIELD.trace(MUL(MUL(MUL(h[2],h[2],q),h[2],q),moment,q))%q
    first = BASE['exact_head'](d,r,FIELD,deleted,COEFFS(r,step1))
    final = BASE['exact_head'](d,r,FIELD,deleted,shifts)
    depths = tuple(-TRIPLE['valuation'](A,q) for A in (first,final))
    assert depths[0]==14 and depths[1]<=11,depths
    assert BASE['residue'](q**11*final,q)==leading
    print(f'{nu} blocks at q={q}: exact depths {depths}, eleventh-layer residue {leading}',flush=True)


if __name__=='__main__':
    verify(117,59,23,38,3,2,1)
    verify(225,113,37,76,6,2,2)
