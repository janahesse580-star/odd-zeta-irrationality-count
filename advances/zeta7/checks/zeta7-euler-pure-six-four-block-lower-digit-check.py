"""Direct first-digit compact cancellation below 5d/24."""

from pathlib import Path
from runpy import run_path


HERE = Path(__file__).parent
HELPER = run_path(str(HERE / 'zeta7-euler-pure-six-four-block-hensel-check.py'))
TRIPLE, BASE, FIELD = (HELPER[key] for key in ('triple','base','field'))
COMPACT = HELPER['compact']


def verify():
    d,p,q,r,L,H = 633,317,131,191,21,25
    deleted,kept,sigma,low2,high2,nodes,cols = HELPER['four_block_data'](d,p,q,r,L,H)
    assert 24*q < 5*d and low2 == []
    l = r-q
    # First digit cancels the two high ordinary-part aggregates and the three
    # low-residue shapes, including their relative phase signs.
    label = []
    multiplier = []
    for t in nodes:
        j = tuple((u-t)//q for u in kept if u%q == t)[2]
        phase = t*pow(q,-1,6)%6
        assert phase in {2:(1,4),3:(3,),4:(5,)}[j]
        label.append(j-2)
        multiplier.append(sigma[t]*(1 if phase != 1 else -1))
    for t,j in high2:
        label.append(j+2)
        multiplier.append(-sigma[t])
    assert set(label) == set(range(5))

    def group(values):
        return [sum(a*b for a,b,j in zip(values,multiplier,label) if j == i)%q for i in range(5)]

    seed = [1]+[0]*(L+H-1)
    a = TRIPLE['coeffs'](l,seed)
    all_values = [a[t] for t in nodes]
    all_values += [sum(c*pow(t-v,-1,q) for v,c in enumerate(a) if v!=t)%q for t,_ in high2]
    # Every low residue below L also participates in the seed, if it exists.
    low_before = [0]*5
    u = r+L+H-1-q
    for t in range(1,L):
        indices = tuple((x-t)//q for x in kept if x%q == t)
        if t<=u and len(indices)==3:
            phase = t*pow(q,-1,6)%6
            scale = -pow(TRIPLE['unit_denominator'](kept,q),-1,q)*TRIPLE['product_mod'](
                (x-t for x in kept if x%q!=t),q)
            low_before[indices[2]-2] += a[t]*scale*(1 if phase!=1 else -1)
    initial = [a+b for a,b in zip(group(all_values),low_before)]
    rows = [list(row)+[-b] for row,b in zip(zip(*(group(col) for col in cols)),initial)]
    residue = TRIPLE['solve'](rows,q,H)
    repaired = seed[:L]+[p*p*x for x in residue]
    assert COMPACT(TRIPLE['coeffs'](r,repaired),kept,q) == [FIELD.zero]*4

    def head(P):
        return BASE['exact_head'](d,r,FIELD,deleted,TRIPLE['coeffs'](r,P))

    depths = tuple(TRIPLE['valuation'](head(P),q) for P in (seed,repaired))
    assert depths[1] >= -7 and depths[0] < depths[1]
    print(f'q={q}, d={d}, all five coordinates, exact head valuations {depths}', flush=True)


if __name__ == '__main__':
    verify()
