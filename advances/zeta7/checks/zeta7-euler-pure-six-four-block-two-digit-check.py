"""Second-digit compact span and exact head on the four-block example."""

from pathlib import Path
from runpy import run_path


OLD = run_path(str(Path(__file__).with_name('zeta7-euler-pure-six-four-block-hensel-check.py')))
BASE, TRIPLE, FIELD = (OLD[key] for key in ('base','triple','field'))
COMPACT = OLD['compact']


def matrix_rows():
    phases = OLD['phases']

    def direction(b,rho):
        return [v for pair in ((b,b-1), (-(b+1),b-2), (1,-1))
                for v in FIELD.multiply(pair,phases[rho])]

    return [[-1,1,1,-1,0,0], [0,2,0,-1,0,0],
            direction(2,2), direction(2,4), direction(3,3), direction(3,5)]


def exact_determinant(matrix):
    if len(matrix) == 1:
        return matrix[0][0]
    return sum((-1)**j*a*exact_determinant([row[:j]+row[j+1:] for row in matrix[1:]])
               for j,a in enumerate(matrix[0]) if a)


def verify():
    expected = matrix_rows()
    assert exact_determinant(expected) == -4
    d,p,q,r,L,H = 325,163,79,94,8,19
    deleted,kept,sigma,low2,high2,nodes,columns = OLD['four_block_data'](d,p,q,r,L,H)
    t2 = low2[0]
    assert low2 == [41] and (70,2) in high2
    l = r-q
    seed = [1]+[0]*(L+H-1)
    j = next(i for i,col in enumerate(columns) if col[0])
    y_axis = [0]*(L+H)
    y_axis[L+j] = p*p*pow(columns[j][0]*sigma[t2],-1,q)
    y_value = TRIPLE['coeffs'](l,seed)[t2]*sigma[t2]%q
    seed = [x-y_value*y for x,y in zip(seed,y_axis)]
    leakage_axis = [q*x for x in y_axis]

    def normalize(P):
        return COMPACT(TRIPLE['coeffs'](r,P),kept,q)

    def hermite(index,value,desired_leakage):
        right = [0]*H
        right[index] = value%q
        rows = [list(row)+[b] for row,b in zip(zip(*columns),right)]
        change = [0]*L+[p*p*x for x in TRIPLE['solve'](rows,q,H)]
        shifts = TRIPLE['coeffs'](r,change)
        assert shifts[t2]%q == 0
        leak = shifts[t2]//q*sigma[t2]%q
        return [x+(desired_leakage-leak)*y for x,y in zip(change,leakage_axis)]

    directions = [hermite(len(nodes),-pow(sigma[t2],-1,q),1),
                  hermite(len(nodes)+len(low2)+high2.index((70,2)),-pow(sigma[70],-1,q),0)]
    for t,b,rho in ((14,2,2),(34,2,4),(15,3,3),(23,3,5)):
        assert tuple((j-t)//q for j in kept if j%q == t) == (0,1,b)
        assert t*pow(q,-1,6)%6 == rho
        directions.append(hermite(nodes.index(t),pow(sigma[t],-1,q),0))

    def coordinates(poly):
        assert poly[0] == FIELD.zero
        return [value for coeff in poly[1:] for value in coeff]

    actual_directions = [coordinates(normalize(direction)) for direction in directions]
    assert actual_directions == [[x%q for x in row] for row in expected]
    initial = coordinates(normalize(seed))
    rows = [list(row)+[-b] for row,b in zip(zip(*actual_directions),initial)]
    weights = TRIPLE['solve'](rows,q,len(directions))
    repaired = [x+sum(a*y for a,y in zip(weights,changes)) for x,changes in zip(seed,zip(*directions))]
    assert normalize(repaired) == [FIELD.zero]*4

    def head(P):
        return BASE['exact_head'](d,r,FIELD,deleted,TRIPLE['coeffs'](r,P))

    before,after = head(seed),head(repaired)
    depths = tuple(TRIPLE['valuation'](A,q) for A in (before,after))
    assert depths[0] == -14 and depths[1] >= -7
    print(f'q={q}, six exact independent directions, two head valuations {depths}', flush=True)


if __name__ == '__main__':
    verify()
