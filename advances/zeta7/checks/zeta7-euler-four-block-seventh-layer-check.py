"""Check the normalized seven-layer equation and height bounds on the four-block band."""

from fractions import Fraction
from pathlib import Path
from runpy import run_path


FILE = Path(__file__).parent / 'zeta7-euler-pure-six-four-block-two-digit-check.py'
LOCAL = run_path(str(FILE))
OLD, BASE, TRIPLE, FIELD = (LOCAL[k] for k in ('OLD', 'BASE', 'TRIPLE', 'FIELD'))
SECOND = OLD['second']


def four_directions(d,p,q,r,L,size,low,single_nodes):
    deleted, kept, sigma, low2, high2, nodes, columns = OLD['four_block_data'](d,p,q,r,L,size)
    shifts = lambda P: TRIPLE['coeffs'](r,P)
    compact = lambda P: OLD['compact'](shifts(P),kept,q)
    add = lambda a,b: SECOND['add'](a,b,q)
    scale = lambda a,b: SECOND['scale'](a,b,q)
    multiply = lambda a,b: SECOND['multiply'](a,b,q)
    w, w_inv = (SECOND['reduce'](OLD['phases'][i*q%6],q) for i in (1,-1))
    t2 = low2[0]
    assert len(low)==L
    seed = low+[0]*size
    pivot = next(j for j,column in enumerate(columns) if column[0])
    first = [0]*(L+size)
    first[L+pivot] = p*p*pow(columns[pivot][0]*sigma[t2],-1,q)
    y = TRIPLE['coeffs'](r-q,seed)[t2]*sigma[t2]%q
    seed = [x-y*v for x,v in zip(seed,first)]
    first = [q*x for x in first]

    def direction(index, value, leakage=0):
        rhs = [0]*len(columns[0])
        rhs[index] = value%q
        rows = [list(row)+[b] for row,b in zip(zip(*columns),rhs)]
        change = [0]*L+[p*p*x for x in TRIPLE['solve'](rows,q,size)]
        values = shifts(change)
        assert values[t2]%q == 0
        delta = values[t2]//q*sigma[t2]%q
        return [a+(leakage-delta)*b for a,b in zip(change,first)]

    basis = [direction(len(nodes),-pow(sigma[t2],-1,q),1),
             direction(len(nodes)+len(low2)+high2.index((70,2)),-pow(sigma[70],-1,q))]
    for t in single_nodes:
        basis.append(direction(nodes.index(t),pow(sigma[t],-1,q)))

    def coords(poly):
        return [v for coefficient in poly[1:4] for v in coefficient]

    def linear_solution(target):
        rows = [list(row)+[b] for row,b in zip(zip(*(coords(compact(U)) for U in basis)),target)]
        coefficients = TRIPLE['solve'](rows,q,len(basis))
        return [sum(a*v for a,v in zip(coefficients,column)) for column in zip(*basis)]

    repair = linear_solution([-x for x in coords(compact(seed))])
    seed = [a+b for a,b in zip(seed,repair)]
    assert compact(seed) == [FIELD.zero]*4

    def abel(poly):
        return SECOND['abel'](poly,q,1,q)

    def delta(b):
        original = [(b,0), (-(b+1),0), (1,0)]
        translated = [(1-b,0), (2-b,0), (1,0)]
        return [add(a,scale(multiply(w,c),-1)) for a,c in zip(original,translated)]

    H1 = [scale(add(FIELD.one,w_inv),-1),add(w_inv,(-1,0)),FIELD.zero]
    K = [add(a,scale(multiply(add(FIELD.one,w),b),-1)) for a,b in zip(delta(3),delta(2))]
    assert abel(H1) == w_inv and abel(K) == FIELD.zero
    assert K[0] == scale(w_inv,2)
    directions = [linear_solution([v for coeff in h for v in coeff]) for h in (H1,K)]
    assert [compact(U) for U in directions] == [[FIELD.zero]+h for h in (H1,K)]

    def normalized_phi(P):
        # Recover Q(qz) mod q from the original numerator, before any compact polynomial shortcut.
        modulus=q**5
        inv = pow(SECOND['prod_unit_mod'](kept,q,q),-1,q)
        terms = [FIELD.zero]*5
        for k,c in enumerate(shifts(P)):
            first_values = SECOND['numerator'](kept,k,q,modulus,5)
            for i,x in enumerate(first_values):
                entry = FIELD.scale(OLD['phases'][k%6],c*x)
                terms[i] = tuple((a+b)%modulus for a,b in zip(terms[i],entry))
        assert all(value%(q**4) == 0 for coefficient in terms for value in coefficient)
        return [tuple(value//(q**4)*inv%q for value in coefficient) for coefficient in terms]

    def normalized_units(P):
        # q^2 B = numerator/(q^2 * unit) because the four multiples of q are retained.
        modulus=q*q
        unit = pow(SECOND['prod_unit_mod'](kept,q,modulus),-1,modulus)
        coefficients = shifts(P)
        values = []
        for k in range(q+len(coefficients)-1):
            vector = SECOND['numerator'](kept,k,q,modulus**2,4)
            assert all(x%modulus == 0 for x in vector)
            values.append([x//modulus*unit%modulus for x in vector])
        total = FIELD.zero
        for b in range(1,q):
            value = [FIELD.zero]*4
            for k,c in enumerate(coefficients):
                for j,entry in enumerate(values[b+k]):
                    term = SECOND['scale'](OLD['phases'][k%6],c*entry,modulus)
                    value[j] = SECOND['add'](value[j],term,modulus)
            reciprocal = pow(b,-1,modulus)
            value = SECOND['mulpoly'](value,[(reciprocal,0),(-q*reciprocal**2,0)],modulus)
            evaluated = SECOND['abel'](value,q,0,modulus)
            term = SECOND['multiply'](OLD['phases'][b%6],evaluated,modulus)
            total = SECOND['add'](total,term,modulus)
        assert all(x%q == 0 for x in total)
        return tuple(x//q for x in total)

    def model(P):
        phi = normalized_phi(P)
        assert phi[0] == FIELD.one
        unit_head = normalized_units(P)

        def predicted(s,t):
            altered = phi[:]
            for i,(h,k) in enumerate(zip(H1,K),1):
                altered[i] = add(altered[i],add(scale(h,s),scale(k,t)))
            inverse = SECOND['inverse_jet'](altered,q)
            product = SECOND['mulpoly'](altered,inverse,q)
            assert product[:7] == [FIELD.one]+[FIELD.zero]*6
            return -FIELD.trace(add(abel(product[7:]),multiply(inverse[6],unit_head)))%q

        return predicted

    return seed,directions,model,normalized_phi,normalized_units,deleted


def verify():
    d, p, q, r, L, size = 325, 163, 79, 94, 8, 19
    seed,directions,model,normalized_phi,normalized_units,deleted = four_directions(
        d,p,q,r,L,size,[1]+[0]*(L-1),(14,34,15,23))
    predicted = model(seed)
    phi = normalized_phi(seed)
    unit_head = normalized_units(seed)

    def state(s,t):
        return [a+q*(s*b+t*c) for a,b,c in zip(seed,*directions)]

    def actual(s,t):
        P = state(s,t)
        assert all(a%(p*p) == 0 for a in P[L:])
        return BASE['exact_head'](d,r,FIELD,deleted,TRIPLE['coeffs'](r,P))

    comparisons = 0
    for s,t in ((0,0),(1,0),(0,1),(2,3),(6,4),(12,13)):
        P = state(s,t)
        assert normalized_units(P) == unit_head
        assert normalized_phi(P)[4] == phi[4]
        observed = BASE['residue'](q**7*actual(s,t),q)
        expected = predicted(s,t)
        assert observed == expected, (s,t,observed,expected,phi,unit_head)
        comparisons += 1

    def derivative(s,t,axis):
        # In characteristic q>7, interpolate the coefficient of X in the degree-seven line.
        pos = (lambda x: predicted(s+x,t)) if axis == 0 else (lambda x: predicted(s,t+x))
        rows = [[x**i%q for i in range(8)]+[pos(x)] for x in range(8)]
        return TRIPLE['solve'](rows,q,8)[1]

    point = next((s,t) for s in range(q) for t in range(q)
                 if predicted(s,t)==0 and (derivative(s,t,0) or derivative(s,t,1)))
    handles = list(point)
    axis = 0 if derivative(*point,0) else 1
    gradient = derivative(*point,axis)
    value = actual(*handles)
    depths = [TRIPLE['valuation'](actual(0,0),q),TRIPLE['valuation'](value,q)]
    for digit in range(1,7):
        residue = BASE['residue'](q**(7-digit)*value,q)
        handles[axis] -= q**digit*residue*pow(gradient,-1,q)
        value = actual(*handles)
        assert TRIPLE['valuation'](value,q) >= digit-6
        depths.append(TRIPLE['valuation'](value,q))
    assert depths[0] == -7 and depths[1] >= -6
    print(f'q={q}: {comparisons} full-head checks, smooth point {point}, gradient {gradient}, depths {depths}')


def height():
    f = Fraction
    lag, two_left, two_right = f('.0312'), f('.3438'), f('.375')
    two_automatic = f('.0096')
    four_left, four_right = f('.225'), f('.249')
    four_width = four_right-four_left
    assert two_right-lag == two_left and four_width == f('.024')

    def rank_lower(x):
        return (two_right-x-max(lag,1-4*x))/2

    corner = (1-lag)/4
    start, turn, peak = (rank_lower(x) for x in (four_left,four_right,corner))
    assert (start,turn,peak) == tuple(f(x) for x in ('.025','.0474','.0508'))
    assert 3*two_left-1 == f('.0314')
    upper_loss = (peak-(3*two_left-1))**2/(6*peak)
    height_top = (two_right-two_left)+two_automatic+four_width-upper_loss
    bound = f('.0636')
    assert f('.0635') < height_top < bound
    assert f('.0408') < height_top
    for rho in (start, f('.0314'),turn,peak):
        loss_slope = max(0,(1-((3*two_left-1)/rho)**2)/6)
        assert loss_slope < f('1/6') < f('2/3')

    four_inner, mixed_inner = f('.0129'), f('.0057')
    assert bound+2*four_width+four_inner == f('.1245') < f('.1246')
    assert bound+(two_right-two_left)+four_width+mixed_inner == f('.1245')
    assert 2*four_width+four_inner == (two_right-two_left)+four_width+mixed_inner == f('.0609')
    print(f'Exact top bound {height_top} < .0636; nonlinear corrections .1245 < .1246; saving .0609')


if __name__ == '__main__':
    verify()
    height()
