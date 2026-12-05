"""Exact compact gates and complete rational heads for the three-block windows."""

from fractions import Fraction
from math import comb, factorial
from pathlib import Path
from runpy import run_path


PREV = run_path(str(Path(__file__).with_name('zeta7-euler-five-six-full-second-digit-check.py')))
FOUR, TRIPLE, FIELD, W, COEFFS, ADD, SCALE, MUL, ABEL = (PREV[n] for n in (
    'FOUR', 'TRIPLE', 'FIELD', 'W', 'COEFFS', 'ADD', 'SCALE', 'MUL', 'ABEL'))
SECOND = PREV['OLDER']['SECOND']
SHAPE = PREV['SHAPE']
DET = PREV['DET']
SOLVE = TRIPLE['solve']
SINGLES = [((0, 1, 2), 2, 1, 0), ((0, 1, 2), 4, 1, 0),
           ((0, 1, 3), 3, 1, 0), ((0, 1, 3), 5, 1, 0)]
HIGH_SINGLES = [((0, 2), 0, 0, 0), ((0, 2), 4, 0, 0),
                ((0, 1), 3, 0, 0), ((0, 1), 5, 0, 0)]
X = ((0,), 0, 0, 0)
Y = ((0, 1), 5, 1, 0)
Y3 = ((0, 1), 3, 1, 0)
K = ((0, 1), 0, 0, 1)


def standard(mode, q, size):
    out = SHAPE(mode)
    if q % 6 == 5:
        out = [(a+b, -b) for a, b in out]
    return [tuple(v % q for v in c) for c in (out+[FIELD.zero]*size)[:size]]


def low_geometry(d, p, q, R, L):
    b, u = d-3*q, R-q
    if not 0 < L < u < b < q:
        return None
    deleted = FOUR['separated_roots'](d, p)
    kept = sorted(set(range(1, d+1))-deleted)
    local = [tuple((a-t)//q for a in range(t, d+1, q) if a in kept) for t in range(q)]
    rows, high, low, passive = [], {}, {}, {0: [], 1: []}
    for t in range(1, q):
        I = local[t]
        rho = t*pow(q, -1, 6) % 6
        if len(I) == 1:
            assert I == (0,) and rho == 0 and t > u
            rows.extend([('E', t), ('D', t)])
            high.setdefault(X, t)
        elif len(I) == 2:
            rows.append(('E', t))
            if L <= t <= u:
                assert I == (0, 1) and rho == 5
                rows.append(('R', t))
                high.setdefault(Y, t)
                low.setdefault(K, t)
        elif L <= t <= u and len(I) == 3:
            rows.append(('R', t))
            low.setdefault((I, rho, 1, 0), t)
        elif L <= t <= u and len(I) == 4 and rho in passive:
            ratio = -sum(pow(a-t, -1, q) for a in kept if a % q != t) % q
            passive[rho].append((t, ratio))
    if X not in high or Y not in high or any(k not in low for k in SINGLES+[K]):
        return None
    reserved = []
    for items in passive.values():
        if not items:
            return None
        t, s = items[0]
        candidate = next((v for v, value in items[1:] if value != s), None)
        if candidate is None:
            return None
        reserved += [t, candidate]
        rows += [('R', t), ('R', candidate)]
    if R-L-len(rows)+1 < q:
        return None
    return kept, deleted, local, rows, high, low, reserved


def combine(base, axes, numbers):
    return [a+sum(c*v[j] for c, v in zip(numbers, axes)) for j, a in enumerate(base)]


def repair(base, axes, target, image, q):
    old = sum(image(base), ())
    goal = sum(target, ())
    columns = [sum(image(axis), ()) for axis in axes]
    equations = [list(row)+[b-a] for row, a, b in zip(zip(*columns), old, goal)]
    answer = combine(base, axes, SOLVE(equations, q, len(axes)))
    assert image(answer) == target
    return answer


def solve_prime_power(rows, count, q, modulus):
    if not rows or modulus == 1:
        return [0]*count
    pivot = next(((i,j) for i,row in enumerate(rows) for j in range(count) if row[j] % q),None)
    if pivot is None:
        assert all(row[-1] % q == 0 for row in rows)
        return solve_prime_power([[c//q for c in row] for row in rows],count,q,modulus//q)
    i,j=pivot
    normalized=[c*pow(rows[i][j],-1,modulus)%modulus for c in rows[i]]
    rest=[]
    for index,row in enumerate(rows):
        if index!=i:
            rest.append([(c-row[j]*a)%modulus for k,(c,a) in enumerate(zip(row,normalized)) if k!=j])
    answer=solve_prime_power(rest,count-1,q,modulus)
    value=(normalized[-1]-sum(x*c for x,c in zip(answer,normalized[:j]+normalized[j+1:-1])))%modulus
    return answer[:j]+[value]+answer[j:]


def local_arithmetic(kept, local, p, q, r, R, L, rows):
    H = R-r-L+1
    unit = TRIPLE['unit_denominator'](kept, q)
    inv_unit = pow(unit, -1, q)
    def sigma(t):
        return (-1)**len(local[t])*inv_unit*TRIPLE['product_mod'](
            (a-t for a in kept if a % q != t), q) % q

    def observations(P):
        a = COEFFS(r-q, P)
        out = []
        for kind, t in rows:
            if kind == 'R':
                out.append(a[t] % q)
            elif kind == 'E':
                out.append(sum(c*pow(t-v, -1, q) for v, c in enumerate(a) if v != t) % q)
            else:
                out.append(-sum(c*pow(t-v, -2, q) for v, c in enumerate(a) if v != t) % q)
        return dict(zip(rows, out))

    columns = [observations([0]*j+[p*p]+[0]*(L+H-1-j)) for j in range(L, L+H)]

    def direction(values):
        equations = [[col[row] for col in columns]+[values.get(row, 0)] for row in rows]
        return [0]*L+[p*p*a for a in SOLVE(equations, q, H)]

    cache = {}

    def normalized(P, x_step, d_power, size):
        modulus = q**(d_power+1)
        key = x_step, d_power, size
        if key not in cache:
            cache[key] = [SECOND['numerator'](kept, k, x_step, modulus, size) for k in range(R+1)]
        coeffs = COEFFS(r, P)
        result = [FIELD.zero]*size
        for k, numerator in enumerate(cache[key]):
            result = [ADD(a, SCALE(W[k % 6], coeffs[k]*b, modulus), modulus)
                      for a, b in zip(result, numerator)]
        return [SCALE(a, pow(unit, -1, modulus), modulus) for a in result]

    def compact(P, level):
        scale = q**(3-level)
        result = normalized(P, q, 3-level, 4)
        assert all(a % scale == 0 for pair in result for a in pair)
        return [tuple(a//scale for a in pair) for pair in result]

    return sigma, observations, direction, normalized, compact


def unit_moment(kept, shifts, q, h=1, precision=1):
    modulus = q**(2+precision)
    inv_unit = pow(TRIPLE['unit_denominator'](kept, q), -1, modulus)
    polynomials = [SECOND['numerator'](kept, k, q, modulus, 2+precision)
                   for k in range(q+len(shifts)-1)]
    out = FIELD.zero
    for b in range(1, q):
        Q = [FIELD.zero]*(2+precision)
        for k, c in enumerate(shifts):
            Q = [ADD(a, SCALE(W[k % 6], c*v*inv_unit, modulus), modulus)
                 for a, v in zip(Q, polynomials[b+k])]
        inverse = pow(b, -1, modulus)
        weight = [(comb(h+j-1, j)*(-q)**j*pow(inverse, h+j, modulus) % modulus, 0)
                  for j in range(2+precision)]
        term = ABEL(SECOND['mulpoly'](Q, weight, modulus), q, 0, modulus)
        out = ADD(out, MUL(W[b % 6], term, modulus), modulus)
    assert all(a % q**2 == 0 for a in out)
    return tuple(a//q**2 for a in out)


def leading_three(physical, moments, q):
    def divide(value, power):
        assert all(c % q**power == 0 for c in value)
        return tuple(c//q**power % q for c in value)

    a, b, c, d, e, f, g = [divide(coefficient, power) for coefficient, power in
                           zip(physical[1:], (3, 2, 2, 1, 1, 0, 0))]
    F, H = [FIELD.one, b, d, f], [a, c, e, g]
    U = [FIELD.one]
    for j in range(1, 5):
        coefficient = FIELD.zero
        for i in range(1, min(j+1, len(F))):
            coefficient = ADD(coefficient, SCALE(MUL(F[i], U[j-i], q), -1, q), q)
        U.append(coefficient)
    odd = SECOND['mulpoly'](H, SECOND['mulpoly'](U, U, q), q)
    m1 = divide(moments[0], 1)
    m2, m3 = moments[1:]
    w2 = W[(2*q) % 6]
    terms = [MUL(w2, odd[3], q), U[4], MUL(U[2], m3, q),
             SCALE(MUL(odd[2], m2, q), -1, q), MUL(U[3], m1, q)]
    result = FIELD.zero
    for term in terms:
        result = ADD(result, term, q)
    return -FIELD.trace(result) % q


def leading_five(physical, moment, q):
    h2, h3, h4 = [tuple(c//q**power % q for c in coefficient)
                  for coefficient, power in zip(physical[2:], (2, 1, 0))]
    terms = [
        SCALE(MUL(W[(2*q) % 6], MUL(h3, h4, q), q), 2, q),
        SCALE(MUL(h4, h4, q), -1, q),
        SCALE(MUL(moment, ADD(SCALE(MUL(h2, h4, q), 2, q), MUL(h3, h3, q), q), q), -1, q),
    ]
    return sum(FIELD.trace(t) for t in terms) % q


def check_low(d, p, q, R, L):
    kept, deleted, local, rows, high, low, reserved = low_geometry(d, p, q, R, L)
    H = len(rows)
    r = R-L-H+1
    sigma, observation, direction, physical, compact = local_arithmetic(
        kept, local, p, q, r, R, L, rows)
    t, v = high[X], high[Y]
    old = [direction({('E', t): -pow(sigma(t), -1, q)}),
           direction({('R', v): pow(sigma(v), -1, q)})]
    assert [compact(a, 1) for a in old] == [standard(mode, q, 4) for mode in (X, Y)]
    seed = [1]+[0]*(L+H-1)
    zero = [FIELD.zero]*4
    # Produce a genuine depth-14 example before imposing the old two gates.
    before = next(combine(seed, old, [c, 0]) for c in range(8)
                  if PREV['OLDER']['PREV']['leading_head'](compact(combine(seed, old, [c, 0]), 1), q))
    seed = repair(before, old, zero, lambda a: compact(a, 1), q)

    def scalar(P):
        obs = observation(P)
        return sum(sigma(t)*obs[('D', t)] for t in range(1, q) if len(local[t]) == 1) % q

    assert unit_moment(kept, COEFFS(r, seed), q) == (scalar(seed), 0)
    moment_axis = direction({('D', t): pow(sigma(t), -1, q)})
    seed = combine(seed, [moment_axis], [-scalar(seed)])
    assert scalar(seed) == 0
    lifted = [[q*c for c in a] for a in old]
    singles = [direction({('R', low[m]): pow(sigma(low[m]), -1, q)}) for m in SINGLES]
    high_modes = []
    high_axes = []
    for mode in (HIGH_SINGLES[1], HIGH_SINGLES[2]):
        t = next(t for t in range(d-3*q+1, q)
                 if local[t] == mode[0] and t*pow(q, -1, 6) % 6 == mode[1])
        high_modes.append(mode)
        high_axes.append(direction({('E', t): -pow(sigma(t), -1, q)}))
    axes = [repair(a, lifted, standard(mode, q, 4), lambda b: compact(b, 0), q)
            for a, mode in zip(singles+high_axes, SINGLES+high_modes)]
    assert all(compact(a, 1) == zero for a in axes)
    one = [FIELD.one]+[FIELD.zero]*3
    seed = repair(seed, axes, one, lambda a: compact(a, 0), q)

    def fifth(P):
        return leading_five(physical(P, 1, 2, 5), (scalar(P), 0), q)

    cubic_axes = [[q*c for c in a] for a in singles[:2]]
    fifth0 = fifth(seed)
    slopes = [(fifth(combine(seed, [a], [1]))-fifth0) % q for a in cubic_axes]
    assert any(slopes)
    j = next(j for j,slope in enumerate(slopes) if slope)
    depth5 = combine(seed, [cubic_axes[j]], [(1-fifth0)*pow(slopes[j], -1, q) % q])
    depth4 = combine(seed, [cubic_axes[j]], [-fifth0*pow(slopes[j], -1, q) % q])
    assert [fifth(a) for a in (depth5, depth4)] == [1, 0]
    depth54 = PREV['exact_head_depths'](kept, q, 3, [COEFFS(r,a) for a in (depth5, depth4)], cutoff=4)
    assert depth54 == [5, 4]
    fifth_residues = PREV['exact_head_depths'](kept, q, 3, [COEFFS(r,a) for a in (depth5, depth4)],
                                               cutoff=5, return_residues=True)
    assert fifth_residues == [1, 0]
    print('dense six-direction span and fifth residue', depth54, fifth_residues, flush=True)

    unit_active = repair(combine(seed,[moment_axis],[1]), axes, one, lambda a:compact(a,0), q)
    assert scalar(unit_active) == 1
    cubic_image = [[FIELD.zero]*3+[FIELD.one],
                   [FIELD.zero]*3+[tuple(c % q for c in W[q % 6])]]
    pure_cubic = [repair([0]*len(seed),axes,target,lambda a:compact(a,0),q)
                  for target in cubic_image]
    pure_cubic = [[q*c for c in a] for a in pure_cubic]
    image = [fifth(combine(unit_active,pure_cubic,[1,0])),
             fifth(combine(unit_active,pure_cubic,[-1,0])),
             fifth(combine(unit_active,pure_cubic,[0,1])),
             fifth(combine(unit_active,pure_cubic,[0,-1]))]
    center = fifth(unit_active)
    linear = [(image[0]-image[1])*pow(2,-1,q)%q, (image[2]-image[3])*pow(2,-1,q)%q]
    first = next((a,b) for a in range(q) for b in range(q)
                 if (center+linear[0]*a+linear[1]*b-2*a*a-2*a*b+b*b)%q == 0)
    unit_active = combine(unit_active,pure_cubic,first)
    assert fifth(unit_active)==0
    active_depth = PREV['exact_head_depths'](kept,q,3,[COEFFS(r,unit_active)],cutoff=4)
    assert active_depth==[4]
    print('nonzero unit moment, quadratic depth-four gate', first, active_depth, flush=True)

    reserve_axes = [repair(direction({('R', v): 1}), lifted, zero, lambda b: compact(b, 0), q)
                    for v in reserved]
    base_fourth = repair(depth5, reserve_axes, [FIELD.zero], lambda a: physical(a, 1, 0, 5)[4:], q)
    assert compact(base_fourth, 0) == one and scalar(base_fourth) == 0 and fifth(base_fourth) == 0
    depth_base_fourth = PREV['exact_head_depths'](kept, q, 3, [COEFFS(r,base_fourth)], cutoff=4)
    assert depth_base_fourth == [4]
    print('base fourth-jet gate', depth_base_fourth, flush=True)

    def no_delete_moments(a):
        return physical(a,1,0,6)[4:6]

    zero_moments = [FIELD.zero]*2
    target_unit = repair(unit_active,reserve_axes,zero_moments,no_delete_moments,q)
    basis_w = tuple(c % q for c in W[q % 6])

    def pure_axis(i, phase):
        target = [FIELD.zero]*4
        target[i] = phase
        out = repair([0]*len(seed),axes,target,lambda a:compact(a,0),q)
        return repair(out,reserve_axes,zero_moments,no_delete_moments,q)

    def divide(value, exponent):
        assert all(c % q**exponent == 0 for c in value)
        return tuple(c//q**exponent % q for c in value)

    h3 = divide(physical(target_unit,1,1,4)[3],1)
    cubic = [pure_axis(3,phase) for phase in (FIELD.one,basis_w)]
    coeffs = SOLVE([[FIELD.one[j],basis_w[j],-h3[j]] for j in range(2)],q,2)
    target_unit = combine(target_unit,cubic,[q*c for c in coeffs])
    G = physical(target_unit,1,2,7)
    assert divide(G[3],1)==FIELD.zero and scalar(target_unit)==1
    b0, d0, f0 = divide(G[2],2), divide(G[4],1), divide(G[6],0)

    f6_target = ADD(SCALE(MUL(MUL(b0,b0,q),b0,q),-1,q),SCALE(MUL(b0,d0,q),2,q),q)
    delta_f6 = ADD(f6_target,SCALE(f0,-1,q),q)
    specifications=[(1,3,FIELD.zero),(2,3,FIELD.zero),(3,2,FIELD.zero),
                    (4,2,FIELD.zero),(5,1,FIELD.zero),(6,1,delta_f6)]
    monomials=[[0]*j+[p*p]+[0]*(L+H-1-j) for j in range(L,L+H)]
    images=[physical(a,1,2,7) for a in monomials]
    conditions=[]
    for degree,exponent,target in specifications:
        for coordinate,targ in enumerate(target):
            conditions.append([(item[degree][coordinate]%(q**exponent))*q**(3-exponent)
                               for item in images]+[targ*q**(3-exponent)])
    conditions.append([scalar(a)*q*q for a in monomials]+[0])
    coefficients=solve_prime_power(conditions,H,q,q**3)
    corrected=combine(target_unit,monomials,coefficients)
    G_after=physical(corrected,1,2,7)
    assert divide(G_after[2],2)==b0 and divide(G_after[4],1)==d0
    assert divide(G_after[6],0)==f6_target and scalar(corrected)==1
    freeze_depth=PREV['exact_head_depths'](kept,q,3,[COEFFS(r,a) for a in (target_unit,corrected)],cutoff=3)
    assert freeze_depth==[4,3]
    print('sixth-jet correction preserving b,d and nonzero M1',freeze_depth,flush=True)
    unit_residue=PREV['exact_head_depths'](kept,q,3,[COEFFS(r,corrected)],
                                          cutoff=3,return_residues=True)[0]
    correction=(-unit_residue*pow(2,-1,q))%q
    second_conditions=[row[:] for row in conditions]
    second_conditions[-3][-1]=correction*q*q
    second_conditions[-2][-1]=0
    second_digits=solve_prime_power(second_conditions,H,q,q**3)
    improved=combine(corrected,monomials,[q*c for c in second_digits])
    depth2=PREV['exact_head_depths'](kept,q,3,[COEFFS(r,improved)],cutoff=2)
    assert depth2==[2]
    print('sixth-jet second digit, nonzero M1',unit_residue,correction,depth2,flush=True)

    def unit_jet(a, h):
        values=COEFFS(r-q,a)
        return -sum(sigma(t)*sum(c*pow(t-v,-h-1,q) for v,c in enumerate(values))
                    for t in range(1,q) if len(local[t])==1)%q

    zero_M_conditions=[row[:] for row in conditions]
    zero_M_conditions[-1][-1]=(-scalar(target_unit))%q*q*q
    zero_M_digits=solve_prime_power(zero_M_conditions,H,q,q**3)
    zero_M=combine(target_unit,monomials,zero_M_digits)
    assert unit_jet(zero_M,1)==0
    residue7=PREV['exact_head_depths'](kept,q,3,[COEFFS(r,zero_M)],
                                      cutoff=3,return_residues=True)[0]
    seventh_images=[physical(a,1,3,8) for a in monomials]
    specs7=[(1,4,FIELD.zero),(2,3,FIELD.zero),(3,3,FIELD.zero),(4,2,FIELD.zero),
            (5,2,FIELD.zero),(6,1,FIELD.zero),(7,1,(-residue7%q,0))]
    seventh_conditions=[]
    for degree,exponent,target in specs7:
        for coordinate,targ in enumerate(target):
            seventh_conditions.append([(jet[degree][coordinate]%q**exponent)*q**(4-exponent)
                                       for jet in seventh_images]+[targ*q**(4-exponent)])
    for h in (1,2,3):
        seventh_conditions.append([unit_jet(v,h)*q**3 for v in monomials]+[0])
    improved7=combine(zero_M,monomials,solve_prime_power(seventh_conditions,H,q,q**4))
    zero_M_depth=PREV['exact_head_depths'](kept,q,3,[COEFFS(r,a) for a in (zero_M,improved7)],cutoff=2)
    assert zero_M_depth==[3,2]
    print('seventh jet, zero M1 and fixed M2/M3',residue7,zero_M_depth,flush=True)

    def fourth_cubic(b):
        inverse3 = ADD(SCALE(MUL(MUL(b,b,q),b,q),-1,q),
                       ADD(SCALE(MUL(b,d0,q),2,q),SCALE(f0,-1,q),q),q)
        return -FIELD.trace(inverse3)%q

    quadratic = [pure_axis(2,phase) for phase in (FIELD.one,basis_w)]
    a,b = next((a,b) for a in range(q) for b in range(q)
               if not fourth_cubic(ADD(b0,ADD((a,0),SCALE(basis_w,b,q),q),q)))
    target_unit = combine(target_unit,quadratic,[q*a,q*b])
    target_depth = PREV['exact_head_depths'](kept,q,3,[COEFFS(r,target_unit)],cutoff=3)
    assert target_depth==[3]
    print('one multiplier with two base no-delete moments, nonzero M1', (a,b), target_depth, flush=True)

    seed = repair(seed, reserve_axes, [FIELD.zero]*2, lambda a: physical(a, 1, 0, 6)[4:6], q)
    assert compact(seed, 0) == one and scalar(seed) == 0

    def divided_cubic(a):
        out = physical(a, 1, 1, 4)[3]
        assert all(c % q == 0 for c in out)
        return [tuple(c//q for c in out)]

    seed = repair(seed, [[q*c for c in a] for a in singles[:2]], [FIELD.zero], divided_cubic, q)
    assert compact(seed, 0) == one and scalar(seed) == 0
    assert physical(seed, 1, 0, 6)[4:6] == [FIELD.zero]*2
    assert unit_moment(kept, COEFFS(r, seed), q) == FIELD.zero
    depths = PREV['exact_head_depths'](kept, q, 3, [COEFFS(r, a) for a in (before, seed)], cutoff=3)
    assert depths[0] == 14 and depths[1] in (3, '<=2')
    print('lower band', (d, p, q, r, L, H), 'full head depths', depths, flush=True)

    original_shifts = COEFFS(r, seed)
    moments = [unit_moment(kept, original_shifts, q, h=h, precision=2 if h == 1 else 1)
               for h in (1, 2, 3)]
    a = COEFFS(r-q, seed)
    for h, moment in enumerate(moments, 1):
        expected = -sum(sigma(t)*sum(c*pow(t-j, -h-1, q) for j,c in enumerate(a) if c)
                        for t in range(1, q) if len(local[t]) == 1) % q
        assert tuple(c % q for c in moment) == (expected, 0)
    lifts = [combine(seed, old, [alpha*q*q, beta*q*q])
             for alpha in range(2) for beta in range(4)]
    residues = PREV['exact_head_depths'](kept, q, 3, [COEFFS(r,a) for a in lifts],
                                         cutoff=3, return_residues=True)
    assert residues == [leading_three(physical(a, 1, 3, 8), moments, q) for a in lifts]
    slope = [residues[j+4]-residues[j] for j in range(4)]
    third_difference = sum((-1)**(3-j)*comb(3,j)*value for j,value in enumerate(slope)) % q
    assert third_difference == -4*factorial(3) % q
    print('third-layer residue', residues, 'mixed coefficient',
          third_difference*pow(factorial(3), -1, q) % q, flush=True)


def check_shoulder(d, p, q, R, L):
    deleted = FOUR['separated_roots'](d, p)
    kept = sorted(set(range(1, d+1))-deleted)
    local = [tuple((a-t)//q for a in range(t, d+1, q) if a in kept) for t in range(q)]
    rows, active = [], {}
    for t in range(1, q):
        I = local[t]
        if len(I) == 1:
            assert I == (0,) and t > R-q
            rows.append(('E', t))
            active.setdefault(X, t)
        elif len(I) == 2 and L <= t <= R-q:
            rho = t*pow(q, -1, 6) % 6
            assert I == (0, 1) and rho in (3, 5)
            rows.append(('R', t))
            active.setdefault((I, rho, 1, 0), t)
    H = len(rows)
    r = R-L-H+1
    if len(active) < 3 or r < q:
        return False
    sigma, _, direction, _, compact = local_arithmetic(kept, local, p, q, r, R, L, rows)
    axes = [direction({('E' if mode == X else 'R', t):
                       (-1 if mode == X else 1)*pow(sigma(t), -1, q)})
            for mode, t in active.items()]
    assert [compact(a, 1) for a in axes] == [standard(mode, q, 4) for mode in active]
    seed = [1]+[0]*(L+H-1)
    before = next(combine(seed, axes, [c, 0, 0]) for c in range(12)
                  if PREV['OLDER']['PREV']['leading_head'](compact(combine(seed, axes, [c, 0, 0]), 1), q))
    after = repair(before, axes, [FIELD.zero]*4, lambda a: compact(a, 1), q)
    depths = PREV['exact_head_depths'](kept, q, 3, [COEFFS(r, a) for a in (before, after)])
    assert depths == [14, 7]
    print('upper shoulder', (d, p, q, r, L, H), 'full head depths', depths, flush=True)
    return True


def check_ranks():
    def projection(mode):
        return sum(standard(mode, 1000003, 4)[1:], ())
    def centered(v):
        return [x if x < 500000 else x-1000003 for x in v]
    assert DET([centered(projection(k)) for k in SINGLES+[X, K]]) == 2
    assert abs(DET([centered(projection(k)) for k in SINGLES+[HIGH_SINGLES[0], HIGH_SINGLES[2]]])) == 2
    assert abs(DET([centered(projection(k)) for k in SINGLES+[HIGH_SINGLES[1], HIGH_SINGLES[2]]])) == 6
    cols = [centered(projection(k)) for k in (X, Y3, Y)]
    assert abs(DET([[v[j] for j in (0, 2, 3)] for v in cols])) == 1

    def rank(rows):
        data = [list(map(Fraction,row)) for row in rows]
        dimension = 0
        for col in range(6):
            pivot_row = next((i for i in range(dimension,len(data)) if data[i][col]), None)
            if pivot_row is None:
                continue
            data[dimension], data[pivot_row] = data[pivot_row], data[dimension]
            pivot = data[dimension]
            for i in range(dimension+1,len(data)):
                if data[i][col]:
                    ratio = data[i][col]/pivot[col]
                    data[i] = [a-ratio*b for a,b in zip(data[i],pivot)]
            dimension += 1
        return dimension

    vectors = [centered(projection(k)) for k in SINGLES+HIGH_SINGLES]
    ranks = [rank([v for j,v in enumerate(vectors) if mask >> j & 1]) for mask in range(256)]
    weights = []
    for mask, r in enumerate(ranks):
        complement = [j for j in range(8) if not (mask >> j & 1)]
        if r == 6 or any(ranks[mask | (1 << j)] == r for j in complement):
            continue
        a = sum((3,3,2,2)[j] for j in complement if j < 4)
        b = sum((8,8,11,11)[j-4] for j in complement if j >= 4)
        weights.append((a,b))
    distinct = set(weights)
    minimal = {x for x in distinct if not any(y != x and y[0] <= x[0] and y[1] <= x[1] for y in distinct)}
    assert (len(weights), len(distinct), minimal) == (197, 67, {(0,27),(2,8),(5,0)})
    print('dense direction flats and distinct weights', len(weights), len(distinct), flush=True)


if __name__ == '__main__':
    check_ranks()
    primes = TRIPLE['base']['primes_through'](1900)
    low_found, high_found = False, False
    for p in primes:
        if p < 110:
            continue
        d = 2*p-1
        R, L = 3*d//8-1, max(3, 3*d//100)
        for q in primes:
            if not d < 4*q < 4*d//3:
                continue
            if 2501*d < 10000*q < 3124*d and not low_found and low_geometry(d,p,q,R,L):
                check_low(d, p, q, R, L)
                low_found = True
            if 3126*d < 10000*q < 3328*d and not high_found:
                high_found = check_shoulder(d, p, q, R, L)
        if low_found and high_found:
            break
    assert low_found and high_found
