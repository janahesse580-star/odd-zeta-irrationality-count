"""Exact order-six four-block compact roots, rank-one repairs, and rational heads."""

from fractions import Fraction as F
from math import comb, prod
from pathlib import Path
from runpy import run_path


TRIPLE = run_path(str(Path(__file__).with_name('zeta7-euler-pure-six-triple-band-check.py')))
BASE = TRIPLE['base']
FIELD = TRIPLE['field']
W = TRIPLE['roots_of_unity']


def separated_roots(d, p):
    deleted = {j for prime in BASE['primes_through'](d) if 8*prime > 3*d and prime != p
               for j in range(prime, d+1, prime)}
    restored = {j for j in range(1, p) if j in deleted and j+p in deleted}
    return deleted - restored


def ordinary_coefficients(r, polynomial):
    return TRIPLE['coeffs'](r, polynomial)


def local_coordinates(d, q, r, deleted, polynomial):
    shifts = ordinary_coefficients(r, polynomial)
    end = len(shifts) - 1
    u = end - q
    assert 4*q < d < 5*q and q <= r and 8*end < 3*d
    kept = set(range(1, d+1)) - deleted
    assert [j for j in sorted(kept) if j % q == 0] == [q, 2*q, 3*q, 4*q]
    by_class = [[j for j in sorted(kept) if j % q == t] for t in range(q)]
    assert min(map(len, by_class)) >= 2
    u_inv = pow(TRIPLE['unit_denominator'](kept, q), -1, q)
    beta = [0]*q
    support = []
    for t in range(1, u+1):
        thin = by_class[t] == [t, t+q]
        expected = t > d-4*q and t+2*q in deleted and t+3*q in deleted
        assert thin == expected
        if thin:
            assert (t+q) % 6 == 0
            beta[t] = u_inv * prod((j-t) % q for j in kept if j not in (t, t+q)) % q
            assert beta[t]
            support.append(t)
    low = ordinary_coefficients(r-q, polynomial)
    y = sum(coefficient * beta[t] for t, coefficient in enumerate(low)) % q

    # Compute the normalized compact Q directly from every root class and shift.
    compact = [FIELD.zero, FIELD.zero, FIELD.zero]
    for k, coefficient in enumerate(shifts):
        roots = by_class[k % q]
        if len(roots) != 2:
            continue
        a, b = ((j-k)//q for j in roots)
        scale = u_inv * coefficient * prod((j-k) % q for j in kept if j not in roots) % q
        for i, value in enumerate((a*b, -(a+b), 1)):
            compact[i] = FIELD.add(compact[i], FIELD.scale(W[k % 6], scale*value))
    compact = [tuple(c % q for c in value) for value in compact]
    expected_linear = FIELD.scale(FIELD.add(FIELD.one, W[-q % 6]), -y)
    expected_square = FIELD.scale(W[-2*q % 6], y)
    assert compact == [FIELD.zero, tuple(c % q for c in expected_linear),
                       tuple(c % q for c in expected_square)]
    return y, support, shifts


def check_windows():
    lower, upper, step = F(225, 1000), F(249, 1000), F(1, 20000)
    center_t = F(1, 8)
    cells = int((upper-lower)/step)
    assert cells*step == upper-lower
    for i in range(cells):
        lo = lower+i*step
        hi = lo+step
        center = (lo+hi)/2
        p1_center = center_t + 2*center
        p2_center = (center_t + 3*center)/2
        for x in (lo, hi):
            for p2 in (p2_center-step, p2_center+step):
                p1 = 2*p2-x
                t = 2*p2-3*x
                assert F(3, 8) < p2 < F(1, 2) < p1 < 1
                assert abs(p1-p1_center) < 4*step
                assert max(1-4*x, F(27, 1000)) < t < F(3, 8)-x < x
    assert 28*(F(1,4)-F(1,5)) - (14*(F(5,24)-F(1,5)) + 21*(F(1,4)-F(5,24))) == F(49,120)
    return cells


def next_layer_modulo(q, kept, shifts):
    modulus = q**4
    unit = prod(j//q if j%q == 0 else j for j in kept) % modulus
    unit_inverse = pow(unit,-1,modulus)
    result = [FIELD.zero]*4
    for k, coefficient in enumerate(shifts):
        local = [1,0,0,0]
        for j in kept:
            local = [((j-k)*local[i] - (q*local[i-1] if i else 0)) % modulus for i in range(4)]
        for i, value in enumerate(local):
            new_value = FIELD.add(result[i], FIELD.scale(W[k%6],unit_inverse*value*coefficient))
            result[i] = tuple(a%modulus for a in new_value)
    assert all(a%q**3 == 0 for row in result for a in row)
    zero, a1, a2, a3 = [tuple(a//q**3 for a in row) for row in result]
    assert zero == FIELD.zero
    trace_linear = FIELD.add(a2,FIELD.scale(FIELD.multiply(W[2*q%6],a1),-1))
    factor = FIELD.add(FIELD.scale(W[q%6],2),FIELD.scale(FIELD.one,-1))
    trace_linear = FIELD.add(trace_linear,FIELD.multiply(factor,a3))
    sixth = TRIPLE['middle']['cyclopower'](a1,6,q)
    return FIELD.trace(FIELD.multiply(sixth,trace_linear)) % q


def finite_examples():
    repair_count = 0
    checks = 0
    positive = 0
    automatic = 0
    next_layer_units = 0
    for p in (53, 67, 79, 89, 101, 127, 179, 199, 211):
        d = 2*p-1
        end = 3*d//8 - 1
        r = d//3
        start = max(1, 27*d//1000)
        if end-r < start:
            continue
        deleted = separated_roots(d, p)
        primes = [q for q in BASE['primes_through'](d) if 4*q < d < 5*q]
        for q in primes:
            polynomial = [1]+[0]*(end-r)
            y, support, shifts = local_coordinates(d,q,r,deleted,polynomial)
            checks += 1
            if 24*q <= 5*d:
                assert y == 0 and not support
                if automatic < 2:
                    head = BASE['exact_head'](d,r,FIELD,deleted,shifts)
                    next_residue = next_layer_modulo(q,[j for j in range(1,d+1) if j not in deleted],shifts)
                    assert BASE['residue'](q**14*head,q) == next_residue
                    next_layer_units += int(next_residue != 0)
                    automatic += 1
            if y and positive < 3:
                head = BASE['exact_head'](d,r,FIELD,deleted,shifts)
                assert BASE['residue'](q**21*head,q) == 27*pow(y,7,q)%q != 0
                positive += 1
            if y and any(t >= start for t in support) and repair_count < 2:
                for j in range(start, len(polynomial)):
                    polynomial[j] = 1
                    updated, _, _ = local_coordinates(d,q,r,deleted,polynomial)
                    polynomial[j] = 0
                    if updated != y:
                        polynomial[j] = p*p * (-y * pow(((updated-y)*p*p)%q,-1,q)%q)
                        break
                else:
                    continue
                repaired_y, _, repaired_shifts = local_coordinates(d,q,r,deleted,polynomial)
                assert repaired_y == 0 and polynomial[j] % (p*p) == 0
                repaired = BASE['exact_head'](d,r,FIELD,deleted,repaired_shifts)
                next_residue = next_layer_modulo(q,[j for j in range(1,d+1) if j not in deleted],repaired_shifts)
                assert BASE['residue'](q**14*repaired,q) == next_residue
                next_layer_units += int(next_residue != 0)
                repair_count += 1
    assert positive and automatic and repair_count
    assert next_layer_units
    return checks, positive, automatic, repair_count, next_layer_units


def guarded_example():
    p, d, q, r = 199, 397, 97, 106
    end = 3*d//8 - 1
    deleted = separated_roots(d, p)
    masked = {j for j in deleted if p < j <= p+end}
    initial_shifts = BASE['coefficients'](r,p,masked,power=2)
    degree = len(masked)
    polynomial = [sum(initial_shifts[k]*comb(r+i-k-1,i-k) for k in range(i+1))
                  for i in range(degree+1)]
    assert ordinary_coefficients(r, polynomial) == initial_shifts
    polynomial += [0]*(end-r-degree)
    y, support, _ = local_coordinates(d,q,r,deleted,polynomial)
    assert y and any(t > degree for t in support)
    for j in range(degree+1, len(polynomial)):
        polynomial[j] = p*p
        updated, _, _ = local_coordinates(d,q,r,deleted,polynomial)
        if updated != y:
            polynomial[j] *= -y*pow((updated-y)%q,-1,q)%q
            break
        polynomial[j] = 0
    else:
        raise AssertionError('expected a high unit column')
    repaired_y, _, shifts = local_coordinates(d,q,r,deleted,polynomial)
    assert repaired_y == 0
    assert all(shifts[k] % (p*p) == 0 for k in range(1,end+1) if k+p in deleted)
    head = BASE['exact_head'](d,r,FIELD,deleted,shifts)
    assert BASE['residue'](p**7*head,p) == p-1
    assert BASE['residue'](q**14*head,q) == next_layer_modulo(q,[j for j in range(1,d+1) if j not in deleted],shifts)
    return p, q


if __name__ == '__main__':
    cells = check_windows()
    local, nonzero, automatic, repaired, next_units = finite_examples()
    print(f'{cells} rational prime windows, {local} compact systems, {nonzero} exact nonzero heads, '
          f'{automatic} exact automatic heads and {repaired} exact repaired heads '
          f'({next_units} depth-fourteen units).')
    print('Protected and repaired on the same exact head:', guarded_example())
