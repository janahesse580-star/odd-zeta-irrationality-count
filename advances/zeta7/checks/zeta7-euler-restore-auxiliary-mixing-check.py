"""Recompute the restored-root residues and multi-digit mix in exact arithmetic."""

from fractions import Fraction as F
from math import comb, factorial, gcd, prod
from pathlib import Path
from runpy import run_path


folder = Path(__file__).resolve().parent
mix = run_path(str(folder / 'zeta7-euler-bounded-rational-mixing-check.py'))
field, abel = mix['field'], mix['abel_value']
base, layer = mix['base'], mix['layer']
mod = base['modulo']


def seed(m, u):
    coeffs = [(-1)**k * comb(m, k) for k in range(m + 1)]
    return [a + u*b for a, b in zip(coeffs + [0], [0] + coeffs)]


def slope(d, q, m, u):
    b = d - q
    value = field.zero
    for k, c in enumerate(seed(m, u)):
        a = (-1)**b if k == 0 else comb(k - 1, b)
        value = field.add(value, field.scale(layer['OMEGA'][k % 6], a*c))
    return field.add(field.one, field.scale(value, (-1)**(b + 1)))


def expected(d, q, m, u, retained):
    S = slope(d, q, m, u)
    derivative = field.add(S, (-1, 0)) if retained else S
    power = layer['OMEGA'][(2*q) % 6]
    for _ in range(6):
        power = layer['multiply'](power, derivative, q)
    power = layer['multiply'](power, field.add(S, (-1, 0)), q)
    return -field.trace(power) % q


def head(d, m, u, deleted):
    common = factorial(d)
    Q = [field.zero] * (d - len(deleted) + 1)
    for k, c in enumerate(seed(m, u)):
        factor = c * prod(a - k for a in deleted)
        phase = layer['OMEGA'][k % 6]
        for j, value in enumerate(base['shifted_numerator'](d, k, deleted)):
            Q[j] = field.add(Q[j], field.scale(phase, factor*value))
    assert Q[0] == field.scale(field.one, common)
    inverse = [field.one]
    for i in range(1, 7):
        value = field.zero
        for j in range(1, i + 1):
            term = field.multiply(Q[j], inverse[i-j])
            value = field.add(value, field.scale(term, -common**(j-1)))
        inverse.append(value)
    U = [field.zero] * (len(Q) - 1)
    for i, value in enumerate(Q):
        for j, coeff in enumerate(inverse):
            if i + j < 7:
                continue
            term = field.multiply(value, coeff)
            index = i + j - 7
            U[index] = field.add(U[index], field.scale(term, common**(6-j)))
    return -field.trace(abel(U, common**7))


def capacity():
    h = [-1, 7, -21, 35, -35, 21, -6]
    center = F(7, 12)
    centered = [sum(h[i]*comb(i,j)*center**(i-j) for i in range(j,7))
                for j in range(7)]
    assert centered[3:] == [F(35,36), F(-35,8), 0, -6]
    rho = F(81, 1000)
    W = sum((1-rho)/g-F(1,g+1) for g in range(7,12))
    assert W == F(123481, 9240000) and 6*W < rho
    assert 7*W > F(9354, 100000)
    return W, 7*W


def finite_case():
    d, p, N = 311, 157, 21
    m = N - 1
    targets, aux = (29, 41), (293, 307, 311)
    assert all(layer['prime'](q) for q in (p,) + targets + aux)
    D = set(aux) | set(range(29, d + 1, 29)) | set(range(41, d + 1, 41))
    assert len(D) <= m and min(D) > N
    assert set(j % p for j in range(1, d+1) if j not in D) == set(range(p))
    for q in targets:
        assert d//q == (d-N)//q
    u = next(u for u in range(19) if all(expected(d,q,m,u,False) != expected(d,q,m,u,True) for q in aux))
    A0 = head(d, m, u, D)
    heads = [head(d, m, u, D - {a}) for a in aux]
    assert all(mod(p**7*A,p) == p-1 for A in [A0] + heads)
    diagonal = []
    for q in aux:
        assert mod(q**7*A0,q) == expected(d,q,m,u,False)
        row = [mod(q**7*(A-A0),q) for A in heads]
        gap = (expected(d,q,m,u,True)-expected(d,q,m,u,False)) % q
        assert row == [gap if q == a else 0 for a in aux]
        diagonal.append(gap)
    for q in targets:
        assert mod(q**7*A0,q) != 0
        assert all(mod(q**7*(A-A0),q) == 0 for A in heads)

    q, extra, bound = 29, 5, 280
    modulus = q**extra
    assert (bound + 1)**len(aux) > modulus and bound < min(aux)
    L = 1 << (len(aux)*bound).bit_length()
    deltas = [A - A0 for A in heads]
    a, b, c = [mod(q**6*value/L,modulus) for value in deltas]
    assert a % q or b % q or c % q
    if c % q == 0:
        if b % q:
            b, c = c, b
            deltas[1], deltas[2] = deltas[2], deltas[1]
        else:
            a, c = c, a
            deltas[0], deltas[2] = deltas[2], deltas[0]
    inv = pow(c,-1,modulus)
    def collision():
        for x in range(-bound,bound+1):
            for y in range(-bound,bound+1):
                z = (-inv*(a*x+b*y)+bound) % modulus - bound
                if z <= bound and (x or y or z):
                    return x,y,z
        raise AssertionError('the finite boxes must have a collision')
    coords = collision()
    A = A0 + sum(max(x,0)*v/L for x,v in zip(coords,deltas))
    B = A0 + sum(max(-x,0)*v/L for x,v in zip(coords,deltas))
    assert A != B and mix['valuation'](B-A,q) >= -1
    final, weight = mix['mixing'](A,B,((q,6),))
    assert mix['valuation'](final,q) >= -1
    assert mod(p**7*final,p) == p-1 and 0 <= weight < 1

    # Use only heads whose root sets each have one replacement.
    modulus = q**3
    assert (bound+1)**2 > modulus
    first, second = heads[1]-heads[0], heads[2]-heads[0]
    a, b = (mod(q**6*v/L,modulus) for v in (first,second))
    common = gcd(gcd(a,b),modulus)
    a, b, modulus = a//common, b//common, modulus//common
    if b % q == 0 and a % q:
        a, b = b, a
        first, second = second, first
    if modulus == 1:
        x,y = 1,0
    else:
        inv = pow(b,-1,modulus)
        x,y = next((x,(-inv*a*x+bound)%modulus-bound) for x in range(1,bound+1)
                   if (-inv*a*x+bound)%modulus-bound<=bound)
    A = heads[0]+(max(x,0)*first+max(y,0)*second)/L
    B = heads[0]+(max(-x,0)*first+max(-y,0)*second)/L
    assert A != B and mix['valuation'](B-A,q) >= -3
    same_degree, same_weight = mix['mixing'](A,B,((q,4),))
    assert mix['valuation'](same_degree,q) >= -3
    assert mod(p**7*same_degree,p) == p-1 and 0 <= same_weight < 1
    return u, diagonal, coords, -mix['valuation'](final,q), weight, (x,y), -mix['valuation'](same_degree,q), same_weight


if __name__ == '__main__':
    print('Exact asymptotic widths and total seven-layer saving:', capacity(), flush=True)
    print('Seed, diagonal residues, and box collisions with final depths and CRT weights:', finite_case())
