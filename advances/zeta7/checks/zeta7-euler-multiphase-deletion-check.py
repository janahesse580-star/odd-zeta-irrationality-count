"""Exact elementary checks for six simultaneous root-deletion prime bands."""

from fractions import Fraction as F
from math import comb, factorial


PHASES = (F(1, 4), F(1, 3), F(1, 2), F(1))
COEFFICIENTS = (-64, 108, -48, 4)


def multiply(left, right):
    result = [0]*(len(left)+len(right)-1)
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            result[i+j] += a*b
    return result


def product_polynomial(roots):
    out = [F(1)]
    for j in roots:
        out = multiply(out, [F(1), F(-1, j)])
    return out


def inverse_jet(poly):
    assert poly[0] == 1
    out = [F(1)]
    for i in range(1, 7):
        out.append(-sum(poly[j]*out[i-j] for j in range(1, min(i, len(poly)-1)+1)))
    return out


def evaluate(poly, value):
    result = 0
    for coefficient in reversed(poly):
        result = result*value+coefficient
    return result


def traces(norm, size):
    out = [2, -1]
    while len(out) <= size:
        out.append(-out[-1]-norm*out[-2])
    return out


def trace_evaluate(values, norm):
    powers = traces(norm, len(values))
    row = list(values)
    out = 0
    for j in range(len(values)):
        out += row[0]*powers[j+1]
        row = [b-a for a, b in zip(row, row[1:])]
    return out


def head(poly, norm):
    product = multiply(poly, inverse_jet(poly))
    assert product[:7] == [1, 0, 0, 0, 0, 0, 0]
    quotient = product[7:]
    return -trace_evaluate([evaluate(quotient, z) for z in range(1, len(quotient)+1)], norm)


def mod(value, p):
    value = F(value)
    return value.numerator*pow(value.denominator, -1, p) % p


def compact(q):
    E = product_polynomial(range(1, q+1))
    J = inverse_jet(E)
    U = multiply(E, J)[7:]
    heads = [head(E, norm) for norm in PHASES]
    residues = []
    for norm, value in zip(PHASES, heads):
        row = traces(norm, q)
        unit_term = J[6]/q*(2+(-1)**(q-1)*row[q])
        residues.append(value-unit_term)
    return E, U, J[6], heads, residues


def shift_weights(repetitions):
    # This is the sign-normalized generating multiplier (1-x^12)^repetitions.
    return [(12*j, (-1)**j*comb(repetitions, j)) for j in range(repetitions+1)]


def product_evaluator(d, p, q, deleted, repetitions):
    modulus = p**(q+1)
    retained = [j for j in range(1, d+1) if j not in deleted]
    denominator_inverse = 1
    for j in retained:
        denominator_inverse = denominator_inverse*pow(j//p if j%p == 0 else j, -1, modulus) % modulus
    weights = shift_weights(repetitions)

    def evaluate_scaled(s, exponent):
        out = 0
        for offset, coefficient in weights:
            value = denominator_inverse
            location = s+offset
            for j in retained:
                value = value*(j-location) % modulus
            out += coefficient*value
        out %= modulus
        scale = p**(q-exponent)
        assert out % scale == 0
        return out//scale % p

    return evaluate_scaled


def verify_modular(d, p, deleted, repetitions, clear_units=False):
    q, b = divmod(d, p)
    assert p*p>d and 12*repetitions<=b
    assert all(a%12==0 and 12*repetitions<a<p for a in deleted)
    E, U, leading, compact_heads, residues = compact(q)
    Q = product_evaluator(d, p, q, deleted, repetitions)
    assert all(Q(p*z, 0) == mod(evaluate(E, z), p) for z in range(q+1))
    computed = [mod(value, p) for value in compact_heads]
    for a in range(1, p):
        values = [mod(leading, p)*Q(a+p*z, 1)*pow(a, -1, p)%p for z in range(q+1)]
        if not any(values):
            continue
        assert a%12 == 0 and not clear_units
        for i, norm in enumerate(PHASES):
            computed[i] = (computed[i]-mod(2*values[0]+trace_evaluate(values[1:], norm), p)) % p
    expected = compact_heads if clear_units else residues
    assert computed == [mod(value, p) for value in expected], (d, p, deleted, computed, expected)
    return sum(a*b for a, b in zip(COEFFICIENTS, computed)) % p


def verify():
    for j in range(4):
        assert sum(weight*norm**j for weight, norm in zip(COEFFICIENTS, PHASES)) == int(j == 3)
    target_weights = (F(-63, 32), F(-728, 729), F(-63, 4096), F(63*728, 64*729))
    target = sum(a*b for a, b in zip(COEFFICIENTS, target_weights))
    assert target > 18
    assert 3**9 < 12**4 and 864*12 < 12500
    assert sum(F(11, 4)**j/factorial(j) for j in range(7)) > 14
    width = sum(F(43, 50*q)-F(1, q+1) for q in range(1, 6))
    width += sum(F(9, 1000*q) for q in range(1, 7))
    assert width == F(32143, 60000)
    kappa6 = inverse_jet(product_polynomial(range(1, 7)))[6]
    protection = kappa6/3
    for q in range(1, 8):
        _, _, _, _, residues = compact(q)
        assert sum(a*b for a, b in zip(COEFFICIENTS, residues)) == (0 if q < 7 else protection)
    p = 13
    for q in range(1, 8):
        B = product_polynomial(j for j in range(1, q*p+1) if j != 12)
        _, _, _, _, residues = compact(q)
        computed = [mod(p**7*head(B, norm), p) for norm in PHASES]
        assert computed == [mod(value, p) for value in residues], (q, computed)
    deleted = set(range(24, 181, 12))
    for p in (191, 193):
        for q in range(1, 8):
            actual = verify_modular(q*p+12, p, deleted, 1)
            assert actual == (0 if q < 7 else mod(protection, p)), (p, q, actual)
        for q in range(1, 7):
            actual = verify_modular(q*p+185, p, deleted, 1, clear_units=True)
            assert actual == (0 if q < 6 else mod(protection, p)), (p, q, actual)
    return target, protection, 28, 26


if __name__ == '__main__':
    print('Target coefficient, protected residue, exact heads, shifted prime cases:', verify())
